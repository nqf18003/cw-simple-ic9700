"""CW Simple IC-9700（日本語名: CW最小限 IC-9700）

IC-9700 USB コントローラー（ウェブ版）の exe 版を、CW最小限 FTDX10 にならって最小限にしたもの（2026-11-23 に名前を変えた）。

IC-9700 に USB ケーブル（COM ポート、CI-V）でつなぎ、CW 運用に要るものだけを操作する Windows ソフト。
CW最小限 FTDX10（ftdx10-clar/）にならった最小限の画面（2026-11-23 ユーザーの希望）:
  周波数・大きなつまみ・1目盛り、RIT（スライダー）、CW スピード・ブレークイン、送信パワー（スライダーと W ボタン）、帯域幅。
  0.4.0 で電源 ON/OFF のボタンと、ログソフトの中継（com0com の仮想 COM）を足した（FTDX10 版にならった。2026-11-23 ユーザーの希望）。
命令や読み出しの決まりはウェブ版（ic9700-usb/app.js）と同じ（ic9700-usb/CLAUDE.md）。

しくみ:
  - 読む糸（Link._read_loop）: COM ポートから読み、FE FE … FD に分けて、返事を待っているもの（send_wait）に渡し、
    画面の糸にも渡す（ui_q）。
  - 送る糸（App._worker）: 仕事（job）を 1 つずつ順に行う。命令を送る・返事を待つのは、すべてこの糸。
  - 画面の糸（tkinter）: 届いた返事で表示を変え、ボタンが押されたら仕事を積む。0.25 秒ごとに「いつもの読み出し」を積む。
  - 中継の糸（RelayPort._loop）: ログソフトとつなぐ仮想 COM から読み、届いた命令を送る糸の仕事にして無線機へ送り、返事を仮想 COM へ返す。
データは無線機（USB の COM ポート）と、中継を使うときは仮想 COM（同じパソコンのログソフト）とやりとりするだけ。ネットには何も送らない。
"""

import gc
import json
import math
import os
import queue
import string
import sys
import threading
import time
import tkinter as tk
from tkinter import messagebox, ttk

try:
    import serial
    import serial.tools.list_ports
except ImportError:  # selftest・デモだけなら無くても動く
    serial = None

VERSION = "0.4.8"
RADIO_ADDR = 0xA2   # IC-9700 の CI-V アドレス（初期値 A2h）
CTRL_ADDR = 0xE0    # こちらのアドレス
POLL_MS = 250       # いつもの読み出しの間隔
POLL_WAIT = 0.3     # いつもの読み出しで、1 つの返事を待つ最長（秒）
BAUDS = [115200, 57600, 38400, 19200, 9600, 4800]
TS_TABLE = [0, 100, 500, 1000, 5000, 6250, 10000, 12500, 20000, 25000, 50000, 100000]
FINE_HZ = 10        # TS OFF のときの 1 目盛り（本体は 10 Hz。ファインチューニング ON なら 1 Hz だが CI-V で読めない）
DEG_PER_STEP = 10   # つまみ 10° で 1 目盛り
RIT_MAX = 100       # RIT のスライダーの端（Hz）。10 Hz ごと。「×10」に印を付けると ±1000 Hz・100 Hz ごと
                    # （0.4.5 で ±1000 Hz にしたが、0.4.6 で CW最小限 FTDX10 と同じ ×10 の形にした。ユーザーの希望）
# 電源を入れる命令（18 01）の前に付ける FE の数（IC-9700 CI-V 説明書: 速さごとに決まっている。115200 bps なら 119 個）
POWER_ON_FE = {115200: 119, 57600: 59, 38400: 40, 19200: 20, 9600: 9, 4800: 5}
POWER_ON_WAIT = 15  # 電源を入れてから、立ち上がって返事をするまで待つ最長（秒）
POWER_OFF_TRIES = 3 # 電源を切る命令を送り直す回数
# 本体から何も届かない時間がこれを超えたら「電源が切れた」と考えて切断する（秒）。
# 0.4.0 は「周波数の返事が 3 回続けて 0.3 秒以内に来ない」だけで切っていたが、本体のダイヤルを回している間は
# 返事が遅れるため、回すと切断されていた（2026-11-23 ユーザー報告）。遅れて届いた返事も「届いた」に数える。
RADIO_GONE_SEC = 5.0
# 周波数の読み出しで返事を待つ最長（秒）と、返事が来なかったとき次を送るまで待つ最長（秒）。
# 0.4.1 では、本体のダイヤルを回して返事が遅れている間も 0.3 秒であきらめて次々に問い合わせを送っていた。
# 本体に問い合わせがたまり、古い周波数の返事が 1 つずつ届いて、表示がゆっくり追いかけた（2026-11-23 ユーザー報告）。
# 今は返事を長めに待ち、来なければ本体から何か届くまで（最長 HOLD 秒）次を送らない。問い合わせは 1 つしか出さない。
FREQ_WAIT = 1.0
FREQ_HOLD = 2.0
ACK_WAIT = 0.3      # 中継の命令を送る前に、このソフトの設定の命令への OK（FB/FA）を待つ最長（秒）
RELAY_MAX = 4       # 中継の仕事がこれ以上たまっていたら、ログソフトの命令を捨てる（ログソフトは送り直す）

MODE_NAMES = {0x00: "LSB", 0x01: "USB", 0x02: "AM", 0x03: "CW", 0x04: "RTTY", 0x05: "FM",
              0x07: "CW-R", 0x08: "RTTY-R", 0x17: "DV", 0x22: "DD"}
BANDS = [
    {"code": 0x01, "name": "144", "lo": 144_000_000, "hi": 148_000_000, "hz": 144_050_000},
    {"code": 0x02, "name": "430", "lo": 420_000_000, "hi": 450_000_000, "hz": 430_050_000},
    {"code": 0x03, "name": "1200", "lo": 1_240_000_000, "hi": 1_300_000_000, "hz": 1_295_000_000},
]
# 機種ごとのバンドの最大出力（W）。CI-V では機種を見分けられないので画面で選ぶ（初めは 50 W。ユーザーの機械は 50 W。
# IC-9700M という機種は無いと分かったので、選びの名前は 50 W／20 W（IC-9700S）／100 W（海外版）にした。2026-11-23 ユーザーの指摘）
MODELS = {"w50": {0x01: 50, 0x02: 50, 0x03: 10}, "w20": {0x01: 20, 0x02: 20, 0x03: 10},
          "w100": {0x01: 100, 0x02: 75, 0x03: 10}}
# W ボタン（そのバンドの最大出力ごと）。FTDX10 版の 5/10/20/50/100 W ボタンにならった
W_BUTTONS = {10: [1, 2, 5, 10], 20: [2, 5, 10, 20], 50: [5, 10, 20, 50], 75: [5, 10, 25, 50, 75], 100: [5, 10, 20, 50, 100]}

GREEN = "#2e7d32"   # ON のボタンの色（FTDX10 版のキーヤー ON と同じ）
ON_BG = "#bcd8ff"   # 選んでいるボタンの色

# 画面の文字（キー → (日本語, 英語)）。足すときは両方書く。{ } の名前は両方でそろえる（自己テストで確かめる）
TEXTS = {
    "app_name": ("CW最小限 IC-9700", "CW Simple IC-9700"),
    "lang_btn": ("English", "日本語"),
    "power_on": ("電源を入れる", "Power ON"),
    "power_off": ("電源を切る", "Power OFF"),
    "power_busy": ("電源を入れ中…", "Powering on…"),
    "power_off_busy": ("電源を切り中…", "Powering off…"),
    "q_power_off": ("無線機の電源を切りますか？", "Turn the radio off?"),
    "q_close_power_off": ("無線機の電源も切りますか？\n\nはい: 電源を切ってから閉じる\nいいえ: 電源は入れたまま閉じる\nキャンセル: 閉じない",
                          "Also turn the radio off?\n\nYes: turn it off, then close\nNo: close and leave it on\nCancel: do not close"),
    "e_close_power_off": ("無線機の電源を切れなかったので、閉じるのをやめました。", "The radio could not be turned off, so the program was not closed."),
    "relay": ("中継する", "Relay"),
    "relay_hint": ("↑ ログソフト（CTESTWIN など）とつなぐ仮想 COM（com0com）の片方",
                   "↑ One side of the virtual COM pair (com0com) shared with your logger (e.g. CTESTWIN)"),
    "relaying": ("中継中", "Relaying"),
    "relay_failed": ("失敗", "Failed"),
    "relay_stopped": ("停止", "Stopped"),
    "sec_conn": ("接続（USB）", "Connection (USB)"),
    "port": ("COM ポート", "COM port"),
    "refresh": ("更新", "Refresh"),
    "baud": ("速さ (bps)", "Baud (bps)"),
    "connect": ("接続", "Connect"),
    "disconnect": ("切断", "Disconnect"),
    "demo": ("デモ", "Demo"),
    "port_hint": ("↑ IC-9700 の COM ポートは 2 つ。番号の小さいほう（CI-V）を選ぶ", "↑ The IC-9700 has two COM ports. Choose the lower number (CI-V)"),
    "sec_rit": ("RIT（受信だけずらす。スライダーから手を離すと送ります）", "RIT (receive only; sent when you release the slider)"),
    "rit_note": ("IC-9700は送信だけはずらせないので、受信をずらします。無線機で変えると、ここも合わせて変わります",
                 "The IC-9700 cannot shift only the transmit frequency, so this shifts the receive frequency. Changes on the radio are followed here."),
    "x10": ("×10（±1000 Hz）", "×10 (±1000 Hz)"),
    "sec_cwpwr": ("CW・送信パワー", "CW / RF power"),
    "speed": ("CW スピード  {v}", "CW speed  {v}"),
    "bk": ("ブレークイン", "Break-in"),
    "keytype": ("キーの種類", "Key type"),
    "key0": ("ストレート", "Straight"),
    "key1": ("バグ", "Bug"),
    "key2": ("パドル", "Paddle"),
    "pwr": ("RF パワー  {v}", "RF power  {v}"),
    "model": ("機種", "Model"),
    "model_w50": ("50 W", "50 W"),
    "model_w20": ("20 W（IC-9700S）", "20 W (IC-9700S)"),
    "model_w100": ("100 W（海外版）", "100 W (export version)"),
    "sec_fil": ("フィルター", "Filter"),
    "width": ("幅（WIDTH）  {v}", "Width  {v}"),
    "fil_fixed": ("このモードでは変えられません", "fixed in this mode"),
    "sec_state": ("無線機の今の状態（つまみで周波数を変えられます）", "Radio status (turn the knob to change the frequency)"),
    "tx_freq": ("送信（ダイヤルの周波数）", "Transmit (dial frequency)"),
    "rx_freq": ("受信（RIT でずらした分を入れた周波数）", "Receive (including the RIT shift)"),
    "rx_shift": ("送信から {v}", "{v} from transmit"),
    "rx_same": ("RIT OFF（送信と同じ）", "RIT OFF (same as transmit)"),
    "step": ("1目盛り", "Step"),
    "locked": ("本体のダイヤルがロックされています", "The dial is locked on the radio"),
    "loading": ("本体から読み取り中…", "Reading from the radio…"),
    "m_hello": ("COM ポートを選んで「接続」を押してください（無線機が無いときは「デモ」で画面を試せます）。",
                "Choose the COM port and press Connect (\"Demo\" lets you try the screen without a radio)."),
    "m_no_serial": ("pyserial が入っていないので、接続できません（デモは使えます）。", "pyserial is not installed (Demo still works)."),
    "m_no_port": ("COM ポートを選んでください。", "Choose a COM port."),
    "m_connecting": ("接続しています…", "Connecting…"),
    "m_checking": ("無線機の返事を確かめています…", "Checking the reply from the radio…"),
    "m_connected": ("接続しました: {port}（{baud} bps）", "Connected: {port} ({baud} bps)"),
    "m_demo": ("デモ（にせの IC-9700）に接続しました。", "Connected to the demo (a fake IC-9700)."),
    "m_wrong_port": ("このポートは周波数の知らせは届きますが、操作を受け付けません。もう片方（番号の小さいほう）の COM ポートを選んでください。",
                     "This port receives frequency reports but does not accept commands. Choose the other COM port (the lower number)."),
    "m_no_reply": ("無線機から返事がありません。もう片方の COM ポートを選んでみてください。それでもだめなら、本体の電源・CI-V アドレス（A2）・速さ・「CI-V USB ポート」の設定を確かめてください。",
                   "No reply from the radio. Try the other COM port. If that fails, check the power, CI-V address (A2), baud rate and \"CI-V USB Port\" setting."),
    "m_busy": ("{port} を開けません。ほかのソフト（WSJT-X・HAMLOG・ウェブ版など）が使っていないか確かめてください。（{msg}）",
               "Cannot open {port}. Make sure no other program (WSJT-X, HAMLOG, the web version, etc.) is using it. ({msg})"),
    "m_failed": ("接続できませんでした: {msg}", "Could not connect: {msg}"),
    "m_closed": ("切断しました。", "Disconnected."),
    "m_lost": ("無線機との接続が切れました（ケーブル・電源を確かめてください）。", "The connection was lost (check the cable and power)."),
    "m_radio_off": ("無線機から返事が無くなったので、切断しました（電源が切れたのかもしれません）。",
                    "The radio stopped answering, so it was disconnected (it may have been turned off)."),
    "m_powering_off": ("無線機の電源を切っています…", "Turning the radio off…"),
    "m_power_off": ("無線機の電源を切りました。", "The radio was turned off."),
    "m_power_off_fail": ("電源を切る命令を {n} 回送りましたが、無線機が切れませんでした。もう一度押すか、無線機の電源スイッチで切ってください。",
                         "The power-off command was sent {n} times, but the radio stayed on. Press again, or use the radio's power switch."),
    "m_powering_on": ("{port} から無線機の電源を入れています…", "Turning the radio on via {port}…"),
    "m_power_wait": ("無線機が立ち上がるのを待っています…（{n} 秒）", "Waiting for the radio to start… ({n} s)"),
    "m_power_on_fail": ("電源を入れる命令を送りましたが、無線機の返事がありません。無線機の電源スイッチで入れてから「接続」を押してください。",
                        "The power-on command was sent, but the radio did not answer. Turn the radio on with its power switch, then press \"Connect\"."),
    "m_power_on_done": ("無線機の電源を入れて、接続しました: {port}", "Turned the radio on and connected: {port}"),
    "m_already_on": ("無線機の電源はすでに入っていたので、そのまま接続しました: {port}", "The radio was already on, so it was simply connected: {port}"),
    "m_relay_noport": ("中継に使う仮想 COM ポートが見つかりません。com0com を入れてから「更新」を押してください。",
                       "No virtual COM port for relaying. Install com0com, then press \"Refresh\"."),
    "m_relay_same": ("中継には、無線機とは別の COM ポート（com0com の仮想 COM）を選んでください。",
                     "For relaying, choose a COM port other than the radio's (a com0com virtual port)."),
    "m_relay_open_fail": ("中継用の {port} を開けませんでした: {e}", "Could not open {port} for relaying: {e}"),
    "m_relaying": ("{port} で中継しています。ログソフトは、{port} と組になっている方の COM につなぎ、無線機は IC-9700（アドレス A2）にしてください。",
                   "Relaying on {port}. Connect your logger to the COM port paired with {port}, as an IC-9700 (address A2)."),
    "m_relay_stopped": ("中継が止まりました: {e}", "Relay stopped: {e}"),
}


def app_dir():
    if getattr(sys, "frozen", False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


SETTINGS_PATH = os.path.join(app_dir(), "cw_simple_ic9700_settings.json")


def clean_settings(d):
    """設定ファイルの中身がこわれていても動くように、おかしい値を取り除く（無ければ初めの値になる。0.4.8）"""
    if not isinstance(d, dict):
        return {}
    d = dict(d)
    if type(d.get("baud")) is not int or d["baud"] not in BAUDS:
        d.pop("baud", None)
    if not isinstance(d.get("model"), str) or d["model"] not in MODELS:
        d.pop("model", None)
    for key in ("port", "relay_port"):
        if not isinstance(d.get(key), str):
            d.pop(key, None)
    return d


def now():
    return time.monotonic()


def jround(x):
    """JavaScript の Math.round と同じ四捨五入（Python の round は偶数に丸めるため）。"""
    return int(math.floor(x + 0.5))


# ---------------------------------------------------------------- CI-V の形

def civ(*body):
    return bytes([0xFE, 0xFE, RADIO_ADDR, CTRL_ADDR, *body, 0xFD])


def bcd_to_hz(b):
    hz, scale = 0, 1
    for x in b:
        hz += (x & 0x0F) * scale
        scale *= 10
        hz += (x >> 4) * scale
        scale *= 10
    return hz


def hz_to_bcd(hz):
    out = []
    for _ in range(5):
        lo = hz % 10
        hz //= 10
        hi = hz % 10
        hz //= 10
        out.append((hi << 4) | lo)
    return out


def offset_to_bytes(hz):
    """RIT のずらす量 → 3 バイト [10 Hz|1 Hz] [1 kHz|100 Hz] [符号 00=+ 01=−]"""
    a = min(9999, abs(jround(hz)))
    d = [a % 10, a // 10 % 10, a // 100 % 10, a // 1000 % 10]
    return [(d[1] << 4) | d[0], (d[3] << 4) | d[2], 0x01 if hz < 0 else 0x00]


def bytes_to_offset(b):
    a = (b[0] & 0x0F) + (b[0] >> 4) * 10 + (b[1] & 0x0F) * 100 + (b[1] >> 4) * 1000
    return -a if b[2] == 0x01 else a


def num_to_bcd2(n):
    n = max(0, min(255, jround(n)))
    return [n // 100, ((n // 10 % 10) << 4) | (n % 10)]


def bcd2_to_num(b):
    return (b[0] >> 4) * 1000 + (b[0] & 0x0F) * 100 + (b[1] >> 4) * 10 + (b[1] & 0x0F)


def wpm_to_raw(w):
    return (w - 6) * 255 / 42


def raw_to_wpm(v):
    return jround(6 + v * 42 / 255)


def pct_to_raw(p):
    return p * 255 / 100


def raw_to_pct(v):
    return jround(v * 100 / 255)


def bcd1_to_num(b):
    return (b >> 4) * 10 + (b & 0x0F)


def num_to_bcd1(n):
    return ((n // 10 % 10) << 4) | (n % 10)


def width_max(mode):
    """そのモードで帯域幅を変えられる番号の上限（変えられないモードは None）"""
    if mode in (0x00, 0x01, 0x03, 0x07):
        return 40
    if mode in (0x04, 0x08):
        return 31
    if mode == 0x02:
        return 49
    return None


def idx_to_hz(mode, i):
    if mode == 0x02:
        return (i + 1) * 200
    return (i + 1) * 50 if i < 10 else (i - 4) * 100


def fmt_width(hz):
    if hz >= 1000:
        return f"{hz / 1000:.{2 if hz % 100 else 1}f} kHz"
    return f"{hz} Hz"


def fmt_freq(hz):
    s = str(hz).rjust(7, "0")
    return f"{s[:-6]}.{s[-6:-3]}.{s[-3:]}"


def fmt_mhz(hz):
    return f"{hz / 1e6:.6f}"


def fmt_step(s):
    return f"{s // 1000 if s % 1000 == 0 else s / 1000} kHz" if s >= 1000 else f"{s} Hz"


def fmt_offset(hz):
    return f"{'+' if hz > 0 else '−' if hz < 0 else '±'}{abs(hz)} Hz"


def fmt_w(x):
    if x < 1:
        return f"{x:.2f}"
    if x < 10:
        return f"{x:.1f}"
    return str(jround(x))


def band_of(hz):
    for b in BANDS:
        if b["lo"] <= hz <= b["hi"]:
            return b
    return None


def port_sort_key(name):
    digits = "".join(ch for ch in name if ch.isdigit())
    return (0 if name.upper().startswith("COM") else 1, int(digits) if digits else 0, name)


def registry_serial_ports():
    """Windows の「HARDWARE\\DEVICEMAP\\SERIALCOMM」から COM ポートを読む（CW最小限 FTDX10 と同じ）。
    com0com の仮想 COM（use Ports class なし）は pyserial の一覧に出ないが、ここには載っている。
    → {'COM20': '\\Device\\com0com10', ...}"""
    try:
        import winreg
    except ImportError:
        return {}
    found = {}
    try:
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"HARDWARE\DEVICEMAP\SERIALCOMM") as k:
            i = 0
            while True:
                try:
                    dev, port, _ = winreg.EnumValue(k, i)
                except OSError:
                    break
                found[str(port)] = str(dev)
                i += 1
    except OSError:
        pass
    return found


def list_serial_ports():
    """COM ポートの一覧（'COM9  説明' の形、番号の小さい順）。com0com の仮想 COM も入れる。"""
    desc = {}
    if serial:
        for p in serial.tools.list_ports.comports():
            desc[p.device] = p.description or ""
    for port, dev in registry_serial_ports().items():
        if port not in desc:
            desc[port] = "com0com (virtual COM)" if "com0com" in dev.lower() else dev
    return [f"{n}  {desc[n]}".strip() for n in sorted(desc, key=port_sort_key)]


def open_serial(port, baud):
    s = serial.Serial()
    s.port = port
    s.baudrate = baud
    s.timeout = 0.1
    s.write_timeout = 1
    # DTR・RTS は下げたまま開く（pyserial は初めは上げる。本体の USB SEND・USB キーイングに割り当てていると送信してしまうため）
    s.dtr = False
    s.rts = False
    s.open()
    return s


def open_relay_serial(port, baud):
    s = serial.Serial()
    # com0com の名前（CNCA0 など）は '\\.\\' を付けないと開けない
    s.port = port if port.upper().startswith("COM") else "\\\\.\\" + port
    s.baudrate = baud
    s.timeout = 0.1
    s.write_timeout = 1
    s.open()
    return s


# ---------------------------------------------------------------- 通信

class FrameParser:
    """届いたバイトを FE … FD のかたまりに分ける"""

    def __init__(self, on_frame):
        self.buf = bytearray()
        self.on_frame = on_frame

    def push(self, data):
        for b in data:
            self.buf.append(b)
            if b == 0xFD:
                i = self.buf.find(0xFE)
                if i >= 0:
                    j = i
                    while j < len(self.buf) and self.buf[j] == 0xFE:
                        j += 1
                    # 頭の FE がいくつあっても FE FE にそろえる（電源を入れる命令 18 01 は FE をたくさん前に付ける）
                    self.on_frame(b"\xFE\xFE" + bytes(self.buf[j:]))
                self.buf = bytearray()
            if len(self.buf) > 512:
                self.buf = bytearray()


class Link:
    """COM ポート（または偽の IC-9700）1 つ。読む糸を持ち、返事を待つ仕組み（send_wait）を持つ。"""

    def __init__(self, ser, on_frame, on_lost):
        self.ser = ser
        self.on_frame = on_frame     # 読む糸から呼ぶ
        self.on_lost = on_lost       # 急に切れたとき（読む糸から呼ぶ）
        self.closed = False
        self.heard = False           # 本体から何か届いた（まちがった COM ポートでも、本体が自分から知らせる周波数は届く）
        self.last_heard = now()      # 本体から最後に何か届いた時刻（返事を待っていないときに遅れて届いたものも）
        self.wlock = threading.Lock()
        self.write_lock = threading.Lock()
        self.waiters = []
        self.acks = 0                # 返事を待たずに送った設定の命令のうち、OK（FB/FA）がまだ来ていない数
        self.ack_cv = threading.Condition()
        self.parser = FrameParser(self._frame)
        self.thread = threading.Thread(target=self._read_loop, daemon=True)

    def start(self):
        self.thread.start()

    def _read_loop(self):
        try:
            while not self.closed:
                n = self.ser.in_waiting
                data = self.ser.read(n or 1)
                if data:
                    self.parser.push(data)
        except Exception:
            pass
        if not self.closed:
            self.close()
            self.on_lost()

    def _frame(self, f):
        if len(f) < 6 or f[1] != 0xFE or f[3] != RADIO_ADDR:   # こだま（FE FE A2 E0 …）は自分あてではないので受け流す
            return
        self.heard = True
        self.last_heard = now()
        if f[4] in (0xFA, 0xFB) and f[2] == CTRL_ADDR:
            with self.ack_cv:
                self.acks = max(0, self.acks - 1)
                self.ack_cv.notify_all()
        with self.wlock:
            for w in list(self.waiters):
                if w["match"](f):
                    self.waiters.remove(w)
                    w["frame"] = f
                    w["ev"].set()
        self.on_frame(f)

    def write(self, data):
        if self.closed:
            raise IOError("closed")
        with self.write_lock:
            self.ser.write(data)

    def write_set(self, data):
        """設定の命令を送る（返事は待たないが、OK がまだ来ていないことを数えておく）。"""
        with self.ack_cv:
            self.acks += 1
        try:
            self.write(data)
        except Exception:
            with self.ack_cv:
                self.acks = max(0, self.acks - 1)
            raise

    def wait_acks(self, timeout):
        """送りっぱなしの設定の命令への OK が、みな届くのを待つ。来なければあきらめて数え直す。"""
        with self.ack_cv:
            self.ack_cv.wait_for(lambda: self.acks == 0 or self.closed, timeout)
            self.acks = 0

    def send_wait(self, data, timeout=1.0, match=None):
        """命令を送り、その返事（同じ命令・番号で始まるもの。「できません」FA でもよい）を待つ。来なければ None。"""
        body = data[4:-1]
        m = match or (lambda f: f[4] == 0xFA or f[4:4 + len(body)] == body)
        w = {"match": m, "ev": threading.Event(), "frame": None}
        with self.wlock:
            self.waiters.append(w)
        try:
            self.write(data)
        except Exception:
            pass
        w["ev"].wait(timeout)
        with self.wlock:
            if w in self.waiters:
                self.waiters.remove(w)
        return w["frame"]

    def close(self):
        if self.closed:
            return
        self.closed = True
        with self.wlock:
            for w in self.waiters:
                w["ev"].set()
            self.waiters.clear()
        try:
            self.ser.close()
        except Exception:
            pass


class RelayPort:
    """中継用の仮想 COM（ログソフトの相手）。読む糸を持ち、届いた FE … FD を on_frame に渡す（読む糸から呼ぶ）。
    書き込みは専用の書く糸で行う（write は積むだけで、すぐ戻る）。
    com0com は、相手側（ログソフト）が開いていないと、書き込みが write_timeout（1 秒）まで止まる。0.4.0〜0.4.2 は本体の読む糸から
    直接書いていたので、本体が自分から出す周波数の知らせ（ダイヤルを回すと毎秒約 30 回）ごとに 1 秒止まり、表示が古い値を
    1 つずつゆっくり追いかけた（「返事が無くなった」で切れたのも同じ原因。2026-11-23 実機の記録で分かった）。"""

    QMAX = 64

    def __init__(self, ser, on_frame):
        self.ser = ser
        self.on_lost = None          # 急に読めなくなったとき on_lost(説明)（読む糸から呼ぶ）
        self.closed = False
        self.lock = threading.Lock()
        self.outq = queue.Queue(self.QMAX)
        self.parser = FrameParser(on_frame)
        self.thread = threading.Thread(target=self._loop, daemon=True)
        self.wthread = threading.Thread(target=self._write_loop, daemon=True)

    def start(self):
        self.thread.start()
        self.wthread.start()

    def _write_loop(self):
        while not self.closed:
            try:
                data = self.outq.get(timeout=0.2)
            except queue.Empty:
                continue
            try:
                with self.lock:
                    self.ser.write(data)
            except Exception:
                # 相手が開いていない・読んでいない → たまっているものは捨てる（古い知らせを後から送らない）
                self._drain()

    def _drain(self):
        try:
            while True:
                self.outq.get_nowait()
        except queue.Empty:
            pass

    def _loop(self):
        err = ""
        try:
            while not self.closed:
                n = self.ser.in_waiting
                data = self.ser.read(n or 1)
                if data:
                    self.parser.push(data)
        except Exception as e:
            err = str(e)
        if not self.closed:
            self.close()
            if self.on_lost:
                self.on_lost(err)

    def write(self, data):
        """積むだけ（すぐ戻る）。あふれたら捨てる。"""
        if self.closed:
            return
        try:
            self.outq.put_nowait(bytes(data))
        except queue.Full:
            pass

    def close(self):
        self.closed = True
        self._drain()
        try:
            self.ser.close()
        except Exception:
            pass


class FakeIC9700:
    """デモ・自己テスト用の偽の IC-9700（pyserial の Serial と同じ使い方: write・read・in_waiting・close）。
    wrong_port=True: 番号の大きいほうの COM ポートのまね（命令には返事をせず、周波数の知らせ 00 だけを出す）"""

    def __init__(self, wrong_port=False):
        self.wrong_port = wrong_port
        self.power = True        # 電源。切れているときは、FE をたくさん付けた 18 01 だけを受け付ける
        self.wake_ok = False
        self.boot_sec = 1.0      # 電源を入れてから返事をするまで
        self.n03 = 0             # 周波数の問い合わせを受けた回数（自己テストで見る）
        self.slow = 0.0          # 返事を遅らせる秒数（本体のダイヤルを回している間のまね）
        self.to = CTRL_ADDR      # 返事の宛先（命令を送ってきた相手。中継のログソフトは別のアドレスのことがある）
        self.cv = threading.Condition()
        self.out = bytearray()
        self.closed = False
        self.hz = 144_050_000
        self.lock = 0
        self.ts = 0x01
        self.off = [0x00, 0x00, 0x00]
        self.rit = 0
        self.wpm = [0x01, 0x28]
        self.pwr = [0x02, 0x55]
        self.bk = 0x01
        self.key = 0x02
        self.nsw = {0x76: 0x02, 0x77: 0x02}
        self.mode = 0x03
        self.fil = 0x01
        self.widths = {1: 0x16, 2: 0x09, 3: 0x04}
        self.stack = {0x01: [[144_050_000, 0x03, 0x01], [144_279_000, 0x01, 0x01], [145_500_000, 0x05, 0x01]],
                      0x02: [[430_050_000, 0x03, 0x01], [433_000_000, 0x05, 0x01], [430_090_000, 0x01, 0x01]],
                      0x03: [[1_295_000_000, 0x03, 0x01], [1_294_100_000, 0x01, 0x01], [1_295_000_000, 0x05, 0x01]]}
        self.f16 = {0x02: 0, 0x22: 0, 0x40: 0, 0x41: 0, 0x48: 0}
        self.cw_texts = []       # 受け取ったモールス文（自己テストで見る）
        self.lock_log = []       # ロックの変化（自己テストで見る）
        self.parser = FrameParser(self._cmd)

    @property
    def in_waiting(self):
        with self.cv:
            return len(self.out)

    def read(self, n=1):
        with self.cv:
            if not self.out and not self.closed:
                self.cv.wait(0.1)
            if self.closed:
                raise IOError("closed")
            data = bytes(self.out[:n])
            del self.out[:n]
            return data

    def write(self, data):
        if self.closed:
            raise IOError("closed")
        if not self.power and bytes([0xFE] * 5) in bytes(data):
            self.wake_ok = True
        self.parser.push(data)
        return len(data)

    def _boot(self):
        self.power = True

    def transceive(self):
        """本体が自分から知らせる周波数（宛先 00）を 1 つ出す"""
        with self.cv:
            self.out += bytes([0xFE, 0xFE, 0x00, RADIO_ADDR, 0x00, *hz_to_bcd(self.hz), 0xFD])
            self.cv.notify_all()

    def close(self):
        with self.cv:
            self.closed = True
            self.cv.notify_all()

    def _reply(self, *body):
        if self.slow:
            threading.Timer(self.slow, lambda: self._put(body)).start()
            return
        self._put(body)

    def _put(self, body):
        with self.cv:
            self.out += bytes([0xFE, 0xFE, self.to, RADIO_ADDR, *body, 0xFD])
            self.cv.notify_all()

    def _ok(self):
        self._reply(0xFB)

    def _cmd(self, b):
        if len(b) < 6 or b[2] != RADIO_ADDR:
            return
        if not self.power:
            if b[4] == 0x18 and b[5] == 0x01 and self.wake_ok:
                self.wake_ok = False
                threading.Timer(self.boot_sec, self._boot).start()
            return
        self.to = b[3]
        if b[4] == 0x18 and b[5] == 0x00:
            self._ok()
            self.power = False
            return
        if self.wrong_port:
            self._reply(0x00, *hz_to_bcd(self.hz))
            return
        c, n = b[4], len(b)
        if c == 0x03:
            self.n03 += 1
            self._reply(0x03, *hz_to_bcd(self.hz))
        elif c == 0x05:
            self.hz = bcd_to_hz(b[5:10])
            self._ok()
        elif c == 0x10:
            if n > 6 and (b[5] & 0x0F > 9 or bcd1_to_num(b[5]) >= len(TS_TABLE)):
                self._reply(0xFA)
            elif n > 6:
                self.ts = b[5]
                self._ok()
            else:
                self._reply(0x10, self.ts)
        elif c == 0x21:
            sub, setting = b[5], n > 7
            if sub == 0x00:
                if setting:
                    self.off = list(b[6:9])
                    self._ok()
                else:
                    self._reply(0x21, 0x00, *self.off)
            elif sub == 0x01:
                if setting:
                    self.rit = b[6]
                    self._ok()
                else:
                    self._reply(0x21, 0x01, self.rit)
            else:
                self._reply(0xFA)   # IC-9700 には ΔTX が無い
        elif c == 0x14 and b[5] in (0x0C, 0x0A, 0x07, 0x08):
            k = {0x0C: "wpm", 0x0A: "pwr"}.get(b[5])
            if n > 7:
                if k:
                    setattr(self, k, list(b[6:8]))
                self._ok()
            elif k:
                self._reply(0x14, b[5], *getattr(self, k))
        elif c == 0x1A and b[5] == 0x05 and b[6] == 0x02 and b[7] == 0x27:
            if n > 9:
                self.key = b[8]
                self._ok()
            else:
                self._reply(0x1A, 0x05, 0x02, 0x27, self.key)
        elif c == 0x1A and b[5] == 0x05 and b[6] == 0x00 and b[7] in self.nsw:
            self._reply(0x1A, 0x05, 0x00, b[7], self.nsw[b[7]])
        elif c == 0x16 and b[5] in self.f16:
            if n > 7:
                self.f16[b[5]] = b[6]
                self._ok()
            else:
                self._reply(0x16, b[5], self.f16[b[5]])
        elif c == 0x16 and b[5] == 0x47:
            if n > 7:
                self.bk = b[6]
                self._ok()
            else:
                self._reply(0x16, 0x47, self.bk)
        elif c == 0x16 and b[5] == 0x50:
            if n > 7:
                self.lock = b[6]
                self.lock_log.append(b[6])
                self._ok()
            else:
                self._reply(0x16, 0x50, self.lock)
        elif c == 0x1A and b[5] == 0x01 and n > 9:   # バンドの記憶の書き込み
            if b[6] in self.stack:
                self.stack[b[6]][b[7] - 1] = [bcd_to_hz(b[8:13]), b[13], b[14]]
            self._ok()
        elif c == 0x1A and b[5] == 0x01:
            st = self.stack.get(b[6])
            st = st[b[7] - 1] if st and 1 <= b[7] <= 3 else None
            if not st:
                self._reply(0xFA)
            else:
                self._reply(0x1A, 0x01, b[6], b[7], *hz_to_bcd(st[0]), st[1], st[2], 0x00, 0x00, 0x00)
        elif c == 0x26:
            self.mode, self.fil = b[6], b[8]
            self._ok()
        elif c == 0x04:
            self._reply(0x04, self.mode, self.fil)
        elif c == 0x06:
            self.mode = b[5]
            self.fil = b[6] if n > 7 else 0x01
            self._ok()
        elif c == 0x1A and b[5] == 0x03:
            if n > 7:
                self.widths[self.fil] = b[6]
                self._ok()
            else:
                self._reply(0x1A, 0x03, self.widths[self.fil])
        elif c == 0x17:
            if b[5] == 0xFF:
                self._ok()
            elif self.mode in (0x03, 0x07):
                self.cw_texts.append(bytes(b[5:-1]).decode("ascii"))
                self._ok()
            else:
                self._reply(0xFA)


# ---------------------------------------------------------------- 画面の部品

class Knob(tk.Canvas):
    """マウスでつまんで回す大きなつまみ（CW最小限 FTDX10 と同じ）。ホイールでも回せる。時計回りで on_step(+n)。"""

    RIDGES = 48
    DEAD = 0.15   # 中心からこの割合までは角度がふらつくので使わない

    def __init__(self, master, size, on_step, on_start=None, on_release=None):
        super().__init__(master, width=size, height=size, highlightthickness=0,
                         bg=master.winfo_toplevel().cget("bg"), cursor="hand2")
        self.c = size / 2
        self.on_step, self.on_start, self.on_release = on_step, on_start, on_release
        self.enabled = False
        self.angle = -math.pi / 2
        self.acc = 0.0
        self.prev = None
        r = size / 2 - 4
        self.r = r
        c = self.c
        self.create_oval(c - r, c - r, c + r, c + r, fill="#1e1e1e", outline="#555", width=2)
        self.body = self.create_oval(c - r * 0.88, c - r * 0.88, c + r * 0.88, c + r * 0.88,
                                     fill="#3a3a3a", outline="#222", width=2)
        self.create_oval(c - r * 0.62, c - r * 0.62, c + r * 0.62, c + r * 0.62, fill="#474747", outline="#333")
        self.ridges = [self.create_line(0, 0, 0, 0, fill="#6a6a6a", width=2) for _ in range(self.RIDGES)]
        self.dimple = self.create_oval(0, 0, 0, 0, fill="#2a2a2a", outline="#888", width=2)
        self.redraw()
        self.bind("<ButtonPress-1>", self.press)
        self.bind("<B1-Motion>", self.drag)
        self.bind("<ButtonRelease-1>", self.release)
        self.bind("<MouseWheel>", self.wheel)

    def set_enabled(self, v):
        self.enabled = v
        if not v:
            self.prev = None
        self.itemconfig(self.body, fill="#3a3a3a" if v else "#2b2b2b")
        self.config(cursor="hand2" if v else "arrow")

    def redraw(self):
        c, r = self.c, self.r
        for i, line in enumerate(self.ridges):
            a = self.angle + i * 2 * math.pi / self.RIDGES
            self.coords(line, c + math.cos(a) * r * 0.89, c + math.sin(a) * r * 0.89,
                        c + math.cos(a) * r * 0.99, c + math.sin(a) * r * 0.99)
        dr, d = r * 0.11, r * 0.45
        x, y = c + math.cos(self.angle) * d, c + math.sin(self.angle) * d
        self.coords(self.dimple, x - dr, y - dr, x + dr, y + dr)

    def _near_center(self, p, q):
        """p から q へまっすぐ動かしたとき、中心のすぐ近くを通るか（中心からの座標）。"""
        dx, dy = q[0] - p[0], q[1] - p[1]
        d2 = dx * dx + dy * dy
        t = max(0.0, min(1.0, -(p[0] * dx + p[1] * dy) / d2)) if d2 else 0.0
        return math.hypot(p[0] + t * dx, p[1] + t * dy) < self.r * self.DEAD

    def press(self, e):
        if not self.enabled:
            return
        self.prev = (e.x - self.c, e.y - self.c)
        if self.on_start:
            self.on_start()

    def release(self, e):
        if self.prev is None:
            return
        self.prev = None
        if self.on_release:
            self.on_release()

    def drag(self, e):
        if self.prev is None:
            return
        old, self.prev = self.prev, (e.x - self.c, e.y - self.c)
        # 中心を横切ると角度が急に反対側へ変わり、周波数が大きく飛ぶ。そこは回したことにしない（0.4.8）
        if self._near_center(old, self.prev):
            return
        a, b = (math.atan2(y, x) for x, y in (old, self.prev))
        d = (b - a + math.pi) % (2 * math.pi) - math.pi    # 画面は y が下向きなので + が時計回り
        self.turn(math.degrees(d))

    def wheel(self, e):
        if not self.enabled:
            return
        if self.on_start:
            self.on_start()
        n = int(e.delta / 120) or (1 if e.delta > 0 else -1)
        self.turn(n * DEG_PER_STEP)
        if self.on_release:
            self.on_release()

    def turn(self, deg):
        self.angle += math.radians(deg)
        self.redraw()
        self.acc += deg
        steps = int(self.acc / DEG_PER_STEP)
        if steps:
            self.acc -= steps * DEG_PER_STEP
            self.on_step(steps)


# ---------------------------------------------------------------- 本体

class App(tk.Tk):
    def __init__(self, settings_path=SETTINGS_PATH):
        super().__init__()
        self.resizable(False, False)
        try:
            self.iconbitmap(default=sys.executable if getattr(sys, "frozen", False)
                            else os.path.join(app_dir(), "icon.ico"))
        except Exception:
            pass
        self.settings_path = settings_path
        self.settings = self.load_settings()
        self.lang = "en" if self.settings.get("lang") == "en" else "ja"
        self.model = self.settings.get("model") if self.settings.get("model") in MODELS else "w50"
        self.i18n = []
        self.last_msg = ("m_hello", {})

        self.link = None
        self.gen = 0                 # 接続・切断のたびに 1 つ増やす（前の回の仕事を止めるため）
        self.ui_q = queue.Queue()    # ほかの糸 → 画面の糸
        self.jobs = queue.Queue()    # 画面の糸 → 送る糸
        self.jlock = threading.Lock()
        self.pending = 0             # 積んである仕事の数（いつもの読み出しを含む）
        self.pending_user = 0        # そのうち、いつもの読み出し以外
        self.polling = False
        self.connecting = False
        self.demo = False
        self.power_busy = None       # "on"（電源を入れ中）・"off"（切り中）
        self.closing = False         # ×で閉じる途中（電源を切ってから閉じる）
        self.relay = None            # 中継の仮想 COM（RelayPort）
        self.relay_state = ("", "black")
        self.slide_start, self.slide_did = None, False   # スライダーに触る前の値・動かしたか（一度に動かすのは 1 本）
        self.reset_state()
        self.worker = threading.Thread(target=self._worker, daemon=True)
        self.worker.start()

        self.build()
        self.refresh_texts()
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.after(15, self.pump)
        self.after(POLL_MS, self.tick)
        if not serial:
            self.say("m_no_serial")

    def reset_state(self):
        self.cur_hz = 0
        self.locked = False
        self.step = 0
        self.pending_hz = 0
        self.flush_job = None
        self.quiet_until = 0
        self.radio_ts = None
        self.ts_on_code = 0x01
        self.last_reply = 0
        self.started_at = 0
        self.turn_idx = self.slow_idx = 0
        self.miss = 0                # いつもの読み出しで、周波数の返事が続けて来なかった回数
        self.miss_at = 0.0           # 最後に返事が来なかった時刻
        self.relay_pending = 0       # たまっている中継の仕事
        self.load_depth = 0
        self.offset_hz = 0
        self.rit_on = None
        self.offset_sent = 0
        self.rit_busy = False
        self.cw = {"wpm": None, "pct": None, "bk": None, "key": None}
        self.cw_sent = {"wpm": 0, "pct": 0, "bk": 0, "key": 0}
        self.slider_busy = {"wpm": False, "pct": False}
        self.mode = None
        self.mode_sent = 0
        self.width_idx = None
        self.width_sent = 0
        self.width_busy = False

    # ---------------- 言語
    def t(self, key, **kw):
        ja, en = TEXTS[key]
        s = en if self.lang == "en" else ja
        return s.format(**kw) if kw else s

    def tw(self, widget, key):
        self.i18n.append((widget, key))
        widget.config(text=self.t(key))
        return widget

    def say(self, key, **kw):
        self.last_msg = (key, kw)
        self.msg_var.set(self.t(key, **kw))

    def toggle_lang(self):
        self.lang = "en" if self.lang == "ja" else "ja"
        self.refresh_texts()
        self.save_settings()

    def refresh_texts(self):
        self.title(f"{self.t('app_name')}  v{VERSION}")
        for widget, key in self.i18n:
            widget.config(text=self.t(key))
        self.model_box["values"] = [self.t("model_" + k) for k in MODELS]
        self.model_box.current(list(MODELS).index(self.model))
        self.set_relay_state(*self.relay_state)
        key, kw = self.last_msg
        self.say(key, **kw)
        self.update_controls()

    # ---------------- 設定
    def load_settings(self):
        try:
            with open(self.settings_path, encoding="utf-8") as f:
                return clean_settings(json.load(f))
        except Exception:
            return {}

    def save_settings(self):
        # COM ポートは画面の表示ではなく、ユーザーが選んだもの（self.settings）を保存する。
        # ケーブルが無いときに仮に出ている別のポートで、覚えていたポートを消さないため（0.4.7）
        data = {"port": self.settings.get("port") or "", "baud": int(self.baud_var.get()),
                "lang": self.lang, "model": self.model,
                "x10": bool(self.x10_var.get()),
                "relay_on": bool(self.relay_on_var.get()), "relay_port": self.settings.get("relay_port") or ""}
        try:
            with open(self.settings_path, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False)
        except Exception:
            pass

    # ---------------- 糸のやりとり
    def post(self, fn):
        """ほかの糸から、画面の糸で fn を行う。"""
        self.ui_q.put(("c", fn))

    def pump(self):
        latest = None   # 周波数（00・03）は、たまっていたらいちばん新しいものだけ表示する（古いものを 1 つずつ追わない）
        try:
            for _ in range(500):
                item = self.ui_q.get_nowait()
                if item[0] == "f":
                    if item[1] == self.gen and self.link:
                        f = item[2]
                        if f[4] in (0x00, 0x03) and len(f) >= 11:
                            latest = f
                        else:
                            self.on_frame(f)
                else:
                    item[1]()
        except queue.Empty:
            pass
        if latest is not None and self.link:
            self.on_frame(latest)
        self.after(15, self.pump)

    def alive(self, g):
        return self.link is not None and g == self.gen

    def run(self, fn, kind="user", g="cur"):
        """送る糸に仕事を積む。g の回が終わっていたら、その仕事はしない（g=None はいつでもする）。"""
        if g == "cur":
            g = self.gen
        with self.jlock:
            self.pending += 1
            if kind != "poll":
                self.pending_user += 1
        self.jobs.put((fn, g, kind))

    def _worker(self):
        while True:
            job = self.jobs.get()
            if job is None:
                return
            fn, g, kind = job
            try:
                if g is None or self.alive(g):
                    fn()
            except Exception:
                pass
            finally:
                with self.jlock:
                    self.pending -= 1
                    if kind != "poll":
                        self.pending_user -= 1

    def cmd(self, data, read=False):
        """命令を 1 つ送る（返事は待たない）。read=True は読み出し（返事が OK ではなく値で来るもの）。"""
        self.run(lambda: self.send(data, read))

    # 以下 send・send_wait・loading は送る糸から呼ぶ
    def send(self, data, read=False):
        link = self.link
        if link:
            try:
                (link.write if read else link.write_set)(data)
            except Exception:
                pass

    def send_wait(self, data, timeout=1.0, match=None):
        link = self.link
        if not link:
            return None
        return link.send_wait(data, timeout, match)

    def loading(self, d):
        self.load_depth = max(0, self.load_depth + d)
        self.post(self.show_state)

    # ---------------- 画面を作る（並びは CW最小限 FTDX10 と同じ: 左上 接続、右上 RIT、左下 CW・送信パワー と フィルター、右下 状態とつまみ）
    def build(self):
        big = ("Yu Gothic UI", 12, "bold")
        top = ttk.Frame(self)
        top.pack(fill="x", padx=8, pady=(6, 2))
        # 電源のボタン（CW最小限 FTDX10 と同じ場所・色。入っているときは緑の「電源を切る」）
        self.power_btn = tk.Button(top, width=13, font=("Yu Gothic UI", 10, "bold"), command=self.power_pressed)
        self.power_btn.pack(side="left", padx=(0, 10))
        self.tw(ttk.Label(top, font=("Yu Gothic UI", 15, "bold")), "app_name").pack(side="left")
        self.tw(ttk.Button(top, command=self.toggle_lang), "lang_btn").pack(side="right")

        body = ttk.Frame(self)
        body.pack(fill="both", padx=6)
        left = ttk.Frame(body)
        left.grid(row=0, column=0, sticky="nsew")
        right = ttk.Frame(body)
        right.grid(row=0, column=1, sticky="nsew", padx=(8, 0))

        # 接続
        cf = self.tw(ttk.LabelFrame(left), "sec_conn")
        cf.pack(fill="x", pady=3)
        self.tw(ttk.Label(cf), "port").grid(row=0, column=0, sticky="w", padx=6, pady=3)
        self.port_var = tk.StringVar()
        self.port_box = ttk.Combobox(cf, textvariable=self.port_var, width=30, state="readonly")
        self.port_box.grid(row=0, column=1, padx=4)
        self.port_box.bind("<<ComboboxSelected>>", lambda e: self.port_chosen())
        self.refresh_btn = self.tw(ttk.Button(cf, command=self.refresh_ports, width=10), "refresh")
        self.refresh_btn.grid(row=0, column=2, padx=4)
        self.tw(ttk.Label(cf), "baud").grid(row=1, column=0, sticky="w", padx=6, pady=3)
        self.baud_var = tk.StringVar(value=str(self.settings.get("baud") if self.settings.get("baud") in BAUDS else 115200))
        self.baud_box = ttk.Combobox(cf, textvariable=self.baud_var, values=[str(b) for b in BAUDS], width=9, state="readonly")
        self.baud_box.grid(row=1, column=1, sticky="w", padx=4)
        self.conn_btn = ttk.Button(cf, command=self.toggle_connect, width=10)
        self.conn_btn.grid(row=1, column=2, padx=4)
        self.demo_btn = self.tw(ttk.Button(cf, command=lambda: self.start_connect(demo=True), width=10), "demo")
        self.demo_btn.grid(row=2, column=2, padx=4, pady=(0, 4))
        self.tw(ttk.Label(cf, foreground="#666"), "port_hint").grid(row=2, column=0, columnspan=2, sticky="w", padx=6)
        # 中継（仮想 COM。CTESTWIN などのログソフトを、このソフトを通して無線機につなぐ。FTDX10 版と同じ）
        self.relay_on_var = tk.BooleanVar(value=bool(self.settings.get("relay_on", False)))
        self.tw(ttk.Checkbutton(cf, variable=self.relay_on_var, command=self.relay_changed), "relay").grid(
            row=3, column=0, sticky="w", padx=6, pady=3)
        self.relay_port_var = tk.StringVar()
        self.relay_box = ttk.Combobox(cf, textvariable=self.relay_port_var, width=30, state="readonly")
        self.relay_box.grid(row=3, column=1, padx=4)
        self.relay_box.bind("<<ComboboxSelected>>", lambda e: self.relay_changed(True))
        self.relay_lbl = ttk.Label(cf, text="", width=10)
        self.relay_lbl.grid(row=3, column=2, padx=4)
        self.tw(ttk.Label(cf, foreground="#666"), "relay_hint").grid(row=4, column=0, columnspan=3, sticky="w", padx=6, pady=(0, 4))
        self.refresh_ports()

        # CW・送信パワー
        wf = self.tw(ttk.LabelFrame(left), "sec_cwpwr")
        wf.pack(fill="x", pady=3)
        self.wpm_lbl = ttk.Label(wf, font=big)
        self.wpm_lbl.grid(row=0, column=0, columnspan=2, sticky="w", padx=8, pady=(4, 0))
        self.wpm_scale = self.make_scale(wf, 6, 48, 1, lambda v: self.slider_moved("wpm", v),
                                         lambda: self.slider_pressed("wpm"), lambda: self.slider_released("wpm"))
        self.wpm_scale.grid(row=1, column=0, columnspan=2, sticky="ew", padx=8)
        self.tw(ttk.Label(wf, font=big), "bk").grid(row=2, column=0, sticky="w", padx=8, pady=6)
        row = ttk.Frame(wf)
        row.grid(row=2, column=1, sticky="w")
        self.bk_btns = []
        for i, name in enumerate(["OFF", "SEMI", "FULL"]):
            btn = tk.Button(row, text=name, width=6, font=("Yu Gothic UI", 10, "bold"), command=lambda i=i: self.send_cw("bk", i))
            btn.pack(side="left", padx=1)
            self.bk_btns.append(btn)
        self.btn_bg = self.bk_btns[0].cget("bg")
        self.tw(ttk.Label(wf, font=big), "keytype").grid(row=3, column=0, sticky="w", padx=8, pady=(0, 6))
        row = ttk.Frame(wf)
        row.grid(row=3, column=1, sticky="w", pady=(0, 6))
        self.key_btns = []
        for i in range(3):
            btn = self.tw(tk.Button(row, width=8, command=lambda i=i: self.send_cw("key", i)), f"key{i}")
            btn.pack(side="left", padx=1)
            self.key_btns.append(btn)
        ttk.Separator(wf).grid(row=4, column=0, columnspan=2, sticky="ew", padx=6, pady=4)
        self.pwr_lbl = ttk.Label(wf, font=big)
        self.pwr_lbl.grid(row=5, column=0, columnspan=2, sticky="w", padx=8)
        self.pwr_scale = self.make_scale(wf, 0, 100, 1, lambda v: self.slider_moved("pct", v),
                                         lambda: self.slider_pressed("pct"), lambda: self.slider_released("pct"))
        self.pwr_scale.grid(row=6, column=0, columnspan=2, sticky="ew", padx=8)
        row = ttk.Frame(wf)
        row.grid(row=7, column=0, columnspan=2, sticky="w", padx=8, pady=3)
        self.w_btns = []
        for _ in range(5):
            btn = tk.Button(row, width=5, command=lambda b=len(self.w_btns): self.press_w(b))
            btn.pack(side="left", padx=1)
            self.w_btns.append(btn)
        row = ttk.Frame(wf)
        row.grid(row=8, column=0, columnspan=2, sticky="w", padx=8, pady=(0, 6))
        self.tw(ttk.Label(row), "model").pack(side="left")
        self.model_box = ttk.Combobox(row, width=28, state="readonly")
        self.model_box.pack(side="left", padx=4)
        self.model_box.bind("<<ComboboxSelected>>", self.model_changed)

        # フィルター
        ff = self.tw(ttk.LabelFrame(left), "sec_fil")
        ff.pack(fill="x", pady=3)
        self.width_lbl = ttk.Label(ff, font=big)
        self.width_lbl.grid(row=0, column=0, columnspan=2, sticky="w", padx=8, pady=(4, 0))
        self.width_scale = self.make_scale(ff, 0, 40, 1, self.width_moved, self.width_pressed, self.width_released)
        self.width_scale.grid(row=1, column=0, columnspan=2, sticky="ew", padx=8)
        self.width_min = ttk.Label(ff, foreground="#666")
        self.width_min.grid(row=2, column=0, sticky="w", padx=8, pady=(0, 4))
        self.width_max_lbl = ttk.Label(ff, foreground="#666")
        self.width_max_lbl.grid(row=2, column=1, sticky="e", padx=8, pady=(0, 4))

        # RIT
        rf = self.tw(ttk.LabelFrame(right), "sec_rit")
        rf.pack(fill="x", pady=3)
        row = ttk.Frame(rf)
        row.pack(fill="x", padx=8, pady=4)
        self.rit_val = ttk.Label(row, text=fmt_offset(0), width=10, font=("Yu Gothic UI", 15, "bold"))
        self.rit_val.pack(side="left")
        self.rit_btn = tk.Button(row, width=8, font=("Yu Gothic UI", 11, "bold"), command=self.press_rit)
        self.rit_btn.pack(side="left", padx=10)
        self.x10_var = tk.BooleanVar(value=bool(self.settings.get("x10", False)))
        self.tw(ttk.Checkbutton(row, variable=self.x10_var, command=self.toggle_x10), "x10").pack(side="left", padx=6)
        # 目盛りの数字は Scale 自身に書かせる（自分で並べると、0 が真ん中からずれた。0.4.5）
        self.rit_scale = self.make_scale(rf, -RIT_MAX, RIT_MAX, 10, self.rit_moved, self.rit_pressed, self.rit_released, length=420)
        self.rit_scale.pack(fill="x", padx=8)
        self.set_rit_range()
        self.tw(ttk.Label(rf, foreground="#666", wraplength=430, justify="left"), "rit_note").pack(anchor="w", padx=8, pady=(2, 6))

        # 状態とつまみ
        sf = self.tw(ttk.LabelFrame(right), "sec_state")
        sf.pack(fill="both", expand=True, pady=3)
        info = ttk.Frame(sf)
        info.grid(row=0, column=0, sticky="nw", padx=8, pady=6)
        # RIT は受信だけをずらすので、ダイヤルの周波数 = 送信、ダイヤル + RIT の量 = 受信
        # （2026-11-23 ユーザーの希望。FTDX10 版の「受信」「送信」の 2 段にならった）
        self.tw(ttk.Label(info), "tx_freq").pack(anchor="w")
        self.freq_lbl = tk.Label(info, text="--.---.--- Hz", font=("Consolas", 22, "bold"))
        self.freq_lbl.pack(anchor="w")
        self.mode_lbl = ttk.Label(info, text="", font=("Yu Gothic UI", 12))
        self.mode_lbl.pack(anchor="w", pady=(0, 6))
        self.tw(ttk.Label(info), "rx_freq").pack(anchor="w")
        self.rx_lbl = tk.Label(info, text="--.---.--- Hz", font=("Consolas", 22, "bold"))
        self.rx_lbl.pack(anchor="w")
        self.rit_info = ttk.Label(info, text="", font=("Yu Gothic UI", 11))
        self.rit_info.pack(anchor="w")
        self.lock_lbl = tk.Label(info, text="", fg="#c62828")
        self.lock_lbl.pack(anchor="w", pady=(8, 0))
        self.loading_lbl = tk.Label(info, text="", fg="#b35900")
        self.loading_lbl.pack(anchor="w")
        self.knob = Knob(sf, 200, self.on_knob, on_start=self.knob_start, on_release=self.flush)
        self.knob.grid(row=0, column=1, padx=8, pady=6)
        row = ttk.Frame(sf)
        row.grid(row=1, column=0, columnspan=2, sticky="e", padx=8, pady=(0, 6))
        self.tw(ttk.Label(row), "step").pack(side="left", padx=4)
        self.step_ts_btn = tk.Button(row, width=11, command=lambda: self.press_step(True))
        self.step_ts_btn.pack(side="left")
        self.step_fine_btn = tk.Button(row, width=7, text=f"{FINE_HZ} Hz", command=lambda: self.press_step(False))
        self.step_fine_btn.pack(side="left", padx=2)

        self.msg_var = tk.StringVar()
        ttk.Label(self, textvariable=self.msg_var, wraplength=900).pack(fill="x", padx=10, pady=(2, 8))

    def make_scale(self, parent, lo, hi, res, on_move, on_press, on_release, length=330):
        s = tk.Scale(parent, from_=lo, to=hi, orient="horizontal", resolution=res, showvalue=0,
                     length=length, takefocus=0, command=lambda v: on_move(int(float(v))))
        s.bind("<ButtonPress-1>", lambda e: on_press())
        s.bind("<ButtonRelease-1>", lambda e: on_release())
        return s

    # スライダーは、動かしたときだけ無線機に送る。触れただけでは送らない
    # （目盛りに合わない無線機の値 +35 Hz などが丸められたり、TWIN PBT が中央に戻ったりするため。0.4.8）
    def slide_begin(self, scale):
        self.slide_start, self.slide_did = scale.get(), False

    def slide_check(self, scale):
        """触る前の値から動いたことがあれば True"""
        if scale.get() != self.slide_start:
            self.slide_did = True
        return self.slide_did

    def mark(self, btn, on):
        btn.config(bg=ON_BG if on else self.btn_bg, relief="sunken" if on else "raised")

    def enable(self, w, on):
        w.config(state="normal" if on else "disabled")

    # ---------------- COM ポート・接続
    def refresh_ports(self):
        items = list_serial_ports()
        self.port_box["values"] = items
        saved = self.settings.get("port") or ""
        pick = next((s for s in items if s.split(" ")[0] == saved), None)
        if pick is None:
            pick = items[0] if items else ""
        self.port_var.set(pick)
        self.relay_box["values"] = items
        saved = self.settings.get("relay_port") or ""
        pick = next((s for s in items if s.split(" ")[0] == saved), None)
        if pick is None:
            pick = next((s for s in items if "com0com" in s.lower()), "")
        self.relay_port_var.set(pick)

    def port_chosen(self):
        port = self.port_var.get().split(" ")[0]
        if port:
            self.settings["port"] = port
            self.save_settings()

    def toggle_connect(self):
        if self.link or self.connecting:
            self.disconnect()
        else:
            self.start_connect(demo=False)

    def start_connect(self, demo=False, fake=None, power_on=False):
        if self.link or self.connecting or self.power_busy:
            return
        port = self.port_var.get().split(" ")[0]
        baud = int(self.baud_var.get())
        if not demo and not fake:
            if not serial:
                self.say("m_no_serial")
                return
            if not port:
                self.say("m_no_port")
                return
            self.settings["port"] = port
        self.save_settings()
        self.reset_state()
        self.power_busy = "on" if power_on else None
        self.demo = demo or bool(fake)
        self.gen += 1
        g = self.gen
        self.connecting = True
        self.say("m_connecting")
        self.update_controls()
        self.run(lambda: self.connect_job(g, port, baud, demo, fake, power_on), g=None)

    def connect_job(self, g, port, baud, demo, fake, power_on=False):
        try:
            ser = fake if fake else FakeIC9700() if demo else open_serial(port, baud)
        except Exception as e:
            msg = str(e)
            busy = "PermissionError" in msg or "Access is denied" in msg or "アクセス" in msg
            self.post(lambda: self.connect_failed(g, "m_busy" if busy else "m_failed", port=port, msg=msg))
            return
        if g != self.gen:
            ser.close()
            return
        def got(f):
            self.ui_q.put(("f", g, f))
            relay = self.relay
            if relay and f[2] == 0x00:   # 本体が自分から知らせるもの（宛先 00）は、ログソフトにも渡す
                relay.write(f)

        link = Link(ser, got, lambda: self.post(lambda: self.on_lost(g)))
        self.link = link
        link.start()
        freq_reply = lambda f: f[4] == 0x03
        power = None
        if power_on:
            self.post(lambda: self.say("m_powering_on", port=port))
            ok = self.send_wait(civ(0x03), 0.8, freq_reply)
            power = "already" if ok else "done"
            if not ok:
                # 電源を入れる: 18 01 の前に FE をたくさん付ける（本体が眠っていても気づくように）。念のため 2 回送る
                wake = bytes([0xFE] * POWER_ON_FE.get(baud, 119)) + civ(0x18, 0x01)
                for i in range(2):
                    if not self.alive(g):
                        return
                    try:
                        link.write(wake)
                    except Exception:
                        pass
                    if i == 0:
                        time.sleep(1.3)
                start = now()
                while not ok and now() - start < POWER_ON_WAIT:
                    if not self.alive(g):
                        return
                    sec = int(now() - start)
                    self.post(lambda: self.say("m_power_wait", n=sec))
                    ok = self.send_wait(civ(0x03), 1.0, freq_reply)
                    if not ok:
                        time.sleep(0.5)
                if not self.alive(g):
                    return
                if not ok:
                    self.post(lambda: (self.disconnect("m_power_on_fail") if g == self.gen else None))
                    return
        else:
            self.post(lambda: self.say("m_checking"))
            # まず周波数を読んで、命令に返事をするポートか確かめる（番号の大きいほうは周波数の知らせ 00 だけ届き、命令に返事が無い）
            ok = None
            for _ in range(3):
                if not self.alive(g):
                    return
                ok = self.send_wait(civ(0x03), 0.8, freq_reply)
                if ok:
                    break
            if not self.alive(g):
                return
            if not ok:
                why = "m_wrong_port" if link.heard else "m_no_reply"
                self.post(lambda: (self.disconnect(why) if g == self.gen else None))
                return
        # つないだ直後に一度ずつ全部読む（モードを先に）
        self.loading(+1)
        try:
            turn, slow = self.poll_lists()
            for c in [civ(0x04)] + [c for c in turn + slow if c != civ(0x04)]:
                if not self.alive(g):
                    return
                self.send_wait(c)
        finally:
            self.loading(-1)
        if self.alive(g):
            self.post(lambda: self.connected_done(g, port, baud, power))

    def connect_failed(self, g, key, **kw):
        if g != self.gen:
            return
        self.connecting = False
        self.power_busy = None
        self.update_controls()
        self.say(key, **kw)

    def connected_done(self, g, port, baud, power=None):
        if g != self.gen or not self.link:
            return
        self.connecting = False
        self.polling = True
        self.power_busy = None
        self.started_at = now()
        if power == "done":
            self.say("m_power_on_done", port=port)
        elif power == "already":
            self.say("m_already_on", port=port)
        elif self.demo:
            self.say("m_demo")
        else:
            self.say("m_connected", port=port, baud=baud)
        self.update_controls()
        if self.relay_on_var.get():
            self.start_relay()

    def on_lost(self, g):
        if g != self.gen:
            return
        was_off = self.power_busy == "off"   # 電源を切ったら USB が消えた、というときは「切れた」
        if not was_off:
            self.closing = False
        self.link = None
        self.gen += 1
        self.polling = False
        self.connecting = False
        self.power_busy = None
        self.stop_relay()
        self.update_controls()
        self.say("m_power_off" if was_off else "m_lost")
        if was_off and self.closing:
            self.finish_close()

    def disconnect(self, key="m_closed", **kw):
        link = self.link
        if key != "m_power_off":
            self.closing = False     # 閉じる途中でも、ほかの理由で切ったら「電源を切ってから閉じる」はやめる
        self.connecting = False
        self.polling = False
        self.power_busy = None
        self.gen += 1
        self.link = None
        self.stop_relay()
        if link:
            self.run(link.close, g=None)
        self.update_controls()
        self.say(key, **kw)

    # ---------------- 電源（CW最小限 FTDX10 にならった。18 00 で切る・FE をたくさん付けた 18 01 で入れる）
    def power_pressed(self):
        if self.power_busy or self.connecting:
            return
        if self.link and self.polling:
            self.power_off()
        else:
            self.start_connect(power_on=True)   # すでに入っていれば、そのまま接続する

    def update_power_btn(self):
        b = self.power_btn
        if self.power_busy:
            b.config(text=self.t("power_off_busy" if self.power_busy == "off" else "power_busy"), state="disabled",
                     bg="#d0d0d0", fg="black")
        elif self.link and self.polling:
            b.config(text=self.t("power_off"), state="normal", bg=GREEN, fg="white",
                     activebackground=GREEN, activeforeground="white")
        else:
            b.config(text=self.t("power_on"), state="disabled" if self.connecting else "normal", bg="#d0d0d0", fg="black",
                     activebackground="#d0d0d0", activeforeground="black")

    def power_off(self, confirm=True):
        if not (self.link and self.polling) or self.power_busy:
            return
        g = self.gen
        if confirm:
            if not messagebox.askyesno(self.t("app_name"), self.t("q_power_off")):
                return
            if g != self.gen or not self.link or self.power_busy:   # 窓が出ている間に接続が切れた
                return
        self.power_busy = "off"
        self.update_controls()
        self.say("m_powering_off")

        def job():
            # 切る命令を送り、少し待って周波数を読む。返事が無ければ切れた。返事があれば送り直す
            for _ in range(POWER_OFF_TRIES):
                if not self.alive(g):
                    return
                self.send_wait(civ(0x18, 0x00), 0.5, lambda f: f[4] in (0xFA, 0xFB))
                time.sleep(1.0)
                if not self.alive(g):
                    return
                if not self.send_wait(civ(0x03), 0.8, lambda f: f[4] == 0x03):
                    self.post(lambda: self.power_off_done(g))
                    return
            self.post(lambda: self.power_off_fail(g))
        self.run(job, g=g)

    def power_off_done(self, g):
        if g != self.gen:
            return
        self.disconnect("m_power_off")
        if self.closing:
            self.finish_close()

    def power_off_fail(self, g):
        if g != self.gen:
            return
        self.power_busy = None
        self.update_controls()
        self.say("m_power_off_fail", n=POWER_OFF_TRIES)
        if self.closing:
            self.closing = False
            messagebox.showerror(self.t("app_name"), self.t("e_close_power_off"))

    def radio_gone(self, g):
        """いつもの読み出しで返事が続けて来なかった（本体の電源スイッチで切ったなど）→ 切断する"""
        if g == self.gen and self.link and self.polling and not self.power_busy:
            self.disconnect("m_radio_off")

    # ---------------- 中継（仮想 COM。ログソフトの命令を無線機へ送り、返事を返す）
    def set_relay_state(self, key, color="black"):
        self.relay_state = (key, color)
        self.relay_lbl.config(text=self.t(key) if key else "", foreground=color)

    def relay_changed(self, chosen=False):
        port = self.relay_port_var.get().split(" ")[0]
        if port and (chosen or self.relay_on_var.get()):
            self.settings["relay_port"] = port
        self.save_settings()
        self.stop_relay()
        if self.link and self.polling and self.relay_on_var.get():
            self.start_relay()

    def start_relay(self, ser=None):
        """ser は自己テスト用（にせの仮想 COM）"""
        self.stop_relay()
        port = self.relay_port_var.get().split(" ")[0]
        if ser is None:
            if not serial:
                return
            if not port:
                self.say("m_relay_noport")
                return
            if port == self.port_var.get().split(" ")[0] and not self.demo:
                self.say("m_relay_same")
                return
            try:
                ser = open_relay_serial(port, int(self.baud_var.get()))
                ser.write_timeout = 0.3   # 相手が開いていないとき、書く糸が長く止まらないように
            except Exception as e:
                self.set_relay_state("relay_failed", "#c62828")
                self.say("m_relay_open_fail", port=port, e=e)
                return
        rp = RelayPort(ser, self.relay_frame)
        rp.on_lost = lambda e: self.post(lambda: self.relay_lost(rp, e))
        self.relay = rp
        rp.start()
        self.set_relay_state("relaying", GREEN)
        self.say("m_relaying", port=port)

    def stop_relay(self):
        rp = self.relay
        self.relay = None
        if rp:
            rp.close()
        self.set_relay_state("")

    def relay_lost(self, rp, e):
        if rp is not self.relay:
            return
        self.relay = None
        self.set_relay_state("relay_stopped", "#c62828")
        self.say("m_relay_stopped", e=e)

    def relay_frame(self, f):
        """ログソフトから命令が届いた（中継の糸から呼ぶ）。無線機につながっていれば、送る糸の仕事にする。"""
        if len(f) < 6 or f[2] != RADIO_ADDR or not self.link or not self.polling:
            return
        if self.relay_pending >= RELAY_MAX:   # 本体の返事が遅れているときに、ログソフトの命令をためこまない
            return
        self.relay_pending += 1
        g = self.gen
        self.run(lambda: self.relay_job(f), "relay", g)

    def relay_job(self, f):
        """送る糸で: ログソフトの命令をそのまま無線機へ送り、ログソフトあての返事を仮想 COM へ返す。
        ログソフトのアドレス（f[3]）のまま送るので、無線機はログソフトあてに返事をする。"""
        try:
            self._relay_job(f)
        finally:
            self.relay_pending = max(0, self.relay_pending - 1)

    def _relay_job(self, f):
        ctrl, body = f[3], f[4:-1]
        k = min(len(body), 2)
        data = f
        if body[:2] == b"\x18\x01":   # 電源を入れる命令には FE をたくさん付ける
            data = bytes([0xFE] * POWER_ON_FE.get(int(self.baud_var.get()), 119)) + f[2:]
        # ログソフトがこのソフトと同じアドレス（E0）のとき、つまみなどの命令への OK をログソフトあてと取り違えないように、
        # 先にそれを待つ。周波数・モードの読み出し（02〜04）に OK（FB）が返ることはないので、それも受け取らない（0.4.7）
        link = self.link
        if link and ctrl == CTRL_ADDR:
            link.wait_acks(ACK_WAIT)
        ng = (0xFA,) if body in (b"\x02", b"\x03", b"\x04") else (0xFA, 0xFB)
        r = self.send_wait(data, 0.5, lambda x: x[2] == ctrl and (x[4] in ng or x[4:4 + k] == body[:k]))
        rp = self.relay
        if r and rp:
            rp.write(r)

    # ---------------- いつもの読み出し
    def poll_lists(self):
        """turn: 回して合わせるもの（約 0.5 秒で一回り）、slow: 押して切り替えるもの（約 0.5 秒で一回り）"""
        turn = [civ(0x14, 0x0C), civ(0x14, 0x0A)]
        if width_max(self.mode) is not None:
            turn.append(civ(0x1A, 0x03))
        turn.append(civ(0x04))
        slow = [civ(0x16, 0x50), civ(0x10), civ(0x21, 0x01), civ(0x16, 0x47), civ(0x1A, 0x05, 0x02, 0x27)]
        return turn, slow

    def busy_now(self):
        return bool(self.pending_hz) or now() < self.quiet_until or self.load_depth > 0

    def tick(self):
        self.after(POLL_MS, self.tick)
        if not self.link or not self.polling:
            return
        if not self.last_reply and now() - self.started_at > 5:
            self.say("m_no_reply")
        if self.pending > 0 or self.busy_now():
            return
        if self.miss and now() - self.miss_at < FREQ_HOLD and self.link.last_heard < self.miss_at:
            return   # 前の問い合わせの返事がまだ（本体が忙しい）。重ねて送らない
        turn, slow = self.poll_lists()
        lst = [civ(0x03), civ(0x21, 0x00)]
        for _ in range(2):
            lst.append(turn[self.turn_idx % len(turn)])
            self.turn_idx += 1
        for _ in range(2):
            lst.append(slow[self.slow_idx % len(slow)])
            self.slow_idx += 1
        g = self.gen

        def job():
            for i, c in enumerate(lst):
                # ボタン・つまみが動いたら、その回の残りは読まない（古い返事で表示が戻らないように）
                if not self.alive(g) or self.busy_now() or self.pending_user > 0:
                    break
                r = self.send_wait(c, FREQ_WAIT if i == 0 else POLL_WAIT)
                if i == 0:   # 周波数の返事が続けて来ない → 本体の電源が切れた
                    if r:
                        self.miss = 0
                    else:
                        self.miss += 1
                        self.miss_at = now()
                        link = self.link
                        # 3 回続けて返事が無く、しかも本体から何も届かない時間が続いたときだけ（ダイヤルを回すと返事が遅れるため）
                        if self.miss >= 3 and link and now() - link.last_heard > RADIO_GONE_SEC:
                            self.post(lambda: self.radio_gone(g))
                        break
        self.run(job, "poll", g)

    # ---------------- 届いた返事（画面の糸）
    def on_frame(self, f):
        c = f[4]
        n = len(f)
        if c in (0x03, 0x00) and n >= 11:
            self.last_reply = now()
            if now() < self.quiet_until or self.pending_hz:
                return
            hz = bcd_to_hz(f[5:10])
            if hz == self.cur_hz and self.step:
                return
            band_changed = band_of(hz) is not band_of(self.cur_hz)
            self.cur_hz = hz
            self.show_state()
            if band_changed:
                self.show_power()
            if not self.step:
                self.set_step(self.radio_ts or FINE_HZ)
        elif c == 0x10 and n >= 7:
            code = bcd1_to_num(f[5])
            if 0 <= code < len(TS_TABLE):
                if code:
                    self.ts_on_code = code
                ts = TS_TABLE[code]
                if ts != self.radio_ts:
                    self.radio_ts = ts
                    self.set_step(ts or FINE_HZ)
        elif c == 0x21 and f[5] == 0x00 and n >= 10:
            hz = bytes_to_offset(f[6:9])
            if not self.rit_busy and now() - self.offset_sent >= 1.5 and hz != self.offset_hz:
                self.offset_hz = hz
                want = abs(hz) > RIT_MAX   # 無線機で ±100 Hz を超えたら ×10 の目盛りにする（FTDX10 版と同じ）
                if want != bool(self.x10_var.get()):
                    self.x10_var.set(want)
                    self.set_rit_range()
                    self.save_settings()
                self.show_rit()
        elif c == 0x21 and f[5] == 0x01 and n >= 8:
            on = f[6] == 0x01
            if now() - self.offset_sent >= 1.5 and on != self.rit_on:
                self.rit_on = on
                self.show_rit()
        elif c == 0x14 and f[5] == 0x0C and n >= 9:
            self.on_radio_cw("wpm", raw_to_wpm(bcd2_to_num(f[6:8])))
        elif c == 0x14 and f[5] == 0x0A and n >= 9:
            self.on_radio_cw("pct", raw_to_pct(bcd2_to_num(f[6:8])))
        elif c in (0x04, 0x01) and n >= 7:
            if now() - self.mode_sent >= 1.5 and f[5] != self.mode:
                self.mode = f[5]
                self.width_idx = None   # モードが変わったら幅を読み直す
                self.show_state()
                self.show_width()
                if width_max(self.mode) is not None:
                    self.cmd(civ(0x1A, 0x03), read=True)
        elif c == 0x1A and f[5] == 0x03 and n >= 8:
            idx = bcd1_to_num(f[6])
            if not self.width_busy and now() - self.width_sent >= 1.5 and idx != self.width_idx:
                self.width_idx = idx
                self.show_width()
        elif c == 0x16 and f[5] == 0x47 and n >= 8:
            self.on_radio_cw("bk", f[6])
        elif c == 0x1A and f[5] == 0x05 and f[6] == 0x02 and f[7] == 0x27 and n >= 10:
            self.on_radio_cw("key", f[8])
        elif c == 0x16 and f[5] == 0x50 and n >= 8:
            if self.locked != (f[6] == 0x01):
                self.locked = f[6] == 0x01
                self.show_state()

    # ---------------- 表示
    def update_controls(self):
        connected = bool(self.link) or self.connecting
        self.conn_btn.config(text=self.t("disconnect" if connected else "connect"))
        self.enable(self.demo_btn, not connected)
        self.enable(self.refresh_btn, not connected)
        self.port_box.config(state="disabled" if connected else "readonly")
        self.baud_box.config(state="disabled" if connected else "readonly")
        self.update_power_btn()
        self.show_state()
        self.show_rit()
        self.show_cw()
        self.show_width()

    def show_state(self):
        on = bool(self.link)
        self.freq_lbl.config(text=f"{fmt_freq(self.cur_hz)} Hz" if on and self.cur_hz else "--.---.--- Hz")
        self.mode_lbl.config(text=MODE_NAMES.get(self.mode, "") if on and self.mode is not None else "")
        self.lock_lbl.config(text=self.t("locked") if on and self.locked else "")
        self.loading_lbl.config(text=self.t("loading") if on and self.load_depth > 0 else "")
        self.knob.set_enabled(on and not self.locked)
        self.step_ts_btn.config(text=f"{fmt_step(TS_TABLE[self.ts_on_code])} (▼)")
        for b in (self.step_ts_btn, self.step_fine_btn):
            self.enable(b, on and not self.locked)
        self.mark(self.step_ts_btn, on and self.step > FINE_HZ)
        self.mark(self.step_fine_btn, on and self.step == FINE_HZ)
        self.show_rx_freq()   # ダイヤルが動いたら受信（RIT 込み）も動く

    def show_rit(self):
        on = bool(self.link)
        self.rit_val.config(text=fmt_offset(self.offset_hz))
        rit = on and bool(self.rit_on)
        self.rit_btn.config(text="RIT ON" if rit else "RIT OFF", bg=GREEN if rit else self.btn_bg,
                            fg="white" if rit else "black", activebackground=GREEN if rit else self.btn_bg)
        self.enable(self.rit_btn, on)
        self.enable(self.rit_scale, on)
        if not self.rit_busy:
            m = self.rit_max()
            self.rit_scale.set(max(-m, min(m, self.offset_hz)))
        self.show_rx_freq()

    def show_rx_freq(self, off=None):
        """受信の周波数（ダイヤル + RIT の量）。RIT OFF なら送信と同じ。off はスライダーを動かしている最中の量"""
        on = bool(self.link) and bool(self.cur_hz)
        rit = on and bool(self.rit_on)
        off = self.offset_hz if off is None else off
        hz = self.cur_hz + off if rit else self.cur_hz
        self.rx_lbl.config(text=f"{fmt_freq(hz)} Hz" if on else "--.---.--- Hz",
                           fg="#c62828" if rit and off else "black")
        if not on or self.rit_on is None:
            self.rit_info.config(text="")
        elif rit:
            self.rit_info.config(text=self.t("rx_shift", v=fmt_offset(off)))
        else:
            self.rit_info.config(text=self.t("rx_same"))

    def show_cw(self):
        on = bool(self.link)
        self.enable(self.wpm_scale, on)   # 止めてあると set が効かないので先に
        if on and self.cw["wpm"] is not None and not self.slider_busy["wpm"]:
            self.wpm_scale.set(self.cw["wpm"])
        if not self.slider_busy["wpm"]:
            self.wpm_lbl.config(text=self.t("speed", v=f"{self.cw['wpm']} WPM" if on and self.cw["wpm"] is not None else "-- WPM"))
        for i, b in enumerate(self.bk_btns):
            self.enable(b, on)
            lit = on and self.cw["bk"] == i
            # OFF 以外を選んでいるときは緑（FTDX10 版のブレークイン ON と同じ色）
            b.config(bg=(GREEN if i else ON_BG) if lit else self.btn_bg, fg="white" if lit and i else "black",
                     relief="sunken" if lit else "raised")
        for i, b in enumerate(self.key_btns):
            self.enable(b, on)
            self.mark(b, on and self.cw["key"] == i)
        self.show_power()

    def band_max_w(self):
        b = band_of(self.cur_hz) if self.link else None
        return MODELS[self.model][b["code"]] if b else None

    def show_power(self, pct=None):
        on = bool(self.link)
        self.enable(self.pwr_scale, on)
        if pct is None:
            pct = self.cw["pct"] if on else None
            if pct is not None and not self.slider_busy["pct"]:
                self.pwr_scale.set(pct)
        mx = self.band_max_w()
        if pct is None:
            v = "--"
        elif mx:
            v = f"{fmt_w(pct * mx / 100)} W（{pct} %）" if self.lang == "ja" else f"{fmt_w(pct * mx / 100)} W ({pct} %)"
        else:
            v = f"{pct} %"
        self.pwr_lbl.config(text=self.t("pwr", v=v))
        ws = W_BUTTONS.get(mx, []) if mx else []
        for i, b in enumerate(self.w_btns):
            if i < len(ws):
                b.config(text=f"{ws[i]}W")
                b.pack(side="left", padx=1)
                self.enable(b, on)
            else:
                b.pack_forget()

    def show_width(self):
        on = bool(self.link)
        mx = width_max(self.mode) if on else None
        self.enable(self.width_scale, on and mx is not None and self.width_idx is not None)
        if mx is not None:
            self.width_scale.config(to=mx)
            self.width_min.config(text=fmt_width(idx_to_hz(self.mode, 0)))
            self.width_max_lbl.config(text=fmt_width(idx_to_hz(self.mode, mx)))
        else:
            self.width_min.config(text="")
            self.width_max_lbl.config(text="")
        if self.width_busy:
            return
        if on and mx is None and self.mode is not None:
            v = self.t("fil_fixed")
        elif on and mx is not None and self.width_idx is not None:
            self.width_scale.set(min(mx, self.width_idx))
            v = fmt_width(idx_to_hz(self.mode, self.width_idx))
        else:
            v = "--"
        self.width_lbl.config(text=self.t("width", v=v))

    # ---------------- 1目盛り・周波数
    def set_step(self, s):
        self.step = s
        self.show_state()

    def press_step(self, ts):
        """本体の TS と連動: ▼ のボタンは本体で最後に使っていた TS、細かいほうは TS OFF（10 Hz）"""
        if not self.link or self.locked or not self.cur_hz:
            return
        code = self.ts_on_code if ts else 0x00
        s = TS_TABLE[code] or FINE_HZ
        self.set_step(s)
        self.radio_ts = TS_TABLE[code]
        self.cmd(civ(0x10, num_to_bcd1(code)))   # 番号は BCD（50 kHz は 10h、100 kHz は 11h）
        self.after(300, lambda: self.link and self.cmd(civ(0x10), read=True))
        r = jround(self.cur_hz / s) * s   # 押した単位で四捨五入する（例: 144.050.880 で 1 kHz → 144.051.000）
        if r != self.cur_hz:
            self.tune_to(r, True)

    def knob_start(self):
        if self.cur_hz and not self.step:
            self.set_step(self.radio_ts or FINE_HZ)

    def on_knob(self, n):
        if not self.link or self.locked or not self.cur_hz or not self.step or self.load_depth:
            return
        self.tune_to(jround(self.cur_hz / self.step) * self.step + n * self.step, False)

    def tune_to(self, hz, now_flag):
        hz = max(100_000_000, min(1_310_000_000, hz))
        changed = band_of(hz) is not band_of(self.cur_hz)
        self.cur_hz = self.pending_hz = hz
        self.show_state()
        if changed:
            self.show_power()
        self.quiet_until = now() + 0.8
        if now_flag:
            self.flush()
        elif not self.flush_job:
            self.flush_job = self.after(60, self.flush)   # 送りすぎないよう 60 ms ごとにまとめる

    def flush(self):
        if self.flush_job:
            self.after_cancel(self.flush_job)
            self.flush_job = None
        if not self.pending_hz or not self.link:
            self.pending_hz = 0
            return
        hz = self.pending_hz
        self.pending_hz = 0
        self.quiet_until = now() + 0.8
        self.cmd(civ(0x05, *hz_to_bcd(hz)))

    # ---------------- RIT
    def press_rit(self):
        if not self.link:
            return
        self.rit_on = not self.rit_on
        self.offset_sent = now()
        self.show_rit()
        self.cmd(civ(0x21, 0x01, 0x01 if self.rit_on else 0x00))

    def rit_max(self):
        return RIT_MAX * 10 if self.x10_var.get() else RIT_MAX

    def rit_step(self):
        return 100 if self.x10_var.get() else 10

    def set_rit_range(self):
        m = self.rit_max()
        self.rit_scale.config(from_=-m, to=m, resolution=self.rit_step(), tickinterval=m // 2)

    def toggle_x10(self):
        """×10 を切り替えたら、ずれの量も 10 倍（または 1/10）にする（CW最小限 FTDX10 と同じ）。"""
        self.set_rit_range()
        self.save_settings()
        v = self.offset_hz * 10 if self.x10_var.get() else self.offset_hz / 10
        m, step = self.rit_max(), self.rit_step()
        v = max(-m, min(m, int(round(v / step)) * step))
        if v == self.offset_hz or not self.link:
            if not self.link:
                self.offset_hz = v
            self.show_rit()
            return
        self.offset_hz = v
        self.offset_sent = now()
        self.show_rit()
        self.cmd(civ(0x21, 0x00, *offset_to_bytes(v)))

    def rit_pressed(self):
        if self.link:
            self.slide_begin(self.rit_scale)
            self.rit_busy = True

    def rit_moved(self, v):
        if self.rit_busy and self.slide_check(self.rit_scale):
            self.rit_val.config(text=fmt_offset(v))
            self.show_rx_freq(v)

    def rit_released(self):
        if not self.rit_busy:
            return
        self.rit_busy = False
        if not self.slide_check(self.rit_scale):
            self.show_rit()
            return
        if self.link:
            v = int(self.rit_scale.get())
            self.offset_hz = v
            self.offset_sent = now()
            self.show_rit()
            self.cmd(civ(0x21, 0x00, *offset_to_bytes(v)))

    # ---------------- CW スピード・ブレークイン・送信パワー
    def on_radio_cw(self, key, value):
        if self.slider_busy.get(key) or now() - self.cw_sent[key] < 1.5 or self.cw[key] == value:
            return
        self.cw[key] = value
        self.show_cw()

    def send_cw(self, key, value):
        if not self.link:
            return
        self.cw[key] = value
        self.cw_sent[key] = now()
        self.show_cw()
        if key == "wpm":
            data = civ(0x14, 0x0C, *num_to_bcd2(wpm_to_raw(value)))
        elif key == "pct":
            data = civ(0x14, 0x0A, *num_to_bcd2(pct_to_raw(value)))
        elif key == "key":
            data = civ(0x1A, 0x05, 0x02, 0x27, value)   # キーの種類 00=ストレート 01=バグ 02=パドル（IC-9700 CI-V 説明書）
        else:
            data = civ(0x16, 0x47, value)
        self.cmd(data)

    def cw_scale(self, key):
        return self.wpm_scale if key == "wpm" else self.pwr_scale

    def slider_pressed(self, key):
        if self.link:
            self.slide_begin(self.cw_scale(key))
            self.slider_busy[key] = True

    def slider_moved(self, key, v):
        if not self.slider_busy[key] or not self.slide_check(self.cw_scale(key)):
            return
        if key == "wpm":
            self.wpm_lbl.config(text=self.t("speed", v=f"{v} WPM"))
        else:
            self.show_power(v)

    def slider_released(self, key):
        if not self.slider_busy[key]:
            return
        self.slider_busy[key] = False
        scale = self.cw_scale(key)
        if self.slide_check(scale):
            self.send_cw(key, int(scale.get()))
        else:
            self.show_cw()

    def press_w(self, i):
        mx = self.band_max_w()
        ws = W_BUTTONS.get(mx, []) if mx else []
        if not self.link or i >= len(ws):
            return
        self.send_cw("pct", max(0, min(100, jround(ws[i] * 100 / mx))))

    def model_changed(self, _e=None):
        i = self.model_box.current()
        self.model = list(MODELS)[i] if 0 <= i < len(MODELS) else "w50"
        self.save_settings()
        self.show_power()

    # ---------------- 帯域幅
    def width_pressed(self):
        if self.link and self.width_idx is not None and width_max(self.mode) is not None:
            self.slide_begin(self.width_scale)
            self.width_busy = True

    def width_moved(self, v):
        if self.width_busy and self.mode is not None and self.slide_check(self.width_scale):
            self.width_lbl.config(text=self.t("width", v=fmt_width(idx_to_hz(self.mode, v))))

    def width_released(self):
        if not self.width_busy:
            return
        self.width_busy = False
        if not self.slide_check(self.width_scale):
            self.show_width()
            return
        if not self.link:
            return
        idx = int(self.width_scale.get())
        self.width_idx = idx
        self.width_sent = now()
        self.show_width()
        self.cmd(civ(0x1A, 0x03, num_to_bcd1(idx)))
        # 帯域幅を変えたら TWIN PBT をセンターに（本体も戻すが念のため。ウェブ版と同じ）
        self.cmd(civ(0x14, 0x07, 0x01, 0x28))
        self.cmd(civ(0x14, 0x08, 0x01, 0x28))

    # ---------------- 終わり
    def on_close(self):
        """×で閉じるとき。無線機につながっていたら「電源も切りますか？」と聞く（FTDX10 版と同じ）。
        はい → 切れたのを確かめてから閉じる／いいえ → そのまま閉じる／キャンセル → 閉じない。"""
        if self.power_busy:
            return
        if self.link and self.polling and not self.demo:
            g = self.gen
            ans = messagebox.askyesnocancel(self.t("app_name"), self.t("q_close_power_off"))
            if ans is None:
                return
            if ans and (g != self.gen or not self.link):   # 窓が出ている間に接続が切れた
                if self.last_msg[0] != "m_radio_off":      # 電源が切れたのではなさそう（ケーブルが抜けたなど）→ 閉じずに知らせる
                    messagebox.showerror(self.t("app_name"), self.t("e_close_power_off"))
                    return
            elif ans:
                self.closing = True
                self.power_off(confirm=False)
                return
        self.finish_close()

    def finish_close(self):
        self.save_settings()
        self.stop_relay()
        if self.link:
            self.disconnect()
            deadline = now() + 1.5
            while self.pending > 0 and now() < deadline:
                time.sleep(0.02)
        self.jobs.put(None)
        self.destroy()


# ---------------------------------------------------------------- 自己テスト

def selftest_ports(folder):
    """COM ポートの記憶: ケーブルが無いときに閉じても消えない・選び直してから「更新」しても戻らない"""
    global list_serial_ports
    path = os.path.join(folder, "ports.json")
    real = list_serial_ports
    ports = ["COM3  x", "COM9  IC-9700", "COM22  com0com"]

    def saved():
        with open(path, encoding="utf-8") as f:
            d = json.load(f)
        return d["port"], d["relay_port"]
    with open(path, "w", encoding="utf-8") as f:
        json.dump({"port": "COM9", "relay_port": "COM22"}, f)
    try:
        list_serial_ports = lambda: ports[:1]
        a = App(settings_path=path)
        a.withdraw()
        assert a.port_var.get().startswith("COM3")
        a.finish_close()
        assert saved() == ("COM9", "COM22"), saved()
        list_serial_ports = lambda: ports
        a = App(settings_path=path)
        a.withdraw()
        assert a.port_var.get().startswith("COM9") and a.relay_port_var.get().startswith("COM22")
        a.update()   # 窓の準備が済んでから選ぶ（済む前の合図は届かない）
        a.port_box.current(0)
        a.port_box.event_generate("<<ComboboxSelected>>")
        a.update()
        a.refresh_ports()
        assert a.port_var.get().startswith("COM3"), a.port_var.get()
        a.finish_close()
        assert saved() == ("COM3", "COM22"), saved()
    finally:
        list_serial_ports = real
    a = None
    gc.collect()   # 閉じた窓の後片付けは、この（画面の）糸で済ませる


def selftest_knob(k):
    """つまみ: 中心を横切っても飛ばない・ふつうに回せば動く"""
    class Ev:
        def __init__(self, x, y):
            self.x, self.y = k.c + x, k.c + y
    got = []
    keep = k.on_step, k.on_start, k.on_release, k.acc
    k.on_step, k.on_start, k.on_release = got.append, None, None

    def path(pts):
        got.clear()
        k.acc = 0.0
        k.press(Ev(*pts[0]))
        for p in pts[1:]:
            k.drag(Ev(*p))
        k.release(None)
        return sum(got)
    try:
        assert abs(path([(60 - i * 2, 1) for i in range(61)])) <= 1      # ゆっくり横切る
        assert abs(path([(60, 3), (-60, 3)])) <= 1                       # 速く横切る
        arc = [(60 * math.cos(math.radians(a)), 60 * math.sin(math.radians(a))) for a in range(0, 96, 5)]
        assert path(arc) == 9 and path(arc[::-1]) == -9                  # 95° 回す
    finally:
        k.on_step, k.on_start, k.on_release, k.acc = keep


def selftest():
    assert hz_to_bcd(144_050_000) == [0x00, 0x00, 0x05, 0x44, 0x01] and bcd_to_hz(hz_to_bcd(1_295_123_450)) == 1_295_123_450
    assert offset_to_bytes(-120) == [0x20, 0x01, 0x01] and bytes_to_offset(offset_to_bytes(-120)) == -120
    assert num_to_bcd2(128) == [0x01, 0x28] and bcd2_to_num([0x02, 0x55]) == 255
    assert raw_to_wpm(bcd2_to_num(num_to_bcd2(wpm_to_raw(25)))) == 25
    assert raw_to_pct(bcd2_to_num(num_to_bcd2(pct_to_raw(50)))) == 50
    assert idx_to_hz(0x03, 9) == 500 and idx_to_hz(0x03, 10) == 600 and idx_to_hz(0x03, 40) == 3600
    assert fmt_width(500) == "500 Hz" and fmt_width(2400) == "2.4 kHz"
    assert fmt_freq(144_050_000) == "144.050.000" and fmt_step(1000) == "1 kHz"
    assert jround(2.5) == 3 and jround(-2.5) == -2
    assert all(mx in W_BUTTONS for m in MODELS.values() for mx in m.values())
    for key, pair in TEXTS.items():
        assert len(pair) == 2 and all(pair), key
        names = [sorted({f[1] for f in string.Formatter().parse(s) if f[1]}) for s in pair]
        assert names[0] == names[1], key

    import tempfile
    selftest_ports(tempfile.mkdtemp())
    good = {"baud": 9600, "model": "w20", "port": "COM9", "relay_port": "COM22", "x10": True}
    assert clean_settings(good) == good and clean_settings([1]) == {}
    assert clean_settings({"baud": 115200.0, "model": ["w50"], "port": 5, "relay_port": None, "lang": "en"}) == {"lang": "en"}
    assert clean_settings({"baud": [1], "model": {}}) == {}
    app = App(settings_path=os.path.join(tempfile.mkdtemp(), "settings.json"))
    app.withdraw()

    def wait_until(cond, sec=5.0, what=""):
        end = now() + sec
        while now() < end:
            app.update()
            if cond():
                return now()
            time.sleep(0.01)
        raise AssertionError("時間切れ: " + what)

    app.start_connect(fake=FakeIC9700(wrong_port=True))
    wait_until(lambda: app.last_msg[0] == "m_wrong_port" and not app.link, 6, "wrong port")

    fake = FakeIC9700()
    app.start_connect(fake=fake)
    wait_until(lambda: app.polling, 10, "connect")
    assert app.cur_hz == 144_050_000 and app.freq_lbl.cget("text") == "144.050.000 Hz"
    assert app.mode == 0x03 and app.width_idx == 16 and app.mode_lbl.cget("text") == "CW"
    assert app.cw["wpm"] == raw_to_wpm(128) and app.cw["pct"] == 100 and app.cw["bk"] == 1
    assert app.step == 100 and app.rit_on is False and app.cw["key"] == 2
    assert app.rx_lbl.cget("text") == "144.050.000 Hz" and app.rit_info.cget("text") == TEXTS["rx_same"][0]
    assert "50 W" in app.pwr_lbl.cget("text"), app.pwr_lbl.cget("text")
    assert [b.cget("text") for b in app.w_btns[:4]] == ["5W", "10W", "20W", "50W"]

    # つまみ: 5 目盛り（100 Hz）
    app.on_knob(5)
    app.flush()
    wait_until(lambda: fake.hz == 144_050_500, 3, "knob")
    selftest_knob(app.knob)
    # 1目盛り 10 Hz（TS OFF）
    app.press_step(False)
    wait_until(lambda: fake.ts == 0 and app.step == FINE_HZ, 3, "step")
    # 本体の TS が 100 kHz → 10 Hz にして ▼ で戻せる（番号は BCD）
    fake.ts = 0x11
    wait_until(lambda: app.step == 100_000, 3, "TS 100k")
    app.press_step(False)
    wait_until(lambda: fake.ts == 0, 3, "TS off")
    app.press_step(True)
    wait_until(lambda: fake.ts == 0x11, 3, "TS back to 100k")
    end = now() + 1.0
    while now() < end:   # 読み直しても 100 kHz のまま
        app.update()
        time.sleep(0.01)
    assert app.step == 100_000, app.step
    app.press_step(False)
    wait_until(lambda: fake.ts == 0 and app.step == FINE_HZ, 3, "TS off again")
    # 本体でスピード・ブレークインを変える → 画面に出る
    t0 = now()
    fake.wpm = num_to_bcd2(wpm_to_raw(30))
    fake.bk = 0
    t1 = wait_until(lambda: app.cw["wpm"] == 30 and app.cw["bk"] == 0, 3, "radio cw")
    print(f"  本体の CW スピード・ブレークインが画面に出るまで {t1 - t0:.2f} 秒")
    # ボタン・スライダー → 本体
    app.send_cw("bk", 2)
    app.press_w(1)   # 10 W → 20 %
    wait_until(lambda: fake.bk == 2 and bcd2_to_num(fake.pwr) == jround(pct_to_raw(20)), 3, "bk / W")
    assert "10 W" in app.pwr_lbl.cget("text"), app.pwr_lbl.cget("text")
    app.slider_pressed("wpm")
    app.wpm_scale.set(22)
    app.slider_released("wpm")
    wait_until(lambda: raw_to_wpm(bcd2_to_num(fake.wpm)) == 22, 3, "wpm")
    # RIT
    app.press_rit()
    app.x10_var.set(False)
    app.set_rit_range()
    app.rit_pressed()
    app.rit_scale.set(-80)
    app.rit_released()
    wait_until(lambda: fake.rit == 1 and bytes_to_offset(fake.off) == -80, 3, "RIT")
    assert app.rx_lbl.cget("text") == fmt_freq(app.cur_hz - 80) + " Hz", app.rx_lbl.cget("text")
    app.x10_var.set(True)   # ×10: -80 → -800
    app.toggle_x10()
    wait_until(lambda: bytes_to_offset(fake.off) == -800, 3, "RIT x10")
    assert int(app.rit_scale.cget("to")) == 1000 and int(app.rit_scale.get()) == -800
    app.x10_var.set(False)  # 戻すと -80
    app.toggle_x10()
    wait_until(lambda: bytes_to_offset(fake.off) == -80, 3, "RIT x1")
    # スライダーに触れただけ（動かさない）→ 何も送らず、表示も変わらない
    app.offset_sent = app.cw_sent["wpm"] = app.cw_sent["pct"] = 0
    fake.off = offset_to_bytes(35)
    fake.wpm, fake.pwr = num_to_bcd2(100), num_to_bcd2(100)
    wait_until(lambda: app.offset_hz == 35 and app.cw["wpm"] == raw_to_wpm(100) and app.cw["pct"] == 39, 5, "radio values")
    sets = []
    real_cmd = app.cmd
    app.cmd = lambda data, read=False: sets.append(data)
    for down, up in ((app.rit_pressed, app.rit_released), (app.width_pressed, app.width_released),
                     (lambda: app.slider_pressed("wpm"), lambda: app.slider_released("wpm")),
                     (lambda: app.slider_pressed("pct"), lambda: app.slider_released("pct"))):
        down()
        app.update_idletasks()
        up()
    del app.cmd
    assert app.cmd == real_cmd and not sets, sets
    assert app.rit_val.cget("text") == "+35 Hz" and not (app.rit_busy or app.width_busy or any(app.slider_busy.values()))
    # キーの種類
    app.send_cw("key", 1)
    wait_until(lambda: fake.key == 1, 3, "key type")
    fake.key = 0
    wait_until(lambda: app.cw["key"] == 0, 4, "radio key type")
    fake.off = offset_to_bytes(250)
    wait_until(lambda: app.offset_hz == 250, 4, "radio RIT")
    assert app.x10_var.get() and int(app.rit_scale.get()) in (200, 300), ("radio RIT > 100 Hz → ×10", app.x10_var.get(), app.rit_scale.get())
    assert app.rx_lbl.cget("text") == fmt_freq(app.cur_hz + 250) + " Hz" and "+250" in app.rit_info.cget("text")
    app.on_knob(1)   # ダイヤルを回すと受信（RIT 込み）も動く
    assert app.rx_lbl.cget("text") == fmt_freq(app.cur_hz + 250) + " Hz"
    app.flush()
    # 帯域幅
    app.width_pressed()
    app.width_scale.set(9)
    app.width_released()
    wait_until(lambda: fake.widths[fake.fil] == num_to_bcd1(9), 3, "width")
    # 本体で FM にする → 幅は変えられない
    fake.mode = 0x05
    wait_until(lambda: app.mode == 0x05, 3, "radio FM")
    assert TEXTS["fil_fixed"][0] in app.width_lbl.cget("text") and str(app.width_scale.cget("state")) == "disabled"
    # 中継: にせのログソフト（アドレス E1）の命令を無線機へ送り、返事を返す
    class FakeLogger:
        def __init__(self):
            self.cv = threading.Condition()
            self.inbox = bytearray()
            self.got = bytearray()
            self.closed = False
            self.block = False

        @property
        def in_waiting(self):
            with self.cv:
                return len(self.inbox)

        def read(self, n=1):
            with self.cv:
                if not self.inbox and not self.closed:
                    self.cv.wait(0.1)
                if self.closed:
                    raise IOError("closed")
                data = bytes(self.inbox[:n])
                del self.inbox[:n]
                return data

        def write(self, data):
            if self.block:
                time.sleep(1.0)
                raise IOError("write timeout")
            with self.cv:
                self.got += data

        def feed(self, data):
            with self.cv:
                self.inbox += data
                self.cv.notify_all()

        def close(self):
            with self.cv:
                self.closed = True
                self.cv.notify_all()

    log = FakeLogger()
    app.start_relay(ser=log)
    assert app.relay_lbl.cget("text") == TEXTS["relaying"][0]
    log.feed(bytes([0xFE, 0xFE, RADIO_ADDR, 0xE1, 0x03, 0xFD]))
    wait_until(lambda: bytes([0xFE, 0xFE, 0xE1, RADIO_ADDR, 0x03]) + bytes(hz_to_bcd(fake.hz)) in log.got, 3, "relay read")
    log.feed(bytes([0xFE] * 4 + [RADIO_ADDR, 0xE1, 0x05, *hz_to_bcd(145_000_000), 0xFD]))   # 頭の FE が多くてもよい
    wait_until(lambda: fake.hz == 145_000_000 and bytes([0xFE, 0xFE, 0xE1, RADIO_ADDR, 0xFB, 0xFD]) in log.got, 3, "relay set")
    wait_until(lambda: app.cur_hz == 145_000_000, 3, "relay freq shown")
    fake.transceive()
    wait_until(lambda: bytes([0xFE, 0xFE, 0x00, RADIO_ADDR, 0x00]) in log.got, 3, "relay transceive")
    # 相手（ログソフト）が開いていない仮想 COM のまね: 書き込みが 1 秒止まる。本体のダイヤルを回したときの知らせ 30 個がすぐ表示に出るか
    log.block = True
    t0 = now()
    for i in range(30):
        fake.hz = 145_000_000 + (i + 1) * 100
        fake.transceive()
    t1 = wait_until(lambda: app.cur_hz == 145_003_000, 3, "transceive while relay blocked")
    print(f"  中継の相手が開いていなくても、本体の知らせ 30 個が表示に出るまで {t1 - t0:.2f} 秒")
    assert t1 - t0 < 1.0
    log.block = False
    app.stop_relay()
    assert log.closed
    log = FakeLogger()   # 前のものは、止めた書き込み（1 秒）が残っているので新しくする
    app.start_relay(ser=log)
    # ログソフトも E0 のとき: つまみの命令への OK を、周波数の問い合わせの返事と取り違えない
    wait_until(lambda: app.pending == 0 and not app.busy_now(), 3, "idle")
    fake.slow = 0.03
    want = bytes([0xFE, 0xFE, CTRL_ADDR, RADIO_ADDR, 0x03])
    ok_e0 = bytes([0xFE, 0xFE, CTRL_ADDR, RADIO_ADDR, 0xFB, 0xFD])
    for i in range(20):
        log.got.clear()
        app.cmd(civ(0x05, *hz_to_bcd(145_010_000 + i * 100)))
        log.feed(civ(0x03))
        wait_until(lambda: want in log.got, 3, "relay E0")
        assert ok_e0 not in log.got, i
    log.got.clear()
    log.feed(civ(0x05, *hz_to_bcd(145_000_000)))   # ログソフトの設定の命令には OK を返す
    wait_until(lambda: ok_e0 in log.got, 3, "relay E0 set")
    fake.slow = 0.0
    app.stop_relay()
    assert log.closed and app.relay is None
    # 本体で 1200 MHz へ → W ボタンが 10 W 用に
    fake.hz = 1_295_000_000
    wait_until(lambda: app.cur_hz == 1_295_000_000, 3, "1200")
    assert [b.cget("text") for b in app.w_btns if b.winfo_manager()] == ["1W", "2W", "5W", "10W"]
    # 本体のロック → つまみが止まる
    fake.lock = 1
    wait_until(lambda: app.locked and not app.knob.enabled, 3, "lock")
    # 言語
    app.toggle_lang()
    assert app.title().startswith("CW Simple IC-9700") and app.conn_btn.cget("text") == "Disconnect"
    app.toggle_lang()
    app.disconnect()
    wait_until(lambda: fake.closed and app.pending == 0, 3, "disconnect")
    assert app.freq_lbl.cget("text") == "--.---.--- Hz"
    assert app.power_btn.cget("text") == TEXTS["power_on"][0]
    # 電源を入れる（切れている本体）→ 立ち上がったら接続
    fake = FakeIC9700()
    fake.power = False
    app.start_connect(fake=fake, power_on=True)
    t0 = now()
    t1 = wait_until(lambda: app.polling and app.last_msg[0] == "m_power_on_done", 15, "power on")
    print(f"  電源を入れてから接続まで {t1 - t0:.2f} 秒（にせの本体は 1 秒で立ち上がる）")
    assert fake.power and app.power_btn.cget("text") == TEXTS["power_off"][0]
    # 電源を切る → 切れたのを確かめて切断
    app.power_off(confirm=False)
    assert app.power_btn.cget("text") == TEXTS["power_off_busy"][0]
    wait_until(lambda: not app.link and app.last_msg[0] == "m_power_off", 6, "power off")
    assert not fake.power
    # すでに入っている本体で「電源を入れる」→ そのまま接続
    fake = FakeIC9700()
    app.start_connect(fake=fake, power_on=True)
    wait_until(lambda: app.polling and app.last_msg[0] == "m_already_on", 6, "already on")
    # 本体の電源スイッチで切った → 返事が無くなって切断
    fake.power = False
    t0 = now()
    wait_until(lambda: not app.link and app.last_msg[0] == "m_radio_off", 20, "radio off")
    print(f"  本体の電源が切れてから切断まで {now() - t0:.1f} 秒")
    # 本体のダイヤルを回している間のように返事が遅れても（0.5 秒）、切断しない
    fake = FakeIC9700()
    app.start_connect(fake=fake)
    wait_until(lambda: app.polling, 10, "connect again")
    fake.slow = 1.5   # 返事が 1.5 秒遅れる（待つのは 1 秒）
    n0 = fake.n03
    end = now() + 8
    while now() < end:
        app.update()
        time.sleep(0.01)
    assert app.link and app.polling, app.last_msg
    print(f"  返事が 1.5 秒遅れる間の周波数の問い合わせ: 8 秒で {fake.n03 - n0} 回")
    assert fake.n03 - n0 <= 6, fake.n03 - n0   # 0.4.1 は約 15 回送っていた
    fake.slow = 0.0
    # 電源・閉じるの窓が出ている間に接続が切れた →「はい」でも固まらず、つなぎ直せる。あとで電源を切っても勝手に閉じない
    old = messagebox.askyesno, messagebox.askyesnocancel, messagebox.showerror
    errors = []

    def lost_yes(*_a):
        app.on_lost(app.gen)
        return True
    messagebox.askyesno = messagebox.askyesnocancel = lost_yes
    messagebox.showerror = lambda *a: errors.append(a)
    try:
        app.power_off()
        assert app.power_busy is None and not app.link
        fake = FakeIC9700()
        app.start_connect(fake=fake)
        wait_until(lambda: app.polling, 10, "reconnect after dialog")
        app.demo = False
        app.on_close()
        assert app.winfo_exists() and not app.closing and len(errors) == 1
        app.start_connect(fake=FakeIC9700())   # 切れたものは使い回さない（前の読む糸が残っているため）
        wait_until(lambda: app.polling, 10, "reconnect after close dialog")
        app.power_off(confirm=False)
        wait_until(lambda: app.last_msg[0] == "m_power_off", 6, "power off after close dialog")
        assert app.winfo_exists()
    finally:
        messagebox.askyesno, messagebox.askyesnocancel, messagebox.showerror = old
    app.on_close()
    print("selftest OK")


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        selftest()
    else:
        App().mainloop()
