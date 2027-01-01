# CW Simple IC-9700

[日本語](README.md)

### [⬇ Download (latest exe)](https://github.com/nqf18003/cw-simple-ic9700/releases/latest)
On that page, click `CW_Simple_IC9700.exe` under **Assets**.

An unofficial Windows program that connects to an Icom **IC-9700** over USB (CI-V) and puts only the controls you use most in CW operation on the PC screen.
It is the IC-9700 sibling of [CW Simple FTDX10](https://github.com/nqf18003/cw-simple-ftdx10). The screen can be switched between Japanese and English.

![Screen (English)](screenshot_en.png)

## Features
- **Power ON / OFF**: the top-left button turns the radio on or off. After power-on it connects automatically.
  Power-off asks for confirmation. The button is green while connected and gray otherwise.
  If you close the program while connected, it asks whether to turn the radio off too.
  If you switch the radio off with its own power switch, the program notices the silence and disconnects.
- **Frequency knob**: turn the big knob to change the frequency. The step is the radio's tuning step (TS) or 10 Hz.
  Both the transmit frequency (dial) and the receive frequency (including the RIT shift) are shown.
- **Type or paste a frequency**: click the transmit or receive number to edit it. Right-click → "Paste" also works. Enter to set, Esc to cancel.
  Both `144.300` (MHz) and `144300` (kHz) work. Frequencies outside the 144, 430 and 1200 MHz bands are not sent.
  With RIT on, typing into the receive number sets the dial so that the receive frequency becomes that value.
- **CW / CW-R buttons**: the current mode is green. Connecting alone never changes the mode.
- **Band stacks**: the radio's three stored settings for each of 144, 430 and 1200 MHz appear as 3×3 buttons. Press one to move to its frequency and mode.
  Green is where you are now; light blue is the last one used on another band. After you tune, the new frequency and mode are written back to the radio's band stack (see "About band stacks").
- **RIT**: a slider shifts the receive frequency by ±100 Hz (10 Hz steps), or ±1000 Hz (100 Hz steps) with "×10" ticked, with an RIT ON/OFF button.
  The IC-9700 has no ΔTX (transmit-only shift), so the receive frequency is shifted. Changes made on the radio are followed.
- **CW speed** (6–48 WPM), **break-in** (OFF / SEMI / FULL) and **key type** (straight / bug / paddle)
- **RF power**: a slider (% and W) plus W buttons. Choose the maximum output under "Model" (50 W / 20 W (IC-9700S) / 100 W (export version));
  the W values follow the maximum output of each band (144 / 430 / 1200 MHz).
- **Filter**: filter width (WIDTH).
- **Use together with WSJT-X (FT8)**: with rigctld, which comes with WSJT-X, both WSJT-X and this program can use the radio at the same time (see "Use together with WSJT-X" below).
- **Relay for logging software**: with com0com (virtual COM ports), a logger such as CTESTWIN can use the same radio through this program (see below).

For modes other than CW / CW-R, use the band stack buttons or the radio itself (the program is kept minimal on purpose).

## Requirements
- Windows 10 / 11
- Icom IC-9700
- A USB cable (rear [USB] port of the radio to the PC)
- The Icom USB driver (from Icom's website)

## How to use
1. Download `CW_Simple_IC9700.exe` from the [latest release](https://github.com/nqf18003/cw-simple-ic9700/releases/latest).
2. Double-click it. No installation is needed.
   - The first time, Windows may show "**Windows protected your PC**" (SmartScreen) because the exe is not signed.
     Click "**More info**", then "**Run anyway**".
3. The radio's CI-V settings (MENU → SET → Connectors → CI-V) can stay at their defaults
   (CI-V address **A2**, CI-V USB Port "Unlink from [REMOTE]", baud rate "Auto", echo back OFF).
4. Under "COM port", choose the **lower-numbered** of the IC-9700's two COM ports
   (the higher one does not accept CI-V commands; if you pick it, the program tells you and disconnects).
5. Press "Connect".
   - If the radio is off, press "**Power ON**" at the top left. The radio turns on and the program connects when it is ready.
   - "**Power OFF**" turns the radio off after confirmation. "Disconnect" alone does not turn the radio off.
6. The top-right button ("English" / "日本語") switches the language.

"Demo" lets you try the screen without a radio.

## About band stacks
- This program **overwrites the radio's band stacks**. It writes when you leave the current stack (moving to another stack or band), and when you disconnect, close the program, or power the radio off from the program.
  Only the frequency, mode and filter are replaced; tone and other settings are kept. If you want to keep the original contents, note them down from the radio's screen first.
- If no stack matches the current frequency, none is green and nothing is written.
- **While using this program, change bands only from this program.** The blue "in use" mark on the radio's screen can be neither read nor moved by the program.
  If you move with the program and then switch on the radio's screen, the radio stores the current frequency in the stack that has its own mark, so a different stack than you expect may change.
- After choosing a stack on the radio's screen, press "Reload" to match the display (changes not yet written are discarded).
- If you turn the radio off with its own power switch, the last change is not written.

## Use together with WSJT-X (optional)
You can go back and forth between FT8 and CW without closing either program.
**rigctld** (Hamlib), which comes with WSJT-X, holds the radio's COM port, and both WSJT-X and this program connect to rigctld.

```
IC-9700 ──USB── rigctld ──(inside the PC, 127.0.0.1:4533)──┬─ WSJT-X
                                                           └─ this program
```

1. **Start rigctld first.** Close WSJT-X and this program, run the following in PowerShell, and leave the window open.
   Change `COM9` to the lower-numbered COM port of your IC-9700 (`3081` is the number for the IC-9700).
   If WSJT-X is installed elsewhere, change the path too.

```powershell
& "C:\WSJT\wsjtx\bin\rigctld-wsjtx.exe" -m 3081 -r COM9 -s 115200 -T 127.0.0.1 -t 4533
```

2. **This program**: choose **rigctld 4533** near the end of the "COM port" list and press "Connect".
   A running rigctld is listed with its port number, like "rigctld 4533  (running)". If it is not there, press "Refresh", or choose "Enter a rigctld port…" and type the `-t` number.
3. **WSJT-X**: in Settings → Radio, set Rig to **Hamlib NET rigctl**, Network Server to `127.0.0.1:4533`, and PTT Method to CAT (only once).

- Turn RIT off for FT8. Otherwise your receive frequency is shifted.
- Change the frequency or mode in one program at a time. If both change it, the last one wins.
- The knob may respond a little late while WSJT-X is talking to the radio.
- When you press "Power ON" via rigctld, the program first checks that the radio is off, then **closes rigctld for a moment**, sends "power on" straight to the radio, and reopens rigctld with the same settings once the radio has started (the black window closes and reopens minimized). It takes about 10–20 seconds until it is connected.
  If WSJT-X shows an error at that time, press "Retry" after the radio is on. If the radio is already on, rigctld is not closed.
- `-t 4533` is the rigctld port number. It differs from the FTDX10's 4532 so that CW Simple FTDX10 can be used at the same time. If you use another number, set the same one in this program and WSJT-X.
- `-T 127.0.0.1` keeps other computers from connecting to rigctld. Do not remove it.

## Relay for logging software (optional)
A COM port can be opened by only one program, so to use a logger (such as CTESTWIN) at the same time,
this program sits in between and passes the logger's commands to the radio.

```
IC-9700 ──USB── this program ──COM22⇔COM23 (com0com)── logger
```

1. **Install com0com** (once)
   1. Download **com0com-2.2.2.0-x64-fre-signed.zip** from https://sourceforge.net/projects/com0com/files/com0com/2.2.2.0/ .
      - Choose the file with **signed** in its name.
      - The newer 3.0.0.0 may fail on Windows 11 with "Code 52 (cannot verify the digital signature)". Use 2.2.2.0 in that case.
   2. Unzip it, right-click the setup exe and choose "Run as administrator".
   3. Make a pair of virtual COM ports. Right-click the Start button → "Terminal (Admin)", then run these two lines one at a time
      (any unused numbers are fine):
      ```powershell
      cd "C:\Program Files (x86)\com0com"
      .\setupc.exe install PortName=COM22 PortName=COM23
      ```
   - Do not change your PC's security settings (test signing, Secure Boot, etc.).
2. **This program**: choose **COM22** next to "Relay", tick "Relay" and connect.
   "Relaying" appears in green. From then on, relaying starts automatically when you connect.
3. **Logger**: radio **IC-9700** (CI-V address A2), COM port **COM23**.

- Start and connect this program before the logger.
- To relay another radio as well (e.g. CW Simple FTDX10), use a separate pair for each radio (e.g. FTDX10 on COM20⇔COM21, IC-9700 on COM22⇔COM23).
  Two radios on the same COM port in the logger will not work.

## Where data goes
- Settings (COM port, baud rate, language, model, relay) are saved in `cw_simple_ic9700_settings.json` next to the exe.
- The program talks only to the radio over USB (and to the virtual COM port when relaying, or to rigctld on the same PC when "rigctld" is chosen). Nothing is sent to the internet.

## Run from source / build the exe
Python 3 is required.

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install pyserial pyinstaller
.\.venv\Scripts\python.exe cw_simple_ic9700.py --selftest
.\.venv\Scripts\python.exe cw_simple_ic9700.py
.\.venv\Scripts\pyinstaller.exe --noconfirm --onefile --windowed --icon icon.ico --name CW_Simple_IC9700 cw_simple_ic9700.py
```

`--selftest` runs a self-test against a fake IC-9700 (no radio needed).

## Notes
- This is an unofficial program made by an individual and is not affiliated with Icom.
- Use it at your own risk. Check the frequency on the radio before transmitting.
- "Power ON" works only when the radio's USB COM port is available while the radio is off.
- The program and its documentation were written mostly by AI (Anthropic's Claude).

## License
MIT License ([LICENSE](LICENSE))

Copyright notices and licenses of the components included in the exe (Python, pyserial, etc.) are in [THIRD_PARTY_NOTICES.txt](THIRD_PARTY_NOTICES.txt).
