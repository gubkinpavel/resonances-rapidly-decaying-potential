#!/usr/bin/env python3
"""Record the proof of a pending theorem.

usage: scripts/mark-proved.py THEOREM MODULE < proof

Removes `--@ pending` before THEOREM in scripts/Statements.lean.in, adds the proof read from the
standard input and the import of RapidDecay.MODULE, updates the counts and the alignment in
formalization.yaml and README.md, and regenerates the statement files.
"""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
name, module = sys.argv[1:3]
proof = sys.stdin.read().rstrip("\n")
template = ROOT / "scripts/Statements.lean.in"
text = template.read_text()

start = text.index(f"\ntheorem {name} ") if f"\ntheorem {name} " in text else text.index(f"\ntheorem {name}\n")
end = text.index("--@ end", start)
if "--@ proof" in text[start:end]:
    raise SystemExit(f"{name} is already proved")
text = text[:end] + "--@ proof\n" + proof + "\n" + text[end:]
mark = text.rindex("--@ pending\n", 0, start)
if "\ntheorem " in text[mark:start]:
    raise SystemExit(f"{name}: no pending mark")
text = text[:mark] + text[mark + len("--@ pending\n"):]
line = f"public import RapidDecay.{module}\n"
if line not in text:
    text = text.replace("--@ solution\n", "--@ solution\n" + line, 1)
template.write_text(text)

yaml = ROOT / "formalization.yaml"
data = yaml.read_text()
data, count = re.subn(rf'(lean: "RapidDecay\.{name}"\n\s+module: "Challenge"\n\s+status: )"[^"]*"',
                      r'\1"proved"', data)
if count != 1:
    raise SystemExit(f"{name}: not found in formalization.yaml")
proved = data.count('status: "proved"')
data = re.sub(r"and \d+ of them are proved", f"and {proved} of them are proved", data)
yaml.write_text(data)
readme = ROOT / "README.md"
readme.write_text(re.sub(r"(\(Challenge\.lean\); )\d+ of them", rf"\g<1>{proved} of them", readme.read_text()))
subprocess.run([sys.executable, str(ROOT / "scripts/generate-statements.py")], check=True)
print(f"{name}: recorded, {proved} proved")
