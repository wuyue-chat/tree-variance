"""Build the manuscript with Tectonic. Pass --redraw to regenerate the figures."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

paper = Path(__file__).resolve().parent
output = paper.parent / 'output' / 'pdf'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--redraw', action='store_true', help='Requires ReportLab 4.4.9')
parser.add_argument('--offline', action='store_true', help='Use the local Tectonic resource cache')
args = parser.parse_args()
exe = shutil.which('tectonic')
if not exe:
    sys.exit('Tectonic must be installed and available on PATH.')
env = dict(os.environ, SOURCE_DATE_EPOCH='1797811200')
output.mkdir(parents=True, exist_ok=True)
if args.redraw:
    subprocess.run([sys.executable, 'draw.py'], cwd=paper, env=env, check=True)
cmd = [exe]
if args.offline:
    cmd.append('--only-cached')
subprocess.run(cmd + ['--outdir', str(output), 'tree-variance.tex'],
               cwd=paper, env=env, check=True)
print(output / 'tree-variance.pdf')
