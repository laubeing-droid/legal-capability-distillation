#!/bin/sh
set -eu
umask 077
: "${1:?private new virtual environment path required}"
test ! -e "$1"
python3 -m venv --system-site-packages "$1"
"$1/bin/python3" -m pip install --only-binary=:all: --index-url https://download.pytorch.org/whl/cpu torch==2.8.0+cpu torchvision==0.23.0+cpu
"$1/bin/python3" -m pip install --only-binary=:all: transformers==5.7.0 tokenizers==0.22.2 safetensors==0.8.0 huggingface-hub==1.33.0 Pillow==13.0.0
"$1/bin/python3" -m pip check
HF_HUB_OFFLINE=1 "$1/bin/python3" -B "$(dirname "$0")/doctor.py"
