#!/bin/sh
set -eu
umask 077
exec "${PYTHON:-python3}" -B "$(dirname "$0")/build.py" "$@"
