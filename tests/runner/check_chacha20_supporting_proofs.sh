#!/bin/sh
set -eu
exec "$(dirname "$0")/check_chacha20_xor_supporting_proofs.sh" "$@"
