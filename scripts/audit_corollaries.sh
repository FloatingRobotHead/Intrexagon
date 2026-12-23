#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t modules < <(python3 -c 'import json; print("\n".join(x["target"][:-5].replace("/", ".") for x in json.load(open("provenance/eight-corollaries.json"))["modules"]))')
lake env lean scripts/CorollaryClient.lean
lake env lean --run scripts/AuditCorollaries.lean "${modules[@]}"
