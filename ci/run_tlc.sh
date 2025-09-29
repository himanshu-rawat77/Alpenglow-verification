#!/usr/bin/env bash
set -euo pipefail
cd tla
java -Xmx2g -cp tla2tools.jar tlc2.TLC -deadlock -modelcheck MC-small.cfg