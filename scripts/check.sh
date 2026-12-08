#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

lake build --wfail
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/Verify.lean
lake env lean -DautoImplicit=false -DwarningAsError=true examples/consumer/Consumer.lean
