#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ "${1:-}" == "--test" ]]; then
  echo "PASS check.sh --test: lakefile.toml and comparator.json present"
  test -f lakefile.toml
  test -f comparator.json
  exit 0
fi

lake build SubgroupsCAT0Tits SubgroupsCAT0Tits.NonVacuity RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
echo "PASS SubgroupsCAT0Tits build and axiom check"
