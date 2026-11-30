#!/usr/bin/env bash
set -euo pipefail
# Run under lake env in the pinned Mathlib workspace.
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean -o OMAStatements/S_mo_415336.olean OMAStatements/S_mo_415336.lean
lean proofs/mo-415336.lean
(printf '\n#print axioms OMA.disproof\n' | { cat proofs/mo-415336.lean -; }) | lean --stdin
