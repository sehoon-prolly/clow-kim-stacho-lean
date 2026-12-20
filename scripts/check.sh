#!/usr/bin/env bash
# Run from any directory. Keep a separate local log even if a check fails.
set -euo pipefail
cd "$(dirname "$0")/.."

mkdir -p .cache/checks
log=$(mktemp ".cache/checks/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
echo "Log $log"

run_checks() {
  git describe --always --dirty
  lean --version
  python3 scripts/check-lean-sources.py
  ruby scripts/validate-formalization.rb
  python3 scripts/experiment.py --max-n 6
  lake build
  lake env lean --stdin <<'LEAN'
import Solution
import Lean.Util.CollectAxioms

#print axioms InducedDegeneracy.clow_kim_stacho
run_cmd do
  let challenge ← Lean.importModules #[{ module := `Challenge }] {}
  let target := ``InducedDegeneracy.clow_kim_stacho
  let some statement := challenge.find? target
    | throwError "Missing Challenge theorem {target}"
  let proof ← Lean.getConstInfo target
  unless statement.toConstantVal == proof.toConstantVal do
    throwError "Challenge and Solution disagree on {target}"
  for name in [``InducedDegeneracy.DegenerateOn, ``InducedDegeneracy.alpha] do
    unless challenge.find? name == (← Lean.getEnv).find? name do
      throwError "Challenge and Solution disagree on definition {name}"
  let axioms ← Lean.collectAxioms target
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
LEAN
  echo "Local checks passed."
}

run_checks 2>&1 | tee "$log"
