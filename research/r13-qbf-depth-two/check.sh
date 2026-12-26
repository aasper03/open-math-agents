#!/usr/bin/env bash
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo_dir=$(cd -- "$source_dir/../.." && pwd)
fc_dir=${OMA_FC:-"$repo_dir/.oma/formal-conjectures"}
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT

proof=proofs/ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H1.lean
cd "$repo_dir"
tools/check.sh "$proof" "$build_dir/evaluator-verdict.json"
cp "$proof" "$build_dir/MatrixToolkit.lean"
for module in FixedWidthQBF FixedWidthPolytime UniformQBF DepthTwo WidthArithmetic \
    DepthTwoVerifier CircuitCompiler DepthTwoReduction; do
    cp "$source_dir/$module.lean" "$build_dir/$module.lean"
done

cd "$fc_dir"
for module in FixedWidthQBF MatrixToolkit FixedWidthPolytime UniformQBF DepthTwo WidthArithmetic \
    DepthTwoVerifier CircuitCompiler DepthTwoReduction; do
    lake env bash -c '
        export LEAN_PATH="$1:$LEAN_PATH"
        lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"
    ' _ "$build_dir" "$module"
done

cat > "$build_dir/Audit.lean" <<'LEAN'
import DepthTwoReduction

/-! Axiom audit for depth-two compilation. -/

#print axioms FixedWidthQBF.sigmaTwo_fixedWitnesses
#print axioms FixedWidthQBF.fixedVerifierPackedPoly
#print axioms FixedWidthQBF.fixedVerifier_paddedClock
#print axioms FixedWidthQBF.Circuits.encodeCircuit_correct
#print axioms FixedWidthQBF.Circuits.encodeCircuit_length_bound
#print axioms FixedWidthQBF.sigmaTwo_complete_of_uniform_circuit_compilation
#print axioms FixedWidthQBF.conjunctionCircuit_regression
#print axioms FixedWidthQBF.disjunctionCircuit_regression
LEAN

lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$1/Audit.lean"' _ "$build_dir"
