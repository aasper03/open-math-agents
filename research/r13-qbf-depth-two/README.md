# Depth-two QBF completeness bridge

This work builds on the width-checked R13 QBF evaluator in
[lefttosolve2/open-math-agents#377408](https://github.com/lefttosolve2/open-math-agents/pull/377408).

Lean verifies the conversion from R13's variable-length witnesses to two fixed-width
blocks, a polynomial-time verifier with a common clock, and the circuit-to-QBF
translation. The translation universally quantifies the gate variables and uses
the negation of the CNF for a rejecting computation. Its serialized output size
has a polynomial bound in the circuit dimensions.

The [conditional reduction](DepthTwoReduction.lean) still assumes a uniform
polynomial-time translation from the bounded Turing-machine verifier to the
serialized circuit formula. It leaves unconditional completeness and the R13
separation hypothesis open.

## Verification

From the checkout containing this directory, put the pinned Lean toolchain on
`PATH` and prepare the formal-conjectures checkout as described in
[VERIFY.md](../../VERIFY.md). Run:

```sh
bash research/r13-qbf-depth-two/check.sh
```

The script checks the parent evaluator, compiles the research modules, and audits
the main theorems and the two regression examples.
