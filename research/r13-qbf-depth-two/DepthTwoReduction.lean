import DepthTwoVerifier
import CircuitCompiler

/-! Connect the depth-two formula compiler to the original R13 hierarchy definition. -/

namespace FixedWidthQBF

open ComplexityTheory BitstringEncoding Circuits

/-- The remaining uniform simulation requirement. A fixed input chooses a
circuit; its free wires encode the two quantified blocks. The entire map from
the input to the serialized circuit formula must run in polynomial time. -/
structure UniformVerifierCompiler (V : DecisionProblem) (width : Polynomial ℕ) where
  gates : List Bool → List Gate
  out : List Bool → ℕ
  valid : ∀ x, validFrom (width.eval x.length + width.eval x.length) (gates x)
  outputInRange : ∀ x, out x < width.eval x.length + width.eval x.length + (gates x).length
  correct : ∀ x a b : List Bool, a.length = width.eval x.length → b.length = width.eval x.length →
    (run (gates x) (a ++ b)).getD (out x) false = V (delimit (delimit x ++ a) ++ b)
  encodingPoly : IsPolyTime (fun x =>
    encodeCircuit (width.eval x.length) (width.eval x.length) (out x) (gates x))

/-- Once a uniform circuit simulation supplies its five obligations, the
verified normalizations give a many-one reduction to the existing QBF language. -/
theorem sigmaTwo_complete_of_uniform_circuit_compilation
    (compile : ∀ V : DecisionProblem, IsPolyTime V → ∀ width : Polynomial ℕ,
      Nonempty (UniformVerifierCompiler V width))
    (L : DecisionProblem) (hL : inSigma 2 L) :
    ∃ reduction : List Bool → List Bool, IsPolyTime reduction ∧
      ∀ x : List Bool, L x = true ↔ rawTruth (uniformCNF 2) 2 (reduction x) := by
  obtain ⟨p, q, M, hM, hLfixed⟩ := sigmaTwo_fixedWitnesses L hL
  let width := witnessWidth p q
  obtain ⟨compiler⟩ := compile (fixedVerifierPacked p q M) (fixedVerifierPackedPoly p q M hM) width
  refine ⟨fun x => encodeCircuit (width.eval x.length) (width.eval x.length) (compiler.out x)
    (compiler.gates x), compiler.encodingPoly, fun x => ?_⟩
  rw [encodeCircuit_correct _ _ _ _ (compiler.valid x) (compiler.outputInRange x), hLfixed]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, fun b hb => by
      rw [compiler.correct x a b ha hb, fixedVerifierPacked_correct]
      exact h b hb⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, fun b hb => by
      rw [← fixedVerifierPacked_correct, ← compiler.correct x a b ha hb]
      exact h b hb⟩

/-- An AND verifier cannot accept for both values of its universal input. -/
theorem conjunctionCircuit_regression :
    ¬ rawTruth (uniformCNF 2) 2 (encodeCircuit 1 1 2 [.conjunction 0 1]) := by
  rw [encodeCircuit_correct 1 1 2 [.conjunction 0 1] ⟨⟨by decide, by decide⟩, trivial⟩ (by decide)]
  rintro ⟨a, ha, hall⟩
  obtain ⟨bit, rfl⟩ := List.length_eq_one_iff.mp ha
  have hfalse := hall [false] rfl
  cases bit <;> contradiction

/-- An OR verifier accepts for every universal input when its first input is true. -/
theorem disjunctionCircuit_regression :
    rawTruth (uniformCNF 2) 2
      (encodeCircuit 1 1 5 [.invert 0, .invert 1, .conjunction 2 3, .invert 4]) := by
  rw [encodeCircuit_correct 1 1 5 [.invert 0, .invert 1, .conjunction 2 3, .invert 4]
    (by simp [validFrom, Gate.valid]) (by decide)]
  refine ⟨[true], rfl, fun b hb => ?_⟩
  obtain ⟨bit, rfl⟩ := List.length_eq_one_iff.mp hb
  cases bit <;> rfl

end FixedWidthQBF
