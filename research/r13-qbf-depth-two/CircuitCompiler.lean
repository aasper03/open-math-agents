import DepthTwo

/-! A linear-clause encoding of topologically ordered Boolean circuits, with
the gate values quantified in the universal block at depth two. -/

namespace FixedWidthQBF.Circuits

open BitstringEncoding
open R13_H2_QBF_H1_Full (CNF evalCNF encCNF)

inductive Gate
  | constant (value : Bool)
  | invert (input : ℕ)
  | conjunction (left right : ℕ)
  deriving DecidableEq

def Gate.valid (bound : ℕ) : Gate → Prop
  | .constant _ => True
  | .invert i => i < bound
  | .conjunction i j => i < bound ∧ j < bound

def Gate.eval (assignment : List Bool) : Gate → Bool
  | .constant b => b
  | .invert i => !assignment.getD i false
  | .conjunction i j => assignment.getD i false && assignment.getD j false

def Gate.clauses (out : ℕ) : Gate → CNF
  | .constant b => [[(out, b)]]
  | .invert i => [[(out, true), (i, true)], [(out, false), (i, false)]]
  | .conjunction i j =>
    [[(out, false), (i, true)], [(out, false), (j, true)], [(out, true), (i, false), (j, false)]]

private theorem getD_append_left {xs ys : List Bool} {i : ℕ} (h : i < xs.length) :
    (xs ++ ys).getD i false = xs.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_right {xs ys : List Bool} {i : ℕ} (h : xs.length ≤ i) :
    (xs ++ ys).getD i false = ys.getD (i - xs.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem Gate.eval_append {gate : Gate} {xs ys : List Bool}
    (h : gate.valid xs.length) : gate.eval (xs ++ ys) = gate.eval xs := by
  cases gate with
  | constant b => rfl
  | invert i => simp only [Gate.eval, getD_append_left h]
  | conjunction i j => simp only [Gate.eval, getD_append_left h.1, getD_append_left h.2]

private theorem Gate.clauses_correct (gate : Gate) (out : ℕ) (assignment : List Bool) :
    evalCNF assignment (gate.clauses out) = true ↔
      assignment.getD out false = gate.eval assignment := by
  cases gate with
  | constant b =>
    cases b <;> cases ho : (assignment[out]?).getD false <;>
      simp [Gate.clauses, evalCNF, Gate.eval, ho]
  | invert i =>
    cases hi : (assignment[i]?).getD false <;> cases ho : (assignment[out]?).getD false <;>
      simp [Gate.clauses, evalCNF, Gate.eval, hi, ho]
  | conjunction i j =>
    cases hi : (assignment[i]?).getD false <;> cases hj : (assignment[j]?).getD false <;>
      cases ho : (assignment[out]?).getD false <;>
      simp [Gate.clauses, evalCNF, Gate.eval, hi, hj, ho]

def validFrom : ℕ → List Gate → Prop
  | _, [] => True
  | n, gate :: tail => gate.valid n ∧ validFrom (n + 1) tail

def run : List Gate → List Bool → List Bool
  | [], input => input
  | gate :: tail, input => run tail (input ++ [gate.eval input])

def gateCNF : ℕ → List Gate → CNF
  | _, [] => []
  | n, gate :: tail => gate.clauses n ++ gateCNF (n + 1) tail

def rejectCNF (inputs out : ℕ) (gates : List Gate) : CNF :=
  gateCNF inputs gates ++ [[(out, false)]]

theorem rejectCNF_clause_bound (inputs out : ℕ) (gates : List Gate) :
    (rejectCNF inputs out gates).length ≤ 3 * gates.length + 1 := by
  have aux (n : ℕ) (gates : List Gate) : (gateCNF n gates).length ≤ 3 * gates.length := by
    induction gates generalizing n with
    | nil => simp [gateCNF]
    | cons gate tail ih =>
      have htail := ih (n + 1)
      cases gate <;> simp [gateCNF, Gate.clauses] <;> omega
  simp only [rejectCNF, List.length_append, List.length_singleton]
  exact Nat.add_le_add_right (aux inputs gates) 1

private theorem evalCNF_append (a : List Bool) (f g : CNF) :
    evalCNF a (f ++ g) = (evalCNF a f && evalCNF a g) := by
  simp [evalCNF]

private theorem run_has_trace (gates : List Gate) (input : List Bool) :
    ∃ trace : List Bool, trace.length = gates.length ∧ run gates input = input ++ trace := by
  induction gates generalizing input with
  | nil => exact ⟨[], rfl, by simp [run]⟩
  | cons gate tail ih =>
    obtain ⟨trace, ht, hr⟩ := ih (input ++ [gate.eval input])
    exact ⟨gate.eval input :: trace, by simp [ht],
      by simpa only [run, List.append_assoc, List.singleton_append] using hr⟩

theorem gateCNF_correct (gates : List Gate) (input trace : List Bool)
    (hv : validFrom input.length gates) (hl : trace.length = gates.length) :
    evalCNF (input ++ trace) (gateCNF input.length gates) = true ↔
      input ++ trace = run gates input := by
  induction gates generalizing input trace with
  | nil =>
    have he : trace = [] := List.eq_nil_of_length_eq_zero hl
    subst trace
    simp [run, gateCNF, evalCNF]
  | cons gate tail ih =>
    obtain ⟨hgate, htail⟩ := hv
    cases trace with
    | nil => simp at hl
    | cons b trace =>
      have hlen : trace.length = tail.length := by simpa using hl
      have hgateOut : (input ++ b :: trace).getD input.length false = b := by
        rw [getD_append_right (by rfl)]
        simp
      have hr := ih (input ++ [b]) trace (by simpa using htail) hlen
      rw [gateCNF, evalCNF_append, Bool.and_eq_true, Gate.clauses_correct, hgateOut,
        Gate.eval_append hgate]
      rw [show input ++ b :: trace = (input ++ [b]) ++ trace by simp [List.append_assoc]]
      rw [← show (input ++ [b]).length = input.length + 1 by simp, hr]
      constructor
      · rintro ⟨rfl, eq⟩
        exact eq
      · intro eq
        have hs := congrArg (fun ws => ws.getD input.length false) eq
        obtain ⟨derived, _, hrun⟩ := run_has_trace tail (input ++ [gate.eval input])
        have hout : (run (gate :: tail) input).getD input.length false = gate.eval input := by
          rw [run, hrun, List.append_assoc, getD_append_right (by rfl)]
          simp
        rw [List.append_assoc, List.singleton_append, hgateOut, hout] at hs
        have hbit : b = gate.eval input := hs
        exact ⟨hbit, by simpa only [run, hbit] using eq⟩

/-- Rejection has a satisfying extension precisely when the circuit outputs false. -/
theorem rejectCNF_correct (gates : List Gate) (input : List Bool) (out : ℕ)
    (hv : validFrom input.length gates) :
    (∃ trace : List Bool, trace.length = gates.length ∧
      evalCNF (input ++ trace) (rejectCNF input.length out gates) = true) ↔
    (run gates input).getD out false = false := by
  have eval_trace (trace : List Bool) (hl : trace.length = gates.length) :
      evalCNF (input ++ trace) (rejectCNF input.length out gates) = true ↔
        input ++ trace = run gates input ∧ (input ++ trace).getD out false = false := by
    rw [rejectCNF, evalCNF_append, Bool.and_eq_true, gateCNF_correct _ _ _ hv hl]
    simp [evalCNF]
  constructor
  · rintro ⟨trace, hlen, hCNF⟩
    obtain ⟨he, hout⟩ := (eval_trace trace hlen).1 hCNF
    rwa [he] at hout
  · intro hout
    obtain ⟨trace, hlen, he⟩ := run_has_trace gates input
    exact ⟨trace, hlen, (eval_trace trace hlen).2 ⟨he.symm, he ▸ hout⟩⟩

/-- The gate variables belong in the universal block: the matrix is the
negation of the CNF for a rejecting computation. -/
theorem quantifiedRejectCNF (aWidth bWidth out : ℕ) (gates : List Gate)
    (hv : validFrom (aWidth + bWidth) gates) :
    (∃ a : List Bool, a.length = aWidth ∧
      ∀ b : List Bool, b.length = bWidth → (run gates (a ++ b)).getD out false = true) ↔
    (∃ a : List Bool, a.length = aWidth ∧
      ∀ b : List Bool, b.length = bWidth → ∀ trace : List Bool, trace.length = gates.length →
        evalCNF (a ++ b ++ trace) (rejectCNF (aWidth + bWidth) out gates) = false) := by
  have reject (a b : List Bool) (ha : a.length = aWidth) (hb : b.length = bWidth) :
      (∃ trace : List Bool, trace.length = gates.length ∧
        evalCNF (a ++ b ++ trace) (rejectCNF (aWidth + bWidth) out gates) = true) ↔
      (run gates (a ++ b)).getD out false = false := by
    have hlen : (a ++ b).length = aWidth + bWidth := by simp [ha, hb]
    rw [← hlen]
    exact rejectCNF_correct gates (a ++ b) out (hlen ▸ hv)
  constructor
  · rintro ⟨a, ha, hall⟩
    refine ⟨a, ha, fun b hb trace ht => ?_⟩
    rw [← Bool.not_eq_true]
    intro httrue
    have hfalse := (reject a b ha hb).1 ⟨trace, ht, httrue⟩
    rw [hall b hb] at hfalse
    contradiction
  · rintro ⟨a, ha, hall⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    rw [← Bool.not_eq_false]
    intro hfalse
    obtain ⟨trace, ht, htrue⟩ := (reject a b ha hb).2 hfalse
    rw [hall b hb trace ht] at htrue
    contradiction

private def bounded (n : ℕ) (f : CNF) : Prop :=
  ∀ clause ∈ f, ∀ literal ∈ clause, literal.1 < n

private theorem clauses_bound {n : ℕ} {gate : Gate} (h : gate.valid n) :
    bounded (n + 1) (gate.clauses n) := by
  intro clause hc literal hl
  cases gate <;> simp [Gate.clauses] at hc <;>
    rcases hc with rfl | rfl | rfl <;> simp at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp_all [Gate.valid] <;> omega

private theorem gateCNF_bound (n : ℕ) (gates : List Gate) (h : validFrom n gates) :
    bounded (n + gates.length) (gateCNF n gates) := by
  induction gates generalizing n with
  | nil => simp [bounded, gateCNF]
  | cons gate tail ih =>
    obtain ⟨hgate, htail⟩ := h
    intro clause hc literal hl
    simp only [gateCNF, List.mem_append] at hc
    rcases hc with hg | ht
    · have hbound := clauses_bound hgate clause hg literal hl
      simp only [List.length_cons]
      omega
    · have hbound := ih (n + 1) htail clause ht literal hl
      simp only [List.length_cons]
      omega

private theorem rejectCNF_bound (n out : ℕ) (gates : List Gate)
    (h : validFrom n gates) (ho : out < n + gates.length) :
    bounded (n + gates.length) (rejectCNF n out gates) := by
  intro clause hc literal hl
  simp only [rejectCNF, List.mem_append, List.mem_singleton] at hc
  rcases hc with hg | rfl
  · exact gateCNF_bound n gates h clause hg literal hl
  · simp only [List.mem_singleton] at hl
    simpa only [hl] using ho

private def shiftIndex (aWidth width i : ℕ) : ℕ :=
  if i < aWidth then i else width + (i - aWidth)

private def shiftFormula (aWidth width : ℕ) (f : CNF) : CNF :=
  f.map (fun clause => clause.map (fun lit => (shiftIndex aWidth width lit.1, lit.2)))

private theorem take_getD {xs : List Bool} {n i : ℕ} (hi : i < n) :
    (xs.take n).getD i false = xs.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

private theorem shiftIndex_lookup (a b : List Bool) (aWidth tailWidth i : ℕ)
    (ha : aWidth ≤ a.length) (hi : i < aWidth + tailWidth) :
    (a ++ b).getD (shiftIndex aWidth a.length i) false =
      (a.take aWidth ++ b.take tailWidth).getD i false := by
  have hlen : (a.take aWidth).length = aWidth := List.length_take_of_le ha
  by_cases hleft : i < aWidth
  · rw [shiftIndex, if_pos hleft, getD_append_left (hleft.trans_le ha)]
    rw [getD_append_left (by simpa only [hlen] using hleft), take_getD hleft]
  · rw [shiftIndex, if_neg hleft, getD_append_right (by omega),
      getD_append_right (by rw [hlen]; omega), hlen]
    have ht : i - aWidth < tailWidth := by omega
    rw [show a.length + (i - aWidth) - a.length = i - aWidth by omega, take_getD ht]

private theorem shiftFormula_correct (a b : List Bool) (aWidth tailWidth : ℕ)
    (f : CNF) (ha : aWidth ≤ a.length) (hf : bounded (aWidth + tailWidth) f) :
    evalCNF (a ++ b) (shiftFormula aWidth a.length f) =
      evalCNF (a.take aWidth ++ b.take tailWidth) f := by
  apply Bool.eq_iff_iff.mpr
  simp only [shiftFormula, evalCNF, List.all_map, Function.comp_apply,
    List.any_map, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h clause hc
    obtain ⟨lit, hl, he⟩ := h clause hc
    refine ⟨lit, hl, ?_⟩
    rw [shiftIndex_lookup _ _ _ _ _ ha (hf clause hc lit hl)] at he
    exact he
  · intro h clause hc
    obtain ⟨lit, hl, he⟩ := h clause hc
    refine ⟨lit, hl, ?_⟩
    rw [shiftIndex_lookup _ _ _ _ _ ha (hf clause hc lit hl)]
    exact he

private def pad (width : ℕ) (xs : List Bool) : List Bool :=
  xs ++ List.replicate (width - xs.length) false

private theorem pad_length {width : ℕ} {xs : List Bool} (h : xs.length ≤ width) :
    (pad width xs).length = width := by
  simp only [pad, List.length_append, List.length_replicate]
  omega

private theorem take_pad (width : ℕ) (xs : List Bool) : (pad width xs).take xs.length = xs := by
  rw [pad, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]

def circuitWidth (aWidth bWidth : ℕ) (gates : List Gate) : ℕ :=
  max aWidth (bWidth + gates.length)

def encodeCircuit (aWidth bWidth out : ℕ) (gates : List Gate) : List Bool :=
  let width := circuitWidth aWidth bWidth gates
  delimit (List.replicate width false) ++
    encCNF (shiftFormula aWidth width (rejectCNF (aWidth + bWidth) out gates))

/-- A straight-line verifier circuit compiles to the actual two-block QBF encoding. -/
theorem encodeCircuit_correct (aWidth bWidth out : ℕ) (gates : List Gate)
    (hv : validFrom (aWidth + bWidth) gates) (ho : out < aWidth + bWidth + gates.length) :
    rawTruth (uniformCNF 2) 2 (encodeCircuit aWidth bWidth out gates) ↔
      ∃ a : List Bool, a.length = aWidth ∧
        ∀ b : List Bool, b.length = bWidth → (run gates (a ++ b)).getD out false = true := by
  let width := circuitWidth aWidth bWidth gates
  let tailWidth := bWidth + gates.length
  let formula := rejectCNF (aWidth + bWidth) out gates
  have hA : aWidth ≤ width := Nat.le_max_left _ _
  have hB : tailWidth ≤ width := Nat.le_max_right _ _
  have hbound : bounded (aWidth + tailWidth) formula := by
    simpa only [formula, tailWidth, ← Nat.add_assoc] using rejectCNF_bound _ _ _ hv ho
  change rawTruth (uniformCNF 2) 2
    (delimit (List.replicate width false) ++ encCNF (shiftFormula aWidth width formula)) ↔ _
  rw [uniformCNF_on_formula, quantifiedRejectCNF aWidth bWidth out gates hv]
  change (∃ a : List Bool, a.length = width ∧ ∀ b : List Bool, b.length = width →
    (!evalCNF (a ++ (b ++ [])) (shiftFormula aWidth width formula)) = true) ↔
    (∃ a : List Bool, a.length = aWidth ∧ ∀ b : List Bool, b.length = bWidth →
      ∀ trace : List Bool, trace.length = gates.length → evalCNF (a ++ b ++ trace) formula = false)
  simp only [List.append_nil]
  constructor
  · rintro ⟨a, ha, hall⟩
    refine ⟨a.take aWidth, List.length_take_of_le (ha ▸ hA), fun b hb t ht => ?_⟩
    have hlen : (b ++ t).length = tailWidth := by simp [hb, ht, tailWidth]
    have hfit : (b ++ t).length ≤ width := hlen ▸ hB
    have h := hall (pad width (b ++ t)) (pad_length hfit)
    have he := shiftFormula_correct a (pad width (b ++ t)) aWidth tailWidth formula (ha ▸ hA) hbound
    rw [ha, ← hlen, take_pad] at he
    rwa [he, Bool.not_eq_true', ← List.append_assoc] at h
  · rintro ⟨a, ha, hall⟩
    refine ⟨pad width a, pad_length (ha.symm ▸ hA), fun b hb => ?_⟩
    have hlen : (b.take tailWidth).length = tailWidth := List.length_take_of_le (hb ▸ hB)
    let bPrefix := (b.take tailWidth).take bWidth
    let trace := (b.take tailWidth).drop bWidth
    have hp : bPrefix.length = bWidth := List.length_take_of_le (by rw [hlen]; exact Nat.le_add_right ..)
    have ht : trace.length = gates.length := by simp [trace, hlen, tailWidth]
    have he := shiftFormula_correct (pad width a) b aWidth tailWidth formula
      (by rw [pad_length (ha.symm ▸ hA)]; exact hA) hbound
    rw [pad_length (ha.symm ▸ hA), ← ha, take_pad] at he
    have hg := hall bPrefix hp trace ht
    rw [List.append_assoc, List.take_append_drop] at hg
    rw [ha] at he
    rw [he, hg]
    rfl

private theorem gateCNF_clause_width (n : ℕ) (gates : List Gate) :
    ∀ clause ∈ gateCNF n gates, clause.length ≤ 3 := by
  induction gates generalizing n with
  | nil => simp [gateCNF]
  | cons gate tail ih =>
    intro clause hc
    simp only [gateCNF, List.mem_append] at hc
    rcases hc with hg | ht
    · cases gate <;> simp [Gate.clauses] at hg <;>
        rcases hg with rfl | rfl | rfl <;> simp
    · exact ih (n + 1) clause ht

private theorem encClause_bound (limit : ℕ) (clause : List (ℕ × Bool))
    (h : ∀ lit ∈ clause, lit.1 < limit) :
    (R13_H2_QBF_H1_Full.encClause clause).length ≤ clause.length * (4 * limit + 5) := by
  induction clause with
  | nil => simp [R13_H2_QBF_H1_Full.encClause]
  | cons lit rest ih =>
    have hi := h lit (List.mem_cons_self ..)
    have hr := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    have hl : (delimit (R13_H2_QBF_H1_Full.encLit lit)).length ≤ 4 * limit + 5 := by
      simp [R13_H2_QBF_H1_Full.encLit]
      omega
    simp only [R13_H2_QBF_H1_Full.encClause, List.map_cons, List.flatten_cons,
      Function.comp_apply, List.length_append, List.length_cons, Nat.succ_mul] at hr ⊢
    omega

private theorem encCNF_bound (limit : ℕ) (f : CNF) (h : bounded limit f)
    (hw : ∀ c ∈ f, c.length ≤ 3) :
    (encCNF f).length ≤ f.length * (6 * (4 * limit + 5) + 1) := by
  induction f with
  | nil => simp [encCNF]
  | cons clause rest ih =>
    have hc := encClause_bound limit clause (h clause (List.mem_cons_self ..))
    have hsmall := hw clause (List.mem_cons_self ..)
    have hmul := Nat.mul_le_mul_right (4 * limit + 5) hsmall
    have hr := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
      (fun c hc => hw c (List.mem_cons_of_mem _ hc))
    have hlen : (delimit (R13_H2_QBF_H1_Full.encClause clause)).length ≤
        6 * (4 * limit + 5) + 1 := by
      rw [length_delimit]
      omega
    simp only [encCNF, List.map_cons, List.flatten_cons, Function.comp_apply, List.length_append,
      List.length_cons, Nat.succ_mul] at hr ⊢
    omega

/-- Unary indexing increases output size only polynomially in the circuit size. -/
theorem encodeCircuit_length_bound (aWidth bWidth out : ℕ) (gates : List Gate)
    (hv : validFrom (aWidth + bWidth) gates) (ho : out < aWidth + bWidth + gates.length) :
    (encodeCircuit aWidth bWidth out gates).length ≤
      2 * circuitWidth aWidth bWidth gates + 1 +
        (3 * gates.length + 1) * (48 * circuitWidth aWidth bWidth gates + 31) := by
  let width := circuitWidth aWidth bWidth gates
  let f := rejectCNF (aWidth + bWidth) out gates
  have hA : aWidth ≤ width := Nat.le_max_left _ _
  have hB : bWidth + gates.length ≤ width := Nat.le_max_right _ _
  have hbound := rejectCNF_bound _ _ _ hv ho
  have hshift : bounded (2 * width) (shiftFormula aWidth width f) := by
    intro clause hc lit hl
    change clause ∈ f.map (fun c => c.map (fun l => (shiftIndex aWidth width l.1, l.2))) at hc
    obtain ⟨original, hOriginal, hClause⟩ :
        ∃ c ∈ f, c.map (fun l => (shiftIndex aWidth width l.1, l.2)) = clause :=
      List.mem_map.mp hc
    subst clause
    change lit ∈ original.map (fun l => (shiftIndex aWidth width l.1, l.2)) at hl
    obtain ⟨actual, ha, hLiteral⟩ :
        ∃ l ∈ original, (shiftIndex aWidth width l.1, l.2) = lit := List.mem_map.mp hl
    subst lit
    have hi := hbound original hOriginal actual ha
    unfold shiftIndex
    split <;> omega
  have hsmall : ∀ clause ∈ shiftFormula aWidth width f, clause.length ≤ 3 := by
    intro clause hc
    change clause ∈ f.map (fun c => c.map (fun l => (shiftIndex aWidth width l.1, l.2))) at hc
    obtain ⟨original, hOriginal, hClause⟩ :
        ∃ c ∈ f, c.map (fun l => (shiftIndex aWidth width l.1, l.2)) = clause :=
      List.mem_map.mp hc
    subst clause
    rw [List.length_map]
    simp only [f, rejectCNF, List.mem_append, List.mem_singleton] at hOriginal
    rcases hOriginal with hg | rfl
    · exact gateCNF_clause_width _ gates original hg
    · simp
  have hsize := encCNF_bound _ _ hshift hsmall
  have hcount := rejectCNF_clause_bound (aWidth + bWidth) out gates
  have hmul := Nat.mul_le_mul_right (48 * width + 31) hcount
  have hsize' : (encCNF (shiftFormula aWidth width f)).length ≤
      f.length * (48 * width + 31) := by
    simpa only [shiftFormula, List.length_map,
      show 6 * (4 * (2 * width) + 5) + 1 = 48 * width + 31 by omega] using hsize
  change (delimit (List.replicate width false) ++ encCNF (shiftFormula aWidth width f)).length ≤ _
  simp only [List.length_append, length_delimit, List.length_replicate]
  change _ ≤ 2 * width + 1 + _
  exact Nat.add_le_add_left (hsize'.trans hmul) _

end FixedWidthQBF.Circuits
