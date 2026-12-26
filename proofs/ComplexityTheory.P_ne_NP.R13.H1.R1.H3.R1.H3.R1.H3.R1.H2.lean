import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1

/-!
Proof of step hypothesis for `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1`.
-/

open ComplexityTheory BitstringEncoding Turing StateTransition

namespace Helper_R13_H1_R1_H3_R1_H3_R1_H3_R1_H2
-- Credit: @aasper03

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma bitEncode_list_bool_nil :
    (BitstringEncoding.bitEncode ([] : List Bool)) = [] := rfl

private lemma bitEncode_list_bool_cons (b : Bool) (l : List Bool) :
    BitstringEncoding.bitEncode (b :: l) = true :: b :: false :: BitstringEncoding.bitEncode l := rfl

private lemma bitEncode_list_bool_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [bitEncode_list_bool_cons, ih]; omega

private lemma undelimit_length_le :
    ∀ (u x r : List Bool), undelimit u = some (x, r) → 2 * x.length + 1 + r.length = u.length
  | [], _, _, hu => by simp [undelimit] at hu
  | false :: rest, x, r, hu => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl⟩
    simp only [List.length_nil, List.length_cons]
    omega
  | true :: [], _, _, hu => by simp [undelimit] at hu
  | true :: b :: u2, x, r, hu => by
    simp only [undelimit] at hu
    cases h2 : undelimit u2 with
    | none => simp [h2] at hu
    | some p =>
      simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      have hrec := undelimit_length_le u2 p.1 p.2 h2
      simp; omega

private lemma bitEncode_pair_length_le {u x y : List Bool} (hu : undelimit u = some (x, y)) :
    (bitEncode (x, y)).length ≤ 2 * (bitEncode u).length + 1 := by
  have hlen := undelimit_length_le u x y hu
  have : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  rw [this, List.length_append, length_delimit, bitEncode_list_bool_length,
      bitEncode_list_bool_length, bitEncode_list_bool_length]
  omega

/-- Labels for the wrapper machine. -/
private inductive WrapLabel (Λ : Type) : Type
  | parse
  | copy
  | rev
  | fail
  | clear0
  | clear1
  | sim (l : Λ)
  deriving DecidableEq

private instance {Λ : Type} [Fintype Λ] : Fintype (WrapLabel Λ) := by
  refine Fintype.ofEquiv (Sum (Fin 6) Λ) ?_
  refine
    { toFun := fun
        | .inl 0 => .parse
        | .inl 1 => .copy
        | .inl 2 => .rev
        | .inl 3 => .fail
        | .inl 4 => .clear0
        | .inl 5 => .clear1
        | .inr l => .sim l
      invFun := fun
        | .parse => .inl 0
        | .copy => .inl 1
        | .rev => .inl 2
        | .fail => .inl 3
        | .clear0 => .inl 4
        | .clear1 => .inl 5
        | .sim l => .inr l
      left_inv := by rintro (i | _) <;> (try fin_cases i) <;> rfl
      right_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl }

/-- Stack index type: `inl 0` is raw input, `inl 1` is reversal buffer, `inr k` are `tm`'s stacks. -/
private abbrev WrapK (K : Type) := Sum (Fin 2) K

private def WrapΓ {K : Type} (Γ : K → Type) : WrapK K → Type
  | .inl _ => Bool
  | .inr k => Γ k

/-- Stack builder helper for `wrapTM` proofs. -/
private def mkStk {K : Type} {Γ : K → Type} (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    ∀ k : WrapK K, List (WrapΓ Γ k)
  | .inl 0 => s0
  | .inl 1 => s1
  | .inr k' => stk k'

/-- Parser scratch state: `(ok, bit1, bit2, bit3)`. -/
private abbrev ParseState := Bool × Option Bool × Option Bool × Option Bool

private def mapLbl {Λ : Type} : Option Λ → Option (WrapLabel Λ)
  | none => some .clear0
  | some l => some (.sim l)

private def liftStmt {K Λ σ : Type} {Γ : K → Type} :
    TM2.Stmt Γ Λ σ → TM2.Stmt (WrapΓ Γ) (WrapLabel Λ) (ParseState × σ)
  | .push k f q => .push (.inr k) (fun v => f v.2) (liftStmt q)
  | .peek k f q => .peek (.inr k) (fun v o => (v.1, f v.2 o)) (liftStmt q)
  | .pop k f q => .pop (.inr k) (fun v o => (v.1, f v.2 o)) (liftStmt q)
  | .load f q => .load (fun v => (v.1, f v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => .sim (f v.2))
  | .halt => .goto (fun _ => .clear0)

private lemma liftStmt_stepAux {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (s : TM2.Stmt Γ Λ σ) (p : ParseState) (v : σ)
    (S : ∀ k : WrapK K, List (WrapΓ Γ k)) :
    TM2.stepAux (liftStmt s) (p, v) S =
      let c := TM2.stepAux s v (fun k => S (.inr k))
      ⟨mapLbl c.l, (p, c.var), fun k =>
        match k with
        | .inl i => S (.inl i)
        | .inr k' => c.stk k'⟩ := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [ih]
    have hstk : (fun k' => Function.update S (.inr k) (f v :: S (.inr k)) (.inr k')) =
        Function.update (fun k' => S (.inr k')) k (f v :: S (.inr k)) := by
      funext k'
      by_cases hk : k' = k
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
    dsimp only
    rw [hstk]
    congr 1
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v (S (.inr k)).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [ih]
    have hstk : (fun k' => Function.update S (.inr k) (S (.inr k)).tail (.inr k')) =
        Function.update (fun k' => S (.inr k')) k (S (.inr k)).tail := by
      funext k'
      by_cases hk : k' = k
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
    dsimp only
    rw [hstk]
    congr 1
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v <;> simp [ih₁, ih₂]
  | goto f =>
    simp only [liftStmt, TM2.stepAux, mapLbl]
    congr 1; funext j; cases j <;> rfl
  | halt =>
    simp only [liftStmt, TM2.stepAux, mapLbl]
    congr 1; funext j; cases j <;> rfl

/-- Helper statement to push a list of booleans onto the reversal stack `.inl 1`. -/
private def pushBools {K Λ σ : Type} {Γ : K → Type} :
    List Bool → TM2.Stmt (WrapΓ Γ) Λ σ → TM2.Stmt (WrapΓ Γ) Λ σ
  | [], q => q
  | b :: bs, q => .push (.inl 1) (fun _ => b) (pushBools bs q)

private lemma pushBools_stepAux {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (bs : List Bool) (q : TM2.Stmt (WrapΓ Γ) Λ σ) (v : σ)
    (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    TM2.stepAux (pushBools bs q) v (mkStk s0 s1 stk) =
      TM2.stepAux q v (mkStk s0 (bs.reverse ++ s1) stk) := by
  induction bs generalizing s1 with
  | nil => simp [pushBools]
  | cons b bs ih =>
    simp only [pushBools, TM2.stepAux]
    have hupd : Function.update (mkStk s0 s1 stk) (.inl 1) (b :: (mkStk s0 s1 stk) (.inl 1)) =
        mkStk s0 (b :: s1) stk := by
      funext k
      cases k with
      | inl i => fin_cases i <;> (simp [Function.update, mkStk]; rfl)
      | inr _ => simp [Function.update, mkStk]; rfl
    rw [hupd, ih]
    simp [List.reverse_cons]

/-- Read 3 bits from `.inl 0`, storing them into `(v.1.2.1, v.1.2.2.1, v.1.2.2.2)`. -/
private def read3 {K Λ σ : Type} {Γ : K → Type}
    (q : TM2.Stmt (WrapΓ Γ) Λ (ParseState × σ)) :
    TM2.Stmt (WrapΓ Γ) Λ (ParseState × σ) :=
  .pop (.inl 0) (fun v o => ((v.1.1, o, none, none), v.2)) <|
  .pop (.inl 0) (fun v o => ((v.1.1, v.1.2.1, o, none), v.2)) <|
  .pop (.inl 0) (fun v o => ((v.1.1, v.1.2.1, v.1.2.2.1, o), v.2)) q

/-- Match a 3-bit block representing bit `b` (`[true, b, false]`) in `(v.1.2.1, v.1.2.2.1, v.1.2.2.2)`. -/
private def isEncBit (b : Bool) (v : ParseState) : Bool :=
  decide (v.2.1 = some true ∧ v.2.2.1 = some b ∧ v.2.2.2 = some false)

/-- Encoding of a single parsed payload bit `b` emitted to the reversal stack. -/
private def emitBit (dMode b : Bool) : List Bool :=
  if dMode then [true, true, true, b, true, false]
  else [true, b, false]

/-- The wrapped program `m`, defined outside `FinTM2` so every lemma shares `[DecidableEq K]`. -/
private def wrapM {K Λ σ : Type} {Γ : K → Type}
    (k₀ k₁ : K) (main : Λ) (m : Λ → TM2.Stmt Γ Λ σ)
    (ie : Γ k₀ ≃ Bool) (oe : Γ k₁ ≃ Bool) (defOut dMode : Bool) :
    WrapLabel Λ → TM2.Stmt (WrapΓ Γ) (WrapLabel Λ) (ParseState × σ)
  | .parse =>
    read3 <|
    .branch (fun v => isEncBit false v.1)
      (if dMode then
        .push (.inl 1) (fun _ => false) (.goto fun _ => .copy)
      else
        .goto fun _ => .rev) <|
    .branch (fun v => isEncBit true v.1)
      (read3 <|
        .branch (fun v => isEncBit true v.1)
          (pushBools
            (if dMode then [true, true, true, true, true, false]
             else [true, true, false])
            (.goto fun _ => .parse)) <|
        .branch (fun v => isEncBit false v.1)
          (pushBools
            (if dMode then [true, true, true, false, true, false]
             else [true, false, false])
            (.goto fun _ => .parse)) <|
        .goto fun _ => .fail) <|
    .goto fun _ => .fail
  | .copy =>
    .pop (.inl 0) (fun v o => ((v.1.1, o, none, none), v.2)) <|
    .branch (fun v => v.1.2.1.isSome)
      (.push (.inl 1) (fun v => v.1.2.1.getD false) (.goto fun _ => .copy)) <|
    .goto fun _ => .rev
  | .rev =>
    .pop (.inl 1) (fun v o => ((v.1.1, o, none, none), v.2)) <|
    .branch (fun v => v.1.2.1.isSome)
      (.push (.inr k₀) (fun v => ie.invFun (v.1.2.1.getD false)) (.goto fun _ => .rev)) <|
    .goto fun _ => .sim main
  | .fail =>
    .push (.inr k₁) (fun _ => oe.invFun defOut) (.goto fun _ => .clear0)
  | .clear0 =>
    .pop (.inl 0) (fun v o => ((v.1.1, o, none, none), v.2)) <|
    .branch (fun v => v.1.2.1.isSome)
      (.goto fun _ => .clear0) <|
    .goto fun _ => .clear1
  | .clear1 =>
    .pop (.inl 1) (fun v o => ((v.1.1, o, none, none), v.2)) <|
    .branch (fun v => v.1.2.1.isSome)
      (.goto fun _ => .clear1) <|
    .load (fun v => ((false, none, none, none), v.2)) .halt
  | .sim l => liftStmt (m l)

/-- Generic parser+wrapper `FinTM2` around `tm`. -/
private def wrapTM (tm : FinTM2) (ie : tm.Γ tm.k₀ ≃ Bool)
    (oe : tm.Γ tm.k₁ ≃ Bool) (defOut dMode : Bool) : FinTM2 :=
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  { K := WrapK tm.K
    kDecidableEq := instDecidableEqSum
    k₀ := .inl 0
    k₁ := .inr tm.k₁
    Γ := WrapΓ tm.Γ
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := WrapLabel tm.Λ
    main := .parse
    σ := ParseState × tm.σ
    initialState := ((false, none, none, none), tm.initialState)
    m := wrapM tm.k₀ tm.k₁ tm.main tm.m ie oe defOut dMode }

private noncomputable def evalsOfExists {σ : Type*} {f : σ → Option σ} {a b : σ} {m : ℕ}
    (h : ∃ t, (flip bind f)^[t] (some a) = some b ∧ t ≤ m) :
    EvalsToInTime f a (some b) m :=
  ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, (Classical.choose_spec h).2⟩

private lemma step_one_eq {σ : Type*} (f : σ → Option σ) (a b : σ) (h : f a = some b) :
    (flip bind f)^[1] (some a) = some b := by
  change (some a).bind f = some b
  exact h

private lemma step_iter_add {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

private lemma iter_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma stepAux_pop_inl0 {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (f : (ParseState × σ) → Option (WrapΓ Γ (.inl 0)) → (ParseState × σ))
    (q : TM2.Stmt (WrapΓ Γ) Λ (ParseState × σ))
    (v : ParseState × σ) (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    TM2.stepAux (.pop (.inl 0) f q) v (mkStk s0 s1 stk) =
      TM2.stepAux q (f v s0.head?) (mkStk s0.tail s1 stk) := by
  dsimp only [TM2.stepAux, mkStk]
  refine congrArg (TM2.stepAux q (f v s0.head?)) ?_
  funext k; cases k with
  | inl i => fin_cases i <;> (simp [Function.update, mkStk]; rfl)
  | inr _ => simp [Function.update, mkStk]; rfl

private lemma stepAux_pop_inl1 {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (f : (ParseState × σ) → Option (WrapΓ Γ (.inl 1)) → (ParseState × σ))
    (q : TM2.Stmt (WrapΓ Γ) Λ (ParseState × σ))
    (v : ParseState × σ) (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    TM2.stepAux (.pop (.inl 1) f q) v (mkStk s0 s1 stk) =
      TM2.stepAux q (f v s1.head?) (mkStk s0 s1.tail stk) := by
  dsimp only [TM2.stepAux, mkStk]
  refine congrArg (TM2.stepAux q (f v s1.head?)) ?_
  funext k; cases k with
  | inl i => fin_cases i <;> (simp [Function.update, mkStk]; rfl)
  | inr _ => simp [Function.update, mkStk]; rfl

private lemma stepAux_push_inl1 {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (f : (ParseState × σ) → WrapΓ Γ (.inl 1))
    (q : TM2.Stmt (WrapΓ Γ) Λ (ParseState × σ))
    (v : ParseState × σ) (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    TM2.stepAux (.push (.inl 1) f q) v (mkStk s0 s1 stk) =
      TM2.stepAux q v (mkStk s0 (f v :: s1) stk) := by
  dsimp only [TM2.stepAux, mkStk]
  have h : Function.update (mkStk s0 s1 stk) (.inl 1) ((f v :: s1) : List (WrapΓ Γ (.inl 1))) =
      mkStk s0 (f v :: s1) stk := by
    funext k; cases k with
    | inl i => fin_cases i <;> (simp [Function.update, mkStk]; rfl)
    | inr _ => simp [Function.update, mkStk]; rfl
  rw [h]

private lemma stepAux_push_inr {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (k₀ : K) (f : (ParseState × σ) → WrapΓ Γ (.inr k₀))
    (q : TM2.Stmt (WrapΓ Γ) Λ (ParseState × σ))
    (v : ParseState × σ) (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    TM2.stepAux (.push (.inr k₀) f q) v (mkStk s0 s1 stk) =
      TM2.stepAux q v (mkStk s0 s1 (Function.update stk k₀ (f v :: stk k₀))) := by
  dsimp only [TM2.stepAux, mkStk]
  have h : Function.update (mkStk s0 s1 stk) (.inr k₀) (f v :: stk k₀ : List (WrapΓ Γ (.inr k₀))) =
      mkStk s0 s1 (Function.update stk k₀ (f v :: stk k₀)) := by
    funext k; cases k with
    | inl i => fin_cases i <;> (simp [Function.update, mkStk]; rfl)
    | inr k' =>
      by_cases hk : k' = k₀
      · subst hk; simp [Function.update, mkStk]; rfl
      · simp [Function.update, mkStk, hk]; rfl
  rw [h]

section PhaseLemmas
variable {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
variable (k₀ k₁ : K) (main : Λ) (m : Λ → TM2.Stmt Γ Λ σ)
variable (ie : Γ k₀ ≃ Bool) (oe : Γ k₁ ≃ Bool) (defOut dMode : Bool)

/-- Simulate `m` inside `wrapM` in lockstep, ending at `.clear0` when `m` halts. -/
private lemma wrapM_sim (p : ParseState) (s0 s1 : List Bool)
    (cfg cfg' : TM2.Cfg Γ Λ σ) (k : ℕ)
    (hk : (flip bind (TM2.step m))^[k] (some cfg) = some cfg') :
    (flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)))^[k]
      (some ⟨mapLbl cfg.l, (p, cfg.var), mkStk s0 s1 cfg.stk⟩) =
    some ⟨mapLbl cfg'.l, (p, cfg'.var), mkStk s0 s1 cfg'.stk⟩ := by
  induction k generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hk
    subst hk; rfl
  | succ k ih =>
    rcases cfg with ⟨l, v, S⟩
    rw [Function.iterate_succ_apply] at hk ⊢
    cases l with
    | none =>
      change (flip bind (TM2.step m))^[k] none = some cfg' at hk
      rw [iter_bind_none] at hk
      simp at hk
    | some l =>
      have hstep : flip bind (TM2.step m) (some ⟨some l, v, S⟩) =
          some (TM2.stepAux (m l) v S) := rfl
      have hstepW : flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode))
          (some ⟨some (WrapLabel.sim l), (p, v), mkStk s0 s1 S⟩) =
          some ⟨mapLbl (TM2.stepAux (m l) v S).l,
            (p, (TM2.stepAux (m l) v S).var),
            mkStk s0 s1 (TM2.stepAux (m l) v S).stk⟩ := by
        change some (TM2.stepAux (liftStmt (m l)) (p, v) (mkStk s0 s1 S)) = _
        rw [liftStmt_stepAux]
        dsimp only [mkStk]
        congr 2; funext k; cases k with | inl i => fin_cases i <;> rfl | inr _ => rfl
      rw [hstep] at hk
      rw [show mapLbl (some l) = some (WrapLabel.sim l) from rfl, hstepW]
      exact ih _ hk

/-- `clear1` phase: pops `s1` off `.inl 1`, resets `var.1`, and halts. -/
private lemma wrapM_clear1 (p : ParseState) (v : σ) (s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    (flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)))^[s1.length + 1]
      (some ⟨some WrapLabel.clear1, (p, v), mkStk [] s1 stk⟩) =
      some ⟨none, ((false, none, none, none), v), mkStk [] [] stk⟩ := by
  induction s1 generalizing p with
  | nil =>
    apply step_one_eq
    change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .clear1) (p, v) (mkStk [] [] stk)) = _
    dsimp only [wrapM]
    rw [stepAux_pop_inl1]
    rfl
  | cons b bs ih =>
    have hstep : TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)
        ⟨some WrapLabel.clear1, (p, v), mkStk [] (b :: bs) stk⟩ =
        some ⟨some WrapLabel.clear1, ((p.1, some b, none, none), v), mkStk [] bs stk⟩ := by
      change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .clear1) (p, v) (mkStk [] (b :: bs) stk)) = _
      dsimp only [wrapM]
      rw [stepAux_pop_inl1]
      rfl
    rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega]
    exact step_iter_add _ 1 (bs.length + 1) _ _ _ (step_one_eq _ _ _ hstep) (ih _)

/-- `clear0` phase: pops `s0` off `.inl 0`, then transitions to `clear1`. -/
private lemma wrapM_clear0 (p : ParseState) (v : σ) (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    ∃ p', (flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)))^[s0.length + 1]
      (some ⟨some WrapLabel.clear0, (p, v), mkStk s0 s1 stk⟩) =
      some ⟨some WrapLabel.clear1, (p', v), mkStk [] s1 stk⟩ := by
  induction s0 generalizing p with
  | nil =>
    refine ⟨(p.1, none, none, none), ?_⟩
    apply step_one_eq
    change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .clear0) (p, v) (mkStk [] s1 stk)) = _
    dsimp only [wrapM]
    rw [stepAux_pop_inl0]
    rfl
  | cons b bs ih =>
    have hstep : TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)
        ⟨some WrapLabel.clear0, (p, v), mkStk (b :: bs) s1 stk⟩ =
        some ⟨some WrapLabel.clear0, ((p.1, some b, none, none), v), mkStk bs s1 stk⟩ := by
      change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .clear0) (p, v) (mkStk (b :: bs) s1 stk)) = _
      dsimp only [wrapM]
      rw [stepAux_pop_inl0]
      rfl
    obtain ⟨p', hp'⟩ := ih (p.1, some b, none, none)
    refine ⟨p', ?_⟩
    rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega]
    exact step_iter_add _ 1 (bs.length + 1) _ _ _ (step_one_eq _ _ _ hstep) hp'

/-- `rev` phase: pops `s1` off `.inl 1` and pushes (reversed) onto `.inr k₀`. -/
private lemma wrapM_rev (p : ParseState) (v : σ)
    (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    ∃ p', (flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)))^[s1.length + 1]
      (some ⟨some WrapLabel.rev, (p, v), mkStk s0 s1 stk⟩) =
      some ⟨some (WrapLabel.sim main), (p', v),
        mkStk s0 [] (Function.update stk k₀ (s1.reverse.map ie.invFun ++ stk k₀))⟩ := by
  induction s1 generalizing p stk with
  | nil =>
    refine ⟨(p.1, none, none, none), ?_⟩
    apply step_one_eq
    change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .rev) (p, v) (mkStk s0 [] stk)) = _
    dsimp only [wrapM]
    rw [stepAux_pop_inl1]
    simp only [List.reverse_nil, List.map_nil, List.nil_append, Function.update_eq_self]
    rfl
  | cons b bs ih =>
    have hstep : TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)
        ⟨some WrapLabel.rev, (p, v), mkStk s0 (b :: bs) stk⟩ =
        some ⟨some WrapLabel.rev, ((p.1, some b, none, none), v),
          mkStk s0 bs (Function.update stk k₀ (ie.invFun b :: stk k₀))⟩ := by
      change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .rev) (p, v) (mkStk s0 (b :: bs) stk)) = _
      dsimp only [wrapM]
      rw [stepAux_pop_inl1, TM2.stepAux.eq_5]
      dsimp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
        Option.getD_some]
      erw [stepAux_push_inr]
      rfl
    obtain ⟨p', hp'⟩ := ih (p.1, some b, none, none)
      (Function.update stk k₀ (ie.invFun b :: stk k₀))
    refine ⟨p', ?_⟩
    rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega]
    refine step_iter_add _ 1 (bs.length + 1) _ _ _ (step_one_eq _ _ _ hstep) ?_
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using hp'

/-- `copy` phase: pops `s0` off `.inl 0` and pushes (reversed) onto `.inl 1`. -/
private lemma wrapM_copy (p : ParseState) (v : σ)
    (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    ∃ p', (flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)))^[s0.length + 1]
      (some ⟨some WrapLabel.copy, (p, v), mkStk s0 s1 stk⟩) =
      some ⟨some WrapLabel.rev, (p', v), mkStk [] (s0.reverse ++ s1) stk⟩ := by
  induction s0 generalizing p s1 with
  | nil =>
    refine ⟨(p.1, none, none, none), ?_⟩
    apply step_one_eq
    change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .copy) (p, v) (mkStk [] s1 stk)) = _
    dsimp only [wrapM]
    rw [stepAux_pop_inl0]
    rfl
  | cons b bs ih =>
    have hstep : TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)
        ⟨some WrapLabel.copy, (p, v), mkStk (b :: bs) s1 stk⟩ =
        some ⟨some WrapLabel.copy, ((p.1, some b, none, none), v),
          mkStk bs (b :: s1) stk⟩ := by
      change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .copy) (p, v) (mkStk (b :: bs) s1 stk)) = _
      dsimp only [wrapM]
      rw [stepAux_pop_inl0, TM2.stepAux.eq_5]
      dsimp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
        Option.getD_some]
      erw [stepAux_push_inl1]
      rfl
    obtain ⟨p', hp'⟩ := ih (p.1, some b, none, none) (b :: s1)
    refine ⟨p', ?_⟩
    rw [show (b :: bs).length + 1 = 1 + (bs.length + 1) by simp; omega]
    refine step_iter_add _ 1 (bs.length + 1) _ _ _ (step_one_eq _ _ _ hstep) ?_
    simpa [List.reverse_cons] using hp'

/-- `fail` phase: pushes `defOut` onto `.inr k₁` and transitions to `.clear0`. -/
private lemma wrapM_fail (p : ParseState) (v : σ)
    (s0 s1 : List Bool) (stk : ∀ k, List (Γ k)) :
    (flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)))^[1]
      (some ⟨some WrapLabel.fail, (p, v), mkStk s0 s1 stk⟩) =
      some ⟨some WrapLabel.clear0, (p, v),
        mkStk s0 s1 (Function.update stk k₁ (oe.invFun defOut :: stk k₁))⟩ := by
  apply step_one_eq
  change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .fail) (p, v) (mkStk s0 s1 stk)) = _
  dsimp only [wrapM]
  erw [stepAux_push_inr]
  rfl

/-- `parse` phase: consumes `bitEncode u` from `.inl 0`. -/
private lemma wrapM_parse :
    ∀ (u : List Bool) (p : ParseState) (v : σ) (s1 : List Bool) (stk : ∀ k, List (Γ k)),
    match undelimit u with
    | none =>
      ∃ (t : ℕ) (p' : ParseState) (s0' s1' : List Bool), t ≤ u.length + 1 ∧
        s0'.length ≤ (bitEncode u).length ∧
        s1'.length ≤ (if dMode then 2 else 1) * (bitEncode u).length + s1.length ∧
        (flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)))^[t]
          (some ⟨some WrapLabel.parse, (p, v), mkStk (bitEncode u) s1 stk⟩) =
          some ⟨some WrapLabel.fail, (p', v), mkStk s0' s1' stk⟩
    | some (x, y) =>
      ∃ (p' : ParseState),
        (flip bind (TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)))^[x.length + 1]
          (some ⟨some WrapLabel.parse, (p, v), mkStk (bitEncode u) s1 stk⟩) =
          if dMode then
            some ⟨some WrapLabel.copy, (p', v),
              mkStk (bitEncode y) (false :: (x.flatMap (emitBit true)).reverse ++ s1) stk⟩
          else
            some ⟨some WrapLabel.rev, (p', v),
              mkStk (bitEncode y) ((x.flatMap (emitBit false)).reverse ++ s1) stk⟩
  | [], p, v, s1, stk => by
    simp only [undelimit]
    refine ⟨1, (p.1, none, none, none), [], s1, by simp, by simp, by simp, ?_⟩
    apply step_one_eq
    change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .parse) (p, v) (mkStk [] s1 stk)) = _
    dsimp only [wrapM, read3]
    rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0]
    rfl
  | false :: y, p, v, s1, stk => by
    simp only [undelimit, List.length_nil, Nat.zero_add, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    refine ⟨(p.1, some true, some false, some false), ?_⟩
    cases dMode
    · apply step_one_eq
      change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut false .parse) (p, v)
        (mkStk (true :: false :: false :: bitEncode y) s1 stk)) = _
      dsimp only [wrapM, read3]
      rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0]
      rfl
    · apply step_one_eq
      change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut true .parse) (p, v)
        (mkStk (true :: false :: false :: bitEncode y) s1 stk)) = _
      dsimp only [wrapM, read3]
      rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0, TM2.stepAux.eq_5]
      dsimp only [isEncBit, decide_true, cond_true, ↓reduceIte, List.head?_cons, List.tail_cons]
      erw [stepAux_push_inl1]
      rfl
  | true :: [], p, v, s1, stk => by
    simp only [undelimit]
    refine ⟨1, (p.1, none, none, none), [], s1, by simp, by simp, by simp, ?_⟩
    apply step_one_eq
    change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .parse) (p, v)
      (mkStk [true, true, false] s1 stk)) = _
    dsimp only [wrapM, read3]
    rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0, TM2.stepAux.eq_5]
    dsimp only [isEncBit, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
      reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
      cond_false, cond_true]
    rw [TM2.stepAux.eq_5]
    dsimp only [isEncBit, decide_true, cond_true]
    rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0]
    rfl
  | true :: b :: u2, p, v, s1, stk => by
    have hstep : TM2.step (wrapM k₀ k₁ main m ie oe defOut dMode)
        ⟨some WrapLabel.parse, (p, v), mkStk (bitEncode (true :: b :: u2)) s1 stk⟩ =
        some ⟨some WrapLabel.parse, ((p.1, some true, some b, some false), v),
          mkStk (bitEncode u2) ((emitBit dMode b).reverse ++ s1) stk⟩ := by
      change some (TM2.stepAux (wrapM k₀ k₁ main m ie oe defOut dMode .parse) (p, v)
        (mkStk (true :: true :: false :: true :: b :: false :: bitEncode u2) s1 stk)) = _
      dsimp only [wrapM, read3]
      rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0]
      cases dMode <;> cases b
      · rw [TM2.stepAux.eq_5]
        simp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [TM2.stepAux.eq_5]
        simp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0, TM2.stepAux.eq_5]
        simp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [TM2.stepAux.eq_5]
        simp only [isEncBit, emitBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [pushBools_stepAux]; rfl
      · rw [TM2.stepAux.eq_5]
        dsimp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, ↓reduceIte]
        rw [TM2.stepAux.eq_5]
        dsimp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, ↓reduceIte]
        rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0, TM2.stepAux.eq_5]
        dsimp only [isEncBit, emitBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, ↓reduceIte]
        rw [pushBools_stepAux]; rfl
      · rw [TM2.stepAux.eq_5]
        simp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [TM2.stepAux.eq_5]
        simp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0, TM2.stepAux.eq_5]
        simp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [TM2.stepAux.eq_5]
        simp only [isEncBit, emitBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [pushBools_stepAux]; rfl
      · rw [TM2.stepAux.eq_5]
        dsimp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, ↓reduceIte]
        rw [TM2.stepAux.eq_5]
        dsimp only [isEncBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, ↓reduceIte]
        rw [stepAux_pop_inl0, stepAux_pop_inl0, stepAux_pop_inl0, TM2.stepAux.eq_5]
        dsimp only [isEncBit, emitBit, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, false_and, and_false, true_and, and_true, decide_false, decide_true,
          cond_false, cond_true, Bool.false_eq_true, ↓reduceIte]
        rw [pushBools_stepAux]; rfl
    have hih := wrapM_parse u2 (p.1, some true, some b, some false) v
      ((emitBit dMode b).reverse ++ s1) stk
    simp only [undelimit]
    cases hu2 : undelimit u2 with
    | none =>
      simp only [hu2, Option.map_none] at hih ⊢
      obtain ⟨t, p', s0', s1', ht, hs0, hs1, hiter⟩ := hih
      refine ⟨1 + t, p', s0', s1', by simp; omega, ?_, ?_, ?_⟩
      · simp only [bitEncode_list_bool_length, List.length_cons] at hs0 ⊢; omega
      · cases dMode <;> cases b <;>
          (simp only [emitBit, bitEncode_list_bool_length, List.length_append, List.length_reverse,
             List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true] at hs1 ⊢; omega)
      · exact step_iter_add _ 1 t _ _ _ (step_one_eq _ _ _ hstep) hiter
    | some xy =>
      simp only [hu2, Option.map_some] at hih ⊢
      obtain ⟨p', hiter⟩ := hih
      refine ⟨p', ?_⟩
      rw [show (b :: xy.1).length + 1 = 1 + (xy.1.length + 1) by simp; omega]
      cases dMode <;>
      · simp only [↓reduceIte, Bool.false_eq_true] at hiter ⊢
        refine step_iter_add _ 1 (xy.1.length + 1) _ _ _ (step_one_eq _ _ _ hstep) ?_
        simpa only [List.flatMap_cons, List.reverse_append, List.append_assoc, List.cons_append] using hiter

end PhaseLemmas

private lemma flatMap_emitBit_false (x : List Bool) :
    x.flatMap (emitBit false) = bitEncode x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [emitBit, bitEncode_list_bool_cons, ih]

private lemma flatMap_emitBit_true (x : List Bool) :
    x.flatMap (emitBit true) ++ [false] = delimit (bitEncode x) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp [emitBit, bitEncode_list_bool_cons, delimit, ← ih]

private lemma initList_wrapTM (tm : FinTM2) (ie : tm.Γ tm.k₀ ≃ Bool) (oe : tm.Γ tm.k₁ ≃ Bool)
    (defOut dMode : Bool) (u : List Bool) :
    initList (wrapTM tm ie oe defOut dMode) (bitEncode u) =
      ⟨some WrapLabel.parse, ((false, none, none, none), tm.initialState),
        mkStk (bitEncode u) [] (fun _ => [])⟩ := by
  simp only [initList, wrapTM]
  congr 1; funext k
  cases k with
  | inl i => fin_cases i <;> rfl
  | inr _ => rfl

private lemma haltList_wrapTM (tm : FinTM2) (ie : tm.Γ tm.k₀ ≃ Bool) (oe : tm.Γ tm.k₁ ≃ Bool)
    (defOut dMode : Bool) (out : List (tm.Γ tm.k₁)) :
    haltList (wrapTM tm ie oe defOut dMode) out =
      ⟨none, ((false, none, none, none), tm.initialState),
        mkStk [] [] (Function.update (fun _ => []) tm.k₁ out)⟩ := by
  simp only [haltList, wrapTM]
  congr 1; funext k
  cases k with
  | inl i => fin_cases i <;> rfl
  | inr k' =>
    by_cases hk : k' = tm.k₁
    · subst hk; simp [Function.update, mkStk]; rfl
    · simp [Function.update, mkStk, hk]; rfl

end Helper_R13_H1_R1_H3_R1_H3_R1_H3_R1_H2

open Helper_R13_H1_R1_H3_R1_H3_R1_H3_R1_H2 in
/-- Proof of `H2`: unpacking `undelimit u` and running a polytime pair predicate `S` preserves `IsPolyTime`. -/
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro S hS
  rcases hS with ⟨c⟩
  let tm := wrapTM c.tm c.inputAlphabet c.outputAlphabet true true
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := c.outputAlphabet
    time := c.time.comp (2 * Polynomial.X + 1) + 5 * Polynomial.X + 6
    outputsFun := fun u => by
      change EvalsToInTime (TM2.step (wrapM c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true))
        (initList (wrapTM c.tm c.inputAlphabet c.outputAlphabet true true)
          (List.map (Equiv.refl Bool).invFun (bitEncode u)))
        (some (haltList (wrapTM c.tm c.inputAlphabet c.outputAlphabet true true)
          (List.map c.outputAlphabet.invFun
            (bitEncode (match undelimit u with | none => true | some (z, y) => S (z, y))))))
        ((c.time.comp (2 * Polynomial.X + 1) + 5 * Polynomial.X + 6).eval (bitEncode u).length)
      erw [show List.map (Equiv.refl Bool).invFun (bitEncode u) = bitEncode u from by simp,
           initList_wrapTM, haltList_wrapTM]
      refine evalsOfExists ?_
      have hparse := wrapM_parse c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
        c.inputAlphabet c.outputAlphabet true true u
        (false, none, none, none) c.tm.initialState [] (fun _ => [])
      cases hu : undelimit u with
      | none =>
        simp only [hu] at hparse
        obtain ⟨t, p', s0', s1', ht, hs0, hs1, hiter⟩ := hparse
        have hfail := wrapM_fail c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true
          p' c.tm.initialState s0' s1' (fun _ => [])
        obtain ⟨p2, hc0⟩ := wrapM_clear0 c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true
          p' c.tm.initialState s0' s1'
          (Function.update (fun _ => []) c.tm.k₁ [c.outputAlphabet.invFun true])
        have hc1 := wrapM_clear1 c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true
          p2 c.tm.initialState s1'
          (Function.update (fun _ => []) c.tm.k₁ [c.outputAlphabet.invFun true])
        have h12 := step_iter_add _ t 1 _ _ _ hiter hfail
        have h123 := step_iter_add _ _ _ _ _ _ h12 hc0
        have hall := step_iter_add _ _ _ _ _ _ h123 hc1
        refine ⟨_, hall, ?_⟩
        rw [bitEncode_list_bool_length] at hs0 hs1 ⊢
        simp only [↓reduceIte, List.length_nil, Nat.add_zero] at hs1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_one]
        omega
      | some zy =>
        rcases zy with ⟨z, y⟩
        simp only [hu, ↓reduceIte, List.append_nil] at hparse
        obtain ⟨p1, hp1⟩ := hparse
        obtain ⟨p2, hp2⟩ := wrapM_copy c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true
          p1 c.tm.initialState (bitEncode y) (false :: (z.flatMap (emitBit true)).reverse) (fun _ => [])
        obtain ⟨p3, hp3⟩ := wrapM_rev c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true
          p2 c.tm.initialState [] ((bitEncode y).reverse ++ false :: (z.flatMap (emitBit true)).reverse) (fun _ => [])
        have hrev_eq : ((bitEncode y).reverse ++ false :: (z.flatMap (emitBit true)).reverse).reverse =
            bitEncode (z, y) := by
          simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
            List.append_assoc, List.singleton_append]
          rw [show z.flatMap (emitBit true) ++ false :: bitEncode y =
                (z.flatMap (emitBit true) ++ [false]) ++ bitEncode y by simp,
              flatMap_emitBit_true]
          rfl
        have h12 := step_iter_add _ _ _ _ _ _ hp1 hp2
        have h123 := step_iter_add _ _ _ _ _ _ h12 hp3
        have hstk_eq :
            mkStk [] []
              (Function.update (fun _ => []) c.tm.k₀
                (((bitEncode y).reverse ++ false :: (z.flatMap (emitBit true)).reverse).reverse.map
                  c.inputAlphabet.invFun ++ [])) =
            mkStk [] []
              (initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (z, y)))).stk := by
          rw [hrev_eq]
          funext k
          cases k with
          | inl i => fin_cases i <;> rfl
          | inr k' =>
            by_cases hk : k' = c.tm.k₀
            · subst hk; simp [mkStk, initList, Function.update]; rfl
            · simp [mkStk, initList, Function.update, hk]; rfl
        rw [hstk_eq] at h123
        have ⟨⟨s, hs⟩, hs_le⟩ := c.outputsFun (z, y)
        have hsim := wrapM_sim c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true
          p3 [] []
          (initList c.tm (List.map c.inputAlphabet.invFun (bitEncode (z, y))))
          (haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (S (z, y))))) s hs
        obtain ⟨p4, hc0⟩ := wrapM_clear0 c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true
          p3 c.tm.initialState [] []
          (Function.update (fun _ => []) c.tm.k₁ (List.map c.outputAlphabet.invFun (bitEncode (S (z, y)))))
        have hc1 := wrapM_clear1 c.tm.k₀ c.tm.k₁ c.tm.main c.tm.m
          c.inputAlphabet c.outputAlphabet true true
          p4 c.tm.initialState []
          (Function.update (fun _ => []) c.tm.k₁ (List.map c.outputAlphabet.invFun (bitEncode (S (z, y)))))
        have hhalt_stk :
            (haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (S (z, y))))).stk =
            Function.update (fun _ => []) c.tm.k₁ (List.map c.outputAlphabet.invFun (bitEncode (S (z, y)))) := by
          funext k; by_cases hk : k = c.tm.k₁
          · subst hk; simp [haltList, Function.update]
          · simp [haltList, Function.update, hk]
        rw [hhalt_stk] at hsim
        have h1234 := step_iter_add _ _ s _ _ _ h123 (by simpa [mapLbl, initList, haltList] using hsim)
        have h12345 := step_iter_add _ _ _ _ _ _ h1234 hc0
        have hall := step_iter_add _ _ _ _ _ _ h12345 hc1
        refine ⟨_, hall, ?_⟩
        have hpair_le := bitEncode_pair_length_le hu
        have hmono := eval_mono_nat c.time hpair_le
        have hlen_u := undelimit_length_le u z y hu
        have hrevlen : ((bitEncode y).reverse ++ false :: (z.flatMap (emitBit true)).reverse).length =
            (bitEncode (z, y)).length := by
          rw [← hrev_eq, List.length_reverse]
        have hylen : (bitEncode y).length = 3 * y.length := bitEncode_list_bool_length y
        have hpair_eq : (bitEncode (z, y)).length = 6 * z.length + 1 + 3 * y.length := by
          change (delimit (bitEncode z) ++ bitEncode y).length = _
          rw [List.length_append, length_delimit, bitEncode_list_bool_length, bitEncode_list_bool_length]
          omega
        have hs_le' : s ≤ c.time.eval (bitEncode (z, y)).length := by
          exact hs_le
        have hbu : (bitEncode u).length = 3 * u.length := bitEncode_list_bool_length u
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_one, List.length_nil]
        rw [bitEncode_list_bool_length] at hpair_le hmono
        rw [hbu]
        omega }⟩

