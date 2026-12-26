import Mathlib

/-!
Self-contained kernel-verified proof of Regime `R0` (`y₀ ≤ x₁`, i.e., `s⁻¹ ≤ u`,
equivalently `0 ≤ x₀ + x₁`) for the `Erdos827` `4 + 1` mixed-branch case (`R4.H1.R1.H1`).

Certificate: 135 Farkas + 26 cycle = 161/161 survivors.
Using `x_d - x_c < x_b - x_a` for all witnesses, `5*(x_b - x_a) < 7*(x_d - x_c)` for `m ≥ 1`,
and `3*(x_b - x_a) < 5*(x_d - x_c)` for `m = 0`.
-/

namespace Erdos827FourPlusOneR0

abbrev W := Nat × Nat × Nat × Nat × Nat
abbrev T := Nat × Nat × Nat

def normT (i j k : Nat) : T :=
  let (a, b) := if i ≤ j then (i, j) else (j, i)
  let (b, c) := if b ≤ k then (b, k) else (k, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

def validT (t : T) : Bool :=
  let (i, j, k) := t
  decide (i ≤ j ∧ j ≤ k ∧ k ≤ 5 ∧ ¬ (i = 0 ∧ j = 0))

def dominates (w z : W) : Bool :=
  let (a, b, c, d, m) := w
  let (p, q, r, s, n) := z
  decide (p ≤ a ∧ b ≤ q ∧ c ≤ r ∧ s ≤ d ∧ m ≤ n)

def okPair (u v : W) : Bool := !(dominates u v || dominates v u)

def opts (om : Nat) : List W :=
  let sub := (List.range 6).filter (· ≠ om)
  match sub with
  | [x0, x1, x2, x3, x4] =>
    [(x1, x2, x3, x4, x0), (x0, x2, x3, x4, x1), (x0, x1, x3, x4, x2),
     (x0, x1, x2, x4, x3), (x0, x1, x2, x3, x4)]
  | _ => []

def isEqEdge (ws : List W) (t1 t2 : T) : Bool :=
  ws.any fun (a, b, c, d, m) =>
    let u := normT a d m
    let v := normT b c m
    (u == t1 && v == t2) || (u == t2 && v == t1)

def isStrictEdge (ws : List W) (t1 t2 : T) : Bool :=
  validT t1 && validT t2 && (
    let (i, j, k) := t1
    (normT (i+1) j k == t2 || normT i (j+1) k == t2 || normT i j (k+1) == t2) ||
    ws.any fun (a, b, c, d, m) =>
      (List.range 6).any fun r =>
        let u := normT a d r
        let v := normT b c r
        (r < m && v == t1 && u == t2) || (m < r && u == t1 && v == t2))

def checkPath (ws : List W) (start : T) : List (T × Bool) → Bool
  | [] => false
  | [(t, st)] => (if st then isStrictEdge ws start t else isEqEdge ws start t)
  | (t, st) :: rest =>
    (if st then isStrictEdge ws start t else isEqEdge ws start t) && checkPath ws t rest

def hasStrict : List (T × Bool) → Bool
  | [] => false
  | (_, st) :: rest => st || hasStrict rest

def checkCycle (ws : List W) (start : T) (edges : List (T × Bool)) : Bool :=
  hasStrict edges &&
  match edges.getLast? with
  | some (last, _) => last == start && checkPath ws start edges
  | none => false

/-- For `R0`: `x_d - x_c < x_b - x_a` (`which = false`), and
`5*(x_b-x_a) < 7*(x_d-x_c)` if `m ≥ 1` or `3*(x_b-x_a) < 5*(x_d-x_c)` if `m = 0` (`which = true`). -/
def gapCoeff (w : W) (which : Bool) (r : Nat) : Int :=
  let (a, b, c, d, m) := w
  let inAB := decide (a ≤ r ∧ r < b)
  let inCD := decide (c ≤ r ∧ r < d)
  if !which then (if inAB then 1 else 0) - (if inCD then 1 else 0)
  else if m ≥ 1 then (if inCD then 7 else 0) - (if inAB then 5 else 0)
  else (if inCD then 5 else 0) - (if inAB then 3 else 0)

def checkFarkas (ws : List W) (weights : List Nat) : Bool :=
  let pairs := ws.flatMap fun w => [(w, false), (w, true)]
  pairs.length == weights.length &&
  weights.any (· > 0) &&
  (List.range 5).all fun r =>
    ((pairs.zip weights).foldl (fun acc ((w, wh), wt) => acc + (wt : Int) * gapCoeff w wh r) 0) ≤ 0

inductive Cert where
  | farkas (weights : List Nat)
  | cycle (start : T) (edges : List (T × Bool))

def checkCert (ws : List W) : Cert → Bool
  | .farkas weights => checkFarkas ws weights
  | .cycle start edges => checkCycle ws start edges

def survivorsFrom (idx : Nat) : Nat → List W → List (List W)
  | 0, chosen => [chosen.reverse]
  | rem + 1, chosen =>
    ((opts idx).filter (fun w => chosen.all (fun u => okPair u w))).flatMap
      (fun w => survivorsFrom (idx + 1) rem (w :: chosen))

def survivors : List (List W) := survivorsFrom 0 6 []

def allCerts : List Cert := [
  .cycle (1, 2, 4) [((0, 3, 4), true), ((0, 1, 5), false), ((1, 2, 4), false)],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [21, 0, 35, 0, 0, 7, 0, 3, 0, 0, 0, 5],
  .cycle (0, 3, 4) [((0, 2, 5), true), ((1, 2, 4), false), ((0, 3, 4), true)],
  .farkas [0, 0, 35, 0, 0, 7, 0, 0, 0, 3, 0, 5],
  .cycle (0, 3, 4) [((0, 2, 5), true), ((1, 2, 4), false), ((0, 3, 4), true)],
  .cycle (0, 4, 5) [((1, 4, 4), true), ((2, 3, 4), true), ((0, 4, 5), false)],
  .farkas [0, 0, 147, 0, 0, 11, 0, 14, 0, 0, 0, 21],
  .cycle (0, 4, 5) [((1, 3, 5), true), ((2, 3, 4), true), ((0, 4, 5), false)],
  .cycle (0, 4, 5) [((1, 4, 4), true), ((2, 3, 4), true), ((0, 4, 5), false)],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 35, 0, 49, 5, 0, 7, 0, 0, 0, 5],
  .cycle (1, 3, 5) [((2, 3, 4), true), ((0, 4, 5), false), ((1, 3, 5), false)],
  .farkas [0, 35, 0, 0, 343, 0, 245, 0, 0, 25, 0, 49],
  .farkas [49, 0, 0, 0, 0, 5, 0, 7, 49, 0, 35, 0],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .cycle (0, 3, 4) [((0, 2, 5), true), ((1, 2, 4), false), ((0, 3, 4), true)],
  .farkas [0, 0, 35, 0, 49, 5, 0, 5, 0, 0, 0, 7],
  .farkas [0, 0, 0, 0, 0, 7, 49, 0, 0, 5, 0, 0],
  .farkas [0, 0, 7, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 7, 49, 0, 0, 5, 0, 0],
  .cycle (0, 3, 4) [((0, 1, 5), true), ((1, 2, 4), false), ((0, 3, 4), true)],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 35, 0, 49, 5, 0, 7, 0, 0, 0, 5],
  .farkas [0, 0, 147, 0, 0, 11, 0, 21, 0, 0, 0, 14],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 7, 0, 0, 0, 5, 49, 0, 0, 5, 35, 0],
  .farkas [0, 7, 49, 0, 0, 0, 0, 0, 0, 5, 0, 7],
  .farkas [35, 0, 0, 0, 49, 5, 0, 7, 0, 0, 0, 0],
  .farkas [35, 0, 0, 0, 49, 5, 0, 7, 0, 0, 0, 0],
  .farkas [35, 0, 0, 0, 49, 5, 0, 7, 0, 0, 0, 0],
  .farkas [0, 0, 7, 0, 0, 1, 7, 0, 0, 1, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .farkas [35, 0, 49, 0, 0, 5, 49, 0, 0, 7, 0, 0],
  .farkas [0, 0, 7, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .farkas [35, 0, 49, 0, 0, 5, 49, 0, 0, 7, 0, 0],
  .farkas [161, 5, 0, 0, 35, 0, 0, 23, 0, 0, 0, 7],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 49, 0, 0, 5, 0, 7, 0, 0],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [7, 0, 7, 0, 7, 0, 0, 1, 0, 2, 7, 0],
  .farkas [35, 0, 0, 0, 49, 0, 0, 5, 0, 7, 0, 0],
  .farkas [21, 0, 0, 0, 35, 0, 0, 8, 0, 0, 0, 7],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [5, 0, 0, 0, 9, 0, 0, 0, 0, 2, 5, 0],
  .cycle (0, 2, 4) [((0, 1, 5), true), ((1, 2, 3), false), ((0, 2, 4), false)],
  .farkas [35, 0, 0, 7, 49, 0, 0, 0, 0, 7, 0, 3],
  .farkas [21, 0, 0, 0, 10, 0, 0, 3, 0, 0, 0, 2],
  .farkas [35, 0, 0, 0, 14, 0, 0, 5, 0, 0, 0, 2],
  .cycle (0, 2, 4) [((0, 1, 5), true), ((1, 2, 3), false), ((0, 2, 4), true)],
  .cycle (0, 2, 4) [((0, 1, 5), true), ((1, 2, 3), false), ((0, 2, 4), true)],
  .cycle (1, 2, 4) [((0, 3, 4), true), ((0, 2, 5), false), ((1, 2, 4), false)],
  .farkas [35, 0, 0, 0, 49, 0, 0, 5, 0, 0, 0, 7],
  .farkas [11, 0, 10, 0, 0, 0, 0, 3, 0, 0, 0, 2],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .cycle (0, 4, 5) [((1, 3, 5), true), ((2, 3, 4), false), ((0, 4, 5), false)],
  .farkas [21, 0, 0, 0, 0, 7, 14, 0, 0, 3, 0, 0],
  .farkas [0, 0, 35, 0, 0, 7, 0, 0, 0, 3, 0, 5],
  .farkas [21, 0, 0, 0, 0, 7, 14, 0, 0, 3, 0, 0],
  .farkas [0, 0, 0, 0, 0, 7, 49, 0, 0, 5, 0, 0],
  .farkas [0, 0, 7, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 7, 49, 0, 0, 5, 0, 0],
  .farkas [35, 0, 0, 0, 49, 5, 0, 7, 0, 0, 0, 0],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 49, 5, 0, 7, 0, 0, 0, 0],
  .farkas [21, 0, 0, 0, 10, 0, 0, 3, 0, 0, 0, 2],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .cycle (0, 3, 5) [((1, 3, 4), true), ((2, 3, 3), true), ((0, 3, 5), true)],
  .farkas [35, 0, 0, 0, 49, 0, 0, 5, 0, 0, 0, 7],
  .farkas [5, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [21, 0, 0, 0, 10, 0, 0, 2, 0, 3, 0, 0],
  .farkas [5, 0, 5, 1, 2, 0, 0, 0, 0, 1, 2, 0],
  .farkas [21, 0, 0, 0, 10, 0, 0, 2, 0, 3, 0, 0],
  .farkas [5, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 5],
  .farkas [21, 0, 0, 0, 14, 0, 0, 7, 0, 0, 0, 3],
  .farkas [35, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 7],
  .farkas [7, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 49, 5, 0, 7, 0, 0, 0, 5],
  .farkas [0, 0, 7, 0, 0, 1, 7, 0, 0, 1, 0, 0],
  .farkas [0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .farkas [5, 0, 5, 1, 2, 0, 2, 0, 0, 1, 0, 0],
  .farkas [0, 0, 7, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .farkas [5, 0, 5, 1, 2, 0, 2, 0, 0, 1, 0, 0],
  .farkas [5, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [14, 0, 21, 7, 21, 0, 0, 0, 0, 3, 0, 2],
  .farkas [35, 0, 35, 0, 0, 0, 35, 7, 0, 10, 35, 0],
  .farkas [35, 0, 0, 0, 49, 5, 0, 0, 0, 7, 0, 0],
  .farkas [5, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 5],
  .farkas [0, 0, 0, 7, 35, 0, 0, 0, 0, 3, 0, 5],
  .farkas [35, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 7],
  .farkas [7, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [105, 0, 105, 35, 70, 0, 0, 0, 0, 15, 0, 14],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [5, 0, 5, 1, 0, 0, 2, 0, 0, 1, 2, 0],
  .farkas [35, 0, 0, 0, 49, 5, 0, 0, 0, 7, 0, 0],
  .farkas [21, 0, 0, 0, 35, 3, 0, 5, 0, 0, 0, 7],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [105, 0, 105, 35, 70, 0, 0, 0, 0, 15, 0, 14],
  .farkas [14, 0, 21, 7, 21, 0, 0, 0, 0, 3, 0, 2],
  .farkas [35, 0, 0, 0, 49, 5, 0, 0, 0, 7, 0, 0],
  .farkas [5, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [21, 0, 10, 0, 0, 0, 0, 2, 0, 3, 10, 0],
  .farkas [5, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 5],
  .farkas [35, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 7],
  .farkas [7, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [21, 0, 0, 0, 10, 0, 0, 0, 0, 3, 0, 2],
  .farkas [5, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0],
  .farkas [21, 0, 0, 0, 14, 0, 0, 3, 0, 0, 0, 7],
  .farkas [35, 3, 21, 7, 21, 0, 0, 0, 0, 0, 0, 5],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), true)],
  .farkas [0, 0, 49, 0, 0, 5, 35, 0, 0, 7, 49, 0],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), true)],
  .farkas [21, 0, 0, 0, 10, 0, 0, 2, 0, 0, 0, 3],
  .cycle (1, 2, 5) [((1, 3, 4), true), ((0, 3, 5), false), ((1, 2, 5), false)],
  .farkas [35, 0, 0, 0, 14, 0, 0, 2, 0, 0, 0, 5],
  .farkas [35, 0, 0, 0, 49, 0, 0, 7, 0, 0, 0, 5],
  .farkas [0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .farkas [0, 0, 7, 0, 0, 1, 7, 0, 0, 0, 0, 1],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), true)],
  .farkas [35, 0, 0, 0, 49, 0, 0, 0, 0, 7, 0, 5],
  .farkas [5, 0, 0, 0, 9, 0, 5, 0, 0, 2, 0, 0],
  .farkas [5, 0, 0, 0, 9, 0, 5, 0, 0, 2, 0, 0],
  .farkas [0, 0, 0, 7, 35, 0, 0, 0, 0, 3, 0, 5],
  .farkas [0, 0, 0, 7, 35, 0, 0, 0, 0, 3, 0, 5],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), false)],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), false)],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 7, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 49, 0, 0, 0, 0, 7, 0, 5],
  .cycle (1, 2, 5) [((1, 3, 4), true), ((0, 4, 5), false), ((1, 2, 5), false)],
  .cycle (1, 2, 3) [((0, 2, 4), true), ((0, 1, 5), false), ((1, 2, 3), false)],
  .farkas [35, 0, 0, 0, 49, 5, 0, 0, 0, 0, 0, 7],
  .farkas [35, 0, 0, 0, 49, 5, 0, 0, 0, 0, 0, 7],
  .cycle (0, 2, 5) [((2, 2, 3), true), ((1, 2, 4), true), ((0, 2, 5), false)],
  .farkas [35, 0, 0, 0, 49, 5, 0, 0, 0, 0, 0, 7],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [21, 7, 49, 0, 0, 0, 0, 7, 0, 0, 0, 3],
  .farkas [0, 0, 35, 0, 0, 7, 0, 0, 0, 3, 0, 5],
  .cycle (0, 1, 5) [((0, 2, 5), true), ((1, 2, 4), false), ((0, 3, 4), true), ((0, 1, 5), false)],
  .farkas [0, 0, 7, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  .farkas [0, 0, 0, 0, 0, 7, 49, 0, 0, 5, 0, 0],
  .farkas [21, 0, 0, 0, 10, 0, 0, 2, 0, 0, 0, 3],
  .cycle (0, 4, 5) [((1, 3, 5), true), ((2, 3, 4), true), ((0, 4, 5), false)],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 49, 0, 0, 7, 0, 0, 0, 5],
  .farkas [35, 0, 0, 0, 49, 5, 0, 0, 0, 0, 0, 7],
  .farkas [0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  .farkas [35, 0, 0, 0, 49, 5, 0, 0, 0, 0, 0, 7]
]

def checkAll : List (List W) → List Cert → Bool
  | [], [] => true
  | w :: ws, c :: cs => checkCert w c && checkAll ws cs
  | _, _ => false

theorem all_certs_ok : checkAll survivors allCerts = true := by
  decide +kernel

private def opts_disjoint_bool : Bool :=
  (List.range 6).all fun o1 =>
    (List.range 6).all fun o2 =>
      (o1 == o2) || (opts o1).all fun w => !(opts o2).contains w

private theorem opts_disjoint_ok : opts_disjoint_bool = true := by
  decide +kernel

theorem opts_disjoint {o1 o2 : Nat} (h1 : o1 < 6) (h2 : o2 < 6) (hne : o1 ≠ o2)
    {w : W} (hw1 : w ∈ opts o1) (hw2 : w ∈ opts o2) : False := by
  have hb := opts_disjoint_ok
  simp only [opts_disjoint_bool, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hb
  rcases hb o1 h1 o2 h2 with heq | hall
  · exact hne heq
  · have hno := hall w hw1
    have hmem : (opts o2).contains w = true := List.contains_iff_mem.mpr hw2
    rw [hmem] at hno
    exact Bool.noConfusion hno

theorem survivors_mem (ws : List W) (hws : ws.length = 6)
    (hsat : ∀ o < 6, ws.getD o (0,0,0,0,0) ∈ opts o)
    (hok : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → okPair u v = true) :
    ws ∈ survivors := by
  have step : ∀ (d : Nat) (acc : List W),
      d ≤ 6 → acc.reverse = ws.take (6 - d) →
      ws ∈ survivorsFrom (6 - d) d acc := by
    intro d
    induction d with
    | zero =>
      intro acc _ hacc
      simp only [survivorsFrom, List.mem_singleton]
      rw [hacc, show 6 - 0 = 6 by omega, show ws.take 6 = ws by rw [← hws]; simp]
    | succ d ih =>
      intro acc hd hacc
      set k := 6 - (d + 1)
      have hklt : k < 6 := by omega
      have hkeq : k + 1 = 6 - d := by omega
      simp only [survivorsFrom, List.mem_flatMap, List.mem_filter, List.all_eq_true]
      set w := ws.getD k (0,0,0,0,0)
      have hwopt : w ∈ opts k := hsat k hklt
      refine ⟨w, ⟨hwopt, ?_⟩, ?_⟩
      · intro u hu
        have hu' : u ∈ acc.reverse := by simpa using hu
        rw [hacc] at hu'
        obtain ⟨j, hjlt, hj⟩ := List.getElem_of_mem hu'
        have hjlt_k : j < k := by
          rw [List.length_take_of_le (by omega)] at hjlt
          exact hjlt
        have huj : u = ws.getD j (0,0,0,0,0) := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          simpa using hj.symm
        have hu_ws : u ∈ ws := by
          rw [huj, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hw_ws : w ∈ ws := by
          show ws.getD k (0,0,0,0,0) ∈ ws
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hne : u ≠ w := by
          intro heq
          have huopt : u ∈ opts j := huj ▸ hsat j (by omega)
          exact opts_disjoint (by omega) hklt (by omega) huopt (heq ▸ hwopt)
        exact hok u hu_ws w hw_ws hne
      · have hres := ih (w :: acc) (by omega) ?_
        · rwa [← hkeq] at hres
        · rw [← hkeq, List.reverse_cons, hacc,
            List.take_succ_eq_append_getElem (show k < ws.length by omega)]
          have hw_eq : w = ws[k]'(by omega) := List.getD_eq_getElem _ _ (by omega)
          rw [hw_eq]
  exact step 6 [] (le_refl 6) rfl

theorem checkAll_mem {wss : List (List W)} {cs : List Cert}
    (h : checkAll wss cs = true) {ws : List W} (hmem : ws ∈ wss) :
    ∃ c, checkCert ws c = true := by
  induction wss generalizing cs with
  | nil => simp at hmem
  | cons w rest ih =>
    cases cs with
    | nil => simp [checkAll] at h
    | cons c crest =>
      simp only [checkAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ⟨c, h.1⟩
      · exact ih h.2 hrest

theorem checkPath_sound (ws : List W) (F : T → ℝ)
    (heq : ∀ t1 t2, isEqEdge ws t1 t2 = true → F t1 = F t2)
    (hlt : ∀ t1 t2, isStrictEdge ws t1 t2 = true → F t1 < F t2)
    (edges : List (T × Bool)) :
    ∀ start last, checkPath ws start edges = true →
      edges.getLast? = some (last, (edges.getLast?.map Prod.snd).getD false) →
      (if hasStrict edges then F start < F last else F start ≤ F last) := by
  induction edges with
  | nil => intro _ _ h; simp [checkPath] at h
  | cons hd rest ih =>
    rcases hd with ⟨t, st⟩
    intro start last hp hlast
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
      have ht : t = last := hlast.1
      subst ht
      simp only [checkPath, hasStrict, Bool.or_false] at hp ⊢
      cases st
      · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact le_of_eq (heq start t hp)
      · simp only [↓reduceIte] at hp ⊢
        exact hlt start t hp
    | cons hd2 rest2 =>
      simp only [checkPath, Bool.and_eq_true] at hp
      have hlast' : (hd2 :: rest2).getLast? =
          some (last, ((hd2 :: rest2).getLast?.map Prod.snd).getD false) := by
        simpa [List.getLast?_cons_cons] using hlast
      have htail := ih t last hp.2 hlast'
      have hstep : (if st then F start < F t else F start = F t) := by
        cases st
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
          exact heq start t hp.1
        · simp only [↓reduceIte] at hp ⊢
          exact hlt start t hp.1
      simp only [hasStrict]
      cases st
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hstep ⊢
        rw [hstep]; exact htail
      · simp only [↓reduceIte, Bool.true_or] at hstep ⊢
        split_ifs at htail
        · exact hstep.trans htail
        · exact hstep.trans_le htail

theorem checkCycle_sound (ws : List W) (F : T → ℝ)
    (heq : ∀ t1 t2, isEqEdge ws t1 t2 = true → F t1 = F t2)
    (hlt : ∀ t1 t2, isStrictEdge ws t1 t2 = true → F t1 < F t2)
    (start : T) (edges : List (T × Bool))
    (hc : checkCycle ws start edges = true) : False := by
  simp only [checkCycle, Bool.and_eq_true] at hc
  rcases hc with ⟨hstrict, hmatch⟩
  cases hlast : edges.getLast? with
  | none => rw [hlast] at hmatch; simp at hmatch
  | some p =>
    rcases p with ⟨last, b⟩
    rw [hlast] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hsound := checkPath_sound ws F heq hlt edges start last hmatch.2 (by rw [hlast]; simp)
    rw [hstrict, hmatch.1] at hsound
    simp only [↓reduceIte] at hsound
    exact lt_irrefl _ hsound

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℝ) (a0 : ℝ) :
    l.foldl (fun a x => a + f x) a0 = a0 + (l.map f).sum := by
  induction l generalizing a0 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (a0 + f x)]; ring

private lemma foldl_add_eq_sum_int {α : Type*} (l : List α) (f : α → Int) (a0 : Int) :
    l.foldl (fun a x => a + f x) a0 = a0 + (l.map f).sum := by
  induction l generalizing a0 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (a0 + f x)]; omega

theorem checkFarkas_sound (ws : List W) (weights : List Nat) (g : Nat → ℝ)
    (hg_pos : ∀ r < 5, 0 < g r)
    (hgap : ∀ w ∈ ws, ∀ wh : Bool,
      0 < (List.range 5).foldl (fun acc r => acc + (gapCoeff w wh r : ℝ) * g r) 0)
    (hc : checkFarkas ws weights = true) : False := by
  simp only [checkFarkas, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hlen, hpos_w⟩, hle⟩
  set pairs := ws.flatMap fun w => [(w, false), (w, true)]
  set z := pairs.zip weights
  have hsum_pos : 0 < (z.map fun p => (p.2 : ℝ) * ∑ r ∈ Finset.range 5, (gapCoeff p.1.1 p.1.2 r : ℝ) * g r).sum := by
    have hgap_sum : ∀ p ∈ z, 0 < ∑ r ∈ Finset.range 5, (gapCoeff p.1.1 p.1.2 r : ℝ) * g r := by
      intro p hp
      have hp1 : p.1 ∈ pairs := (List.of_mem_zip hp).1
      rcases List.mem_flatMap.mp hp1 with ⟨w, hw, hmem⟩
      have hfold := hgap w hw p.1.2
      rw [foldl_add_eq_sum, zero_add] at hfold
      have heq_f : ((List.range 5).map fun r => (gapCoeff w p.1.2 r : ℝ) * g r).sum =
          ∑ r ∈ Finset.range 5, (gapCoeff w p.1.2 r : ℝ) * g r := by
        simp [Finset.sum_range_succ, List.range_succ]; ring
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h1
      · have hw1 : p.1.1 = w := congrArg Prod.fst h1
        rw [hw1, ← heq_f]; exact hfold
      · have hw1 : p.1.1 = w := congrArg Prod.fst h1
        rw [hw1, ← heq_f]; exact hfold
    obtain ⟨wt, hwt_mem, hwt_pos⟩ := hpos_w
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hwt_mem
    have hz_len : z.length = weights.length := by simp [z, List.length_zip, hlen]
    have hpi_mem : z[i]'(by omega) ∈ z := List.getElem_mem _
    have hpi_pos : 0 < (z[i]'(by omega)).2 := by
      simp only [z, List.getElem_zip]; simpa [hget] using hwt_pos
    have hnn : ∀ x ∈ z, 0 ≤ (x.2 : ℝ) * ∑ r ∈ Finset.range 5, (gapCoeff x.1.1 x.1.2 r : ℝ) * g r :=
      fun x hx => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hgap_sum x hx))
    have hstrict : 0 < ((z[i]'(by omega)).2 : ℝ) *
        ∑ r ∈ Finset.range 5, (gapCoeff (z[i]'(by omega)).1.1 (z[i]'(by omega)).1.2 r : ℝ) * g r :=
      mul_pos (Nat.cast_pos.mpr hpi_pos) (hgap_sum _ hpi_mem)
    have hlist_pos : ∀ (l : List ((W × Bool) × Nat)) (f : (W × Bool) × Nat → ℝ),
        (∀ x ∈ l, 0 ≤ f x) → (∃ x ∈ l, 0 < f x) → 0 < (l.map f).sum := by
      intro l f h1 h2
      induction l with
      | nil => simp at h2
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases h2 with ⟨x, hx, hxpos⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · have hys : 0 ≤ (ys.map f).sum := List.sum_nonneg (by
            intro a ha; rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩; exact h1 b (by simp [hb]))
          linarith
        · linarith [h1 y (by simp), ih (fun b hb => h1 b (by simp [hb])) ⟨x, hxs, hxpos⟩]
    exact hlist_pos z _ hnn ⟨_, hpi_mem, hstrict⟩
  have hsum_nonpos : (z.map fun p => (p.2 : ℝ) * ∑ r ∈ Finset.range 5, (gapCoeff p.1.1 p.1.2 r : ℝ) * g r).sum ≤ 0 := by
    have hswap : (z.map fun p => (p.2 : ℝ) * ∑ r ∈ Finset.range 5, (gapCoeff p.1.1 p.1.2 r : ℝ) * g r).sum =
        ∑ r ∈ Finset.range 5, ((z.map fun p => (p.2 : Int) * gapCoeff p.1.1 p.1.2 r).sum : ℝ) * g r := by
      induction z with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, add_mul, Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro r _; ring
    rw [hswap]
    apply Finset.sum_nonpos
    intro r hr
    have hle_r := hle r (List.mem_range.mp hr |> List.mem_range.mpr)
    rw [foldl_add_eq_sum_int, zero_add] at hle_r
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle_r) (le_of_lt (hg_pos r (List.mem_range.mp hr)))
  linarith

theorem r0_combo_false (ws : List W) (F : T → ℝ) (g : Nat → ℝ)
    (hws : ws.length = 6)
    (hsat : ∀ o < 6, ws.getD o (0,0,0,0,0) ∈ opts o)
    (hok : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → okPair u v = true)
    (hg_pos : ∀ r < 5, 0 < g r)
    (hgap : ∀ w ∈ ws, ∀ wh : Bool,
      0 < (List.range 5).foldl (fun acc r => acc + (gapCoeff w wh r : ℝ) * g r) 0)
    (heq : ∀ t1 t2, isEqEdge ws t1 t2 = true → F t1 = F t2)
    (hlt : ∀ t1 t2, isStrictEdge ws t1 t2 = true → F t1 < F t2) : False := by
  have hmem := survivors_mem ws hws hsat hok
  obtain ⟨c, hc⟩ := checkAll_mem all_certs_ok hmem
  cases c with
  | farkas weights => exact checkFarkas_sound ws weights g hg_pos hgap hc
  | cycle start edges => exact checkCycle_sound ws F heq hlt start edges hc

end Erdos827FourPlusOneR0
