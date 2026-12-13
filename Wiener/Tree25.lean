module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A 25-vertex depth-two tree

Label the centre by (0,0). Branch i has a hub (i,0) adjacent to the
centre, with leaves (i,1), ..., (i,k) adjacent to that hub. Branch
indices start at 1. The explicit distance formula below counts edges
on the unique path in this model. No general graph API is assumed.
-/

namespace Tree25
open Polynomial

abbrev Vertex := ℕ × ℕ

def branch (i k : ℕ) : List Vertex :=
  (List.range (k+1)).map (fun j => (i,j))

def vertices : List Vertex :=
  [(0,0)] ++ branch 1 9 ++ branch 2 2 ++ branch 3 1 ++ branch 4 1 ++
    branch 5 1 ++ branch 6 0 ++ branch 7 0 ++ branch 8 0 ++ branch 9 0 ++ branch 10 0

def depth (u : Vertex) : ℕ :=
  if u.1 = 0 then 0 else if u.2 = 0 then 1 else 2

/-- Different branches meet at the centre. Inside one branch only the
hub-to-leaf and leaf-to-leaf distances need to be distinguished. -/
def dist (u v : Vertex) : ℕ :=
  if u = v then 0 else
    if u.1 ≠ v.1 then depth u + depth v else
      if u.2 = 0 ∨ v.2 = 0 then 1 else 2

/-- Each vertex is paired once with every subsequent vertex. -/
def pairDistances : List Vertex → List ℕ
  | [] => []
  | u :: us => us.map (dist u) ++ pairDistances us

def D := pairDistances vertices

theorem vertex_check : vertices.length = 25 ∧ vertices.Nodup := by decide

set_option maxHeartbeats 4000000 in
theorem spectrum :
    D.length = 300 ∧ D.count 1 = 24 ∧ D.count 2 = 96 ∧
    D.count 3 = 126 ∧ D.count 4 = 54 ∧
    D.all (fun d => decide (1 ≤ d ∧ d ≤ 4)) = true := by
  decide +kernel

noncomputable section

/-- The Wiener polynomial sums one monomial per unordered distinct pair. -/
def W : ℚ[X] := (D.map (fun d => (X : ℚ[X])^d)).sum

private theorem collect (ds : List ℕ)
    (h : ds.all (fun d => decide (1 ≤ d ∧ d ≤ 4)) = true) :
    (ds.map (fun d => (X : ℚ[X])^d)).sum =
      (ds.count 1 : ℚ[X])*X + (ds.count 2 : ℚ[X])*X^2 +
      (ds.count 3 : ℚ[X])*X^3 + (ds.count 4 : ℚ[X])*X^4 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    have hs : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hs with rfl | rfl | rfl | rfl <;> norm_num [List.count_cons] <;> ring

theorem coefficients : W = 24*X+96*X^2+126*X^3+54*X^4 := by
  obtain ⟨_,h1,h2,h3,h4,ha⟩ := spectrum
  unfold W
  rw [collect D ha, h1, h2, h3, h4]
  norm_num

theorem factorization : W = 6*X*(X+1)*(3*X+2)^2 := by
  rw [coefficients]
  ring

theorem double_root : rootMultiplicity (-2/3 : ℚ) W = 2 := by
  let r : ℚ := -2/3
  have hc : (3 : ℚ[X]) * C r = -2 := by
    rw [show (3 : ℚ[X]) = C (3 : ℚ) by rw [map_ofNat], ← C_mul]
    norm_num [r, map_ofNat]
  have he : (3 : ℚ[X])*X+2 = 3*(X-C r) := by linear_combination hc
  have hw : W = (X-C r)*(X-C r)*(54*X*(X+1)) := by
    rw [factorization, he]
    ring
  have hf : (X-C r) ≠ 0 := X_sub_C_ne_zero r
  have hg : ¬ IsRoot (54*X*(X+1)) r := by norm_num [IsRoot, r]
  have hgn : (54*X*(X+1) : ℚ[X]) ≠ 0 := by
    intro h
    apply hg
    rw [h]
    simp
  change rootMultiplicity r W = 2
  rw [hw, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hf hf) hgn),
    rootMultiplicity_mul (mul_ne_zero hf hf), rootMultiplicity_eq_zero hg,
    rootMultiplicity_X_sub_C]
  simp

end
end Tree25

#print axioms Tree25.double_root
#print axioms Tree25.spectrum
