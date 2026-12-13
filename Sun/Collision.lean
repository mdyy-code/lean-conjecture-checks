module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Collisions in a Lucas sequence

The normalization agrees with Sun's uₖ(A,1). The statements about collisions
use actual congruences of integers. We may witness a congruence by computing
in any field of characteristic p.
-/

namespace Sun

def U (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => A * U A (n + 1) - U A n

def Collision (A : ℤ) (p n : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ U A i ≡ U A j [ZMOD (p : ℤ)]

variable {K : Type*} [Field K] {A : ℤ} {x y : K} {p n m : ℕ}

/-- A denominator-free form of Binet's identity. -/
theorem binet (hxy : x*y = 1) (hs : x + y = (A : K)) (k : ℕ) :
    (x-y)*(U A k : K) = x^k - y^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more k h₀ h₁ =>
    rw [U, Int.cast_sub, Int.cast_mul, ← hs]
    linear_combination (x+y)*h₁ - h₀ + (x^k-y^k)*hxy

theorem congruence [CharP K p] (hxy : x*y = 1) (hs : x + y = (A : K))
    (hne : x ≠ y) {i j : ℕ} (h : x^i-y^i = x^j-y^j) :
    U A i ≡ U A j [ZMOD (p : ℤ)] := by
  rw [← binet hxy hs, ← binet hxy hs] at h
  have he := mul_left_cancel₀ (sub_ne_zero.mpr hne) h
  rw [Int.modEq_iff_dvd, ← CharP.intCast_eq_zero_iff K p, Int.cast_sub, he, sub_self]

theorem companion (hxy : x*y = 1) (h : x^m = 1) : y^m = 1 := by
  simpa [mul_pow, h] using congrArg (fun t : K => t^m) hxy

theorem collision_one [CharP K p] (hxy : x*y = 1) (hs : x+y = (A : K))
    (hne : x ≠ y) (hm : 0 < m) (hmn : m+1 ≤ n) (h : x^m = 1) :
    Collision A p n := by
  refine ⟨1, m+1, le_rfl, by omega, hmn, congruence hxy hs hne ?_⟩
  rw [pow_succ x m, pow_succ y m, h, companion hxy h]
  simp

theorem collision_neg [CharP K p] (hxy : x*y = 1) (hs : x+y = (A : K))
    (hne : x ≠ y) (hm : 3 ≤ m) (hmn : m-1 ≤ n) (h : x^m = -1) :
    Collision A p n := by
  have hy : y^m = -1 := by
    have ht := congrArg (fun t : K => t^m) hxy
    simpa [mul_pow, h, neg_eq_iff_eq_neg] using ht
  have hx' : x^(m-1) = -y := by
    have hh : x^(m-1) * x = -1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), h]
    linear_combination y*hh - x^(m-1)*hxy
  have hy' : y^(m-1) = -x := by
    have hh : y^(m-1) * y = -1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), hy]
    linear_combination x*hh - y^(m-1)*hxy
  refine ⟨1, m-1, le_rfl, by omega, hmn, congruence hxy hs hne ?_⟩
  rw [hx', hy']
  ring

/-- The elementary parity argument reduces the problem to an obstruction
at the prime 3. Here e is a cube root of the characteristic root x. -/
theorem collision_of_half_period [CharP K p] {e : K}
    (hxy : x*y = 1) (hs : x+y = (A : K)) (hne : x ≠ y) (he : x = e^3)
    (hm : 5 ≤ m) (hmn : m-1 ≤ n) (h : e^(2*m) = 1)
    (obstruction : Odd m → e^m = 1 → 3 ∣ m) :
    Collision A p n := by
  have ee : (e^m)^2 = 1 := by rw [← pow_mul, mul_comm m, h]
  rcases sq_eq_one_iff.mp ee with ep | en
  · have hx : x^m = 1 := by rw [he, ← pow_mul, mul_comm 3, pow_mul, ep, one_pow]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | odd
    · have hk' : (x^k)^2 = 1 := by rw [sq, ← pow_add, ← hk, hx]
      rcases sq_eq_one_iff.mp hk' with h₁ | h₂
      · exact collision_one hxy hs hne (by omega) (by omega) h₁
      · exact collision_neg hxy hs hne (by omega) (by omega) h₂
    · obtain ⟨k, hk⟩ := obstruction odd ep
      have h₁ : x^k = 1 := by rw [he, ← pow_mul, ← hk, ep]
      exact collision_one hxy hs hne (by omega) (by omega) h₁
  · have hx : x^m = -1 := by rw [he, ← pow_mul, mul_comm 3, pow_mul, en]; norm_num
    exact collision_neg hxy hs hne (by omega) hmn hx

end Sun
