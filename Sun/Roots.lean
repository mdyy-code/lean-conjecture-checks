module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Cubic obstruction

A root e with trace 2 − 3t² and inverse f is subject to Frobenius either
fixing it or interchanging it with f. If m is odd and e^m = 1, the
difference (e−1)e^((m−1)/2)/t is a square root of −3, which transforms
under Frobenius with the same sign as e−f. Thus a primitive cube root of
unity has order dividing 2m.
-/

namespace Sun
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {m : ℕ} {e f : K}

theorem cube_root_obstruction (htwo : (2 : K) ≠ 0) (hthree : (3 : K) ≠ 0)
    (g : K) (hg : g^2 = -3)
    (hp : (p = 2*m+1 ∧ g^p = g) ∨ (p+1 = 2*m ∧ g^p = -g)) :
    3 ∣ m := by
  let z := (g-1)/2
  have hz : z^2+z+1 = 0 := by
    unfold z
    field_simp
    linear_combination hg
  have hz3 : z^3 = 1 := by linear_combination (z-1)*hz
  have hn : z ≠ 1 := by
    intro he
    apply hthree
    linear_combination hz - (z+2)*he
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz3
  have h2m : z^(2*m) = 1 := by
    have fr : z^p = (g^p-1)/2 := by
      dsimp [z]
      rw [← frobenius_def, map_div₀, map_sub, map_one, map_ofNat, frobenius_def]
    rcases hp with ⟨hp, ha⟩ | ⟨hp, ha⟩
    · rw [ha] at fr
      apply mul_right_cancel₀ hz0
      rw [← pow_succ, ← hp, one_mul, fr]
    · rw [ha] at fr
      rw [← hp, pow_succ, fr]
      dsimp [z]
      field_simp
      linear_combination -hg
  have hd := orderOf_dvd_of_pow_eq_one h2m
  rw [orderOf_eq_prime hz3 hn] at hd
  exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)

theorem odd_obstruction (t : ℤ) (ht : (t : K) ≠ 0)
    (htwo : (2 : K) ≠ 0) (hthree : (3 : K) ≠ 0)
    (hef : e*f = 1) (hb : e+f = 2-3*(t : K)^2)
    (hp : (p = 2*m+1 ∧ e^p = e) ∨ (p+1 = 2*m ∧ e^p = f))
    (hm : Odd m) (he : e^m = 1) : 3 ∣ m := by
  obtain ⟨k, hk⟩ := hm
  let g := (e-1)*e^k/(t : K)
  have he' : e^(2*k+1) = 1 := by rwa [← hk]
  have hq : (e-1)^2 = -3*(t : K)^2*e := by
    linear_combination e*hb - hef
  have hg : g^2 = -3 := by
    dsimp [g]
    field_simp
    rw [hq, ← pow_mul, mul_comm k]
    rw [pow_succ] at he'
    linear_combination -3*(t : K)^2*he'
  have fr : g^p = (e^p-1)*(e^p)^k/(t : K) := by
    dsimp [g]
    rw [← frobenius_def, map_div₀, map_mul, map_sub, map_one, map_pow, map_intCast,
      frobenius_def]
  apply cube_root_obstruction htwo hthree g hg (p := p)
  rcases hp with ⟨hp, ha⟩ | ⟨hp, ha⟩
  · exact Or.inl ⟨hp, by rw [fr, ha]⟩
  · refine Or.inr ⟨hp, ?_⟩
    have he0 : e ≠ 0 := left_ne_zero_of_mul_eq_one hef
    have hfk : f^k = e^(k+1) := by
      apply mul_left_cancel₀ (pow_ne_zero k he0)
      rw [← mul_pow, hef, one_pow, ← pow_add, show k+(k+1) = 2*k+1 by omega, he']
    rw [fr, ha, hfk, pow_succ]
    dsimp [g]
    field_simp
    linear_combination hef

end Sun
