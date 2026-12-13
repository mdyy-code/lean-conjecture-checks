module

public import Sun.Collision
public import Sun.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-!
# The exceptional family

For B = 2 − 3t², the Lucas parameter A = B³ − 3B admits characteristic
roots x = e³, y = f³, where e + f = B and ef = 1. Frobenius either fixes
or exchanges e,f. The resulting collision occurs already among the first
(p−1)/2 terms, independently of the sign of the Legendre symbol.
-/

namespace Sun

def B (t : ℤ) : ℤ := 2 - 3*t^2
def A (t : ℤ) : ℤ := B t ^ 3 - 3 * B t

variable {K : Type*} [Field K]

theorem inverse_pair [IsAlgClosed K] (b : K) (h2 : (2 : K) ≠ 0) :
    ∃ e f : K, e*f = 1 ∧ e+f = b := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4) (n := 2) (by decide)
  refine ⟨(b+d)/2, (b-d)/2, ?_, ?_⟩
  · field_simp
    linear_combination -hd
  · field_simp
    ring

theorem frobenius_pair (b : ℤ) (p : ℕ) [Fact p.Prime] [CharP K p]
    {e f : K} (hef : e*f = 1) (hb : e+f = (b : K)) :
    e^p = e ∨ e^p = f := by
  have he : e^2-(b : K)*e+1 = 0 := by
    linear_combination e*hb - hef
  have h := congrArg (frobenius K p) he
  rw [map_add, map_sub, map_pow, map_mul, map_intCast, map_one, map_zero, frobenius_def] at h
  apply or_iff_not_imp_left.mpr
  intro hn
  apply sub_eq_zero.mp
  apply (mul_eq_zero_iff_left (sub_ne_zero.mpr hn)).mp
  linear_combination h - e^p*hb + hef

theorem collision_aux (K : Type*) [Field K] [IsAlgClosed K]
    (t : ℤ) (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp : 11 ≤ p) (hd : ¬ (p : ℤ) ∣ A t ^ 2 - 4) :
    Collision (A t) p ((p-1)/2) := by
  have hsmall (i : ℕ) (hi : 0 < i) (hi' : i < p) : (i : K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K p i).mp (Nat.not_dvd_of_pos_of_lt hi hi')
  have h2 : (2 : K) ≠ 0 := by simpa using hsmall 2 (by decide) (by omega)
  have h3 : (3 : K) ≠ 0 := by simpa using hsmall 3 (by decide) (by omega)
  obtain ⟨e, f, hef, hb⟩ := inverse_pair (B t : K) h2
  have hxy : e^3*f^3 = 1 := by rw [← mul_pow, hef, one_pow]
  have hs : e^3+f^3 = (A t : K) := by
    unfold A
    push_cast
    rw [← hb]
    linear_combination -3*(e+f)*hef
  have hne : e^3 ≠ f^3 := by
    intro h
    apply hd
    rw [← CharP.intCast_eq_zero_iff K p]
    push_cast
    rw [← hs]
    linear_combination (e^3-f^3)*h + 4*hxy
  have hb' : e+f = 2-3*(t : K)^2 := by
    simpa [B] using hb
  have ht : (t : K) ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hb'
    have eq : e = f := by
      apply sub_eq_zero.mp
      apply eq_zero_of_pow_eq_zero (n := 2)
      linear_combination (e+f+2)*hb' - 4*hef
    exact hne (congrArg (fun u : K => u^3) eq)
  have hprime : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two (by omega)
  rcases frobenius_pair (B t) p hef hb with hfix | hsw
  · have hm : e^(2*k) = 1 := by
      apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hef)
      rw [← pow_succ, ← hk, hfix, one_mul]
    exact collision_of_half_period hxy hs hne rfl (by omega) (by omega) hm
      (odd_obstruction t ht h2 h3 hef hb' (p := p) (.inl ⟨hk,hfix⟩))
  · have hk' : p+1 = 2*(k+1) := by omega
    have hm : e^(2*(k+1)) = 1 := by rw [← hk', pow_succ, hsw, mul_comm, hef]
    exact collision_of_half_period hxy hs hne rfl (by omega) (by omega) hm
      (odd_obstruction t ht h2 h3 hef hb' (p := p) (.inr ⟨hk',hsw⟩))

/-- Uniform finite obstruction, with no uncomputed exceptions for p ≥ 11. -/
theorem collision (t : ℤ) (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p)
    (hd : ¬ (p : ℤ) ∣ A t ^ 2 - 4) :
    Collision (A t) p ((p-1)/2) :=
  collision_aux (AlgebraicClosure (ZMod p)) t p hp hd

end Sun
