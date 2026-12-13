module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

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

/-!
# Sun's Conjecture 5.4(ii) on the Lucas sequence U

The interval, the Legendre symbol and the infinitude quantifier are all
explicit. For every integer t we classify the eligible primes for A(t).
-/

namespace Sun

def horizon (a : ℤ) (p : ℕ) [Fact p.Prime] : ℕ :=
  ((p : ℤ) - legendreSym p (a^2-4)).toNat / 2

def Good (a : ℤ) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩; Odd p ∧ ¬ (p : ℤ) ∣ a^2-4 ∧
    Set.InjOn (fun k => (U a k : ZMod p)) (Set.Icc 1 (horizon a p))

def Conjecture54ii : Prop :=
  ∀ a : ℤ, 2 < |a| → ¬ IsSquare (2-a) → {p : ℕ | Good a p}.Infinite

theorem horizon_lower (a : ℤ) (p : ℕ) [Fact p.Prime]
    (hd : ¬ (p : ℤ) ∣ a^2-4) : (p-1)/2 ≤ horizon a p := by
  have hn : ((a^2-4 : ℤ) : ZMod p) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hd
  unfold horizon
  rcases legendreSym.eq_one_or_neg_one p hn with h | h <;> omega

theorem no_collision_of_good {a : ℤ} {p : ℕ} (hg : Good a p) :
    ¬ Collision a p ((p-1)/2) := by
  obtain ⟨hp, _, hd, hi⟩ := hg
  let hp' : Fact p.Prime := ⟨hp⟩
  rintro ⟨i, j, hi1, hij, hj, he⟩
  have hj' := hj.trans (horizon_lower a p hd)
  exact hij.ne (hi (show i ∈ Set.Icc 1 (horizon a p) from ⟨hi1, hij.le.trans hj'⟩)
    (show j ∈ Set.Icc 1 (horizon a p) from ⟨hi1.trans hij.le, hj'⟩)
    ((ZMod.intCast_eq_intCast_iff _ _ _).mpr he))

theorem A_cast (t : ℤ) (p : ℕ) :
    (A t : ZMod p) = (2-3*(t : ZMod p)^2)^3-3*(2-3*(t : ZMod p)^2) := by
  simp [A, B]

private theorem disc_ne {a : ℤ} {p : ℕ} [Fact p.Prime]
    (hd : ¬ (p : ℤ) ∣ a^2-4) : (a : ZMod p)^2 ≠ 4 := by
  have hn : ((a^2-4 : ℤ) : ZMod p) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hd
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, sub_ne_zero] using hn

local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem good_five_zero {a : ℤ} (ha : (a : ZMod 5) = 0) : Good a 5 := by
  have hdis : ((a^2-4 : ℤ) : ZMod 5) = 1 := by
    rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, ha]
    decide
  have hn : ((a^2-4 : ℤ) : ZMod 5) ≠ 0 := by rw [hdis]; decide
  have hleg : legendreSym 5 (a^2-4) = 1 := by
    rw [legendreSym.eq_one_iff 5 hn, hdis]
    exact ⟨1, by simp⟩
  have hbound : horizon a 5 = 2 := by unfold horizon; rw [hleg]; decide
  refine ⟨by decide, by decide, mt (CharP.intCast_eq_zero_iff (ZMod 5) 5 _).mpr hn, ?_⟩
  rw [hbound]
  intro i hi j hj he
  rcases Set.mem_Icc.mp hi with ⟨h1,h2⟩
  rcases Set.mem_Icc.mp hj with ⟨h3,h4⟩
  interval_cases i <;> interval_cases j <;> simp [U, ha] at *

theorem good_iff (t : ℤ) (p : ℕ) :
    Good (A t) p ↔ p = 5 ∧ (A t : ZMod 5) = 0 := by
  constructor
  · intro hg
    have hc := no_collision_of_good hg
    obtain ⟨hp, ho, hd, _⟩ := hg
    by_cases hlarge : 11 ≤ p
    · exact (hc (@collision t p ⟨hp⟩ hlarge hd)).elim
    have hs : p = 3 ∨ p = 5 ∨ p = 7 := by
      have small : ∀ k : Fin 11, k.val.Prime → k.val % 2 = 1 →
          k.val = 3 ∨ k.val = 5 ∨ k.val = 7 := by decide
      exact small ⟨p, by omega⟩ hp (Nat.odd_iff.mp ho)
    have hne := @disc_ne (A t) p ⟨hp⟩ hd
    rcases hs with rfl | rfl | rfl
    · exfalso
      apply hne
      rw [A_cast]
      exact (show ∀ x : ZMod 3, ((2-3*x^2)^3-3*(2-3*x^2))^2 = 4 by decide) _
    · refine ⟨rfl, ?_⟩
      have tab : ∀ x : ZMod 5, let y := (2-3*x^2)^3-3*(2-3*x^2); y^2 = 4 ∨ y = 0 := by decide
      rw [A_cast] at hne ⊢
      exact (tab _).resolve_left hne
    · have tab : ∀ x : ZMod 7, let y := (2-3*x^2)^3-3*(2-3*x^2); y^2 = 4 ∨ y^2 = 2 := by decide
      have hv : (A t : ZMod 7)^2 = 2 := by
        rw [A_cast] at hne ⊢
        exact (tab _).resolve_left hne
      exfalso
      apply hc
      refine ⟨1, 3, by decide, by decide, by decide, ?_⟩
      apply (ZMod.intCast_eq_intCast_iff _ _ 7).mp
      simp [U, ← sq, hv]
      norm_num
  · rintro ⟨rfl, ha⟩
    exact good_five_zero ha

theorem eligible_iff (t : ℤ) (p : ℕ) :
    Good (A t) p ↔ p = 5 ∧ ((t : ZMod 5) = 2 ∨ (t : ZMod 5) = -2) := by
  rw [good_iff, A_cast]
  exact and_congr_right fun _ =>
    (show ∀ x : ZMod 5, (2-3*x^2)^3-3*(2-3*x^2)=0 ↔ x=2 ∨ x= -2 by decide) _

theorem none_97198 (p : ℕ) : ¬ Good (-97198) p := by
  rw [show (-97198 : ℤ) = A 4 by decide, eligible_iff]
  exact fun h => (by decide : ¬ ((↑(4 : ℤ) : ZMod 5) = 2 ∨ (↑(4 : ℤ) : ZMod 5) = -2)) h.2

theorem parameter_identity (t : ℤ) : 2 - A t = 3 * (3*(t^3-t))^2 := by
  unfold A B
  ring

theorem parameter_bound (t : ℤ) (ht : 2 ≤ t) : A t < -t := by
  have h₁ : 4 ≤ t^2 := by nlinarith
  have h₂ : 3*t ≤ t^3-t := by nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ t by omega)]
  have h₃ : t^3-t ≤ (t^3-t)^2 := by nlinarith
  nlinarith [parameter_identity t]

theorem nonsquare (t : ℤ) (ht : 2 ≤ t) : ¬ IsSquare (2-A t) := by
  let y := 3*(t^3-t)
  have he : 2 - A t = 3*y^2 := parameter_identity t
  have hy : y ≠ 0 := by
    intro h
    rw [h] at he
    have := parameter_bound t ht
    norm_num at he
    omega
  rintro ⟨x, hx⟩
  have hx' : (3 : ℚ)*(y : ℚ)^2 = (x : ℚ)*x := by
    exact_mod_cast he.symm.trans hx
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h3 : IsSquare (3 : ℤ) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(x : ℚ)/y, ?_⟩
    push_cast
    field_simp
    nlinarith
  obtain ⟨w, hw⟩ := h3
  have hv : (w : ZMod 4)*(w : ZMod 4) = 3 := by simpa using congrArg (fun n : ℤ => (n : ZMod 4)) hw.symm
  exact (show ∀ z : ZMod 4, z*z ≠ 3 by decide) _ hv

theorem finite_good (t : ℤ) : {p : ℕ | Good (A t) p}.Finite := by
  apply (Set.finite_singleton 5).subset
  intro p hp
  exact ((good_iff t p).mp hp).1

theorem unique_five (p : ℕ) : Good (-970) p ↔ p = 5 := by
  rw [show (-970 : ℤ) = A 2 by decide, good_iff]
  exact and_iff_left (by decide)

theorem refutation : ¬ Conjecture54ii := by
  intro h
  exact h (A 2) (by decide) (nonsquare 2 le_rfl) (finite_good 2)

theorem infinitely_many :
    {a : ℤ | 2 < |a| ∧ ¬ IsSquare (2-a) ∧ {p : ℕ | Good a p}.Finite}.Infinite := by
  apply Set.infinite_of_forall_exists_lt
  intro a
  let t := max 2 (-a)
  have ht : 2 ≤ t := le_max_left _ _
  have hlow : -a ≤ t := le_max_right _ _
  have hb := parameter_bound t ht
  exact ⟨A t, ⟨by rw [abs_of_neg (by omega : A t < 0)]; omega,
    nonsquare t ht, finite_good t⟩, by omega⟩

theorem infinitely_many_empty :
    {a : ℤ | 2 < |a| ∧ ¬ IsSquare (2-a) ∧ ∀ p, ¬Good a p}.Infinite := by
  apply Set.infinite_of_forall_exists_lt
  intro a
  let s := max 2 (-a)
  have hs : 2 ≤ s := le_max_left _ _
  have hlow : -a ≤ s := le_max_right _ _
  have ht : 2 ≤ 5*s := by omega
  have hb := parameter_bound (5*s) ht
  refine ⟨A (5*s), ⟨by rw [abs_of_neg (by omega : A (5*s) < 0)]; omega,
    nonsquare (5*s) ht, ?_⟩, by omega⟩
  intro p hp
  have h := ((eligible_iff (5*s) p).mp hp).2
  rw [Int.cast_mul, Int.cast_ofNat, show (5 : ZMod 5) = 0 by decide, zero_mul] at h
  exact (by decide : ¬ ((0 : ZMod 5) = 2 ∨ (0 : ZMod 5) = -2)) h

end Sun

#print axioms Sun.collision
#print axioms Sun.eligible_iff
#print axioms Sun.none_97198
#print axioms Sun.infinitely_many_empty
#print axioms Sun.good_iff
#print axioms Sun.unique_five
#print axioms Sun.refutation
#print axioms Sun.infinitely_many

/-!
# Exact order tests for both questions in Sun 5.4

All the hypotheses, the horizon, the two recurrences and their reductions
are explicit. We work in any field containing the two characteristic roots.
-/
namespace Sun

def V (a : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | k + 2 => a * V a (k+1) - V a k

def Distinct (W : ℤ → ℕ → ℤ) (a : ℤ) (p m : ℕ) : Prop :=
  Set.InjOn (fun k => (W a k : ZMod p)) (Set.Icc 1 m)

variable {K : Type*} [Field K] {x y : K} {a : ℤ} {p i j m : ℕ}

theorem binetV (hxy : x*y = 1) (hs : x+y = (a : K)) (k : ℕ) :
    (V a k : K) = x^k + y^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [V]
  | one => simp [V, hs]
  | more k h₀ h₁ =>
    rw [V, Int.cast_sub, Int.cast_mul, ← hs]
    linear_combination (x+y)*h₁ - h₀ + (x^k+y^k)*hxy

private theorem via_field (K : Type*) [Field K] [CharP K p] (b c : ℤ) :
    (b : ZMod p) = (c : ZMod p) ↔ (b : K) = (c : K) := by
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd,
      ← CharP.intCast_eq_zero_iff K p, Int.cast_sub, sub_eq_zero, eq_comm]

private theorem pow_diff_iff (hx : x ≠ 0) (hij : i < j) :
    x^i = x^j ↔ x^(j-i) = 1 := by
  have h : x^j = x^i * x^(j-i) := by rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [h, eq_comm, ← mul_eq_left₀ (pow_ne_zero i hx)]

theorem U_pair [CharP K p] (hxy : x*y = 1) (hs : x+y = (a : K))
    (hne : x ≠ y) (hij : i < j) :
    (U a i : ZMod p) = (U a j : ZMod p) ↔ x^(j-i) = 1 ∨ x^(i+j) = -1 := by
  have hx := left_ne_zero_of_mul_eq_one hxy
  have hi : x^i*y^i=1 := by rw [← mul_pow, hxy, one_pow]
  have hj : x^j*y^j=1 := by rw [← mul_pow, hxy, one_pow]
  have h : x^i*x^j*((x^i-y^i)-(x^j-y^j)) = (x^i-x^j)*(x^(i+j)+1) := by
    rw [pow_add]
    linear_combination x^i*hj - x^j*hi
  rw [via_field K, ← mul_right_inj' (sub_ne_zero.mpr hne), binet hxy hs, binet hxy hs,
      ← sub_eq_zero, ← mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero i hx) (pow_ne_zero j hx)),
      h, mul_eq_zero, sub_eq_zero, pow_diff_iff hx hij, add_eq_zero_iff_eq_neg]

theorem V_pair [CharP K p] (hxy : x*y = 1) (hs : x+y = (a : K))
    (hij : i < j) :
    (V a i : ZMod p) = (V a j : ZMod p) ↔ x^(j-i) = 1 ∨ x^(i+j) = 1 := by
  have hx := left_ne_zero_of_mul_eq_one hxy
  have hi : x^i*y^i=1 := by rw [← mul_pow, hxy, one_pow]
  have hj : x^j*y^j=1 := by rw [← mul_pow, hxy, one_pow]
  have h : x^i*x^j*((x^i+y^i)-(x^j+y^j)) = (x^i-x^j)*(x^(i+j)-1) := by
    rw [pow_add]
    linear_combination x^j*hi - x^i*hj
  rw [via_field K, binetV hxy hs, binetV hxy hs, ← sub_eq_zero,
      ← mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero i hx) (pow_ne_zero j hx)),
      h, mul_eq_zero, sub_eq_zero, pow_diff_iff hx hij, sub_eq_zero]

private theorem inj_iff (W : ℤ → ℕ → ℤ) :
    Distinct W a p m ↔ ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m →
      (W a i : ZMod p) ≠ (W a j : ZMod p) := by
  constructor
  · intro h i j hi hij hj he
    exact hij.ne (h ⟨hi,hij.le.trans hj⟩ ⟨hi.trans hij.le,hj⟩ he)
  · intro h i hi j hj he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact (h i j hi.1 hl hj.2 he).elim
    · exact hl
    · exact (h j i hj.1 hl hi.2 he.symm).elim

private theorem alternatives (hm : 3 ≤ m) (h : x^(2*m) = 1) :
    (0 < orderOf x ∧ orderOf x < m) ∨ orderOf x = m ∨ orderOf x = 2*m := by
  have hd := orderOf_dvd_of_pow_eq_one h
  have hp := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨k,hk⟩ := hd
  by_cases hk1 : k = 1
  · rw [hk1, mul_one] at hk
    omega
  by_cases hk2 : k = 2
  · rw [hk2] at hk
    omega
  have hk0 : k ≠ 0 := by intro he; rw [he, mul_zero] at hk; omega
  have hk3 : 3 ≤ k := by omega
  have hle := Nat.mul_le_mul_left (orderOf x) hk3
  exact .inl ⟨hp, by omega⟩

private theorem no_shorter (h1 : 0 < i) (h2 : i < orderOf x) : x^i ≠ 1 :=
  fun he => (Nat.not_dvd_of_pos_of_lt h1 h2) (orderOf_dvd_of_pow_eq_one he)

private theorem halfway (hm : 0 < m) (hd : orderOf x = 2*m) : x^m = -1 := by
  have h : (x^m)^2 = 1 := by
    rw [← pow_mul, mul_comm, ← hd, pow_orderOf_eq_one]
  exact (sq_eq_one_iff.mp h).resolve_left (no_shorter hm (by omega))


theorem V_order [CharP K p] (hxy : x*y = 1) (hs : x+y = (a : K))
    (hm : 3 ≤ m) (h : x^(2*m) = 1) :
    Distinct V a p m ↔ orderOf x = 2*m := by
  rw [inj_iff]
  constructor
  · intro hin
    rcases alternatives hm h with ⟨hpos,hd⟩|hd|hd
    · exfalso
      apply hin 1 (orderOf x+1) le_rfl (by omega) (by omega)
      apply (V_pair hxy hs (by omega : 1 < orderOf x+1)).mpr
      exact .inl (by rw [Nat.add_sub_cancel, pow_orderOf_eq_one])
    · exfalso
      apply hin 1 (m-1) le_rfl (by omega) (by omega)
      apply (V_pair hxy hs (by omega : 1 < m-1)).mpr
      exact .inr (by rw [show 1+(m-1)=orderOf x by omega, pow_orderOf_eq_one])
    · exact hd
  · intro hd i j hi hij hj he
    rcases (V_pair hxy hs hij).mp he with h₁ | h₂
    · exact no_shorter (by omega) (by omega) h₁
    · exact no_shorter (by omega) (by omega) h₂

theorem U_order [CharP K p] (hxy : x*y = 1) (hs : x+y = (a : K))
    (hne : x ≠ y) (h2 : (2 : K) ≠ 0) (hm : 3 ≤ m) (h : x^(2*m) = 1) :
    Distinct U a p m ↔ orderOf x = m ∧ Odd m := by
  rw [inj_iff]
  constructor
  · intro hin
    rcases alternatives hm h with ⟨hpos,hd⟩|hd|hd
    · exfalso
      apply hin 1 (orderOf x+1) le_rfl (by omega) (by omega)
      apply (U_pair hxy hs hne (by omega : 1 < orderOf x+1)).mpr
      exact .inl (by rw [Nat.add_sub_cancel, pow_orderOf_eq_one])
    · refine ⟨hd, ?_⟩
      rcases Nat.even_or_odd m with ⟨k,hk⟩|ho
      · exfalso
        have hm1 : x^m = 1 := hd ▸ pow_orderOf_eq_one x
        have hneg : x^k = -1 := halfway (by omega) (by omega)
        apply hin k m (by omega) (by omega) le_rfl
        apply (U_pair hxy hs hne (by omega : k < m)).mpr
        exact .inr (by rw [pow_add, hm1, mul_one, hneg])
      · exact ho
    · exfalso
      apply hin 1 (m-1) le_rfl (by omega) (by omega)
      apply (U_pair hxy hs hne (by omega : 1 < m-1)).mpr
      exact .inr (by rw [show 1+(m-1)=m by omega]; exact halfway (by omega) hd)
  · rintro ⟨hd,ho⟩ i j hi hij hj he
    rcases (U_pair hxy hs hne hij).mp he with h₁ | h₂
    · exact no_shorter (by omega) (by omega) h₁
    · have hm1 : x^m = 1 := hd ▸ pow_orderOf_eq_one x
      have hh := congrArg (fun z : K => z^m) h₂
      change (x^(i+j))^m = (-1 : K)^m at hh
      rw [← pow_mul, mul_comm (i+j), pow_mul, hm1, one_pow, ho.neg_one_pow] at hh
      apply h2
      linear_combination hh

theorem exact_period [Fact p.Prime] [CharP K p] (hp : 7 ≤ p)
    (hd : ¬ (p : ℤ) ∣ a^2-4) (hxy : x*y = 1) (hs : x+y = (a : K)) :
    x^(2*horizon a p) = 1 := by
  have h2 : (2 : K) ≠ 0 := by
    simpa using mt (CharP.cast_eq_zero_iff K p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  have hn : ((a^2-4 : ℤ) : ZMod p) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hd
  have hdisc : ((a^2-4 : ℤ) : K) = (x-y)^2 := by
    push_cast
    rw [← hs]
    linear_combination 4*hxy
  have hχ := congrArg (ZMod.castHom (dvd_refl p) K) (legendreSym.eq_pow p (a^2-4))
  rw [map_intCast, map_pow, map_intCast, hdisc, ← pow_mul] at hχ
  have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ht : 2 * (p/2) + 1 = p := by obtain ⟨k,hk⟩ := hodd; omega
  have hminus : x^p-y^p = (legendreSym p (a^2-4) : K)*(x-y) := by
    rw [hχ, ← pow_succ, ht, ← frobenius_def, ← frobenius_def, ← map_sub, frobenius_def]
  have hplus : x^p+y^p = x+y := by
    rw [← frobenius_def, ← frobenius_def, ← map_add, hs, map_intCast]
  unfold horizon
  rcases legendreSym.eq_one_or_neg_one p hn with he|he
  · rw [he, Int.cast_one] at hminus
    have hfix : x^p = x := by
      apply mul_left_cancel₀ h2
      linear_combination hplus + hminus
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hxy)
    rw [← pow_succ, one_mul, he, show 2 * ((↑p - 1 : ℤ).toNat / 2) + 1 = p by omega, hfix]
  · rw [he, Int.cast_neg, Int.cast_one] at hminus
    have hsw : x^p = y := by
      apply mul_left_cancel₀ h2
      linear_combination hplus + hminus
    rw [he, show 2 * ((↑p - -1 : ℤ).toNat / 2) = p+1 by omega,
        pow_succ, hsw, mul_comm, hxy]

/-- The two order tests with the exact Legendre horizon of the conjecture. -/
theorem order_tests [Fact p.Prime] [CharP K p] (hp : 7 ≤ p)
    (hd : ¬ (p : ℤ) ∣ a^2-4) (hxy : x*y = 1) (hs : x+y = (a : K)) :
    (Distinct V a p (horizon a p) ↔ orderOf x = 2*horizon a p) ∧
    (Distinct U a p (horizon a p) ↔ orderOf x = horizon a p ∧ Odd (horizon a p)) := by
  have h := exact_period hp hd hxy hs
  have hm : 3 ≤ horizon a p := by have := horizon_lower a p hd; omega
  have h2 : (2 : K) ≠ 0 := by
    simpa using mt (CharP.cast_eq_zero_iff K p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  have hne : x ≠ y := by
    intro he
    apply hd
    rw [← CharP.intCast_eq_zero_iff K p]
    push_cast
    rw [← hs]
    linear_combination (x-y)*he + 4*hxy
  exact ⟨V_order hxy hs hm h, U_order hxy hs hne h2 hm h⟩

/-- No hypothesis on chosen roots is needed for this form. -/
theorem joint_classification (a : ℤ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hd : ¬ (p : ℤ) ∣ a^2-4) :
    ∃ x y : AlgebraicClosure (ZMod p), x*y = 1 ∧ x+y = (a : AlgebraicClosure (ZMod p)) ∧
      (Distinct V a p (horizon a p) ↔ orderOf x = 2*horizon a p) ∧
      (Good a p ↔ orderOf x = horizon a p ∧ Odd (horizon a p)) := by
  let F := AlgebraicClosure (ZMod p)
  have h2 : (2 : F) ≠ 0 := by
    simpa using mt (CharP.cast_eq_zero_iff F p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  obtain ⟨x,y,hxy,hs⟩ := inverse_pair (a : F) h2
  obtain ⟨hv,hu⟩ := order_tests hp hd hxy hs
  refine ⟨x,y,hxy,hs,hv, ?_⟩
  rw [← hu]
  constructor
  · rintro ⟨_,_,_,h⟩
    exact h
  · intro h
    have hprime : p.Prime := Fact.out
    exact ⟨hprime, hprime.odd_of_ne_two (by omega), hd, h⟩

theorem disjoint [Fact p.Prime] (hp : 7 ≤ p) (hd : ¬ (p : ℤ) ∣ a^2-4) :
    ¬ (Distinct V a p (horizon a p) ∧ Good a p) := by
  obtain ⟨_,_,_,_,hv,hu⟩ := joint_classification a p hp hd
  rw [hv,hu]
  have := horizon_lower a p hd
  omega


private theorem sign_cast [Fact p.Prime] [CharP K p] (b : ℤ) :
    (legendreSym p b : K) = (b : K) ^ (p/2) := by
  simpa only [map_intCast, map_pow] using
    congrArg (ZMod.castHom (dvd_refl p) K) (legendreSym.eq_pow p b)

/-- Both quadratic characters, evaluated in the splitting field. -/
theorem signs [Fact p.Prime] [CharP K p] (hp : 7 ≤ p)
    (hd : ¬ (p : ℤ) ∣ a^2-4) (hxy : x*y = 1) (hs : x+y = (a : K)) :
    (legendreSym p (a+2) : K) = x^(horizon a p) ∧
    (legendreSym p (2-a) : K) = (-1 : K)^(horizon a p) * x^(horizon a p) := by
  have hn : ((a^2-4 : ℤ) : ZMod p) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hd
  have hx := left_ne_zero_of_mul_eq_one hxy
  have hq : (x+1)^2 = ((a+2 : ℤ) : K)*x := by
    push_cast
    rw [← hs]
    linear_combination -hxy
  have hx1 : x+1 ≠ 0 := by
    intro he
    have hu := (mul_eq_zero.mp (hq.symm.trans (by rw [he]; simp))).resolve_right hx
    apply hd
    rw [← CharP.intCast_eq_zero_iff K p, show a^2-4=(a+2)*(a-2) by ring,
        Int.cast_mul, hu, zero_mul]
  have hodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ht : 2 * (p/2) + 1 = p := by obtain ⟨k,hk⟩ := hodd; omega
  have ht' : x^p+1 = (legendreSym p (a+2) : K)*x^(p/2)*(x+1) := by
    rw [sign_cast, ← mul_pow, ← hq, ← pow_mul, ← pow_succ, ht, ← frobenius_def,
        ← frobenius_def, map_add, map_one]
  have hper := exact_period hp hd hxy hs
  have hprod : (legendreSym p (a+2) : K) * x^(horizon a p) = 1 ∧
      (legendreSym p (a+2) : K) * (legendreSym p (2-a) : K) = (-1 : K)^(horizon a p) := by
    rw [← Int.cast_mul, ← legendreSym.mul, show (a+2)*(2-a) = (-1)*(a^2-4) by ring,
        legendreSym.mul, Int.cast_mul, sign_cast (-1), Int.cast_neg, Int.cast_one]
    rcases legendreSym.eq_one_or_neg_one p hn with he|he
    · have hm : horizon a p = p/2 := by unfold horizon; rw [he]; omega
      have hfix : x^p = x := by
        calc
          x^p = x^(2*horizon a p + 1) := by rw [hm,ht]
          _ = x := by rw [pow_succ,hper,one_mul]
      rw [hm, he, Int.cast_one, mul_one]
      refine ⟨?_,rfl⟩
      apply mul_right_cancel₀ hx1
      rw [← ht', hfix, one_mul]
    · have hm : horizon a p = p/2+1 := by unfold horizon; rw [he]; omega
      have hsw : x^p*x = 1 := by
        rw [← pow_succ, show p+1 = 2*horizon a p by omega, hper]
      rw [hm, he, Int.cast_neg, Int.cast_one, pow_succ (-1 : K)]
      refine ⟨?_,rfl⟩
      apply mul_right_cancel₀ hx1
      linear_combination -x*ht' + hsw
  have hu : (legendreSym p (a+2) : K) = x^(horizon a p) := by
    apply mul_right_cancel₀ (pow_ne_zero _ hx)
    rw [hprod.1, ← pow_add, ← two_mul, hper]
  refine ⟨hu, ?_⟩
  rw [← hprod.2, mul_right_comm, hprod.1, one_mul]


/-- The square obstructions in Sun's statement, without any density hypothesis. -/
theorem quadratic_necessary [Fact p.Prime] (hp : 7 ≤ p) (hd : ¬ (p : ℤ) ∣ a^2-4) :
    (Distinct V a p (horizon a p) → ¬ IsSquare ((a+2 : ℤ) : ZMod p)) ∧
    (Good a p → IsSquare ((a+2 : ℤ) : ZMod p) ∧ ¬ IsSquare ((2-a : ℤ) : ZMod p)) := by
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨x,y,hxy,hs,hv,hu⟩ := joint_classification a p hp hd
  obtain ⟨h₁,h₂⟩ := signs hp hd hxy hs
  have hn : ((a^2-4 : ℤ) : ZMod p) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hd
  rw [show a^2-4 = (a+2)*(a-2) by ring, Int.cast_mul] at hn
  have ha := left_ne_zero_of_mul hn
  have hb : ((2-a : ℤ) : ZMod p) ≠ 0 := by
    rw [show 2-a = -(a-2) by ring, Int.cast_neg]
    exact neg_ne_zero.mpr (right_ne_zero_of_mul hn)
  have hh : (1 : F) ≠ -1 := by
    have h2 : (2 : F) ≠ 0 := by
      simpa using mt (CharP.cast_eq_zero_iff F p 2).mp
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
    intro he
    apply h2
    linear_combination he
  have hm : 0 < horizon a p := by have := horizon_lower a p hd; omega
  rw [hv, hu, ← legendreSym.eq_one_iff p ha, ← legendreSym.eq_one_iff p hb]
  constructor
  · intro h he
    rw [he, Int.cast_one, halfway hm h] at h₁
    exact hh h₁
  · rintro ⟨h,ho⟩
    have hpow : x^horizon a p = 1 := h ▸ pow_orderOf_eq_one x
    rw [hpow] at h₁
    rw [ho.neg_one_pow, hpow, mul_one] at h₂
    constructor
    · rcases legendreSym.eq_one_or_neg_one p ha with he|he
      · exact he
      · rw [he,Int.cast_neg,Int.cast_one] at h₁
        exact (hh h₁.symm).elim
    · intro he
      rw [he,Int.cast_one] at h₂
      exact hh h₂

#print axioms quadratic_necessary
#print axioms signs
#print axioms U_pair
#print axioms V_pair
#print axioms exact_period
#print axioms order_tests
#print axioms joint_classification
#print axioms disjoint

end Sun

/-!
# Local form of the cubic obstruction

In the square class 2 − a = 3c², distinctness forces 3 ∣ m.
It then rules out every cubic trace b³ − 3b in the residue field.
-/

namespace Sun

variable {p : ℕ} [Fact p.Prime] {a : ℤ}

private theorem split_or_inert (hp : 7 ≤ p) (hd : ¬ (p : ℤ) ∣ a^2-4) :
    p = 2 * horizon a p + 1 ∨ p + 1 = 2 * horizon a p := by
  have hn : ((a^2-4 : ℤ) : ZMod p) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hd
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  unfold horizon
  rcases legendreSym.eq_one_or_neg_one p hn with h | h <;> omega

private theorem no_cubic_trace {K : Type*} [Field K] [CharP K p] [IsAlgClosed K]
    (hp : 7 ≤ p) (hd : ¬ (p : ℤ) ∣ a^2-4) (h2 : (2 : K) ≠ 0)
    (hi : Distinct U a p (horizon a p)) (h3 : 3 ∣ horizon a p)
    (b : ℤ) (hb : (a : K) = (b : K)^3 - 3*b) : False := by
  obtain ⟨e,f,hef,hs⟩ := inverse_pair (b : K) h2
  have hxy : e^3*f^3 = 1 := by rw [← mul_pow, hef, one_pow]
  have hsum : e^3+f^3 = (a : K) := by
    rw [hb, ← hs]
    linear_combination -3*(e+f)*hef
  have hord := ((order_tests hp hd hxy hsum).2.mp hi).1
  have hne : e^3 ≠ f^3 := by
    intro he
    apply hd
    rw [← CharP.intCast_eq_zero_iff K p]
    push_cast
    rw [← hsum]
    linear_combination (e^3-f^3)*he + 4*hxy
  have hper := exact_period hp hd hxy hsum
  have he : e^(2*horizon a p) = 1 := by
    rcases split_or_inert hp hd with hspl | hin
    · have hfix : (e^3)^p = e^3 := by rw [hspl, pow_succ, hper, one_mul]
      rw [pow_right_comm] at hfix
      rcases frobenius_pair b p hef hs with he | hf
      · apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hef)
        rw [← pow_succ, ← hspl, he, one_mul]
      · rw [hf] at hfix
        exact (hne hfix.symm).elim
    · have hsw : (e^3)^p = f^3 := by
        apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hxy)
        rw [hxy, mul_comm, ← pow_succ, hin, hper]
      rw [pow_right_comm] at hsw
      rcases frobenius_pair b p hef hs with he | hf
      · rw [he] at hsw
        exact (hne hsw).elim
      · rw [← hin, pow_succ, hf, mul_comm, hef]
  obtain ⟨k,hk⟩ := h3
  have hshort : (e^3)^(2*k) = 1 := by rw [← pow_mul, show 3*(2*k) = 2*horizon a p by omega, he]
  have hlow := horizon_lower a p hd
  have hdiv := orderOf_dvd_of_pow_eq_one hshort
  rw [hord] at hdiv
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdiv

/-- Lemma 3. Both c and the excluded b range over the entire residue field. -/
theorem local_obstruction (hp : 7 ≤ p) (hg : Good a p)
    (c : ZMod p) (hc : 2 - (a : ZMod p) = 3*c^2) :
    3 ∣ horizon a p ∧ ∀ b : ZMod p, (a : ZMod p) ≠ b^3 - 3*b := by
  let F := AlgebraicClosure (ZMod p)
  let φ := ZMod.castHom (dvd_refl p) F
  obtain ⟨_, _, hd, hi⟩ := hg
  have hsmall (i : ℕ) (hi : 0 < i) (hi' : i < p) : (i : F) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff F p i).mp (Nat.not_dvd_of_pos_of_lt hi hi')
  have h2 : (2 : F) ≠ 0 := by simpa using hsmall 2 (by decide) (by omega)
  have h3 : (3 : F) ≠ 0 := by simpa using hsmall 3 (by decide) (by omega)
  have lift (z : ZMod p) : φ z = ((z.val : ℤ) : F) := by
    rw [Int.cast_natCast, ← map_natCast φ, ZMod.natCast_zmod_val]
  have hc' : (a : F) = 2-3*((c.val : ℤ) : F)^2 := by
    have h := congrArg φ hc
    rw [map_sub, map_ofNat, map_intCast, map_mul, map_ofNat, map_pow, lift] at h
    linear_combination -h
  have hn : ((c.val : ℤ) : F) ≠ 0 := by
    intro he
    apply hd
    rw [← CharP.intCast_eq_zero_iff F p]
    push_cast
    rw [hc']
    rw [he]
    norm_num
  obtain ⟨x,y,hxy,hs⟩ := inverse_pair (a : F) h2
  have ht := (order_tests hp hd hxy hs).2.mp hi
  have hx : x^horizon a p = 1 := ht.1 ▸ pow_orderOf_eq_one x
  have hper := exact_period hp hd hxy hs
  have hspl : (p = 2*horizon a p+1 ∧ x^p=x) ∨ (p+1 = 2*horizon a p ∧ x^p=y) := by
    rcases split_or_inert hp hd with h|h
    · refine .inl ⟨h, ?_⟩
      calc
        x^p = x^(2*horizon a p+1) := congrArg (fun i : ℕ => x^i) h
        _ = x := by rw [pow_succ, hper, one_mul]
    · refine .inr ⟨h, ?_⟩
      apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hxy)
      rw [hxy, mul_comm, ← pow_succ, h, hper]
  have hdiv := odd_obstruction (c.val : ℤ) hn h2 h3 hxy (hs.trans hc') hspl ht.2 hx
  refine ⟨hdiv, ?_⟩
  intro b hb
  apply no_cubic_trace hp hd h2 hi hdiv (b.val : ℤ)
  have h := congrArg φ hb
  rw [map_intCast, map_sub, map_pow, map_mul, map_ofNat, lift] at h
  exact h

#print axioms local_obstruction

end Sun
