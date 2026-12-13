module

public import Sun.Core
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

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
