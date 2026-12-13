module

public import Sun.Main

@[expose] public section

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
