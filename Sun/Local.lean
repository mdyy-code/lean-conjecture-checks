module

public import Sun.Order

@[expose] public section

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
