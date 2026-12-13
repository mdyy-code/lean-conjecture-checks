module

public import Waldschmidt.Constant

@[expose] public section

open Finset

namespace NaiveWald

/-- Pure-power rows for the (d+1)st power of a maximal monomial ideal. -/
abbrev Row (e d : ℕ) := {γ : Fin e → ℕ // (∑ i, γ i) = d}

def rows (e d : ℕ) (_ : Row e d) : Finset (Fin e) := univ

def weights (e d : ℕ) (q : Row e d) (i : Fin e) : ℕ := q.val i + 1

variable {e d k r : ℕ}

theorem row_description (he : 0 < e) (z : Fin e → ℕ) :
    contains (rows e d) (weights e d) z ↔ d < ∑ i, z i := by
  constructor
  · intro h
    by_contra! hsum
    let j : Fin e := ⟨0, he⟩
    let γ := fun i => z i + if i = j then d - (∑ i, z i) else 0
    have hg : (∑ i, γ i) = d := by
      simp [γ, sum_add_distrib, Nat.add_sub_of_le hsum]
    obtain ⟨i,_,hi⟩ := h ⟨γ,hg⟩
    change γ i + 1 ≤ z i at hi
    unfold γ at hi
    omega
  · intro h q
    by_contra! hn
    have hle : ∀ i, z i ≤ q.val i := by
      intro i
      exact Nat.le_of_lt_succ (hn i (mem_univ i))
    exact (not_le.mpr h) ((sum_le_sum (fun i _ => hle i)).trans_eq q.property)

private theorem fit (j k : ℕ) :
    (2*k+2-j) * (j+1) ≤ (k+1) * (k+2) := by
  by_cases h : j ≤ 2*k+2
  · have hx : (2*k+2-j) + j = 2*k+2 := Nat.sub_add_cancel h
    rcases le_or_gt j k with hj | hj
    · have hp := Nat.mul_le_mul_left (k+1-j) hj
      have heq : (k+1-j) + j = k+1 := Nat.sub_add_cancel (by omega)
      nlinarith only [hp, heq, hx, congrArg (fun x => x*j) hx,
        congrArg (fun x => x*j) heq, congrArg (fun x => x*k) heq]
    · have hp := Nat.mul_le_mul_left (j-k) (show k+1 ≤ j by omega)
      have heq : j-k + k = j := Nat.sub_add_cancel (by omega)
      nlinarith only [hp, heq, hx, congrArg (fun x => x*j) hx,
        congrArg (fun x => x*j) heq, congrArg (fun x => x*k) heq]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

/-- A small, explicit certificate. No least common multiple is needed. -/
theorem certificate (e k r : ℕ) :
    containsPower (rows e (e*k+r)) (weights e (e*k+r))
      (e * (k+2) - r) (fun _ => (k+1)*(k+2)) := by
  intro q
  refine ⟨fun i => 2*k+2-q.val i, ?_, fun i _ => fit (q.val i) k⟩
  change e * (k+2) - r ≤ ∑ i, (2*k+2-q.val i)
  have hs : (∑ _i : Fin e, (2*k+2)) ≤ (∑ i, (2*k+2-q.val i)) + ∑ i, q.val i := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  rw [q.property, sum_const, card_fin, smul_eq_mul] at hs
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith

/-- The rational bound is attained by the row model of the indicated
power of the maximal monomial ideal. -/
theorem exact_constant (k : ℕ) (hr : r < e) :
    constant (rows e (e*k+r)) (weights e (e*k+r)) = bound e k r := by
  let d := e*k+r
  let F := rows e d
  let w := weights e d
  have he := Nat.zero_lt_of_lt hr
  have hinit : ∀ β : Fin e → ℕ, (∑ i, β i) < d+1 →
      ∃ q, ∀ i ∈ F q, β i < w q i := by
    intro β hβ
    have hn : ¬ contains F w β := by
      rw [show F = rows e d from rfl, show w = weights e d from rfl, row_description he]
      omega
    unfold contains at hn
    push Not at hn
    exact hn
  have hlow : ∀ x ∈ ratios F w, bound e k r ≤ x := by
    rintro _ ⟨m,z,hm,hz,rfl⟩
    have h := (pure_powers F w z (Nat.succ_pos d) le_rfl he
      (fun _ => by simp [F,rows]) hinit hz).1
    have hk : d/e = k := by
      rw [show d = r+e*k by unfold d; omega, Nat.add_mul_div_left _ _ he,
        Nat.div_eq_of_lt hr, zero_add]
    have hrem : d%e = r := by
      have hs := Nat.div_add_mod d e
      rw [hk] at hs
      unfold d at hs ⊢
      omega
    rw [Nat.succ_sub_one, hk, hrem] at h
    exact (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr h
  have hm' : r < e*(k+2) := by
    nlinarith
  have hm := Nat.sub_pos_of_lt hm'
  have hu : bound e k r ∈ ratios F w := by
    refine ⟨_,_,hm,certificate e k r,?_⟩
    rw [sum_const, card_fin, smul_eq_mul, Nat.cast_sub hm'.le]
    push_cast
    have he' : (0:ℝ) < e := by positivity
    unfold bound
    rw [← mul_div_mul_left _ _ he'.ne', mul_sub, mul_div_cancel₀ _ he'.ne']
  exact le_antisymm (csInf_le ⟨_,hlow⟩ hu) (le_csInf ⟨_,hu⟩ hlow)

end NaiveWald
