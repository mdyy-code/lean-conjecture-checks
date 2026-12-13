module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace NaiveWald

variable {N e k d : ℕ}

/-- Allocate d units across N rows.  The chosen and the unchosen entries lie
on opposite sides of the threshold t, with ties permitted on either side. -/
theorem greedy (z : Fin N → ℝ) (hz : ∀ i, 0 ≤ z i)
    (c : ℕ) (W : ℕ → ℝ) (hzero : W 0 = 0)
    (hpos : ∀ j, 0 < W (j + 1))
    (hmono : ∀ j, j < c → W j ≤ W (j+1))
    (hd : d ≤ N * c) :
    ∃ (β : Fin N → ℕ) (t : ℝ), (∑ i, β i) = d ∧ 0 ≤ t ∧
      (∀ i, β i ≤ c) ∧ (∀ i, t * W (β i) ≤ z i) ∧
      (∀ i, β i < c → z i ≤ t * W (β i + 1)) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0, ∑ i, z i / W (0+1), by simp,
      sum_nonneg (fun i _ => div_nonneg (hz i) (hpos 0).le),
      fun _ => Nat.zero_le _, ?_, ?_⟩
    · intro i
      simpa [hzero] using hz i
    · intro i _
      exact (div_le_iff₀ (hpos 0)).mp
        (single_le_sum (f := fun j => z j / W (0+1))
          (fun j _ => div_nonneg (hz j) (hpos 0).le) (mem_univ i))
  | succ d ih =>
    obtain ⟨β, t, hb, ht, hcap, hlo, hhi⟩ := ih (by omega)
    let S := univ.filter (fun i => β i < c)
    have hs : S.Nonempty := by
      by_contra h
      have heq : ∀ i, β i = c := by
        intro i
        exact le_antisymm (hcap i) (le_of_not_gt
          (fun hi => h ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩))
      simp [heq] at hb
      omega
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun i => z i / W (β i + 1)) hs
    have hjc : β j < c := (mem_filter.mp hj).2
    let u := z j / W (β j + 1)
    have hu : 0 ≤ u := div_nonneg (hz j) (hpos _).le
    have hut : u ≤ t := (div_le_iff₀ (hpos _)).mpr (hhi j hjc)
    have huj : u * W (β j + 1) = z j := div_mul_cancel₀ _ (hpos _).ne'
    refine ⟨fun i => β i + if i = j then 1 else 0, u, ?_, hu, ?_, ?_, ?_⟩
    · simp [sum_add_distrib, hb]
    · intro i
      by_cases hij : i = j
      · simpa [hij] using Nat.succ_le_of_lt hjc
      · simpa [hij] using hcap i
    · intro i
      by_cases hij : i = j
      · simpa [hij] using huj.le
      · have hn : 0 ≤ W (β i) := by
          cases β i with
          | zero => exact hzero.ge
          | succ n => exact (hpos n).le
        simpa [hij] using (mul_le_mul_of_nonneg_right hut hn).trans (hlo i)
    · intro i hi
      by_cases hij : i = j
      · simp [hij] at hi ⊢
        exact huj.ge.trans (mul_le_mul_of_nonneg_left (hmono _ hi) hu)
      · simp [hij] at hi ⊢
        exact (div_le_iff₀ (hpos _)).mp
          (hmax i (mem_filter.mpr ⟨mem_univ i, hi⟩))

/-- A row estimate on the selected support, and a residual estimate off it,
give the desired bound for every subset of size at most e. -/
theorem sum_estimate {z : Fin N → ℝ} {β : Fin N → ℕ} {t p H : ℝ}
    (F : Finset (Fin N)) (hF : F.card ≤ e) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hb : (∑ i, (β i : ℝ)) = e * p)
    (hlo : ∀ i, t * β i ≤ z i)
    (hrow : ∀ i, H * (z i / (β i + 1 : ℝ)) ≤ (z i - t * β i) + t * p) :
    H * (∑ i ∈ F, z i / (β i + 1 : ℝ)) ≤ ∑ i, z i := by
  rw [Finset.mul_sum]
  refine (sum_le_sum (s := F) (fun i _ => hrow i)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun i => z i - t * β i)
    (subset_univ F) (fun i _ _ => sub_nonneg.mpr (hlo i))
  have hc : (F.card : ℝ) ≤ e := by exact_mod_cast hF
  refine (add_le_add hs (mul_le_mul_of_nonneg_right hc (mul_nonneg ht hp))).trans ?_
  rw [sum_sub_distrib, ← Finset.mul_sum, hb]
  exact le_of_eq (by ring)

/-- The allocation needed for the integral conjectural bound. -/
theorem allocation (z : Fin N → ℝ) (hz : ∀ i, 0 ≤ z i) (he : e ≤ N) (k : ℕ) :
    ∃ β : Fin N → ℕ, (∑ i, β i) = e * k ∧ ∀ F : Finset (Fin N), F.card ≤ e →
      (k + 1 : ℝ) * (∑ i ∈ F, z i / (β i + 1 : ℝ)) ≤ ∑ i, z i := by
  obtain ⟨β,t,hb,ht,hcap,hlo,hhi⟩ :=
    greedy z hz k (fun j => (j : ℝ)) (by simp) (by intro j; positivity)
      (by intro j _; simp) (Nat.mul_le_mul_right k he)
  refine ⟨β, hb, fun F hF => sum_estimate (p := k) F hF ht (by positivity)
    (by rw [← Nat.cast_sum, hb, Nat.cast_mul]) hlo ?_⟩
  intro i
  let v := z i / (β i + 1 : ℝ)
  have hv : v * (β i + 1 : ℝ) = z i := div_mul_cancel₀ _ (by positivity)
  change (k + 1 : ℝ) * v ≤ _
  rcases (hcap i).eq_or_lt with h | h
  · rw [← h]
    linarith only [hv]
  · have hv' : v ≤ t := (div_le_iff₀ (by positivity : 0 < (β i + 1 : ℝ))).mpr
      (by simpa using hhi i h)
    have hc : (β i : ℝ) ≤ k := by exact_mod_cast h.le
    linarith only [hv, mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr hc)]

/-- Combinatorial form of Conjecture 4.24. For a monomial of exponent z
in the mth naive power, take k = (α(I)-1)/e. Each test exponent β misses
some irreducible component F, whose generators have exponents > β there. -/
theorem conjecture {z : Fin N → ℝ} (hz : ∀ i, 0 ≤ z i)
    (he : e ≤ N) {m : ℝ}
    (h : ∀ β : Fin N → ℕ, (∑ i, β i) = e * k →
      ∃ F : Finset (Fin N), F.card ≤ e ∧
        m ≤ ∑ i ∈ F, z i / (β i + 1 : ℝ)) :
    (k + 1 : ℝ) * m ≤ ∑ i, z i := by
  obtain ⟨β,hb,hF⟩ := allocation z hz he k
  obtain ⟨F,hc,hm⟩ := h β hb
  exact (mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ k + 1)).trans (hF F hc)

end NaiveWald
