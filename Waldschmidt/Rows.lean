module

public import Waldschmidt.Equality
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open Finset

namespace NaiveWald

variable {e d : ℕ}

/-- Finiteness of the rows follows from the bound d on each coordinate. -/
noncomputable instance finiteRows (e d : ℕ) : Fintype (Row e d) := by
  let f : Row e d → (Fin e → Fin (d+1)) :=
    fun q i => ⟨q.val i, Nat.lt_succ_of_le ((single_le_sum (f := q.val)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq q.property)⟩
  apply Fintype.ofInjective f
  intro q p heq
  exact Subtype.ext (funext (fun i => congrArg Fin.val (congrFun heq i)))

/-- The exponent vector of p is excluded by precisely its own row. -/
theorem irredundant (p q : Row e d) :
    (∃ i ∈ rows e d q, weights e d q i ≤ p.val i) ↔ p ≠ q := by
  constructor
  · rintro ⟨i,_,hi⟩ rfl
    exact Nat.not_succ_le_self _ hi
  · intro h
    by_contra! hn
    have hle : ∀ i, p.val i ≤ q.val i := fun i => Nat.le_of_lt_succ (hn i (mem_univ i))
    apply h
    apply Subtype.ext
    funext i
    apply le_antisymm (hle i)
    by_contra! hi
    have hlt := sum_lt_sum (s := univ) (fun j _ => hle j) ⟨i, mem_univ i, hi⟩
    rw [p.property, q.property] at hlt
    exact (lt_irrefl _ hlt)

theorem row_initial (he : 0 < e) (d : ℕ) :
    initial (rows e d) (weights e d) = d+1 := by
  let j : Fin e := ⟨0, he⟩
  let z : Fin e → ℕ := fun i => if i = j then d+1 else 0
  have hz : (∑ i, z i) = d+1 := by simp [z]
  have hm := (row_description (d := d) he z).mpr (by omega)
  have hmem : d+1 ∈ {n : ℕ | ∃ v : Fin e → ℕ,
      contains (rows e d) (weights e d) v ∧ n = ∑ i, v i} :=
    ⟨z, hm, hz.symm⟩
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) hmem) (le_csInf ⟨_,hmem⟩ ?_)
  rintro _ ⟨v,hv,rfl⟩
  exact (row_description he v).mp hv

theorem row_height (he : 0 < e) (d : ℕ) :
    height (rows e d) = e := by
  let j : Fin e := ⟨0, he⟩
  let q : Row e d := ⟨fun i => if i = j then d else 0, by simp⟩
  change height (rows e d) = e
  apply le_antisymm
  · exact Finset.sup_le fun _ _ => by simp [rows]
  · have h : (rows e d q).card ≤ height (rows e d) :=
      Finset.le_sup (f := fun p => (rows e d p).card) (mem_univ q)
    simpa [rows] using h

end NaiveWald
