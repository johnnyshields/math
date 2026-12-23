/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Entry.BandBlock

/-!
# The port cofactor and the cap minors are nonzero

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`: "Fix any connected span-`u` component prime
`f = c_f h_u + d_f`.  Localize `c_f ≠ 0`"; `lem:coincident-reader`: "the cap contact coefficient at
`τ` is `φ` divided by a nonzero cap minor").

A band block has rows `ξ_0 = u > ξ_1 > ⋯ > ξ_k` and columns `ζ_0 > ⋯ > ζ_k = 0` with
`ζ_i < ξ_i` (no empty row) and `ζ_i ≤ ξ_{i+1}` (consecutive rows overlap).  Its entry `h_u` sits at
`(0, k)` only.

* `det_ne_zero_of_dominates`: a Jacobi–Trudi determinant `det (h_{ξ_i - ζ_j})` on injective, not
  necessarily sorted lists with `ζ ≥ 0` is nonzero as soon as, for every column value `c`, at
  least as many rows as columns are `≥ c`.  Sorting both lists changes the determinant by a sign,
  and the counting condition is exactly the interlacing of the sorted lists (`betaDet_ne_zero`).
* `port_minor_ne_zero`: the cofactor of `h_u`, the minor without row `0` and column `k`.
* `cap_row_minor_ne_zero`: row `0` (label `u`) replaced by a row `τ ∉ ξ`, `ζ_k ≤ τ ≤ u`: the minor
  `κ_R / ρ` of the top cap.
* `cap_col_minor_ne_zero`: column `k` (label `0`) replaced by a column `τ ∉ ζ`, `τ ≤ u`: the minor
  `κ_L / ρ` of the bottom cap.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace BandMinors

open Finset

variable {k : ℕ}

/-- A strictly decreasing reordering of an injective list. -/
theorem exists_strictAnti_perm {n : ℕ} {f : Fin n → ℤ} (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), StrictAnti (f ∘ σ) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort f), ?_⟩
  refine Antitone.strictAnti_of_injective (fun a b hab => ?_) (hf.comp (Equiv.injective _))
  simp only [Function.comp_apply, Equiv.coe_trans]
  exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hab)

/-- In a strictly decreasing list, exactly `t + 1` entries are at least the entry `t`. -/
theorem card_ge_entry {n : ℕ} {s : Fin n → ℤ} (hs : StrictAnti s) (t : Fin n) :
    (univ.filter fun i => s t ≤ s i).card = t + 1 := by
  have : (univ.filter fun i => s t ≤ s i) = Iic t := by
    ext i; simp [hs.le_iff_ge]
  rw [this, Fin.card_Iic]

/-- Counting through a reordering. -/
theorem card_comp_perm {n : ℕ} (f : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (c : ℤ) :
    (univ.filter fun i => c ≤ f (σ i)).card = (univ.filter fun i => c ≤ f i).card := by
  refine card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun _ _ _ _ h => σ.injective h)
    fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩

/-- **The dominance criterion.**  A Jacobi–Trudi determinant on injective lists with nonnegative
columns is nonzero when every column value is dominated: at least as many rows as columns are at
least that value. -/
theorem det_ne_zero_of_dominates {ξ ζ : Fin (k + 1) → ℤ} (hξ : Function.Injective ξ)
    (hζ : Function.Injective ζ) (hz : ∀ j, 0 ≤ ζ j)
    (hdom : ∀ j, (univ.filter fun j' => ζ j ≤ ζ j').card ≤
      (univ.filter fun i => ζ j ≤ ξ i).card) :
    (Matrix.of fun i j => SkewGluing.hh (ξ i - ζ j)).det ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_strictAnti_perm hξ
  obtain ⟨π, hπ⟩ := exists_strictAnti_perm hζ
  have hle : ∀ t, (ζ ∘ π) t ≤ (ξ ∘ σ) t := by
    intro t
    by_contra hc
    replace hc := lt_of_not_ge hc
    have h1 := hdom (π t)
    have e1 : (univ.filter fun j' => ζ (π t) ≤ ζ j').card = t + 1 := by
      rw [← card_comp_perm ζ π]; exact card_ge_entry hπ t
    have e2 : (univ.filter fun i => ζ (π t) ≤ ξ i).card ≤ t := by
      rw [← card_comp_perm ξ σ]
      calc (univ.filter fun i => ζ (π t) ≤ ξ (σ i)).card ≤ (Iio t).card := by
            refine card_le_card fun i hi => ?_
            simp only [mem_filter, mem_univ, true_and] at hi
            simp only [mem_Iio]
            by_contra h'
            replace h' := le_of_not_gt h'
            have := hσ.antitone h'
            simp only [Function.comp_apply] at this hc
            omega
        _ = t := Fin.card_Iio t
    omega
  have hne := betaDet_ne_zero hσ hπ (fun j => hz _) hle
  unfold CornerGluing.betaDet at hne
  intro h0
  apply hne
  have e : (Matrix.of fun i j : Fin (k + 1) => SkewGluing.hh ((ξ ∘ σ) i - (ζ ∘ π) j)) =
      ((Matrix.of fun i j => SkewGluing.hh (ξ i - ζ j)).submatrix σ id).submatrix id π := by
    ext i j; rfl
  rw [show (CornerGluing.hh : ℤ → _) = SkewGluing.hh from rfl, e, Matrix.det_permute',
    Matrix.det_permute, h0]
  ring

variable {ξ ζ : Fin (k + 1) → ℤ}

/-- **The port cofactor is nonzero**: the minor of a band block without its port row `0` and
port column `k`. -/
theorem port_minor_ne_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ∀ j, 0 ≤ ζ j)
    (hov : ∀ i : Fin k, ζ i.castSucc ≤ ξ i.succ) (hk : 1 ≤ k) :
    (Matrix.of fun i j : Fin k => SkewGluing.hh (ξ i.succ - ζ j.castSucc)).det ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := betaDet_ne_zero (ξ := fun i => ξ i.succ) (ζ := fun j => ζ j.castSucc)
    (fun a b h => hξ (Fin.succ_lt_succ_iff.mpr h))
    (fun a b h => hζ (Fin.castSucc_lt_castSucc_iff.mpr h))
    (fun j => hz _) hov
  exact this

/-- **The top cap minor is nonzero**: the port row `0` replaced by a row `τ` not among the rows,
with `ζ_k ≤ τ`. -/
theorem cap_row_minor_ne_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ∀ j, 0 ≤ ζ j)
    (hlt : ∀ i, ζ i < ξ i) (hov : ∀ i : Fin k, ζ i.castSucc ≤ ξ i.succ) {τ : ℤ}
    (hτ : ∀ i, ξ i ≠ τ) (hτk : ζ (Fin.last k) ≤ τ) :
    (Matrix.of fun i j => SkewGluing.hh (Function.update ξ 0 τ i - ζ j)).det ≠ 0 := by
  refine det_ne_zero_of_dominates ?_ hζ.injective hz fun j => ?_
  · intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · rw [ha, hb]
    · subst ha; simp only [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hτ b)
    · subst hb; simp only [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hτ a)
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hξ.injective hab
  rw [card_ge_entry hζ j]
  by_cases hj : (j : ℕ) < k
  · -- the rows `1, …, j + 1`
    calc (j : ℕ) + 1 = (Ioc (0 : Fin (k + 1)) ⟨j + 1, by omega⟩).card := by
          rw [Fin.card_Ioc]; simp
      _ ≤ _ := by
          refine card_le_card fun i hi => ?_
          simp only [mem_Ioc, Fin.le_def, Fin.lt_def] at hi
          simp only [mem_filter, mem_univ, true_and]
          have hi0 : i ≠ 0 := fun h => by rw [h] at hi; simp at hi
          rw [Function.update_of_ne hi0]
          have h1 := hov ⟨j, hj⟩
          have h2 : ξ ⟨j + 1, by omega⟩ ≤ ξ i := hξ.antitone (Fin.le_def.mpr (by simp; omega))
          simp only [Fin.castSucc_mk, Fin.succ_mk] at h1
          exact le_trans (by exact h1) h2
  · -- all the rows
    have hjk : j = Fin.last k := Fin.ext (by simp; omega)
    subst hjk
    calc ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = (univ : Finset (Fin (k + 1))).card := by simp
      _ ≤ _ := by
          refine card_le_card fun i _ => ?_
          simp only [mem_filter, mem_univ, true_and]
          by_cases hi0 : i = 0
          · rw [hi0, Function.update_self]; exact hτk
          · rw [Function.update_of_ne hi0]
            exact le_trans (hζ.antitone (Fin.le_last i)) (hlt i).le

/-- **The bottom cap minor is nonzero**: the port column `k` replaced by a column `τ` not among the
columns, with `0 ≤ τ ≤ ξ_0`. -/
theorem cap_col_minor_ne_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ∀ j, 0 ≤ ζ j)
    (hov : ∀ i : Fin k, ζ i.castSucc ≤ ξ i.succ) {τ : ℤ}
    (hτ : ∀ j, ζ j ≠ τ) (hτ0 : 0 ≤ τ) (hτu : τ ≤ ξ 0) :
    (Matrix.of fun i j => SkewGluing.hh (ξ i - Function.update ζ (Fin.last k) τ j)).det ≠ 0 := by
  set ζ' := Function.update ζ (Fin.last k) τ with hζ'
  have hinj : Function.Injective ζ' := by
    intro a b hab
    by_cases ha : a = Fin.last k <;> by_cases hb : b = Fin.last k
    · rw [ha, hb]
    · subst ha; simp only [ζ', Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hτ b)
    · subst hb; simp only [ζ', Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hτ a)
    · simp only [ζ', Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hζ.injective hab
  refine det_ne_zero_of_dominates hξ.injective hinj (fun j => ?_) fun j => ?_
  · by_cases hj : j = Fin.last k
    · rw [hζ', hj, Function.update_self]; exact hτ0
    · rw [hζ', Function.update_of_ne hj]; exact hz j
  -- the number `c₀` of old columns at least the value, and the rows `0, …, c₀`
  set c := ζ' j
  set S := (univ.filter fun j' : Fin (k + 1) => j' ≠ Fin.last k ∧ c ≤ ζ j')
  have hS : (univ.filter fun j' => c ≤ ζ' j').card ≤ S.card + 1 := by
    calc (univ.filter fun j' => c ≤ ζ' j').card ≤ (insert (Fin.last k) S).card := by
          refine card_le_card fun j' hj' => ?_
          simp only [mem_filter, mem_univ, true_and] at hj'
          by_cases h : j' = Fin.last k
          · exact mem_insert.mpr (Or.inl h)
          · refine mem_insert.mpr (Or.inr ?_)
            simp only [S, mem_filter, mem_univ, true_and]
            rw [hζ', Function.update_of_ne h] at hj'
            exact ⟨h, hj'⟩
      _ ≤ S.card + 1 := card_insert_le _ _
  -- the old columns at least `c` are an initial segment `0, …, s - 1`, `s ≤ k`
  set s := S.card
  have hSeg : ∀ j' : Fin (k + 1), j' ∈ S ↔ (j' : ℕ) < s := by
    have key : S = (univ.filter fun j' : Fin (k + 1) => (j' : ℕ) < s) := by
      have hdown : ∀ a b : Fin (k + 1), a ≤ b → b ∈ S → a ∈ S := by
        intro a b hab hb
        simp only [S, mem_filter, mem_univ, true_and] at hb ⊢
        refine ⟨fun h => hb.1 (Fin.ext ?_), le_trans hb.2 (hζ.antitone hab)⟩
        have h1 := Fin.le_def.mp hab
        have h2 := b.2
        rw [h] at h1
        simp only [Fin.val_last] at h1 ⊢
        omega
      have hnl : ∀ b ∈ S, (b : ℕ) < k := fun b hb => by
        simp only [S, mem_filter, mem_univ, true_and] at hb
        have := b.2
        rcases Nat.lt_or_ge (b : ℕ) k with h | h
        · exact h
        · exact absurd (Fin.ext (by simp; omega)) hb.1
      -- a down-closed set of `Fin (k + 1)` is an initial segment of its own size
      ext a
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        have : (Iic a) ⊆ S := fun b hb => hdown b a (mem_Iic.mp hb) ha
        have := card_le_card this
        rw [Fin.card_Iic] at this
        omega
      · intro ha
        by_contra hna
        have : S ⊆ Iio a := fun b hb => by
          rw [mem_Iio]; by_contra h; exact hna (hdown a b (le_of_not_gt h) hb)
        have := card_le_card this
        rw [Fin.card_Iio] at this
        omega
    intro j'
    rw [key]; simp
  have hsk : s ≤ k := by
    by_contra h
    have := (hSeg (Fin.last k)).mpr (by simp; omega)
    simp [S] at this
  -- the rows `0, …, s` are at least `c`
  calc (univ.filter fun j' => c ≤ ζ' j').card ≤ s + 1 := hS
    _ = (Iic (⟨s, by omega⟩ : Fin (k + 1))).card := by rw [Fin.card_Iic]
    _ ≤ _ := by
        refine card_le_card fun i hi => ?_
        simp only [mem_Iic, Fin.le_def] at hi
        simp only [mem_filter, mem_univ, true_and]
        have hξi : ξ ⟨s, by omega⟩ ≤ ξ i := hξ.antitone (Fin.le_def.mpr (by simpa using hi))
        refine le_trans ?_ hξi
        rcases Nat.eq_zero_or_pos s with hs0 | hs0
        · -- no old column is at least `c`: then `c ≤ ξ_0`
          by_cases hj : j = Fin.last k
          · simp only [c, hζ', hj, Function.update_self]
            simpa [hs0] using hτu
          · have : j ∈ S := by simp [S, hj, c, hζ']
            rw [hSeg] at this; omega
        · -- the old column `s - 1` is at least `c`, and overlaps the row `s`
          have hm : (⟨s - 1, by omega⟩ : Fin (k + 1)) ∈ S := (hSeg _).mpr (by simp; omega)
          simp only [S, mem_filter, mem_univ, true_and] at hm
          have h1 := hov ⟨s - 1, by omega⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk, show s - 1 + 1 = s by omega] at h1
          exact le_trans hm.2 h1

end BandMinors

end SkewRibbonPeriod
