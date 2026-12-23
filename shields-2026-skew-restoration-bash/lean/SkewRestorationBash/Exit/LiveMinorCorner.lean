/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorBoard
import SkewRestorationBash.Exit.CellsNativeBoard

/-!
# The deleted entry of a live inverse is nonzero when the minor board is feasible

For a live board `(r, c, V)` of the physical raw matrix and slots `t, bot`, the entry `V bot t` is
nonzero as soon as some board with a left inverse has the flags of the minor (row `t` and column
`bot` deleted).  No second window is needed: the board may come from nonnegative prefix height.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The deleted entry is nonzero when the minor's flag lists are those of a board with a left
inverse. -/
theorem live_minor_corner_ne_zero {d : ℕ} {s : Type} [Fintype s] [DecidableEq s]
    (r c : s ↪ Fin d) (V : Matrix s s CohField)
    (iAB : (physicalRawMatrix d).submatrix r c * V = 1) (t bot : s)
    {I' C' : Type} [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']
    (r₀ : I' ↪ Fin d) (c₀ : C' ↪ Fin d) (V₀ : Matrix C' I' CohField)
    (hrr : Set.range (rowsWithout r t) = Set.range r₀)
    (hcc : Set.range (colsWithout c bot) = Set.range c₀)
    (hVA : V₀ * (physicalRawMatrix d).submatrix r₀ c₀ = 1) :
    V bot t ≠ 0 :=
  corner_ne_zero_of_minor_kernel ((physicalRawMatrix d).submatrix r c) V iAB t bot
    (fun u hu => kernel_trivial_of_range (physicalRawMatrix d) (rowsWithout r t)
      (colsWithout c bot) r₀ c₀ V₀ hrr hcc hVA u hu)

/-- **The deleted entry of a live inverse is nonzero when the minor has nonnegative prefix
height.**  The flag lists are those of the live board `r, c` with row `t` and column `bot` deleted;
the board comes from `exists_native_board_of_prefix`. -/
theorem live_minor_corner_ne_zero_of_prefix {w : ℕ} {s : Type} [Fintype s] [DecidableEq s]
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (iAB : (physicalRawMatrix (w + 1)).submatrix r c * V = 1) (t bot : s)
    (hheight : ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height
      ((Finset.univ.image fun i => ((r i).val : ℤ)).erase ((r t).val : ℤ))
      ((Finset.univ.image fun i => ((c i).val : ℤ)).erase ((c bot).val : ℤ)) l) :
    V bot t ≠ 0 := by
  classical
  set X₀ : Finset ℤ := Finset.univ.image fun i => ((r i).val : ℤ) with hX₀
  set Y₀ : Finset ℤ := Finset.univ.image fun i => ((c i).val : ℤ) with hY₀
  have hrinj : Function.Injective fun i => ((r i).val : ℤ) := fun a b h => by
    have h' : ((r a).val : ℤ) = ((r b).val : ℤ) := h
    exact r.injective (Fin.ext (Nat.cast_injective h'))
  have hcinj : Function.Injective fun i => ((c i).val : ℤ) := fun a b h => by
    have h' : ((c a).val : ℤ) = ((c b).val : ℤ) := h
    exact c.injective (Fin.ext (Nat.cast_injective h'))
  have htX : ((r t).val : ℤ) ∈ X₀ := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have hbY : ((c bot).val : ℤ) ∈ Y₀ := Finset.mem_image.mpr ⟨bot, Finset.mem_univ _, rfl⟩
  have hsq : (X₀.erase ((r t).val : ℤ)).card = (Y₀.erase ((c bot).val : ℤ)).card := by
    rw [Finset.card_erase_of_mem htX, Finset.card_erase_of_mem hbY, hX₀, hY₀,
      Finset.card_image_of_injective _ hrinj, Finset.card_image_of_injective _ hcinj]
  have hXb : ∀ i ∈ X₀.erase ((r t).val : ℤ), 0 ≤ i ∧ i ≤ w := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hi)
    have := (r k).isLt
    exact ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.mp this⟩
  have hYb : ∀ i ∈ Y₀.erase ((c bot).val : ℤ), 0 ≤ i ∧ i ≤ w := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hi)
    have := (c k).isLt
    exact ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.mp this⟩
  obtain ⟨B, hB⟩ := exists_native_board_of_prefix _ _ hsq hXb hYb hheight
  refine live_minor_corner_ne_zero r c V iAB t bot (Function.Embedding.subtype (· ∈ B.rows))
    (Function.Embedding.subtype (· ∈ B.cols)) B.inverse ?_ ?_ B.inverse_mul_raw
  · have hrange : ∀ x : Fin (w + 1), x ∈ Set.range (rowsWithout r t) ↔ x ∈ B.rows := by
      intro x
      rw [mem_range_rowsWithout, (hB x).1, Finset.mem_erase, hX₀, Finset.mem_image]
      constructor
      · rintro ⟨⟨k, hk⟩, hne⟩
        refine ⟨fun h => hne ?_, k, Finset.mem_univ _, by rw [hk]⟩
        exact Fin.ext (by exact_mod_cast h)
      · rintro ⟨hne, k, -, hk⟩
        have hkx : r k = x := Fin.ext (by exact_mod_cast hk)
        exact ⟨⟨k, hkx⟩, fun h => hne (by rw [h])⟩
    ext x
    rw [hrange x]
    simp
  · have hrange : ∀ x : Fin (w + 1), x ∈ Set.range (colsWithout c bot) ↔ x ∈ B.cols := by
      intro x
      rw [mem_range_colsWithout, (hB x).2, Finset.mem_erase, hY₀, Finset.mem_image]
      constructor
      · rintro ⟨⟨k, hk⟩, hne⟩
        refine ⟨fun h => hne ?_, k, Finset.mem_univ _, by rw [hk]⟩
        exact Fin.ext (by exact_mod_cast h)
      · rintro ⟨hne, k, -, hk⟩
        have hkx : c k = x := Fin.ext (by exact_mod_cast hk)
        exact ⟨⟨k, hkx⟩, fun h => hne (by rw [h])⟩
    ext x
    rw [hrange x]
    simp

end SkewRestorationBash
