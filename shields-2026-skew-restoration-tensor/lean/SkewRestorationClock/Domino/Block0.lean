/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Block0.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Domino.NERank
import SkewRestorationClock.Domino.RegisterRank
import SkewRestorationClock.Domino.InitialPeriod

/-!
# The initial block of the finite proper projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`lem:register`: "the true initial proper period").

For a profile `P` with `H_B(w) = 1` (the cut after position `w`), the principal block of the finite
proper projection `projOp` on the window `[0, w + 1)` is `M_{1/U} · L[J,J] · M_{𝓗U}` with `L[J,J]`
a padded inverse of the local square (`block0_factor`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

local notation "oblk" => SkewRestorationClock.Operators.blk

theorem lowerUnit_mulMat {w : ℕ} {K : Type*} [Field K] {g : K⟦X⟧} (hg : constantCoeff g ≠ 0) :
    LowerUnit (mulMat w g) := by
  refine ⟨fun a c hac => by simp [mulMat_apply, not_le.mpr hac], fun a => ?_⟩
  simp [mulMat_apply, hg]

theorem isCut_properPaddedInverse {n : ℕ} (P : Profile n) {w : ℕ} (hw : w < Prof.span P)
    (h1 : heightB P.cells w = 1) : IsCut (Prof.properPaddedInverse P) (w + 1) := by
  have hLf := Prof.isPaddedInverse_properPaddedInverse P
  have cut := (cut_iff_heightB P hw).mpr h1
  intro k l hk hl
  unfold SkewRestorationClock.Operators.ext
  split_ifs with hkl
  · by_cases hc : (⟨k, hkl.1⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properCol P)
    · by_cases hb : (⟨l, hkl.2⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properRow P)
      · exact padded_inverse_cut hLf (fun i c h => by simp [mulMat_apply, not_le.mpr h]) cut hc
          (by simpa using Nat.lt_succ_iff.mp hk) hb (by simpa using hl)
      · exact hLf.col_eq_zero _ _ hb
    · exact hLf.row_eq_zero _ hc _
  · rfl

theorem block0_factor {n : ℕ} (P : Profile n) {w : ℕ} (hw : w < Prof.span P)
    (h1 : heightB P.cells w = 1) :
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 0 0 (w + 1) =
      mulMat w (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)⁻¹ *
        blk (Prof.properPaddedInverse P) 0 0 (w + 1) *
        mulMat w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  have hw' : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hc2 := isCut_properPaddedInverse P hw h1
  exact blk_projOpOf (Prof.properPaddedInverse P) jtSeries _ hw'
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using hc2)

/-- **`lem:register`, first window: equal upper triangles at `t = 0` give equal initial words.**
Let two profiles of span at least `2(w+1)` with the cut `H_B(w) = 1`, and strips `S₁`, `S₂` whose
finite signals are those of the proper squares.  If the transformed difference of the two cyclic
projections has all entries of order at least `1` (an empty color), then the words `X` and `Y` of
the two profiles agree on the positions `[0, w + 1)` (`Y` away from `0`). -/
theorem first_window_words_eq {n₁ n₂ : ℕ} (P₁ : Profile n₁) (P₂ : Profile n₂) {w : ℕ}
    (hm₁ : 2 * (w + 1) ≤ Prof.span P₁) (hm₂ : 2 * (w + 1) ≤ Prof.span P₂)
    (h₁ : heightB P₁.cells w = 1) (h₂ : heightB P₂.cells w = 1)
    (S₁ S₂ : AnyStrip LambdaField (w + 1) jtSeries)
    (hS₁ : S₁.U = unitU (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries)
    (hS₂ : S₂.U = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
    {K' : Type*} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ (w + 1))
    (hpK : ((w + 1 : ℕ) : K') ≠ 0)
    (hempty : ∀ i j : Fin (w + 1), OrdGe 1 (tSeries (w + 1) ζ (fun a b =>
      (cycProj S₁.L jtSeries S₁.û - cycProj S₂.L jtSeries S₂.û) a b) i j)) :
    ∀ i : ℕ, i < w + 1 → (wordX P₁.cells i = 1 ↔ wordX P₂.cells i = 1) ∧
      (i ≠ 0 → (wordY P₁.cells i = 1 ↔ wordY P₂.cells i = 1)) := by
  have hpos : 0 < w + 1 := Nat.succ_pos w
  -- data of the two profiles
  have key : ∀ {n : ℕ} (P : Profile n) (hm : 2 * (w + 1) ≤ Prof.span P)
      (h : heightB P.cells w = 1),
      (∀ j : Fin (w + 1), oblk (Prof.properPaddedInverse P) 0 0 (w + 1) 0 j = 0) ∧
      constantCoeff (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = 1 ∧
      IsPaddedInverse (mulMat w jtSeries) (oblk (Prof.properPaddedInverse P) 0 0 (w + 1))
        (Finset.univ.filter fun j : Fin (w + 1) =>
          winEmb 0 w (by omega) j ∈
            Finset.univ.image (Prof.properCol P))
        (Finset.univ.filter fun j : Fin (w + 1) =>
          winEmb 0 w (by omega) j ∈
            Finset.univ.image (Prof.properRow P)) := by
    intro n P hm h
    have hw : w < Prof.span P := by omega
    have hw' : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
    have hLf := Prof.isPaddedInverse_properPaddedInverse P
    have h0 := Prof.properPadded_zero_notMem P
    have hrow : ∀ j, Prof.properPaddedInverse P 0 j = 0 := hLf.row_eq_zero 0 h0
    refine ⟨fun j => ?_, constantCoeff_unitU _ _ hrow, ?_⟩
    · simp only [SkewRestorationClock.Operators.blk, Matrix.of_apply, zero_add,
        Fin.val_zero]
      unfold SkewRestorationClock.Operators.ext
      have hj := j.2
      rw [dif_pos (And.intro (by omega) (by omega))]
      exact hrow _
    · exact isPaddedInverse_blk hLf hw' (fun k l hk _ => absurd hk (Nat.not_lt_zero _))
        (by simpa using isCut_properPaddedInverse P hw h)
  have ent : ∀ {n : ℕ} (P : Profile n) (hm : 2 * (w + 1) ≤ Prof.span P)
      (h : heightB P.cells w = 1) (S : AnyStrip LambdaField (w + 1) jtSeries)
      (hS : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (a b : Fin (w + 1)),
      (mulMat w (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)⁻¹ *
        oblk (Prof.properPaddedInverse P) 0 0 (w + 1) *
        mulMat w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) a b =
      if (a : ℕ) = 0 then 0 else constantCoeff (cycProj S.L jtSeries S.û a b) := by
    intro n P hm h S hS a b
    have hw : w < Prof.span P := by omega
    obtain ⟨hr, -, -⟩ := key P hm h
    by_cases ha : (a : ℕ) = 0
    · have h0 : a = 0 := Fin.ext ha
      rw [if_pos ha, h0]
      exact first_row_projOpOf (oblk (Prof.properPaddedInverse P)
        0 0 (w + 1)) jtSeries _ hr b
    · rw [if_neg ha]
      have h1 := initial_period hpos (by omega) (Prof.isPaddedInverse_properPaddedInverse P)
        (Prof.properPadded_zero_notMem P) (Prof.properPadded_last_notMem P) S hS a b
        (Nat.one_le_iff_ne_zero.mpr ha)
      rw [h1, ← block0_factor P hw h]
      simp [SkewRestorationClock.Operators.blk, SkewRestorationClock.Operators.ext]
      have ha2 := a.2
      have hb2 := b.2
      rw [dif_pos (And.intro (by omega) (by omega))]
  obtain ⟨-, hU1, hPI1⟩ := key P₁ hm₁ h₁
  obtain ⟨-, hU2, hPI2⟩ := key P₂ hm₂ h₂
  have hlow : ∀ i c : Fin (w + 1), i < c → mulMat w jtSeries i c = 0 := fun i c h => by
    simp [mulMat_apply, not_le.mpr h]
  have hJ : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hAU : ∀ U : LambdaField⟦X⟧, constantCoeff U = 1 → LowerUnit (mulMat w U⁻¹) := fun U hU => by
    refine lowerUnit_mulMat ?_
    rw [PowerSeries.constantCoeff_inv, hU]; simp
  have hBU : ∀ U : LambdaField⟦X⟧, constantCoeff U = 1 → LowerUnit (mulMat w (jtSeries * U)) :=
    fun U hU => lowerUnit_mulMat (by rw [map_mul, hU, mul_one]; exact hJ)
  have hcc : ∀ a b : Fin (w + 1), a ≤ b →
      constantCoeff (cycProj S₁.L jtSeries S₁.û a b) =
        constantCoeff (cycProj S₂.L jtSeries S₂.û a b) := by
    intro a b hab
    have h0 := constantCoeff_upper_eq_zero hζ hpK (fun a b =>
      (cycProj S₁.L jtSeries S₁.û - cycProj S₂.L jtSeries S₂.û) a b) hempty a b hab
    simp only [Matrix.sub_apply, map_sub] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨hC, hI⟩ := lists_eq_of_upper_eq hPI1 hPI2 hlow hlow (hAU _ hU1) (hBU _ hU1)
    (hAU _ hU2) (hBU _ hU2) (fun a b hab => by
      rw [ent P₁ hm₁ h₁ S₁ hS₁ a b, ent P₂ hm₂ h₂ S₂ hS₂ a b]
      by_cases ha : (a : ℕ) = 0
      · rw [if_pos ha, if_pos ha]
      · rw [if_neg ha, if_neg ha]; exact hcc a b hab)
  intro i hi
  have hs₁ : i < Prof.span P₁ := by omega
  have hs₂ : i < Prof.span P₂ := by omega
  have hC' := Finset.ext_iff.mp hC ⟨i, hi⟩
  have hI' := Finset.ext_iff.mp hI ⟨i, hi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, winEmb, zero_add,
    mem_properCol_iff, mem_properRow_iff] at hC' hI'
  refine ⟨?_, fun hi0 => ?_⟩
  · have hne₁ : (⟨i, by omega⟩ : Fin (Prof.span P₁ + 1)) ≠ Fin.last (Prof.span P₁) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hne₂ : (⟨i, by omega⟩ : Fin (Prof.span P₂ + 1)) ≠ Fin.last (Prof.span P₂) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [hne₁, hne₂] using hI'
  · have hne : (i : ℕ) ≠ 0 := hi0
    have h1 : (⟨i, by omega⟩ : Fin (Prof.span P₁ + 1)) ≠ 0 := fun h =>
      hne (by simpa using congrArg Fin.val h)
    have h2 : (⟨i, by omega⟩ : Fin (Prof.span P₂ + 1)) ≠ 0 := fun h =>
      hne (by simpa using congrArg Fin.val h)
    simpa [h1, h2] using hC'

end SkewRestorationClock.Domino
