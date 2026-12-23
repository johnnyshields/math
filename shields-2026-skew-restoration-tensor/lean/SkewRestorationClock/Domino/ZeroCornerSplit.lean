/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ZeroCornerSplit.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.SplitIncl
import SkewRestorationClock.Domino.SelInclAssembly
import SkewRestorationClock.Operators.HeadsXZero
import SkewRestorationClock.Operators.HeadsPairChart
import SkewRestorationClock.Operators.HeadsCornerStat
import SkewRestorationClock.Operators.SpanHeadIncl

/-!
# The inclusions at a head with both mate corners zero, from the head split of the actual boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`).

`SplitIds S`: the four identities of the descent for a head split `S` (`eq:transverse` for the
drivers of `R_0`, `lem:neighbors` for two nonzero deviations, `eq:self` for the constant driver
and for the drivers of `R_0`).

`incl_zero_corner_of_split`: for a profile pair with a spanning internal head `s₀` and an internal
head `i` where the plain corner of the mate vanishes, the head split of the actual boards (reference
`A = B_{s₀}^+ - c E_0` with `c` chosen so that `A` has zero corner) exists by
`spanning_lower_delta`, its deviations are strictly lower triangular when the four identities hold
for it, and `incl_both_of_lower_rows` turns that into both inclusions at the window `i p`.  The deviation at
a head with a nonzero corner vanishes (`xzero_chartfree`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators

/-- **The four identities of the descent for a head split.** -/
def SplitIds {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) : Prop :=
  (∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ j, 1 ≤ j → j + 1 < M →
      Transverse S u j 1 (j + 1)) ∧
    (∀ j, 1 ≤ j → j + 1 < M → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1) ∧
    (∀ x : K⟦X⟧, SelfId S x 1) ∧
    (∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ i, 1 ≤ i → i < M → SelfId S u i)

/-- **The inclusions at an internal head with zero plain mate corner**, from the head split of the
actual boards and the four identities of the descent. -/
theorem incl_zero_corner_of_split {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (w + 1) 0
      (Fin.last w) ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < M)
    (hz1 : blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (w + 1) 0 (Fin.last w) = 0) :
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (w + 1)
    let Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (w + 1)
    (∀ S : HeadSplit w W M,
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W →
      (∀ j, 1 ≤ j → j < M → S.Bp j = Bp j ∧ S.Bm j = Bm j) → SplitIds S) →
    ∃ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) L CH IH ∧
      Incl w (i * p) (by have := hwin i hi2; omega) (hwin i hi2) CH IH ∧
      Incl w (i * p) (by have := hwin i hi2; omega) (hwin i hi2)
        (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) := by
  intro L m W Bp Bm hin
  classical
  have hjp : ∀ j, j < M → j * p + p ≤ M * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  have hmwa : ∀ j, j < M → j * p + (w + 1) + (M - j) * p = m + 1 := fun j hj => by
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    change _ = Prof.span PF + 1
    omega
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlF
  have hcutsAll : ∀ j, j < M →
      (IsCut (Prof.properPaddedInverse PF) (j * p) ∧
        IsCut (Prof.properPaddedInverse PF) (j * p + (w + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (j * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (j * p + (w + 1))) ∧
      (IsCut L (j * p) ∧ IsCut L (j * p + (w + 1)) ∧ IsCut (antiT L) (j * p) ∧
        IsCut (antiT L) (j * p + (w + 1))) := by
    intro j hj
    obtain ⟨_, hF2, hH2⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hj
    have e : j * p + w + 1 = j * p + (w + 1) := by omega
    rw [e] at hF2 hH2
    exact ⟨hF2, hH2⟩
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  -- the star duality
  have hstar : ∀ j, 1 ≤ j → j < M → Bm (M - j) = adj (gram w W) (Bp j) := by
    intro j hj1 hj2
    obtain ⟨-, c1, c2, -, -⟩ := hcutsAll j hj2
    obtain ⟨-, -, -, k1, k2⟩ := hcutsAll (M - j) (by omega)
    exact blk_projOp_antiT_adj (hmwa j hj2) c1 c2 k1 k2 hU hU'
  have hstarP : ∀ j, 1 ≤ j → j < M → Bp (M - j) = adj (gram w W) (Bm j) := by
    intro j hj1 hj2
    have h := hstar (M - j) (by omega) (by omega)
    rw [Nat.sub_sub_self hj2.le] at h
    rw [h, adj_adj hGu hsym]
  -- the bare corners
  have hcorBp : ∀ j, j < M → corner (Bp j) =
      blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
    intro j hj
    obtain ⟨-, c1, c2, -, -⟩ := hcutsAll j hj
    exact corner_projOp_blk hH h0H (hwin j hj) c1 c2
  have hcorBm : ∀ j, j < M → corner (Bm j) =
      blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
    intro j hj
    obtain ⟨-, -, -, k1, k2⟩ := hcutsAll j hj
    exact corner_projOp_blk hH' h0H' (hwin j hj) k1 k2
  -- the reference
  set c : LambdaField := corner (Bp s₀) / constantCoeff W with hc
  set A := Bp s₀ - c • E0 w W with hA
  have hcorA : corner A = 0 := by
    rw [hA, corner_sub]
    have : corner (c • E0 w W) = c * constantCoeff W := by
      unfold corner; rw [Matrix.smul_apply]; exact congrArg (c • ·) (corner_E0 W) |>.trans (by simp)
    rw [this, hc, div_mul_cancel₀ _ hW, sub_self]
  have hpair := hpair_chartfree PF PH hS hp hspan h1 h2 hm hw0 hwin hconjF hconjH hsrcIncl hs1 hs2
    hcorner c
  choose! μ hμ using hpair
  obtain ⟨S, hSA, hSB, hXdef, hlow⟩ := spanning_lower_delta hW A Bp Bm μ hstarP hμ
  -- the deviation vanishes at the heads with a nonzero corner
  have hX : ∀ j, 1 ≤ j → j < M →
      (corner (Bp j - A) ≠ 0 ∨ corner (Bm j - adj (gram w W) A) ≠ 0) →
      Bp j - A - (corner (Bp j - A) / constantCoeff W) • E0 w W = 0 := by
    intro j hj1 hj2 hcj
    have hcj' : blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
        blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
      rcases hcj with h | h
      · left
        rw [corner_sub, hcorA, sub_zero, hcorBp j hj2] at h
        exact h
      · right
        rw [corner_sub, corner_adj hW, hcorA, sub_zero, hcorBm j hj2] at h
        exact h
    exact xzero_chartfree PF PH hS hp hspan h1 h2 hm hw0 hwin hconjF hconjH hsrcIncl hs1 hs2
      hcorner c hj1 hj2 hcj'
  obtain ⟨htr, hboth, hselfAll, hself⟩ := hin S hSA hSB
  have hlowS := hlow hX htr hboth hselfAll hself
  -- the first-row differences at the spanning head
  obtain ⟨CH₁, IH₁, hH₁, -, -, hC1, -⟩ := lem_span_head_incl PF PH hS hp hspan h1 h2 hs1 hs2 hm hw0
    (hwin s₀ hs2) hconjF hconjH hcorner (hsrcIncl s₀ hs1 hs2)
  have hC1' : Bp s₀ - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w) (blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) 0) :=
    fr_of_coeffVec_one hC1
  -- the deviation at the head `i`
  have hXi : S.X i = Bp i - A := by
    rw [hXdef i, (hSB i hi1 hi2).1, corner_sub, hcorA, hcorBp i hi2, hz1]
    simp
  have hlowrows : ∀ x y : Fin (w + 1), x ≠ 0 → x ≤ y →
      (blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) -
        blk (projOp m L jtSeries) 0 0 (w + 1)) x y = 0 := by
    intro x y hx hxy
    have e1 : blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) -
        blk (projOp m L jtSeries) 0 0 (w + 1) =
        S.X i + ((Bp s₀ - blk (projOp m L jtSeries) 0 0 (w + 1)) - c • E0 w W) := by
      rw [hXi, hA]; change Bp i - _ = _; abel
    rw [e1, hC1', Matrix.add_apply, hlowS i (by omega) x y hxy]
    have hx0 : (e0 w : Fin (w + 1) → LambdaField) x = 0 := by
      simp [e0, hx]
    simp [E0, Matrix.vecMulVec_apply, hx0]
  -- both inclusions from the lower rows
  obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ := span_head_boards_chi PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hweak := padded_col_le_row hH e he
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := hcutsAll i hi2
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, ⟨c0, c0', c0a, c0a'⟩⟩ := hcutsAll 0 (by omega)
  have e0' : 0 * p + (w + 1) = w + 1 := by omega
  rw [e0'] at f0' f0a' c0' c0a'
  obtain ⟨⟨i1, i2⟩, -, ⟨i3, i4⟩, -⟩ := hsrcIncl i hi1 hi2 CFx IFx hF
  have hinc := incl_both_of_lower_rows he hweak hH h0H hlH hF h0F hlF hχ (hwin i hi2)
    cF cF' f0' cFa cFa' f0a' cH cH' c0' cHa cHa' c0a' i1 i2 i3 i4
    (Nat.mul_pos hi1 hp) (exists_variation m) hlowrows
  exact ⟨CHx, IHx, hH, hinc.1, hinc.2⟩

end SkewRestorationClock.Domino
