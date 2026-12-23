/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ZeroCornerTransverse.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.ZeroCornerSplit
import SkewRestorationClock.Operators.HeadsPerIndex
import SkewRestorationClock.Operators.HeadsSourceShift
import SkewRestorationClock.Operators.HeadsEdgePair
import SkewRestorationClock.Operators.HeadsInitBlock

/-!
# `eq:transverse` on the actual boards from the matching of the reference

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`).

`htr_of_swap`: for the head split `S` of the actual boards with the reference
`A = B_{s₀}^+ - c E_0`, the identity `Transverse S u j 1 (j + 1)` (`u ∈ R_0`, `1 ≤ j`,
`j + 1 < M`) follows from `transverse_of_shifts` once the two inputs below are given.  Everything
else is derived:
the multiples of `E_0` by which the source heads differ (`blk_projOp_sub_E0`), the source star
duality (`blk_projOp_antiT_adj`), the common paired edge (`edge_pair_common` at `a = j p`, `s = p`)
and the corner pairs (`mate_corner_pair`, `corner_projOp_blk`).

* `hWag`: the series `W = H U U'` of the source board and that of the mate board agree through
  degree `w` (all that `E_0` and the Gram matrix see: `E0_congr`, `gram_congr`).
* `hswap`: the reference `A` agrees with the head `F_1^+` or the head `F_1^-` of the source modulo
  `K E_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators

/-- **`eq:transverse` on the actual boards from `hWag` and `hswap`.** -/
theorem htr_of_swap {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    {s₀ : ℕ} :
    let L := hm ▸ Prof.properPaddedInverse PH
    let LF := Prof.properPaddedInverse PF
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (w + 1)
    let Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (w + 1)
    let Fp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m LF jtSeries) (j * p) (j * p) (w + 1)
    let Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m (antiT LF) jtSeries) (j * p) (j * p) (w + 1)
    (∀ n ≤ w, coeff n (jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries) =
      coeff n W) →
    ((∃ c : LambdaField, Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W =
        Fp 1 + c • E0 w W) ∨
      (∃ c : LambdaField, Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W =
        Fm 1 + c • E0 w W)) →
    ∀ S : HeadSplit w W M,
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W →
      (∀ j, 1 ≤ j → j < M → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      ∀ u : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ j, 1 ≤ j → j + 1 < M →
        Transverse S u j 1 (j + 1) := by
  intro L LF m W Bp Bm Fp Fm hWag hswap S hSA hSB u hu j hj1 hjM
  classical
  have hmwa : ∀ i, i < M → i * p + (w + 1) + (M - i) * p = m + 1 := fun i hi => by
    have : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    change _ = Prof.span PF + 1
    omega
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlF
  have hcutsAll : ∀ i, i < M →
      (IsCut LF (i * p) ∧ IsCut LF (i * p + (w + 1)) ∧ IsCut (antiT LF) (i * p) ∧
        IsCut (antiT LF) (i * p + (w + 1))) ∧
      (IsCut L (i * p) ∧ IsCut L (i * p + (w + 1)) ∧ IsCut (antiT L) (i * p) ∧
        IsCut (antiT L) (i * p + (w + 1))) := by
    intro i hi
    obtain ⟨_, hF2, hH2⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hi
    have e : i * p + w + 1 = i * p + (w + 1) := by omega
    rw [e] at hF2 hH2
    exact ⟨hF2, hH2⟩
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hUF : constantCoeff (unitU m LF jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)]; exact one_ne_zero
  have hUF' : constantCoeff (unitU m (antiT LF) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF'.row_eq_zero 0 h0F')]; exact one_ne_zero
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  -- the windows at the ends
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, -⟩ := hcutsAll 0 (by omega)
  have e0' : 0 * p + (w + 1) = w + 1 := by omega
  rw [e0'] at f0' f0a'
  have hWF : E0 w (unitU m (antiT LF) jtSeries * (jtSeries * unitU m LF jtSeries)) = E0 w W :=
    E0_congr fun n hn => by
      rw [show unitU m (antiT LF) jtSeries * (jtSeries * unitU m LF jtSeries) =
        jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries by ring]
      exact hWag n hn
  have hWF' : E0 w (unitU m (antiT (antiT LF)) jtSeries * (jtSeries * unitU m (antiT LF) jtSeries))
      = E0 w W :=
    E0_congr fun n hn => by
      rw [antiT_antiT, show unitU m LF jtSeries * (jtSeries * unitU m (antiT LF) jtSeries) =
        jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries by ring]
      exact hWag n hn
  -- the source heads differ by multiples of `E_0`
  have hmem : ∀ t, 1 ≤ t → t < M → 1 ≤ M - t ∧ M - t < M := fun t h1 h2 => ⟨by omega, by omega⟩
  have hP : ∀ t, 1 ≤ t → t < M → ∃ c : LambdaField, Fp t = Fp 1 + c • E0 w W := by
    intro t ht1 ht2
    obtain ⟨⟨c1, c2, -, -⟩, -⟩ := hcutsAll t ht2
    obtain ⟨⟨d1, d2, -, -⟩, -⟩ := hcutsAll 1 (by omega)
    obtain ⟨-, -, -, k1, k2⟩ := hcutsAll (M - t) (by omega)
    obtain ⟨-, -, -, l1, l2⟩ := hcutsAll (M - 1) (by omega)
    obtain ⟨⟨i1, i2⟩, -, -, -⟩ := hsrcIncl t ht1 ht2 CF IF hF
    obtain ⟨⟨j1, j2⟩, -, -, -⟩ := hsrcIncl 1 le_rfl (by omega) CF IF hF
    obtain ⟨-, -, ⟨i3, i4⟩, -⟩ := hsrcIncl (M - t) (hmem t ht1 ht2).1 (hmem t ht1 ht2).2 CF IF hF
    obtain ⟨-, -, ⟨j3, j4⟩, -⟩ := hsrcIncl (M - 1) (by omega) (by omega) CF IF hF
    have key := blk_projOp_sub_E0 (m := m) (w := w) (a := t * p) (b := 1 * p) (a' := (M - t) * p)
      (b' := (M - 1) * p) hF hF' h0F h0F' (hmwa t ht2) (hmwa 1 (by omega)) c1 c2 d1 d2 f0' f0a'
      i1 i2 j1 j2 i3 i4 j3 j4
    refine ⟨blk LF (t * p) (t * p) (w + 1) 0 (Fin.last w) -
      blk LF (1 * p) (1 * p) (w + 1) 0 (Fin.last w), ?_⟩
    have : Fp t - Fp 1 = _ := key
    rw [hWF] at this
    exact sub_eq_iff_eq_add'.mp this
  have hM : ∀ t, 1 ≤ t → t < M → ∃ c : LambdaField, Fm t = Fm 1 + c • E0 w W := by
    intro t ht1 ht2
    obtain ⟨⟨-, -, c1, c2⟩, -⟩ := hcutsAll t ht2
    obtain ⟨⟨-, -, d1, d2⟩, -⟩ := hcutsAll 1 (by omega)
    obtain ⟨⟨k1, k2, -, -⟩, -⟩ := hcutsAll (M - t) (by omega)
    obtain ⟨⟨l1, l2, -, -⟩, -⟩ := hcutsAll (M - 1) (by omega)
    obtain ⟨-, -, ⟨i1, i2⟩, -⟩ := hsrcIncl t ht1 ht2 CF IF hF
    obtain ⟨-, -, ⟨j1, j2⟩, -⟩ := hsrcIncl 1 le_rfl (by omega) CF IF hF
    obtain ⟨⟨i3, i4⟩, -, -, -⟩ := hsrcIncl (M - t) (hmem t ht1 ht2).1 (hmem t ht1 ht2).2 CF IF hF
    obtain ⟨⟨j3, j4⟩, -, -, -⟩ := hsrcIncl (M - 1) (by omega) (by omega) CF IF hF
    have hF'' : IsPaddedInverse (mulMat m jtSeries) (antiT (antiT LF)) CF IF := by
      rw [antiT_antiT]; exact hF
    have key := blk_projOp_sub_E0 (m := m) (w := w) (a := t * p) (b := 1 * p) (a' := (M - t) * p)
      (b' := (M - 1) * p) hF' hF'' h0F' h0F (hmwa t ht2) (hmwa 1 (by omega)) c1 c2 d1 d2 f0a'
      (by rw [antiT_antiT]; exact f0') i1 i2 j1 j2 i3 i4 j3 j4
    refine ⟨blk (antiT LF) (t * p) (t * p) (w + 1) 0 (Fin.last w) -
      blk (antiT LF) (1 * p) (1 * p) (w + 1) 0 (Fin.last w), ?_⟩
    have : Fm t - Fm 1 = _ := key
    rw [hWF'] at this
    exact sub_eq_iff_eq_add'.mp this
  -- the source star duality with the common `W`
  have hstarF : ∀ t, 1 ≤ t → t < M → Fp (M - t) = adj (gram w W) (Fm t) := by
    intro t ht1 ht2
    have h := (fun j (hj1 : 1 ≤ j) (hj2 : j < M) => by
      obtain ⟨⟨c1, c2, -, -⟩, -⟩ := hcutsAll j hj2
      obtain ⟨⟨-, -, k1, k2⟩, -⟩ := hcutsAll (M - j) (by omega)
      exact blk_projOp_antiT_adj (hmwa j hj2) c1 c2 k1 k2 hUF hUF' :
      ∀ j, 1 ≤ j → j < M → blk (projOp m (antiT LF) jtSeries) ((M - j) * p) ((M - j) * p) (w + 1) =
        adj (gram w (jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries))
          (blk (projOp m LF jtSeries) (j * p) (j * p) (w + 1)))
    rw [gram_congr hWag] at h
    have h' := h (M - t) (by omega) (by omega)
    rw [Nat.sub_sub_self ht2.le] at h'
    change Fp (M - t) = _
    have : blk (projOp m (antiT LF) jtSeries) (t * p) (t * p) (w + 1) =
        adj (gram w W) (blk (projOp m LF jtSeries) ((M - t) * p) ((M - t) * p) (w + 1)) := h'
    rw [show Fm t = blk (projOp m (antiT LF) jtSeries) (t * p) (t * p) (w + 1) from rfl, this,
      adj_adj hGu hsym]
  -- the corners of the mate heads are those of the source heads, in some order
  have hcorners : ∀ t, 1 ≤ t → t < M →
      (corner (Bp t) = corner (Fp t) ∧ corner (Bm t) = corner (Fm t)) ∨
      (corner (Bp t) = corner (Fm t) ∧ corner (Bm t) = corner (Fp t)) := by
    intro t ht1 ht2
    obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := hcutsAll t ht2
    have hmp := mate_corner_pair hw0 (hwin t ht2) hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH'
      cHa cHa'
    have e1 : corner (Bp t) = blk L (t * p) (t * p) (w + 1) 0 (Fin.last w) :=
      corner_projOp_blk hH h0H (hwin t ht2) cH cH'
    have e2 : corner (Bm t) = blk (antiT L) (t * p) (t * p) (w + 1) 0 (Fin.last w) :=
      corner_projOp_blk hH' h0H' (hwin t ht2) cHa cHa'
    have e3 : corner (Fp t) = blk LF (t * p) (t * p) (w + 1) 0 (Fin.last w) :=
      corner_projOp_blk hF h0F (hwin t ht2) cF cF'
    have e4 : corner (Fm t) = blk (antiT LF) (t * p) (t * p) (w + 1) 0 (Fin.last w) :=
      corner_projOp_blk hF' h0F' (hwin t ht2) cFa cFa'
    rw [e1, e2, e3, e4]
    rcases hmp with ⟨a, b⟩ | ⟨a, b⟩
    · left; exact ⟨a.symm, b.symm⟩
    · right; exact ⟨b.symm, a.symm⟩
  -- the common paired edge
  obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ := span_head_boards_chi PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH
  have hjM' : j + 1 < M := hjM
  have hjlt : j < M := by omega
  have cuts4 : ∀ d, d < M → Cuts4 LF L (d * p) ∧ Cuts4 LF L (d * p + (w + 1)) := by
    intro d hd
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hcutsAll d hd
    exact ⟨⟨a1, a3, b1, b3⟩, ⟨a2, a4, b2, b4⟩⟩
  have hE1 : (j + 1) * p = j * p + p := by ring
  have hws1 : j * p + p + (w + 1) ≤ m + 1 := by
    have := hwin (j + 1) hjM'; rw [hE1] at this; exact this
  have hws2 : p + (w + 1) ≤ m + 1 := by
    have := hwin 1 (by omega); rwa [one_mul] at this
  have c1 : Cuts4 LF L p := by simpa using (cuts4 1 (by omega)).1
  have c2 : Cuts4 LF L (p + (w + 1)) := by simpa using (cuts4 1 (by omega)).2
  have c3 : Cuts4 LF L (j * p) := (cuts4 j hjlt).1
  have c4 : Cuts4 LF L (j * p + p + (w + 1)) := by
    have := (cuts4 (j + 1) hjM').2; rwa [hE1] at this
  have hsumE := edge_pair_common (a := j * p) (s := p) (w := w) hF hH h0F h0H hlF hlH hχ hws1 hws2
    hp c1 c2 c3 c4 (exists_variation m) u
  unfold edgeBlockU at hsumE
  have hsum : edgeBlock (S.Bp (j + 1)) (S.Bp j) (mulMat w (act (S.Bp 1) u)) (mulMat w u) +
      edgeBlock (S.Bm (j + 1)) (S.Bm j) (mulMat w (act (S.Bm 1) u)) (mulMat w u) =
      edgeBlock (Fp (j + 1)) (Fp j) (mulMat w (act (Fp 1) u)) (mulMat w u) +
      edgeBlock (Fm (j + 1)) (Fm j) (mulMat w (act (Fm 1) u)) (mulMat w u) := by
    rw [(hSB (j + 1) (by omega) hjM').1, (hSB j hj1 hjlt).1, (hSB 1 le_rfl (by omega)).1,
      (hSB (j + 1) (by omega) hjM').2, (hSB j hj1 hjlt).2, (hSB 1 le_rfl (by omega)).2]
    simp only [Bp, Bm, Fp, Fm, hE1, one_mul]
    exact hsumE
  have hck : (corner (S.Bp (j + 1)) = corner (Fp (j + 1)) ∧
        corner (S.Bm (j + 1)) = corner (Fm (j + 1))) ∨
      (corner (S.Bp (j + 1)) = corner (Fm (j + 1)) ∧
        corner (S.Bm (j + 1)) = corner (Fp (j + 1))) := by
    rw [(hSB (j + 1) (by omega) hjM').1, (hSB (j + 1) (by omega) hjM').2]
    exact hcorners (j + 1) (by omega) hjM'
  have hcj : (corner (S.Bp j) = corner (Fp j) ∧ corner (S.Bm j) = corner (Fm j)) ∨
      (corner (S.Bp j) = corner (Fm j) ∧ corner (S.Bm j) = corner (Fp j)) := by
    rw [(hSB j hj1 hjlt).1, (hSB j hj1 hjlt).2]
    exact hcorners j hj1 hjlt
  have hswap' : (∃ c : LambdaField, S.A = Fp 1 + c • E0 w W) ∨
      (∃ c : LambdaField, S.A = Fm 1 + c • E0 w W) := by
    rw [hSA]; exact hswap
  exact transverse_of_shifts hW S u hu j 1 (j + 1) hj1 hjlt le_rfl (by omega) (by omega) hjM'
    Fp Fm hP hM hstarF hswap' hsum hck hcj

end SkewRestorationClock.Domino
