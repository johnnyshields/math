/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ZeroCornerSumsD.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.ZeroCornerSums

/-!
# `eq:transverse` at every `(j, d, j + d)` on the actual boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:transverse`): "If `u ∈ R_0`, `j, d ≥ 1`, `k = j + d < M`, and
`y = X_d u`, then [`eq:transverse`]."

`htr_of_sums_d` is `htr_of_sums` for an arbitrary distance `d`: the edge from the window `j p` to
`(j + d) p` with the moving multiplier at the window `d p`.  The hypotheses are those of
`htr_of_sums`; the proof is that of `htr_of_sums` with the paired edge taken at the shift `d p`
(`edge_pair_common`) and the source heads at `j`, `d`, `j + d` relative to the source reference
`F_1^+`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators

/-- **`eq:transverse` at every `(j, d, j + d)` on the actual boards from `hWag` and the sum
comparison.** -/
theorem htr_of_sums_d {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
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
    {s₀ : ℕ} (hs₀1 : 1 ≤ s₀) (hs₀M : s₀ < M)
    (hcor : blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (w + 1) 0 (Fin.last w) ≠ 0) :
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
    ∀ S : HeadSplit w W M,
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W →
      (∀ j, 1 ≤ j → j < M → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      ∀ u : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
        ∀ j d, 1 ≤ j → 1 ≤ d → j + d < M → Transverse S u j d (j + d) := by
  intro L LF m W Bp Bm Fp Fm hWag S hSA hSB u hu j d hj1 hd1 hjM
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
    rw [Operators.constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hUF : constantCoeff (unitU m LF jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)]; exact one_ne_zero
  have hUF' : constantCoeff (unitU m (antiT LF) jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hF'.row_eq_zero 0 h0F')]; exact one_ne_zero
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
  have hstarF : ∀ t, 1 ≤ t → t < M → Fp (M - t) = adj (Operators.gram w W) (Fm t) := by
    intro t ht1 ht2
    have h := (fun j (hj1 : 1 ≤ j) (hj2 : j < M) => by
      obtain ⟨⟨c1, c2, -, -⟩, -⟩ := hcutsAll j hj2
      obtain ⟨⟨-, -, k1, k2⟩, -⟩ := hcutsAll (M - j) (by omega)
      exact blk_projOp_antiT_adj (hmwa j hj2) c1 c2 k1 k2 hUF hUF' :
      ∀ j, 1 ≤ j → j < M → blk (projOp m (antiT LF) jtSeries) ((M - j) * p) ((M - j) * p) (w + 1) =
        adj (Operators.gram w (jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries))
          (blk (projOp m LF jtSeries) (j * p) (j * p) (w + 1)))
    rw [gram_congr hWag] at h
    have h' := h (M - t) (by omega) (by omega)
    rw [Nat.sub_sub_self ht2.le] at h'
    change Fp (M - t) = _
    have : blk (projOp m (antiT LF) jtSeries) (t * p) (t * p) (w + 1) =
        adj (Operators.gram w W) (blk (projOp m LF jtSeries) ((M - t) * p) ((M - t) * p) (w + 1)) := h'
    rw [show Fm t = blk (projOp m (antiT LF) jtSeries) (t * p) (t * p) (w + 1) from rfl, this,
      adj_adj hGu hsym]
  -- the common paired edge
  obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ := span_head_boards_chi PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH
  have hjM' : j + d < M := hjM
  have hjlt : j < M := by omega
  have hdlt : d < M := by omega
  have cuts4 : ∀ d, d < M → Cuts4 LF L (d * p) ∧ Cuts4 LF L (d * p + (w + 1)) := by
    intro d hd
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hcutsAll d hd
    exact ⟨⟨a1, a3, b1, b3⟩, ⟨a2, a4, b2, b4⟩⟩
  have hE1 : (j + d) * p = j * p + d * p := by ring
  have hws1 : j * p + d * p + (w + 1) ≤ m + 1 := by
    have := hwin (j + d) hjM'; rw [hE1] at this; exact this
  have hws2 : d * p + (w + 1) ≤ m + 1 := hwin d hdlt
  have hdp : 1 ≤ d * p := Nat.mul_pos (by omega) (by omega)
  have c1 : Cuts4 LF L (d * p) := (cuts4 d hdlt).1
  have c2 : Cuts4 LF L (d * p + (w + 1)) := (cuts4 d hdlt).2
  have c3 : Cuts4 LF L (j * p) := (cuts4 j hjlt).1
  have c4 : Cuts4 LF L (j * p + d * p + (w + 1)) := by
    have := (cuts4 (j + d) hjM').2; rwa [hE1] at this
  have hsumE := edge_pair_common (a := j * p) (s := d * p) (w := w) hF hH h0F h0H hlF hlH hχ hws1
    hws2 hdp c1 c2 c3 c4 (exists_variation m) u
  unfold edgeBlockU at hsumE
  have hsum : edgeBlock (S.Bp (j + d)) (S.Bp j) (mulMat w (act (S.Bp d) u)) (mulMat w u) +
      edgeBlock (S.Bm (j + d)) (S.Bm j) (mulMat w (act (S.Bm d) u)) (mulMat w u) =
      edgeBlock (Fp (j + d)) (Fp j) (mulMat w (act (Fp d) u)) (mulMat w u) +
      edgeBlock (Fm (j + d)) (Fm j) (mulMat w (act (Fm d) u)) (mulMat w u) := by
    rw [(hSB (j + d) (by omega) hjM').1, (hSB j hj1 hjlt).1, (hSB d hd1 hdlt).1,
      (hSB (j + d) (by omega) hjM').2, (hSB j hj1 hjlt).2, (hSB d hd1 hdlt).2]
    simp only [Bp, Bm, Fp, Fm, hE1]
    exact hsumE

  -- the source heads relative to their own reference `F_1^+`
  choose! a ha using hP
  have hcstarT : ∀ t, 1 ≤ t → t < M → Fm t = adj (Operators.gram w W) (Fp (M - t)) := fun t h1 h2 => by
    rw [hstarF t h1 h2, adj_adj hGu hsym]
  have hF1 : ∀ t, 1 ≤ t → t < M →
      Fp t = Fp 1 + a t • E0 w W ∧
        Fm t = adj (Operators.gram w W) (Fp 1) + a (M - t) • E0 w W := fun t h1 h2 => by
    refine ⟨ha t h1 h2, ?_⟩
    rw [hcstarT t h1 h2, ha (M - t) (by omega) (by omega), adj_add, adj_smul, adj_E0 hW]
  have hFj : ∀ t, (t = j ∨ t = d ∨ t = j + d) →
      Fp t = Fp 1 + a t • E0 w W ∧
        Fm t = adj (Operators.gram w W) (Fp 1) + a (M - t) • E0 w W := fun t ht => by
    refine hF1 t ?_ ?_ <;> rcases ht with rfl | rfl | rfl <;> omega
  -- the reference sums of the two boards agree
  have hH0 : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hP2 := common_P_sum hF hH h0F h0H hlF hlH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hblkR : ∀ t : ℕ, blk (projOp m L jtSeries) (t * p) (t * p) (w + 1) +
      blk (projOp m (antiT L) jtSeries) (t * p) (t * p) (w + 1) =
      blk (projOp m LF jtSeries) (t * p) (t * p) (w + 1) +
        blk (projOp m (antiT LF) jtSeries) (t * p) (t * p) (w + 1) := fun t => by
    rw [← blk_add, ← blk_add, hP2]
  have hRj : S.Bp j + S.Bm j = Fp j + Fm j := by
    rw [(hSB j hj1 hjlt).1, (hSB j hj1 hjlt).2]; exact hblkR j
  have hRk : S.Bp (j + d) + S.Bm (j + d) = Fp (j + d) + Fm (j + d) := by
    rw [(hSB (j + d) (by omega) hjM').1, (hSB (j + d) (by omega) hjM').2]; exact hblkR (j + d)
  have hsumj : S.A + S.B + (S.lamP j + S.lamM j) • E0 w W =
      Fp 1 + adj (Operators.gram w W) (Fp 1) + (a j + a (M - j)) • E0 w W := by
    rw [← S.Bp_add_Bm, hRj]
    obtain ⟨e1, e2⟩ := hFj j (Or.inl rfl)
    rw [e1, e2]; simp only [add_smul]; abel
  -- the first-row forms of the reference head in the two readings
  have hwm : w < m := by
    have : 0 < M * p := Nat.mul_pos (by omega) (by omega)
    have e : m = M * p + w := hspan
    omega
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hw0 (hwin s₀ hs₀M) hcor
  have hs₀' : M - s₀ < M := by omega
  have hcorT : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - s₀) * p) ((M - s₀) * p)
      (w + 1) 0 (Fin.last w) ≠ 0 := by
    rw [corner_blk_antiT (hmwa s₀ hs₀M)]; exact hcor
  obtain ⟨-, -, -, -, -, hC1, -⟩ := lem_span_head_incl_of_heights PF PH hS hp hspan h1 h2 hs₀1
    hs₀M hm hw0 (hwin s₀ hs₀M) hconjF hconjH hcor
    (fun CF' IF' h => hsrcIncl s₀ hs₀1 hs₀M CF' IF' h)
  obtain ⟨-, -, -, -, -, -, hD1⟩ := lem_span_head_incl_minus_of_heights PF PH hS hp hspan h1 h2
    (t := M - s₀) (by omega) hs₀' hm hw0 (hwin (M - s₀) hs₀') hconjF hconjH hcorT
    (fun CF' IF' h => hsrcIncl (M - s₀) (by omega) hs₀' CF' IF' h)
  rw [← e0_eq_coeffVec] at hC1 hD1
  -- cuts of the mate at the windows `s₀ p` and `(M - s₀) p`, and at `w + 1`
  obtain ⟨-, ⟨t1, t2, -, -⟩⟩ := hcutsAll s₀ hs₀M
  obtain ⟨-, ⟨-, -, v3, v4⟩⟩ := hcutsAll (M - s₀) hs₀'
  obtain ⟨-, ⟨-, z1, -, z2⟩⟩ := hcutsAll 0 (by omega)
  rw [e0'] at z1 z2
  have hwj : j * p + (w + 1) ≤ m + 1 := hwin j hjlt
  obtain ⟨⟨c1, c2, c3, c4⟩, -⟩ := hcutsAll j hjlt
  have hwp1 : 1 * p + (w + 1) ≤ m + 1 := hwin 1 (by omega)
  obtain ⟨⟨d1, d2, d3, d4⟩, -⟩ := hcutsAll 1 (by omega)
  obtain ⟨i1, i2⟩ := (hsrcIncl 1 le_rfl (by omega) CFx IFx hF).1
  obtain ⟨i3, i4⟩ := (hsrcIncl 1 le_rfl (by omega) CFx IFx hF).2.2.1
  have hw1 : w + 1 ≤ m + 1 := by omega
  obtain ⟨r₁, hC'⟩ : ∃ r : Fin (w + 1) → LambdaField,
      blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (e0 w) r := ⟨_, hC1⟩
  obtain ⟨r₂, hD''⟩ : ∃ r : Fin (w + 1) → LambdaField,
      blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) -
        blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r := ⟨_, hD1⟩
  obtain ⟨rF, hrF⟩ := blk_first_row_form hF h0F hwp1 d1 d2 f0' i1 i2
  obtain ⟨rM, hrM⟩ := blk_first_row_form hF' h0F' hwp1 d3 d4 f0a' i3 i4
  have hFp1e : Fp 1 *ᵥ e0 w = rF 0 • e0 w :=
    blk_mulVec_e0_of_firstRow _ _ rF hrF (blk_init_mulVec_e0 hF hw1)
  have hFm1e : Fm 1 *ᵥ e0 w = rM 0 • e0 w :=
    blk_mulVec_e0_of_firstRow _ _ rM hrM (blk_init_mulVec_e0 hF' hw1)
  have hdual := blk_projOp_antiT_adj (w := w) (hmwa s₀ hs₀M) (L := L) t1 t2 v3 v4 hU hU'
  have hPe : blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) *ᵥ e0 w = r₁ 0 • e0 w :=
    blk_mulVec_e0_of_firstRow _ _ r₁ hC' (blk_init_mulVec_e0 hH hw1)
  have hQe : blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) *ᵥ e0 w =
      r₂ 0 • e0 w := blk_mulVec_e0_of_firstRow _ _ r₂ hD'' (blk_init_mulVec_e0 hH' hw1)
  have hPP := (blk_idem_board hH h0H (by have := hwin s₀ hs₀M; omega :
    s₀ * p + (w + 1) ≤ m + 1) t1 t2 z1).1
  have hQQ := (blk_idem_board hH' h0H' (by have := hwin (M - s₀) hs₀'; omega :
    (M - s₀) * p + (w + 1) ≤ m + 1) v3 v4 z2).1
  have hQe' : Operators.adj (Operators.gram w W)
      (blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1)) *ᵥ e0 w = r₂ 0 • e0 w := by
    rw [← hdual]; exact hQe
  have hadjQ : Operators.adj (Operators.gram w W)
      (blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1)) =
      blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) := by
    rw [hdual, adj_adj hGu hsym]
  have hPe'' : Operators.adj (Operators.gram w W)
      (blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1)) *ᵥ e0 w =
      r₁ 0 • e0 w := by rw [hadjQ]; exact hPe
  set c0 : LambdaField := corner (Bp s₀) / constantCoeff W with hc0
  have hSB' : S.B = Operators.adj (Operators.gram w W) S.A := rfl
  have hSBe : S.B = blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) -
      c0 • E0 w W := by
    rw [hSB', hSA, adj_sub, adj_smul, adj_E0 hW, ← hdual]
  have hSAe : S.A = blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) - c0 • E0 w W := hSA
  have hshA : ∀ μ : LambdaField, S.A + μ • E0 w W =
      blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) - (c0 - μ) • E0 w W := fun μ => by
    rw [hSAe, sub_smul]; abel
  have hshB : ∀ μ : LambdaField, S.B + μ • E0 w W =
      blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) -
        (c0 - μ) • E0 w W := fun μ => by
    rw [hSBe, sub_smul]; abel
  -- the part of `u` without constant term and the constant part
  have key : ∀ (a0 : LambdaField) (u1 : LambdaField⟦X⟧), constantCoeff u1 = 0 →
      u = a0 • (1 : LambdaField⟦X⟧) + u1 →
      SelfEq S j (Fp 1) (a j) (a (M - j)) u := by
    intro a0 u1 hu1 hueq
    rw [hueq]
    refine selfEq_split S j (Fp 1) (a j) (a (M - j)) a0 1 u1 ?_ ?_
    · -- the constant driver: idempotence of the four matrices
      obtain ⟨q1, hq1⟩ := refCol_of_col (W := W) _ (r₁ 0) hPe c0
      obtain ⟨q2, hq2⟩ := refCol_of_col (W := W) _ (r₂ 0) hQe c0
      have h2 : Operators.adj (Operators.gram w W) (Fp 1) = Fm 1 - a (M - 1) • E0 w W := by
        rw [(hF1 1 le_rfl (by omega)).2]; abel
      obtain ⟨q4, hq4⟩ := refCol_of_col (W := W) _ (rM 0) hFm1e (a (M - 1))
      refine selfEq_unit S j (Fp 1) (a j) (a (M - j)) q1 q2 (rF 0) q4 ?_ ?_ hFp1e ?_ ?_ ?_ ?_ ?_
      · rw [hSAe]; exact hq1
      · rw [hSBe]; exact hq2
      · rw [h2]; exact hq4
      · obtain ⟨c', hc'⟩ := refSq_of_idem hW _ (r₁ 0) (r₂ 0) hPP hPe hQe' (c0 - S.lamP j)
        exact ⟨c', by rw [hshA]; exact hc'⟩
      · obtain ⟨c', hc'⟩ := refSq_of_idem hW _ (r₂ 0) (r₁ 0) hQQ hQe hPe'' (c0 - S.lamM j)
        exact ⟨c', by rw [hshB]; exact hc'⟩
      · exact ⟨0, by
          rw [zero_smul, add_zero, ← (hFj j (Or.inl rfl)).1]
          exact (blk_idem_board hF h0F hwj c1 c2 f0').1⟩
      · exact ⟨0, by
          rw [zero_smul, add_zero, ← (hFj j (Or.inl rfl)).2]
          exact (blk_idem_board hF' h0F' hwj c3 c4 f0a').1⟩
    · -- the part without constant term: the derivative of the equal sums
      obtain ⟨D, hD⟩ := exists_variation_series m u1 hu1
      obtain ⟨hrefP, hrefM, hZA, hZB⟩ := mateRef_data_blk (a := s₀ * p) (a' := (M - s₀) * p)
        hwm (hmwa s₀ hs₀M) hH h0H hlH hD t1 t2 z1 v3 v4 z2 r₁ r₂ hC' hD'' c0 S hSA
      obtain ⟨cP, hlowP⟩ := head_low_derivative (a := j * p) hF h0F hlF hD hwj c1 c2 f0' W
      obtain ⟨cM, hlowM⟩ := head_low_derivative (a := j * p) hF' h0F' hlF' hD hwj c3 c4 f0a' W
      obtain ⟨φ1, hφ1⟩ := act_blk_first_row hF h0F hwp1 d1 d2 f0' i1 i2 u1
      obtain ⟨φ2, hφ2⟩ := act_blk_first_row hF' h0F' hwp1 d3 d4 f0a' i3 i4 u1
      have hFmj := hFj j (Or.inl rfl)
      refine hself_of_derivation S D u1 j (blk (projOp m L jtSeries) 0 0 (w + 1))
        (blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) (blk (projOp m LF jtSeries) 0 0 (w + 1))
        (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) (Fp 1) (a j) (a (M - j)) hrefP hrefM hZA
        hZB ?_ ?_ ⟨φ1, hφ1⟩ ?_ hsumj
      · exact ⟨cP, by rw [← hFmj.1]; exact hlowP⟩
      · exact ⟨cM, by rw [← hFmj.2]; exact hlowM⟩
      · have h2 : Operators.adj (Operators.gram w W) (Fp 1) = Fm 1 - a (M - 1) • E0 w W := by
          rw [(hF1 1 le_rfl (by omega)).2]; abel
        refine ⟨φ2 - a (M - 1) * (rhoRow w W ⬝ᵥ coeffVec w u1), ?_⟩
        rw [h2, act_sub, act_E0_smul_scalar, hφ2, sub_smul]
        abel
  have hSelf : SelfEq S j (Fp 1) (a j) (a (M - j)) u :=
    key (constantCoeff u) (u - constantCoeff u • (1 : LambdaField⟦X⟧)) (by simp)
      (by abel)
  exact transverse_of_sums hW S u hu j d (j + d) Fp Fm (Fp 1) a (fun t => a (M - t))
    (Or.inl hFj) hsum hRj hRk hSelf

end SkewRestorationClock.Domino
