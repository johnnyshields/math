/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNative.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionNeutralPair
import SkewRestorationClock.Grid.FreeActionLowEnds
import SkewRestorationClock.Grid.FreeActionChartLf

/-!
# The adjoint of the opposite child's neutral head is a native projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `eq:flags`): "the opposite selected child contributes `-Bv`" with `B = A^*` the
turned choice through `K`, and `A` a neutral projection of the plus read.

`hnat_core`: the incident child is the strip of the half-turned mark `ω_K^*` over the half-turned row
outer `R^*`; the mate `P` has the end windows of `ω_K`.  Then the adjoint, for the Gram matrix of
`W`, of the neutral head of the child at the window `a p` is the projection `P_{L₁, U}` of a padded
inverse `L₁` whose flags are one of the two neutral lists of any base with the lists of `P` at the
two caps, in the initial gauge `U` of `P`.  The proof: the adjoint is the neutral head of the
forward strip `ω_K ∘ R` (`neutralHead_rotate_adj`, `neutralHead_translate`); that head is the
projection of the window block of the strip board with a gauge that agrees with the initial gauge of
`P` through degree `w` (`unitU_low_eq`, `lowEnds_of_windowsAgree`); the flags of the window are
`slotHead ω_K.case s t R C 0 0`, which is a neutral list of any base with the same caps
(`neutral_pair_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- A base has distinct phases when the attachment case is mixed. -/
theorem isBase_st {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (h : IsBase cs s t R C) :
    s ≠ t ∨ ¬ cs.IsMixed := by
  cases cs
  · exact Or.inr (by simp [AttachCase.IsMixed])
  · exact Or.inr (by simp [AttachCase.IsMixed])
  · exact Or.inl (fun e => h.2 (e ▸ h.1))
  · exact Or.inl (fun e => h.2 (e ▸ h.1))

/-- A set of `Fin (w + 1)` whose image in `ℕ` is `T` is the filter of the elements lying in `T`. -/
theorem filter_eq_of_map {w : ℕ} {S : Finset (Fin (w + 1))} {T : Finset ℕ}
    (h : S.map Fin.valEmbedding = T) :
    Finset.univ.filter (fun c : Fin (w + 1) => (c : ℕ) ∈ T) = S := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← h, Finset.mem_map,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨x, hx, hxc⟩
    have : x = c := Fin.ext hxc
    exact this ▸ hx
  · intro hc; exact ⟨c, hc, rfl⟩

/-- The three head lists of a strip: the caps and the neutral list. -/
theorem strip_cap_lists {ω : MarkedInner} {s t p : ℕ} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ}
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    ∃ Rb Cb : Finset ℕ, IsBase ω.case s t Rb Cb ∧
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0 =
        slotHead ω.case s t Rb Cb 0 1 ∧
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width N =
        slotHead ω.case s t Rb Cb 1 0 ∧
      ∀ a, 1 ≤ a → a < N →
        headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width a =
          slotHead ω.case s t Rb Cb 0 0 := by
  obtain ⟨Rb, Cb, hb, h0, hneut⟩ := strip_heads hω hp hf hph hR hspR hRrow
  refine ⟨Rb, Cb, hb, h0, ?_, hneut⟩
  have := compose_head_eq hω hp hf hph hR (j := N) (by omega)
  have hX := wordX_span hR
  have hY := wordY_span hR
  rw [hspR] at hX hY
  rw [hX, hY, h0, slotHead_slotHead] at this
  exact this

/-- **The adjoint of the neutral head of the opposite child is a native projection.**  See the module
docstring.  `ωE = ω_K^*`, `RE = R^*` are the data of the child strip; `W` has the low coefficients of
`J Γ` of the forward strip `ω_K ∘ R`; `(cs, s₀, t₀, R₀, C₀)` is any base whose caps are the lists of
`P` at `0` and `K`. -/
theorem hnat_core {p w a N K ν : ℕ} {ωK ωE : MarkedInner} {R'' RE : Diagram} (P : Profile (ν + 1))
    (hω : ωK.IsLegal) (hp : ωK.period = p) (hf : 2 ≤ p) (hR : IsConnectedSkew R'')
    (hspR : span R'' = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R'' i = 0)
    (ha1 : 1 ≤ a) (haN : a < N) (hE : ωE = ωK.rotate) (hRE : RE = rotate R'')
    (hw : ωK.width = w) (hcast : ωE.width = w) (hK1 : 1 ≤ K)
    (hspP : K * p + w = Prof.span P) (hwin : WindowsAgree p ωK.E P.cells)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1)) {W : LambdaField⟦X⟧}
    (hW : ∀ n ≤ w, coeff n W = coeff n (jtSeries * gammaPair (ωK.compose R'')))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ} (hbase : IsBase cs s₀ t₀ R₀ C₀)
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s₀ t₀ R₀ C₀ 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p w K = slotHead cs s₀ t₀ R₀ C₀ 1 0) :
    ∃ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      (IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1) ∨
       IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 1 1).1)) ∧
      adj (gram w W) (castMat hcast (neutralHead ωE RE p a)) =
        projOpOf L₁ jtSeries (unitU w (endBoardInit P w) jtSeries) := by
  subst hE hRE hw
  have getPh : ∀ ω : MarkedInner, ω.IsLegal → ∃ s t : ℕ, ω.HasPhases s t := by
    intro ω hω
    obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
    obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    exact ⟨s, t, hph⟩
  obtain ⟨s, t, hph⟩ := getPh ωK hω
  obtain ⟨s', t', hph'⟩ := getPh ωK.rotate (MarkedInner.isLegal_rotate hω)
  obtain ⟨Rb, Cb, hb, h0, hN, hneut⟩ := strip_cap_lists hω hp hf hph hR hspR hRrow
  have hw0 := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hsp := strip_span hω hp hR
  rw [hspR] at hsp
  have hC := hω.isConnectedSkew_compose hR
  obtain ⟨hmP0, hmPK⟩ := headLists_ends_compose_of_windowsAgree hω hp hf P hK1 hspP.symm hwin hR
  rw [hspR] at hmPK
  have h01 : slotHead cs s₀ t₀ R₀ C₀ 0 1 = slotHead ωK.case s t Rb Cb 0 1 :=
    hI.symm.trans (hmP0.trans h0)
  have h10 : slotHead cs s₀ t₀ R₀ C₀ 1 0 = slotHead ωK.case s t Rb Cb 1 0 :=
    hT.symm.trans (hmPK.trans hN)
  have hpair := neutral_pair_eq (isBase_st hbase) (isBase_st hb) h01 h10
  obtain ⟨hL, h0L, -⟩ := bdL_facts (ωK.compose R'')
  have hk1 : 1 ≤ N - a := by omega
  have hkN : N - a < N := by omega
  obtain ⟨c1, c2⟩ := strip_cuts hω hp hf hR hspR hRrow hk1 hkN
  have hkp : (N - a) * p < N * p := Nat.mul_lt_mul_of_pos_right hkN hp0
  have hwin' : (N - a) * p + (ωK.width + 1) ≤ Prof.span (cellProfile (ωK.compose R'')).2 + 1 := by
    rw [hsp]; omega
  have hLowE := lowEnds_of_windowsAgree hω hp hf P hK1 hspP.symm hwin hR
  have hU1 : ∀ n ≤ ωK.width,
      coeff n (unitU (Prof.span (cellProfile (ωK.compose R'')).2) (bdL (ωK.compose R''))
        jtSeries) = coeff n (unitU ωK.width (endBoardInit P ωK.width) jtSeries) := by
    intro n hn
    have e1 := unitU_low_eq hL h0L (Prof.isPaddedInverse_properPaddedInverse P)
      (Prof.properPadded_zero_notMem P) (by omega) (by omega)
      (by rw [zero_add]; exact hcut1) (fun c hc => (hLowE.1 c hc).symm)
      (fun c hc => (hLowE.2.1 c hc).symm) n hn
    rw [e1]
    exact unitU_blk_agree (H := jtSeries) _ (by omega) hcut1 n hn
  have hU0 : constantCoeff (unitU (Prof.span (cellProfile (ωK.compose R'')).2)
      (bdL (ωK.compose R'')) jtSeries) ≠ 0 := by
    rw [unitU_const hL h0L]; exact one_ne_zero
  have hloc : neutralHead ωK R'' p (N - a) =
      projOpOf (Operators.blk (bdL (ωK.compose R'')) ((N - a) * p) ((N - a) * p) (ωK.width + 1))
        jtSeries (unitU ωK.width (endBoardInit P ωK.width) jtSeries) := by
    unfold neutralHead projOp
    exact blk_projOpOf_local _ jtSeries _ hwin' c1 c2 _ hU1 hU0
  -- the adjoint
  have hG0 := constantCoeff_HG (ωK.compose R'')
  have hGu := isUnit_det_gram (w := ωK.width) hG0
  have hGs := gram_symm (w := ωK.width) (jtSeries * gammaPair (ωK.compose R''))
  have hrot := neutralHead_rotate_adj hω hp hf hph' hR hspR hRrow (a := a) (k := N - a)
    (by omega) ha1 hk1
  have hadj : adj (gram ωK.width W) (castMat hcast (neutralHead ωK.rotate (rotate R'') p a)) =
      projOpOf (Operators.blk (bdL (ωK.compose R'')) ((N - a) * p) ((N - a) * p)
        (ωK.width + 1)) jtSeries (unitU ωK.width (endBoardInit P ωK.width) jtSeries) := by
    rw [show castMat hcast (neutralHead ωK.rotate (rotate R'') p a) =
      castMat (MarkedInner.width_rotate ωK) (neutralHead ωK.rotate (rotate R'') p a) from rfl,
      hrot, Operators.gram_congr hW, adj_adj hGu hGs, ← hloc]
    exact neutralHead_translate hω hp hf hph hR hspR hRrow ha1 haN hk1 hkN
  -- the flags
  have hflC : (winSel ((N - a) * p) ωK.width hwin'
      (Finset.univ.image (Prof.properCol (cellProfile (ωK.compose R'')).2))).map
        Fin.valEmbedding = (slotHead ωK.case s t Rb Cb 0 0).2 := by
    rw [winSel_cols_map _ hwin' (Nat.mul_pos hk1 hp0), headLists_cellProfile hC,
      hneut (N - a) hk1 hkN]
  have hflR : (winSel ((N - a) * p) ωK.width hwin'
      (Finset.univ.image (Prof.properRow (cellProfile (ωK.compose R'')).2))).map
        Fin.valEmbedding = (slotHead ωK.case s t Rb Cb 0 0).1 := by
    rw [winSel_rows_map _ hwin' (by rw [hsp]; omega), headLists_cellProfile hC,
      hneut (N - a) hk1 hkN]
  have hpad := isPaddedInverse_blk hL hwin' c1 c2
  have fC := filter_eq_of_map hflC
  have fR := filter_eq_of_map hflR
  refine ⟨_, ?_, hadj⟩
  rcases hpair with h | h
  · left
    rw [← h, fC, fR]; exact hpad
  · right
    rw [← h, fC, fR]; exact hpad

end SkewRestorationClock.Grid
