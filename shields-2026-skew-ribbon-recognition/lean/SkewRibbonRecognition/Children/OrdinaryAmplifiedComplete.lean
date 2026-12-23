/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.OrdinaryCompletePairs
import SkewRibbonRecognition.Children.OrdinaryTwoCopyPhysical
import SkewRibbonRecognition.Children.FiniteResponseClosures

/-!
# The amplified ordinary coface products

Formalizes the actual marked and empty child comparisons
and their complete products in `ph:ordinary-two-copy`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

private theorem twoCopy_private_flags_a {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t : ℤ} (hp : μ.HasPhases s t) {x : ℤ} (hv : (μ.width : ℤ) < x) (hr : x < μ.period) :
    (x ∈ betaX (twoCopy μ) ↔ x ∈ betaX μ.E) ∧
    (μ.period + x ∈ betaX (twoCopy μ) ↔ x ∈ betaX μ.E) ∧
    (x ∈ betaY (twoCopy μ) ↔ x ∈ betaY μ.E) ∧
    (μ.period + x ∈ betaY (twoCopy μ) ↔ x ∈ betaY μ.E) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs, hsv, ht, htv, hv0, hvr, hsp, -⟩ := ordWordsH hl hc hp
  rcases hp with ⟨hW, hs0, ht0⟩ | ⟨hW, hph⟩
  · rw [empty_betaX_twoCopy hl hW, empty_betaX_twoCopy hl hW,
      empty_betaY_twoCopy hl hW, empty_betaY_twoCopy hl hW]
    simp only [mem_ordBm, mem_ordCm, mem_betaX_iff_Xw hJ, mem_betaY_iff_Yw hJ, hsp,
      add_sub_cancel_left]
    omega
  · rw [mem_betaX_twoCopy hl hW hc hph, mem_betaX_twoCopy hl hW hc hph,
      mem_betaY_twoCopy hl hW hc hph, mem_betaY_twoCopy hl hW hc hph]
    simp only [mem_ordBp, mem_ordBm, mem_ordCp, mem_ordCm, mem_betaX_iff_Xw hJ,
      mem_betaY_iff_Yw hJ, hsp, add_sub_cancel_left]
    omega

private theorem ordinary_twoCopy_actual_ports {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t δ i j : ℤ} (hp : μ.HasPhases s t)
    (hiv : (μ.width : ℤ) < i) (hjr : j < μ.period) (hir : i < μ.period)
    (hjv : (μ.width : ℤ) < j)
    (hiX : i ∉ betaX μ.E) (hjY : j ∈ betaY μ.E)
    (hid : (μ.width : ℤ) < i - δ) (hidr : i - δ < μ.period)
    (hjd : (μ.width : ℤ) < j - δ) (hjdr : j - δ < μ.period)
    (hXd : i - δ ∈ betaX μ.E) (hYd : j - δ ∉ betaY μ.E)
    (hline : i + j = μ.period + s + t + δ) :
    let Z := twoCopy μ
    let a := μ.period + i
    let b := μ.period + j
    let e := (μ.width : ℤ) - s - t
    a ∉ betaX Z ∧ a + e ∉ betaX (SkewGluing.rotate Z) ∧
    b ∈ betaY Z ∧ b + e ∈ betaY (SkewGluing.rotate Z) ∧
    (μ.width : ℤ) < a ∧ (μ.width : ℤ) < a + e ∧ (μ.width : ℤ) < b ∧ (μ.width : ℤ) < b + e ∧
    a < span Z ∧ a + e < span (SkewGluing.rotate Z) := by
  dsimp only
  have hZ := isConnectedSkew_twoCopy hl
  have hsp := span_twoCopy hl
  have hr0 := hl.period_pos
  have hv0 : 0 ≤ (μ.width : ℤ) := by positivity
  have hm : 2 * μ.period + μ.width - (i - δ) =
      μ.period + j + ((μ.width : ℤ) - s - t) := by omega
  have hn : 2 * μ.period + μ.width - (j - δ) =
      μ.period + i + ((μ.width : ℤ) - s - t) := by omega
  have hi := (twoCopy_private_flags_a hl hc hp hiv hir).2.1.not.mpr hiX
  have hj := (twoCopy_private_flags_a hl hc hp hjv hjr).2.2.2.mpr hjY
  have hXi := (twoCopy_private_flags_a hl hc hp hid hidr).1.mpr hXd
  have hYj := (twoCopy_private_flags_a hl hc hp hjd hjdr).2.2.1.not.mpr hYd
  refine ⟨hi, ?_, hj, ?_, by omega, by omega, by omega, by omega, by omega, ?_⟩
  · rw [← hn, betaX_rotate hZ, Finset.mem_image]
    rintro ⟨y, hy, h⟩
    have : y = j - δ := by omega
    exact hYj (this ▸ hy)
  · rw [← hm, betaY_rotate hZ, Finset.mem_image]
    exact ⟨i - δ, hXi, by rw [hsp]⟩
  · rw [span_rotate]; omega

/-- The genuine marked or empty factor in an ordinary field. -/
noncomputable def ordinaryTwoCopyMarkMinor (μ : MarkedInner) (s t : ℤ) (opposite : Bool) : Lambda := by
  classical
  exact if μ.W = ∅ then 1 else if opposite then markCofactor μ.W μ.width t else markCofactor μ.W s 0

set_option maxHeartbeats 1200000 in
/-- The actual two-copy amplification produces both strict child comparisons and their complete
products from the same active rational matrix entry. The `G` and `P` field normalizers are the
actual returned coefficients of their respective fields. -/
theorem ordinary_complete_amplified_a {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .a)
    (hp : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hpr : p.val < L.μ.period) (hgr : g.val < L.μ.period)
    (hpd : (L.μ.width : ℤ) < p.val - L.δ) (hpdr : p.val - L.δ < L.μ.period)
    (hgd : (L.μ.width : ℤ) < g.val - L.δ) (hgdr : g.val - L.δ < L.μ.period)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    let Z := twoCopy L.μ
    let e := (L.μ.width : ℤ) - s - t
    let i := L.μ.period + p.val
    let j := L.μ.period + g.val
    let P := (cellProfile Z).2
    let P' := (cellProfile (SkewGluing.rotate Z)).2
    ∃ q : ℚ, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) =
        (q : CoordField (LandingCoords L)) ∧
    (-q = 1 ∨ -q = -1) ∧ OrdinaryCompletePair Z i j (i + e) (j + e) ∧
    ∃ (M : OrdinaryMarkBlock P L.μ.width (ordinaryTwoCopyMarkMinor L.μ s t false))
      (M' : OrdinaryMarkBlock P' L.μ.width (ordinaryTwoCopyMarkMinor L.μ s t true))
      (bG bG' bP bP' : ℕ),
      (cellProfile Z).1 - bG = (cellProfile (SkewGluing.rotate Z)).1 - bG' ∧
      (cellProfile Z).1 - bP = (cellProfile (SkewGluing.rotate Z)).1 - bP' ∧
      cellSchur (ordinaryPrivateCells P bG M.cut) = cellSchur (ordinaryPrivateCells P' bG' M'.cut) ∧
      cellSchur (ordinaryPrivateCells P bP M.cut) = cellSchur (ordinaryPrivateCells P' bP' M'.cut) := by
  classical
  dsimp only
  have hshape := (ordinary_response_closure_of_current hb hcur hc hp).1 σ
  have hl := L.legal
  have hZ := isConnectedSkew_twoCopy hl
  have hZ' := isConnectedSkew_rotate hZ
  have hpv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
  have hgv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
  have hpX := (Finset.mem_filter.mp p.2).2
  have hgY := (Finset.mem_filter.mp g.2).2
  have hXd := active_target_memH hc hp σ p g hpd hpdr hne
  have hYd : g.val - L.δ ∉ betaY L.μ.E := by
    intro hY
    obtain ⟨j, hj⟩ := (properCols_ex_iff (cellProfile L.μ.E).2 (g.val - L.δ)).mpr
      ⟨Endpoints.mem_betaY_iff.mp hY, by omega⟩
    have hv := ordThetaPoint_eq_zero_of_column (landingBaseAlphabet L s t)
      (cellProfile L.μ.E).2 (by simpa using base_rotate_det_ne_zeroH (L := L) hc hp) j
    change (cellProfile L.μ.E).2.zeta j.castSucc = _ at hj
    rw [hj] at hv
    have hF := landingF₁_inr_closedH (L := L) hc hp σ g hgd
    simp only [Int.toNat_natCast] at hF
    have hF0 : landingF₁ L s t σ (.inr g) = 0 := by
      rw [hF]
      change ordThetaPoint (landingBaseAlphabet L s t) (cellProfile L.μ.E).2 (g.val - L.δ) / _ = 0
      rw [hv, zero_div]
    have hgp : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inl p) = 0 := by
      unfold firstMatrix
      rw [hF0]
      exact map_zero _
    apply hne
    rw [hshape.2.2.1 (.inl p) (.inr g), hgp, neg_zero]
  obtain ⟨q, hq, -⟩ := active_relation_branchH hb hcur hc hp σ hshape p g hpd hpdr hXd hne
  have hline₀ := active_line_branchH hb hcur hc hp σ p g hne
  have hline : p.val + g.val = L.μ.period + s + t + L.δ := by
    have hn : (0 : ℤ) ≤ L.μ.width := by positivity
    rw [Int.toNat_of_nonneg (show 0 ≤ p.val by omega),
      Int.toNat_of_nonneg (show 0 ≤ g.val by omega), hl.period_toNat_cast] at hline₀
    omega
  refine ⟨q, hq, ?_⟩
  let Z := twoCopy L.μ
  let P := (cellProfile Z).2
  let P' := (cellProfile (SkewGluing.rotate Z)).2
  let i := L.μ.period + p.val
  let j := L.μ.period + g.val
  let e := (L.μ.width : ℤ) - s - t
  let i' := i + e
  let j' := j + e
  obtain ⟨hiX, hi'X, hjY, hj'Y, hiv, hi'v, hjv, hj'v, hiN, hi'N⟩ :=
    ordinary_twoCopy_actual_ports hl hc hp hpv hgr hpr hgv hpX hgY hpd hpdr hgd hgdr hXd hYd hline
  change i ∉ betaX Z at hiX
  change i' ∉ betaX (SkewGluing.rotate Z) at hi'X
  change j ∈ betaY Z at hjY
  change j' ∈ betaY (SkewGluing.rotate Z) at hj'Y
  obtain ⟨jk, hjk⟩ := (properCols_ex_iff P j).mpr ⟨Endpoints.mem_betaY_iff.mp hjY, by
    have h := hl.period_pos; dsimp [j]; omega⟩
  obtain ⟨jk', hjk'⟩ := (properCols_ex_iff P' j').mpr ⟨Endpoints.mem_betaY_iff.mp hj'Y, by omega⟩
  have hiX' : ∀ l, P.xi l ≠ i := fun l he => hiX (Endpoints.mem_betaX_iff.mpr ⟨l, he⟩)
  have hi'X' : ∀ l, P'.xi l ≠ i' := fun l he => hi'X (Endpoints.mem_betaX_iff.mpr ⟨l, he⟩)
  have hi₂ : i < P.xi 0 := by rwa [← span_eq_xi_zero hZ]
  have hi₂' : i' < P'.xi 0 := by rwa [← span_eq_xi_zero hZ']
  obtain ⟨hg0, hg'0, hG, hP⟩ := ordinary_twoCopy_physical_a hb hcur hc hp σ hshape p g hpr hgr
    hpd hpdr hgd hgdr hXd hline q hq
  change mixedG (SkewGluing.rotate Z) j' / _ = _ * (mixedG Z j / _) at hG
  rw [mixedG_at_properCol jk' hjk', mixedG_at_properCol jk hjk] at hG
  change mixedQ Z i' / _ = _ * (cofaceP P i / _) at hP
  have hP' : cofaceP P' i' / mixedGt (SkewGluing.rotate Z) (L.μ.widthZ - s) =
      ((-q : ℚ) : FractionRing Lambda) * (cofaceP P i / mixedGt Z t) := by
    unfold mixedQ at hP
    rw [(rotate_profile_facts hZ i').2]
    simpa only [Rat.cast_neg] using hP
  have hG' : cofaceG P' jk' / mixedGt (SkewGluing.rotate Z) (L.μ.widthZ - s) =
      ((-q : ℚ) : FractionRing Lambda) * (cofaceG P jk / mixedGt Z t) := by
    simpa only [Rat.cast_neg] using hG
  have hjkV : (L.μ.width : ℤ) < properCols P jk := by rwa [hjk]
  have hjk'V : (L.μ.width : ℤ) < properCols P' jk' := by rwa [hjk']
  rcases hp with ⟨hW, hs, ht⟩ | ⟨hW, hp⟩
  · let M := ordinary_empty_mark_block P
    let M' := ordinary_empty_mark_block P'
    have hv := MarkedInner.width_eq_zero_of_eq_empty hW
    have hvz : L.μ.widthZ = 0 := by change (L.μ.width : ℤ) = 0; rw [hv]; rfl
    have hm : (1 : Lambda) ∈ lowLetters L.μ.width := (lowLetters _).one_mem
    have hM : OrdinaryMarkBlock P L.μ.width (1 : Lambda) := by simpa only [hv] using M
    have hM' : OrdinaryMarkBlock P' L.μ.width (1 : Lambda) := by simpa only [hv] using M'
    simp only [hs, ht, hvz, sub_zero, ordinary_zero_normalizer, div_one] at hG' hP'
    obtain ⟨hsg, hCh, bG, bG', bP, bP', -, -, -, -, -, -, hrG, hrP, hg, hp⟩ :=
      ordinary_complete_pair_of_raw hZ hM hM' one_ne_zero one_ne_zero hm hm jk jk' hjkV hjk'V
        hiv hi'v hiX' hi'X' hi₂ hi₂' (q := -q) (by simpa only [map_one, div_one, mul_one] using hG')
        (by simpa only [map_one, div_one, mul_one] using hP')
    rw [hjk, hjk'] at hCh
    rw [show ordinaryTwoCopyMarkMinor L.μ s t false = 1 by simp [ordinaryTwoCopyMarkMinor, hW],
      show ordinaryTwoCopyMarkMinor L.μ s t true = 1 by simp [ordinaryTwoCopyMarkMinor, hW]]
    exact ⟨hsg, hCh, hM, hM', bG, bG', bP, bP', hrG, hrP, hg, hp⟩
  · obtain ⟨hm₁, hm₂, hm₁v, hm₂v⟩ := markCofactor_data hl hc hp hW
    obtain ⟨M⟩ := ordinary_low_mark_block_twoCopy hl hc hp hW
    obtain ⟨M'⟩ := ordinary_upper_mark_block_twoCopy hl hc hp hW
    obtain ⟨-, hL⟩ := ordinary_mark_solve_Z hl hc hp hW
    have hU := ordinary_mark_solve_star_Z hl hc hp hW
    have hmap₂ := (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hm₂
    obtain ⟨hsg, hCh, bG, bG', bP, bP', -, -, -, -, -, -, hrG, hrP, hg, hp⟩ :=
      ordinary_complete_pair_of_raw hZ M M' hm₁ hm₂ hm₁v hm₂v jk jk' hjkV hjk'V hiv hi'v
        hiX' hi'X' hi₂ hi₂' (normalized_ordinary_clear hg0 hmap₂ hL hU hG')
        (normalized_ordinary_clear hg0 hmap₂ hL hU hP')
    rw [hjk, hjk'] at hCh
    have hW0 := Finset.nonempty_iff_ne_empty.mp hW
    rw [show ordinaryTwoCopyMarkMinor L.μ s t false = markCofactor L.μ.W s 0 by
      simp [ordinaryTwoCopyMarkMinor, hW0],
      show ordinaryTwoCopyMarkMinor L.μ s t true = markCofactor L.μ.W L.μ.width t by
        simp [ordinaryTwoCopyMarkMinor, hW0]]
    exact ⟨hsg, hCh, M, M', bG, bG', bP, bP', hrG, hrP, hg, hp⟩

end SkewRibbonRecognition
