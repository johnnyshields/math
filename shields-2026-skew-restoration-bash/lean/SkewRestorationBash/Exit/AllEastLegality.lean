/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastLegalitySource
import SkewRestorationBash.Exit.ActualCapSupport

/-!
# Legality of the extra row and column of the all-east mate

The true caps of the mate at a pin that is zero in both readings have the row positions of a
connected head \(V\) and its column positions with column zero replaced by an extra column.  If the
extra columns are \(t'\) (forward) and \(w - s'\) (turned), then

* neither extra column is the terminal position \(w\), and
* the board \(V\) with the row \(s'\) added and the column \(t'\) added has prefix charge at
  least one at every position below \(w\), so it is connected also when \(s' < t'\).

A zero of the charge, or a terminal extra column, would be a square cut of one cap, and the two cap
slopes would then have product zero through \(w\), against `tts_allEast_mate_product_ne_zero`.

The paper (`rs:spanning-zero`): "A terminal detached unit \(u_\sigma=w\) would have slope exactly
\(-z^w\); the other cap slope has degree at least one, so this is excluded.  [...] Hence \(U\) is
connected in both tail orders."

Sorry-free.
-/

open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowPos colPos rowSet colSet)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

/-- The position sets of the seats of an actual cap are its flag lists. -/
theorem cap_position_images {D : Diagram} {w : ℕ} (A : OneTailActualCap D w) :
    (Finset.univ.image fun i : MarkedCapSeat D w => ((rowPos (nativeBeta D) i.val : ℕ) : ℤ)) =
        A.rows.image (fun i => (i.val : ℤ)) ∧
      (Finset.univ.image fun i : MarkedCapSeat D w => ((colPos (nativeBeta D) i.val : ℕ) : ℤ)) =
        A.cols.image (fun i => (i.val : ℤ)) := by
  classical
  constructor
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(A.rowEquiv i).val, (A.rowEquiv i).2, ?_⟩
      rw [A.row_position i]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨A.rowEquiv.symm ⟨r, hr⟩, ?_⟩
      have := A.row_position (A.rowEquiv.symm ⟨r, hr⟩)
      rw [A.rowEquiv.apply_symm_apply] at this
      rw [← this]
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(A.colEquiv i).val, (A.colEquiv i).2, ?_⟩
      rw [A.col_position i]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨A.colEquiv.symm ⟨r, hr⟩, ?_⟩
      have := A.col_position (A.colEquiv.symm ⟨r, hr⟩)
      rw [A.colEquiv.apply_symm_apply] at this
      rw [← this]

/-- The position sets of the seats of a cap of `ZeroCapShape`: the row positions of the head and
its column positions with column zero replaced by the extra column. -/
theorem zero_cap_images {D : Diagram} {w m : ℕ} (A : OneTailActualCap D w)
    (U : BetaDiagram (m + 1)) (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hsh : ZeroCapShape w m U A.rows A.cols) (u : ℕ) (hu : u ∈ A.cols.map Fin.valEmbedding)
    (hcol : colSet U = (A.cols.map Fin.valEmbedding).erase u) :
    (Finset.univ.image fun i : MarkedCapSeat D w => ((rowPos (nativeBeta D) i.val : ℕ) : ℤ)) =
        Xpos U ∧
      (Finset.univ.image fun i : MarkedCapSeat D w => ((colPos (nativeBeta D) i.val : ℕ) : ℤ)) =
        (insert (u : ℤ) (Ypos U)).erase 0 := by
  classical
  obtain ⟨hR, hC⟩ := cap_position_images A
  have hnz : ∀ n : ℕ, n ∈ A.cols.map Fin.valEmbedding → n ≠ 0 := by
    intro n hn h0
    obtain ⟨i, hi, e⟩ := Finset.mem_map.mp hn
    apply A.no_zero
    have : i = 0 := Fin.ext (by rw [Fin.val_zero]; exact e.trans h0)
    exact this ▸ hi
  have hcast : ∀ (S : Finset (Fin (w + 1))) (T : Finset ℤ), (∀ x ∈ T, 0 ≤ x) →
      (∀ n : ℕ, n ∈ S.map Fin.valEmbedding ↔ (n : ℤ) ∈ T) →
      S.image (fun i => (i.val : ℤ)) = T := by
    intro S T hT hiff
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (hiff i.val).mp (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    · intro hx
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hT x hx)
      obtain ⟨i, hi, e⟩ := Finset.mem_map.mp ((hiff n).mpr hx)
      exact Finset.mem_image.mpr ⟨i, hi, by rw [Fin.valEmbedding_apply] at e; rw [e]⟩
  constructor
  · rw [hR]
    apply hcast
    · intro x hx; exact (mem_Xpos_le U hx).1
    · intro n
      rw [hsh.1, Xpos_mem_iff, hUs]
  · rw [hC]
    apply hcast
    · intro x hx
      have := Finset.mem_of_mem_erase hx
      rcases Finset.mem_insert.mp this with h | h
      · rw [h]; positivity
      · exact (mem_Ypos_le U h).1
    · intro n
      have hmap : A.cols.map Fin.valEmbedding = insert u (colSet U) := by
        rw [hcol]; exact (Finset.insert_erase hu).symm
      rw [hmap, Finset.mem_erase, Finset.mem_insert, Finset.mem_insert, Ypos_mem_iff]
      have hn0 : n = u ∨ n ∈ colSet U → n ≠ 0 := fun h =>
        hnz n (by rw [hmap]; exact Finset.mem_insert.mpr h)
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro h0; exact hn0 h (by exact_mod_cast h0)
        · rcases h with h | h
          · left; rw [h]
          · right; right; exact h
      · rintro ⟨hne, h⟩
        rcases h with h | h | h
        · left; exact_mod_cast h
        · exact absurd (by exact_mod_cast h) hne
        · right; exact h

/-- **The support of the slope of a cap of `ZeroCapShape` across a cut of its charge.** -/
theorem zero_cap_slope_support {D : Diagram} {w m : ℕ} (A : OneTailActualCap D w)
    (U : BetaDiagram (m + 1)) (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hsh : ZeroCapShape w m U A.rows A.cols) (u : ℕ) (hu : u ∈ A.cols.map Fin.valEmbedding)
    (hcol : colSet U = (A.cols.map Fin.valEmbedding).erase u) {k : ℕ} (hk : k < w)
    (hcut : heightU U k + (if u ≤ k then 1 else 0) = 1) :
    ∀ n : ℕ, n ≤ k → (directedMarkedCapSlope D w).coeff n = 0 := by
  classical
  obtain ⟨hR, hC⟩ := zero_cap_images A U hUs hsh u hu hcol
  have hw : (w : ℤ) = U.row 0 - U.col (Fin.last m) := by
    have := hw_of_span U hUs
    exact this
  have hwX : (w : ℤ) ∈ Xpos U := by rw [hw]; exact top_mem_Xpos U
  have hu0 : (u : ℤ) ∉ Ypos U := by
    intro h
    rcases (Ypos_mem_iff U u).mp h with h0 | h1
    · apply A.no_zero
      obtain ⟨i, hi, e⟩ := Finset.mem_map.mp hu
      have : i = 0 := Fin.ext (by rw [Fin.val_zero]; exact e.trans h0)
      exact this ▸ hi
    · have := Finset.mem_erase.mp (hcol ▸ h1 : u ∈ (A.cols.map Fin.valEmbedding).erase u)
      exact this.1 rfl
  obtain ⟨iw, hiw⟩ : ∃ i : MarkedCapSeat D w, rowPos (nativeBeta D) i.val = w := by
    rw [← hR] at hwX
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hwX
    exact ⟨i, by exact_mod_cast hi⟩
  apply actual_cap_slope_support iw hiw hk
  rw [hR, hC, cap_height_extra U hu0 k]
  omega

set_option maxHeartbeats 3200000 in
-- The assembly runs through the exported cap and window data.
/-- **Legality of the extra row and column at a pin that is zero in both readings.**  The head
`U₀`, the turned head `U₁`, and the extra columns `uF`, `uT` of the two true caps satisfy: neither
extra column is the terminal position, and the board of `U₀` with the column `uF` and the row
`w - uT` added has prefix charge at least one below `w`. -/
theorem tts_allEast_pin_legal {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = false)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = false) :
    ∃ (m₀ m₁ : ℕ) (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
      (hU₀ : U₀.Connected) (hU₁ : U₁.Connected) (uF uT : ℕ),
      SkewCoframeRigidity.Coframe.span U₀ = χ.ω.width ∧
      SkewCoframeRigidity.Coframe.span U₁ = χ.ω.width ∧
      cellProfile (betaRealize U₁ hU₁) = cellProfile (betaRealize U₀.rotation hU₀.rotation) ∧
      ZeroCapShape χ.ω.width m₀ U₀ (OneTailActualCap.ofCut H χ.ω.width hd₀).rows
        (OneTailActualCap.ofCut H χ.ω.width hd₀).cols ∧
      ZeroCapShape χ.ω.width m₁ U₁ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U₀ hU₀) (k : ℤ) ∧
        Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U₀ hU₀) (k : ℤ)) ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (betaRealize U₁ hU₁) (k : ℤ) ∧
        Yw (rotate H) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (betaRealize U₁ hU₁) (k : ℤ)) ∧
      uF ∈ (OneTailActualCap.ofCut H χ.ω.width hd₀).cols.map Fin.valEmbedding ∧
      uT ∈ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.map Fin.valEmbedding ∧
      colSet U₀ = ((OneTailActualCap.ofCut H χ.ω.width hd₀).cols.map Fin.valEmbedding).erase uF ∧
      colSet U₁ = ((OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.map
        Fin.valEmbedding).erase uT ∧
      0 < uF ∧ uF < χ.ω.width ∧ 0 < uT ∧ uT < χ.ω.width ∧
      ∀ k : ℕ, k < χ.ω.width →
        1 ≤ heightU U₀ k + (if uF ≤ k then 1 else 0) -
          (if χ.ω.width - uT ≤ k then 1 else 0) := by
  classical
  have hnz := tts_allEast_mate_product_ne_zero hχ hW hHH hI hH hs hph hTT hNF hNH hd₀ hd₁
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let αZ := ttAlpha (spZ χ.ω s t hTT.2.2) χ.ω.width
  have hαZ : noTailTopEval χ.ω.width (X - C αZ) =
      noTailPanelMonic (cellProfile (spZ χ.ω s t hTT.2.2)).2 :=
    ttAlpha_spec hZc hw0 (hZs.trans rfl)
  obtain ⟨m₀, m₁, U₀, U₁, hm, ⟨hshF, hshT⟩,
      ⟨hU₀, hU₁, -, -, hsp₀, hsp₁, -, -, hwd₀, hwd₁⟩, hprof⟩ :=
    tts_allEast_mate_pin_flags hχ hW hHH hI hH hs hph hTT hNF hNH αZ hαZ hj hjM hlf hlt hd₀ hd₁
  obtain ⟨hU₀', hU₁', hprof'⟩ := hprof
  obtain ⟨uF, huF, -, hcolF⟩ := hshF.2.2.2
  obtain ⟨uT, huT, -, hcolT⟩ := hshT.2.2.2
  have hUs₀ : SkewCoframeRigidity.Coframe.span U₀ = χ.ω.width :=
    (betaRealize_span U₀ hU₀).symm.trans hsp₀
  have hUs₁ : SkewCoframeRigidity.Coframe.span U₁ = χ.ω.width :=
    (betaRealize_span U₁ hU₁).symm.trans hsp₁
  let AF := OneTailActualCap.ofCut H χ.ω.width hd₀
  let AT := OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁
  have hF0 : 0 < uF := by
    obtain ⟨i, hi, e⟩ := Finset.mem_map.mp huF
    by_contra h
    apply AF.no_zero
    have : i = 0 := Fin.ext (by rw [Fin.val_zero]; rw [Fin.valEmbedding_apply] at e; omega)
    exact this ▸ hi
  have hT0 : 0 < uT := by
    obtain ⟨i, hi, e⟩ := Finset.mem_map.mp huT
    by_contra h
    apply AT.no_zero
    have : i = 0 := Fin.ext (by rw [Fin.val_zero]; rw [Fin.valEmbedding_apply] at e; omega)
    exact this ▸ hi
  have hFle : uF ≤ χ.ω.width := by
    obtain ⟨i, -, e⟩ := Finset.mem_map.mp huF
    rw [Fin.valEmbedding_apply] at e
    have := i.isLt
    omega
  have hTle : uT ≤ χ.ω.width := by
    obtain ⟨i, -, e⟩ := Finset.mem_map.mp huT
    rw [Fin.valEmbedding_apply] at e
    have := i.isLt
    omega
  have hw : (χ.ω.width : ℤ) = U₀.row 0 - U₀.col (Fin.last m₀) := hw_of_span U₀ hUs₀
  have hpos0 : ∀ k : ℕ, k < χ.ω.width → 1 ≤ heightU U₀ k := fun k hk =>
    heightU_pos hU₀ (by rw [← hw]; exact_mod_cast hk)
  have hcF : ∀ {k : ℕ}, k < χ.ω.width → heightU U₀ k + (if uF ≤ k then 1 else 0) = 1 →
      ∀ n : ℕ, n ≤ k → (directedMarkedCapSlope H χ.ω.width).coeff n = 0 :=
    fun {k} hk hc => zero_cap_slope_support AF U₀ hUs₀ hshF uF huF hcolF hk hc
  have hcT : ∀ {k : ℕ}, k < χ.ω.width → heightU U₁ k + (if uT ≤ k then 1 else 0) = 1 →
      ∀ n : ℕ, n ≤ k → (directedMarkedCapSlope (rotate H) χ.ω.width).coeff n = 0 :=
    fun {k} hk hc => zero_cap_slope_support AT U₁ hUs₁ hshT uT huT hcolT hk hc
  have hz0 : ∀ k : ℕ, k < χ.ω.width → heightU U₀ k ≥ 1 := hpos0
  refine ⟨m₀, m₁, U₀, U₁, hU₀, hU₁, uF, uT, hUs₀, hUs₁, ?_, hshF, hshT, hwd₀, hwd₁, huF, huT,
    hcolF, hcolT, hF0, ?_, hT0, ?_, ?_⟩
  · exact hprof'
  · -- the forward extra column is not the terminal position
    by_contra hcon
    have hFw : uF = χ.ω.width := by omega
    have h1 := hcF (k := χ.ω.width - 1) (by omega) (by
      rw [heightU_pred_top U₀ hw (by omega), ite_eq_right (by omega)]; rfl)
    have h2 := hcT (k := 0) (by omega) (by
      rw [heightU_zero U₁, ite_eq_right (by omega)]; rfl)
    exact hnz (slope_product_zero_of_supports (k₁ := χ.ω.width - 1) (k₂ := 0) h1 h2 (by omega))
  · -- the turned extra column is not the terminal position
    by_contra hcon
    have hTw : uT = χ.ω.width := by omega
    have h1 := hcT (k := χ.ω.width - 1) (by omega) (by
      have hw1 : (χ.ω.width : ℤ) = U₁.row 0 - U₁.col (Fin.last m₁) := by
        have := hw_of_span U₁ hUs₁
        exact this
      rw [heightU_pred_top U₁ hw1 (by omega), ite_eq_right (by omega)]; rfl)
    have h2 := hcF (k := 0) (by omega) (by
      rw [heightU_zero U₀, ite_eq_right (by omega)]; rfl)
    exact hnz (slope_product_zero_of_supports (k₁ := 0) (k₂ := χ.ω.width - 1) h2 h1 (by omega))
  · -- the legality of the extended board
    intro k hk
    by_contra hcon
    have hk1 := hpos0 k hk
    have hA : χ.ω.width - uT ≤ k := by
      by_contra h; rw [ite_eq_right h] at hcon; omega
    have hB : ¬ uF ≤ k := by
      intro h; rw [ite_eq_left h, ite_eq_left hA] at hcon; omega
    have hC : heightU U₀ k = 1 := by
      rw [ite_eq_right hB, ite_eq_left hA] at hcon; omega
    have h1 := hcF (k := k) hk (by rw [hC, ite_eq_right hB]; rfl)
    have hk' : χ.ω.width - 1 - k < χ.ω.width := by omega
    have hT := heightU_turned U₀ U₁ hU₀' hU₁' hUs₀ hprof' hk'
    have e2 : χ.ω.width - 1 - (χ.ω.width - 1 - k) = k := by omega
    rw [e2, hC] at hT
    have h2 := hcT (k := χ.ω.width - 1 - k) hk' (by
      rw [hT, ite_eq_right (by omega)]; rfl)
    exact hnz (slope_product_zero_of_supports (k₁ := k) (k₂ := χ.ω.width - 1 - k) h1 h2
      (by omega))

end SkewRestorationBash
