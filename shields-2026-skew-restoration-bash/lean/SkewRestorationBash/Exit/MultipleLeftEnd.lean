/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReferenceBack
import SkewRestorationBash.Exit.MultipleEnumMatch
import SkewRestorationBash.Exit.MultipleAssembly
import SkewRestorationBash.Exit.MultipleCapPositions

/-!
# The left zero end of a run in a link

The first node of a run in the link is a window whose gap positions at its grid are known (the
induction hypothesis of the sweep).  Its flag positions in the link are the mate's, shifted by the
least column of the lower occurrence (`link_gap_flags`); the mate's are the reference's
(`reference_positions_of_gapPositions`); and the reference window's labels are the reference's
positions (`window_row_positions`).  So the link's window and the reference window have the same
labels, and `gap_window_blocks_eq` gives the equality of their normalized blocks in Toeplitz gauges
of the same series.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix Shields

section LeftEnd

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **The positions of the reference diagram's window, from the gap positions of the mate.** -/
theorem reference_positions_words {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    {G : Diagram} (hG : IsConnectedSkew G) {m k : ℕ}
    (hrec : NativeForwardWordReceipt η G m s t) (hk : k < m) {j : ℕ} (hj : j < span D) {d : ℕ}
    (hdp : η.width + 1 + (d + 1) = η.period.toNat) (hGP : GapPositions η D H j) :
    ∀ r₀ : ℕ, η.width < r₀ → r₀ < η.period.toNat →
      ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)) ↔
          Xw G ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1) ∧
        ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)) ↔
          Yw G ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1) := by
  obtain ⟨hR, hC⟩ := reference_positions_of_gapPositions hη hq hph hD hH hspanH hG hrec hk hj hdp hGP
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hspanG : span G = m * η.period.toNat + η.width := by
    have := hrec.1
    have h2 : (span G : ℤ) = ((m * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast; rw [hpz]; exact this
    exact_mod_cast h2
  intro r₀ hr0 hr1
  have hb1 : 0 < k * η.period.toNat + r₀ := by omega
  have hb2 : k * η.period.toNat + r₀ < span G := by
    have h1 : (k + 1) * η.period.toNat ≤ m * η.period.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (k + 1) * η.period.toNat = k * η.period.toNat + η.period.toNat := by ring
    omega
  exact ⟨(hR r₀ hr0 hr1).trans (rows_mem_iff_word hG hb1 hb2),
    (hC r₀ hr0 hr1).trans (cols_mem_iff_word hG hb1 hb2)⟩


/-- **The positions of the reference diagram's window, from known gap words.**  If the mate's
words at grid `j` are the native words of the inner on the gap residues (`GapWordsAt`), its flag
positions there are the native reference's. -/
theorem reference_positions_of_words {η : MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {H : Diagram} (hH : IsConnectedSkew H) {G : Diagram}
    {m k j : ℕ} (hrec : NativeForwardWordReceipt η G m s t) (hk : k < m)
    (hjH : (j + 1) * η.period.toNat ≤ span H)
    (hgw : ∀ r : ℤ, η.widthZ < r → r < η.period →
      Xw H ((j : ℤ) * η.period + r) = Xw η.E r ∧ Yw H ((j : ℤ) * η.period + r) = Yw η.E r) :
    ∀ r₀ : ℕ, η.width < r₀ → r₀ < η.period.toNat →
      ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)) ↔
          Xw G ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1) ∧
        ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)) ↔
          Yw G ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1) := by
  intro r₀ hr0 hr1
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hb1 : 0 < j * η.period.toNat + r₀ := by omega
  have hb2 : j * η.period.toNat + r₀ < span H := by
    have h2 : (j + 1) * η.period.toNat = j * η.period.toNat + η.period.toNat := by ring
    omega
  have hgw' := hgw (r₀ : ℤ) (by change (η.width : ℤ) < r₀; exact_mod_cast hr0)
    (by rw [← hpz]; exact_mod_cast hr1)
  have e : ((j : ℤ) * η.period + r₀) = ((j * η.period.toNat + r₀ : ℕ) : ℤ) := by
    push_cast; rw [hpz]
  rw [e] at hgw'
  obtain ⟨hX, hY⟩ := native_reference_words hη hph hrec hk r₀ hr0 hr1
  exact ⟨(rows_mem_iff_word hH hb1 hb2).trans (by rw [hgw'.1, hX]),
    (cols_mem_iff_word hH hb1 hb2).trans (by rw [hgw'.2, hY])⟩

end LeftEnd

section Link

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  {c : SelectedCoordinate X hX} {d : ℕ} {J J' : Type*} [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J'] {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)} {nx : ℕ}

set_option maxHeartbeats 800000 in
/-- **The left zero end of a run in a link.**  The link's window at the grid `j` of a mate whose
reference positions are known (`hw`: the mate's row and column positions at `j p + r₀` are the
word bits of the native reference diagram at `k p + r₀`) has the same normalized block, in a Toeplitz
gauge, as the native reference window.  `hw` is `reference_positions_words` for known gap positions
and `reference_positions_of_words` for known gap words. -/
theorem link_left_end_blocks {η : MarkedInner} {D H : Diagram}
    {F v u n' : ℕ} (h : LinkHyps (cellProfile H).2 F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (linkBoard (cellProfile H).2 h).col)
    (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
      (Fin n') J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n').trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    {k j : ℕ} (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hw : ∀ r₀ : ℕ, η.width < r₀ → r₀ < η.period.toNat →
      ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)) ↔
          Xw Paux.cells ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1) ∧
        ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)) ↔
          Yw Paux.cells ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1))
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hWs : (W.start : ℤ) + (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ =
      ((j * η.period.toNat + (η.width + 1) : ℕ) : ℤ))
    (hpos : 0 < W.start) (htop : ∀ i : Fin (d + 1), ((W.start + i.val : ℕ) : ℤ) < Q.xi 0)
    (hLcut : ∀ hlt : F + n' + 3 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨F + n' + 3, by omega⟩ <
      (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hFcut : ∀ hF : 0 < F, (cellProfile H).2.xi ⟨F + 1, by have := h.hL; omega⟩ <
      (cellProfile H).2.zeta ⟨F - 1, by have := h.hL; omega⟩)
    (hdelR : ∀ i : Fin (d + 1), ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
      (cellProfile H).2.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩)
    (hdelC : ∀ i : Fin (d + 1), ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
      (cellProfile H).2.zeta ⟨v, by
      have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells)
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1)
        g0) W.negative).submatrix (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit ((Paux.topVar : ℕ) + 1) g0) U.negative).submatrix
        (strideWindow U.fits) (strideWindow U.fits) := by
  refine gap_window_blocks_eq' c (SkewRibbonPeriod.toCornerProfile Q) Paux W U hWr hWc hUr hUc
    ?_ ?_ g g0
  · intro x
    have a := (link_gap_flags (cellProfile H).2 h Q hQx hQz hWs hpos htop hLcut hFcut hdelR hdelC
      x).1
    have b := (hw (η.width + 1 + x.val) (by omega) (by have := x.isLt; omega)).1
    have e1 : j * η.period.toNat + (η.width + 1) + x.val = j * η.period.toNat + (η.width + 1 + x.val) :=
      by ring
    have e2 : U.start + x.val = k * η.period.toNat + (η.width + 1 + x.val) := by rw [hUs]; ring
    have cc := (original_profile_proper_flag_words Paux (k := ((U.start + x.val : ℕ) : ℤ))
      (by exact_mod_cast (hpU x).1) (by exact_mod_cast (hpU x).2)).1
    rw [e1] at a
    rw [e2] at cc ⊢
    exact a.trans (b.trans cc.symm)
  · intro x
    have a := (link_gap_flags (cellProfile H).2 h Q hQx hQz hWs hpos htop hLcut hFcut hdelR hdelC
      x).2
    have b := (hw (η.width + 1 + x.val) (by omega) (by have := x.isLt; omega)).2
    have e1 : j * η.period.toNat + (η.width + 1) + x.val = j * η.period.toNat + (η.width + 1 + x.val) :=
      by ring
    have e2 : U.start + x.val = k * η.period.toNat + (η.width + 1 + x.val) := by rw [hUs]; ring
    have cc := (original_profile_proper_flag_words Paux (k := ((U.start + x.val : ℕ) : ℤ))
      (by exact_mod_cast (hpU x).1) (by exact_mod_cast (hpU x).2)).2
    rw [e1] at a
    rw [e2] at cc ⊢
    exact a.trans (b.trans cc.symm)

end Link

section Numerator

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  {c : SelectedCoordinate X hX} {d : ℕ} {J J' : Type*} [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J'] {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)} {nx n1 : ℕ}

/-- **The left zero end of a run in any numerator.**  A window `W` of a numerator profile `Qc` whose
flag positions are the mate's at grid `j` (`hZR`, `hZC`: the content of `link_gap_flags`,
`cap_gap_flags` or `bot_gap_flags`) has, when the mate's positions there are the native
reference's (`hw`), the same normalized block as the native reference window. -/
theorem numerator_left_end_blocks {η : MarkedInner} {H : Diagram}
    (Qc : CornerGluing.Profile n1) (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n1) J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n1).trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    {k j : ℕ} (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hw : ∀ r₀ : ℕ, η.width < r₀ → r₀ < η.period.toNat →
      ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)) ↔
          Xw Paux.cells ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1) ∧
        ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)) ↔
          Yw Paux.cells ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1))
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hZR : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin n1 => Qc.xi x.succ) ↔
      ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)))
    (hZC : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin n1 => Qc.zeta x.castSucc) ↔
      ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)))
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells)
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit ((Qc.topVar : ℕ) + 1) g0) W.negative).submatrix
        (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit ((Paux.topVar : ℕ) + 1) g0) U.negative).submatrix
        (strideWindow U.fits) (strideWindow U.fits) := by
  refine gap_window_blocks_eq' c Qc Paux W U hWr hWc hUr hUc ?_ ?_ g g0
  · intro x
    have a := hZR x
    have b := (hw (η.width + 1 + x.val) (by omega) (by have := x.isLt; omega)).1
    have e1 : j * η.period.toNat + (η.width + 1) + x.val =
        j * η.period.toNat + (η.width + 1 + x.val) := by ring
    have e2 : U.start + x.val = k * η.period.toNat + (η.width + 1 + x.val) := by rw [hUs]; ring
    have cc := (original_profile_proper_flag_words Paux (k := ((U.start + x.val : ℕ) : ℤ))
      (by exact_mod_cast (hpU x).1) (by exact_mod_cast (hpU x).2)).1
    rw [e1] at a
    rw [e2] at cc ⊢
    exact a.trans (b.trans cc.symm)
  · intro x
    have a := hZC x
    have b := (hw (η.width + 1 + x.val) (by omega) (by have := x.isLt; omega)).2
    have e1 : j * η.period.toNat + (η.width + 1) + x.val =
        j * η.period.toNat + (η.width + 1 + x.val) := by ring
    have e2 : U.start + x.val = k * η.period.toNat + (η.width + 1 + x.val) := by rw [hUs]; ring
    have cc := (original_profile_proper_flag_words Paux (k := ((U.start + x.val : ℕ) : ℤ))
      (by exact_mod_cast (hpU x).1) (by exact_mod_cast (hpU x).2)).2
    rw [e1] at a
    rw [e2] at cc ⊢
    exact a.trans (b.trans cc.symm)

/-- **The left zero end of a run in the top cap.** -/
theorem cap_left_end_blocks {η : MarkedInner} {H : Diagram} {f l : ℕ}
    (h : CapHyps (cellProfile H).2 f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (capBoard (cellProfile H).2 h).col) (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
      (Fin l) J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb l).trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    {k j : ℕ} (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hw : ∀ r₀ : ℕ, η.width < r₀ → r₀ < η.period.toNat →
      ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)) ↔
          Xw Paux.cells ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1) ∧
        ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)) ↔
          Yw Paux.cells ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1))
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hWs : (W.start : ℤ) + (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩ =
      ((j * η.period.toNat + (η.width + 1) : ℕ) : ℤ))
    (hpos : 0 < W.start)
    (hLcut : ∀ hlt : l + 2 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨l + 2, by omega⟩ <
      (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩)
    (hdelR : ∀ i : Fin (d + 1), ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
      (cellProfile H).2.xi ⟨f + 1, by have := h.hl; have := h.hfl; omega⟩)
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells)
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1)
        g0) W.negative).submatrix (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit ((Paux.topVar : ℕ) + 1) g0) U.negative).submatrix
        (strideWindow U.fits) (strideWindow U.fits) :=
  numerator_left_end_blocks (η := η) (H := H) (SkewRibbonPeriod.toCornerProfile Q) Paux W U hWr hWc
    hUr hUc hdp hw hUs
    (fun i => (cap_gap_flags (cellProfile H).2 h Q hQx hQz hWs hpos hLcut hdelR i).1)
    (fun i => (cap_gap_flags (cellProfile H).2 h Q hQx hQz hWs hpos hLcut hdelR i).2)
    hpU g g0

/-- **The left zero end of a run in the bottom cap.** -/
theorem bot_left_end_blocks {η : MarkedInner} {H : Diagram} {f l n' : ℕ}
    (h : BotCapHyps (cellProfile H).2 f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (botBoard (cellProfile H).2 h).col) (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
      (Fin n') J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n').trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    {k j : ℕ} (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hw : ∀ r₀ : ℕ, η.width < r₀ → r₀ < η.period.toNat →
      ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)) ↔
          Xw Paux.cells ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1) ∧
        ((((j * η.period.toNat + r₀ : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)) ↔
          Yw Paux.cells ((k * η.period.toNat + r₀ : ℕ) : ℤ) = 1))
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hWs : W.start = j * η.period.toNat + (η.width + 1))
    (htop : ∀ i : Fin (d + 1), ((W.start + i.val : ℕ) : ℤ) < Q.xi 0)
    (hFcut : ∀ hF : 0 < f, (cellProfile H).2.xi ⟨f + 1, by have := h.hm; omega⟩ <
      (cellProfile H).2.zeta ⟨f - 1, by have := h.hm; omega⟩)
    (hdelC : ∀ i : Fin (d + 1), ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
      (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩)
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells)
    (g : ℕ → OtherField c.top) (g0 : g 0 = 1) :
    (normalizedInverse (toeplitzGaugeUnit (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1)
        g0) W.negative).submatrix (strideWindow W.fits) (strideWindow W.fits) =
      (normalizedInverse (toeplitzGaugeUnit ((Paux.topVar : ℕ) + 1) g0) U.negative).submatrix
        (strideWindow U.fits) (strideWindow U.fits) :=
  numerator_left_end_blocks (η := η) (H := H) (SkewRibbonPeriod.toCornerProfile Q) Paux W U hWr hWc
    hUr hUc hdp hw hUs
    (fun i => (bot_gap_flags (cellProfile H).2 h Q hQx hQz hWs htop hFcut hdelC i).1)
    (fun i => (bot_gap_flags (cellProfile H).2 h Q hQx hQz hWs htop hFcut hdelC i).2)
    hpU g g0

end Numerator

end SkewRestorationBash
