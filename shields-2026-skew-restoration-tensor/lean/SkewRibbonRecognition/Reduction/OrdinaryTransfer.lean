-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/OrdinaryTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/OrdinaryTransfer.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/OrdinaryTransfer.lean (dependency closure of the cell admission)
import SkewGluing.MarkTransfer
import SkewGluing.Aligned.OrdinaryEdge
import SkewGluing.Invariance

/-!
# Transfer of legal marks between composites with a fixed inner

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction" (`sec:reduction`, proof of `rt:preprocessing`): "The complete windows `[0,w]` and
`[S-w-1,S-1]` therefore agree as cell sets ... The mark-locality lemma transfers the full upper
mark", in the ordinary cases, where "the origin also reads the equal coarse row count".

For a legal mark `μ` of any attachment case and connected outers `V`, `V'` of equal span, the
southwest-normalized composites `V ∘_μ J` and `V' ∘_μ J` agree on the first `q` diagonals, and on
the last `q` diagonals up to the content-zero translation
`τ = (o(ne V') - o(sw V')) - (o(ne V) - o(sw V))` of the origins.  The mark-locality lemma then
carries every legal mark of width `1 ≤ u < q` from one composite to the other, with displacement
`v + τ`.  For Schur-equal outers `τ = 0`: in the mixed cases the origin shift reads only the span,
and in the ordinary cases the origin is the lattice map, which also reads the row count, equal for
Schur-equal connected outers.  At width zero the transfer is the equality of the two displacements
`v_H`, which read the same two numbers (`IsLegal.legal_transfer_of_cellSchur_eq`).

**Differs from the paper's route.**  The substrate's `IsLegalNonempty.mark_transfer` covers mixed
inners; here the windows are read through `sw_compose` and `ne_compose`, which hold for every
attachment case, and the ordinary last window carries the row-extent shift explicitly.

Sorry-free.
-/

namespace SkewGluing

namespace MarkedInner

variable {μ : MarkedInner} {D D' : Diagram}

/-- The first `q` diagonals of the southwest-normalized composite are those of the normalized
inner, for every attachment case. -/
theorem IsLegal.normalize_compose_first_any (hμ : μ.IsLegal) (hD : IsConnectedSkew D)
    {x : ℤ × ℤ} (hx : content x ≤ μ.period - 1) :
    x ∈ normalize (μ.compose D) ↔ x ∈ normalize μ.E := by
  have hq := hμ.period_pos
  have hDne := hD.2.1
  have hEne : μ.E.Nonempty := hμ.1.1.2.1
  have hF := hμ.isConnectedSkew_compose hD
  have hmin := hμ.minContent_compose hD
  have hsw := sw_compose hμ hD
  have hwin := hμ.compose_first_window hD
  rw [mem_normalize, mem_normalize]
  have hcx : content (x + sw (μ.compose D)) ≤
      minContent μ.E + minContent D * μ.period + μ.period - 1 := by
    rw [content_add, content_sw hF.2.1, hmin]
    omega
  have e : x + sw (μ.compose D) - μ.origin D (sw D) = x + sw μ.E := by
    rw [hsw]; abel
  constructor
  · intro hmem
    have hmem' : x + sw (μ.compose D) ∈ (μ.compose D).filter
        (fun x => content x ≤ minContent μ.E + minContent D * μ.period + μ.period - 1) :=
      Finset.mem_filter.mpr ⟨hmem, hcx⟩
    rw [hwin, mem_translate, e, Finset.mem_filter] at hmem'
    exact hmem'.1
  · intro hmem
    have hc3 : content (x + sw μ.E) ≤ minContent μ.E + μ.period - 1 := by
      rw [content_add, content_sw hEne]
      omega
    have hmem' : x + sw (μ.compose D) ∈ SkewGluing.translate (μ.origin D (sw D))
        (μ.E.filter fun y => content y ≤ minContent μ.E + μ.period - 1) := by
      rw [mem_translate, e, Finset.mem_filter]
      exact ⟨hmem, hc3⟩
    rw [← hwin, Finset.mem_filter] at hmem'
    exact hmem'.1

/-- The displacement between the origins of the last and the first copies. -/
def originShift (μ : MarkedInner) (D : Diagram) : ℤ × ℤ := μ.origin D (ne D) - μ.origin D (sw D)

theorem content_originShift (hD : IsConnectedSkew D) :
    content (μ.originShift D) = (maxContent D - minContent D) * μ.period := by
  unfold originShift
  rw [content_sub, content_origin, content_origin, content_ne hD.2.1, content_sw hD.2.1]
  ring

/-- The last `q` diagonals of the southwest-normalized composite are those of the normalized inner,
translated by the origin shift, for every attachment case. -/
theorem IsLegal.normalize_compose_last_any (hμ : μ.IsLegal) (hD : IsConnectedSkew D)
    {x : ℤ × ℤ} (hx : (maxContent D - minContent D) * μ.period + μ.widthZ ≤ content x) :
    x ∈ normalize (μ.compose D) ↔ x ∈ SkewGluing.translate (μ.originShift D) (normalize μ.E) := by
  have hq := hμ.period_pos
  have hDne := hD.2.1
  have hEne : μ.E.Nonempty := hμ.1.1.2.1
  have hF := hμ.isConnectedSkew_compose hD
  have hmin := hμ.minContent_compose hD
  have hsw := sw_compose hμ hD
  have hwin := hμ.compose_last_window hD
  rw [mem_normalize, mem_translate, mem_normalize]
  have hcx : minContent μ.E + maxContent D * μ.period + μ.width ≤
      content (x + sw (μ.compose D)) := by
    rw [content_add, content_sw hF.2.1, hmin]
    have : (maxContent D - minContent D) * μ.period = maxContent D * μ.period -
        minContent D * μ.period := by ring
    have hw' : (μ.width : ℤ) = μ.widthZ := rfl
    omega
  have e : x + sw (μ.compose D) - μ.origin D (ne D) = x - μ.originShift D + sw μ.E := by
    rw [hsw]; unfold originShift; abel
  have hcs := content_originShift (μ := μ) hD
  have hc3 : minContent μ.E + μ.width ≤ content (x - μ.originShift D + sw μ.E) := by
    rw [content_add, content_sub, hcs, content_sw hEne]
    have hw' : (μ.width : ℤ) = μ.widthZ := rfl
    omega
  constructor
  · intro hmem
    have hmem' : x + sw (μ.compose D) ∈ (μ.compose D).filter
        (fun x => minContent μ.E + maxContent D * μ.period + μ.width ≤ content x) :=
      Finset.mem_filter.mpr ⟨hmem, hcx⟩
    rw [hwin, mem_translate, e, Finset.mem_filter] at hmem'
    exact hmem'.1
  · intro hmem
    have hmem' : x + sw (μ.compose D) ∈ SkewGluing.translate (μ.origin D (ne D))
        (μ.E.filter fun y => minContent μ.E + μ.width ≤ content y) := by
      rw [mem_translate, e, Finset.mem_filter]
      exact ⟨hmem, hc3⟩
    rw [← hwin, Finset.mem_filter] at hmem'
    exact hmem'.1

/-- The hypotheses of `shields-2026-skew-gluing.tex#lem:gluing-mark-locality` for two
southwest-normalized composites with the
same inner of any attachment case and outers of equal span `r ≥ 2`, at a width `1 ≤ u < q`, with
`τ` the difference of the origin shifts. -/
theorem IsLegal.markWindows_compose_any (hμ : μ.IsLegal)
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hspan : span D = span D')
    (hr : 2 ≤ span D) {u : ℕ} (hu1 : 1 ≤ u) (huq : (u : ℤ) < μ.period) :
    MarkWindows (normalize (μ.compose D)) (normalize (μ.compose D'))
      (μ.originShift D' - μ.originShift D) (span (μ.compose D)) u := by
  have hq : μ.widthZ < μ.period := hμ.2.2.1.2
  have hF := hμ.isConnectedSkew_compose hD
  have hF' := hμ.isConnectedSkew_compose hD'
  have hN : (span (μ.compose D) : ℤ) = (span D : ℤ) * μ.period + μ.widthZ := span_compose hD hμ
  have hN' : (span (μ.compose D') : ℤ) = (span D' : ℤ) * μ.period + μ.widthZ :=
    span_compose hD' hμ
  have hNN : span (μ.compose D') = span (μ.compose D) := by
    have : (span (μ.compose D') : ℤ) = span (μ.compose D) := by rw [hN, hN', hspan]
    exact_mod_cast this
  have hsD := span_eq_of_isConnectedSkew hD
  have hsD' := span_eq_of_isConnectedSkew hD'
  have hdiff : maxContent D' - minContent D' = maxContent D - minContent D := by
    have : (span D : ℤ) = span D' := by rw [hspan]
    omega
  refine ⟨isConnectedSkew_normalize hF, isConnectedSkew_normalize hF', sw_normalize_eq hF,
    sw_normalize_eq hF', by rw [span_normalize], by rw [span_normalize, hNN], hu1, ?_, ?_, ?_, ?_⟩
  · have : (2 : ℤ) ≤ span D := by exact_mod_cast hr
    have := mul_le_mul_of_nonneg_right this (show (0 : ℤ) ≤ μ.period by omega)
    have hw0 : (0 : ℤ) ≤ μ.widthZ := Int.natCast_nonneg _
    have : (2 * u : ℕ) < span (μ.compose D) := by
      have : ((2 * u : ℕ) : ℤ) < span (μ.compose D) := by push_cast; nlinarith
      exact_mod_cast this
    exact this
  · intro x hx0 hx1
    rw [hμ.normalize_compose_first_any hD (by omega),
      hμ.normalize_compose_first_any hD' (by omega)]
  · intro x hx0 hx1
    have hl : (maxContent D - minContent D) * μ.period + μ.widthZ ≤ content x := by
      have : (span D : ℤ) * μ.period = (maxContent D - minContent D) * μ.period + μ.period := by
        rw [hsD]; ring
      omega
    have hl' : (maxContent D' - minContent D') * μ.period + μ.widthZ ≤ content x := by
      rw [hdiff]; exact hl
    rw [hμ.normalize_compose_last_any hD' hl', mem_translate, mem_translate,
      hμ.normalize_compose_last_any hD (x := x - (μ.originShift D' - μ.originShift D)) (by
        rw [content_sub, content_sub, content_originShift hD, content_originShift hD', hdiff,
          sub_self, sub_zero]; exact hl), mem_translate,
      show x - (μ.originShift D' - μ.originShift D) - μ.originShift D = x - μ.originShift D' by
        abel]
  · rw [content_sub, content_originShift hD, content_originShift hD', hdiff, sub_self]

/-- **The mark transfer, widths `1 ≤ u < q`, any attachment case.**  A legal mark of width `u` on
the southwest-normalized `V ∘_μ J` is legal on `V' ∘_μ J` with the displacement moved by the
difference of the origin shifts, and conversely. -/
theorem IsLegal.legal_transfer_any (hμ : μ.IsLegal)
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hspan : span D = span D')
    (hr : 2 ≤ span D) {u : ℕ} (hu1 : 1 ≤ u) (huq : (u : ℤ) < μ.period) (W : Diagram)
    (v : ℤ × ℤ) (cs : AttachCase) (hW : span W = u) :
    (MarkedInner.mk (normalize (μ.compose D)) W v cs).IsLegal ↔
      (MarkedInner.mk (normalize (μ.compose D')) W (v + (μ.originShift D' - μ.originShift D))
        cs).IsLegal := by
  have M := hμ.markWindows_compose_any hD hD' hspan hr hu1 huq
  have hF := hμ.isConnectedSkew_compose hD
  constructor
  · intro hl
    have L := localMark_of_legal (isConnectedSkew_normalize hF) (sw_normalize_eq hF)
      (span_normalize _) hW hu1 hl
    exact (mark_locality M L cs).mp hl
  · intro hl
    have hF' := hμ.isConnectedSkew_compose hD'
    have hN : (span (μ.compose D) : ℤ) = (span D : ℤ) * μ.period + μ.widthZ := span_compose hD hμ
    have hN' : (span (μ.compose D') : ℤ) = (span D' : ℤ) * μ.period + μ.widthZ :=
      span_compose hD' hμ
    have hNN : span (μ.compose D') = span (μ.compose D) := by
      have : (span (μ.compose D') : ℤ) = span (μ.compose D) := by rw [hN, hN', hspan]
      exact_mod_cast this
    have L := localMark_of_legal (isConnectedSkew_normalize hF') (sw_normalize_eq hF')
      (by rw [span_normalize, hNN]) hW hu1 hl
    have := (mark_locality M.symm L cs).mp hl
    rwa [show v + (μ.originShift D' - μ.originShift D) + -(μ.originShift D' - μ.originShift D) = v
      by abel] at this

end MarkedInner

/-! ### Row extent -/

/-- On the cell diagram of a profile with `n + 1` rows, the southwest cell is `(n, n)`. -/
theorem sw_profileCells {n : ℕ} (P : Profile n) : sw P.cells = ((n : ℤ), (n : ℤ)) := by
  have hc := P.isConnectedSkew_cells
  have hmem := P.mem_cells_diag
  have hge : ∀ x ∈ P.cells, 0 ≤ content x := by
    intro x hx
    obtain ⟨a, b⟩ := x
    obtain ⟨i, rfl, h1, -⟩ := Profile.mem_cells.mp hx
    have := P.zeta_nonneg i
    simp only [content]
    omega
  have h1 := content_sw_le hmem
  have h2 := hge _ (sw_mem hc.2.1)
  symm
  exact MarkedInner.eq_sw_of_content hc hmem (by
    rw [← content_sw hc.2.1]; simp only [content] at h1 h2 ⊢; omega)

/-- On the cell diagram of a profile, the northeast cell is in row `0`. -/
theorem ne_profileCells_fst {n : ℕ} (P : Profile n) : (ne P.cells).1 = 0 := by
  have hc := P.isConnectedSkew_cells
  have hP0 : (((0 : ℤ), P.xi 0 - 1)) ∈ P.cells := by
    have := (Profile.mem_cells_fin P 0 (P.xi 0 - 1)).mpr
      ⟨by have := P.xi_sub_zeta 0; have := P.r_pos 0; simp; omega, by simp⟩
    simpa using this
  have hle : ∀ x ∈ P.cells, content x ≤ P.xi 0 - 1 := by
    intro x hx
    obtain ⟨a, b⟩ := x
    obtain ⟨i, rfl, -, h2⟩ := Profile.mem_cells.mp hx
    have := P.xi_strictAnti.antitone (Fin.zero_le i)
    simp only [content]
    omega
  have h1 := content_le_ne hP0
  have h2 := hle _ (ne_mem hc.2.1)
  have := MarkedInner.eq_ne_of_content hc hP0 (by
    rw [← content_ne hc.2.1]; simp only [content] at h1 h2 ⊢; omega)
  rw [← this]

/-- **The row extent of a connected diagram is its row count minus one.** -/
theorem sw_fst_sub_ne_fst {D : Diagram} (hD : IsConnectedSkew D) :
    (sw D).1 - (ne D).1 + 1 = numRows D := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  set P := (cellProfile D).2
  have hne := P.isConnectedSkew_cells.2.1
  rw [hv, sw_translate hne, ne_translate hne, sw_profileCells, Prod.fst_add, Prod.fst_add,
    ne_profileCells_fst]
  unfold numRows
  rw [rowSet_translate_cells]
  simp
  omega

namespace MarkedInner

variable {μ : MarkedInner} {D D' : Diagram}

/-- **In the ordinary cases the origin shift reads only the span and the row count.** -/
theorem originShift_eq_of_ordinary (hord : ¬ μ.case.IsMixed) (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hspan : span D = span D') (hrows : numRows D = numRows D') :
    μ.originShift D = μ.originShift D' := by
  have h1 := lat_vH (ω := μ) (V := D) hord
  have h2 := lat_vH (ω := μ) (V := D') hord
  unfold originShift
  have hv : vH D = vH D' := by
    have r1 := sw_fst_sub_ne_fst hD
    have r2 := sw_fst_sub_ne_fst hD'
    have c1 := content_vH hD
    have c2 := content_vH hD'
    have hs := span_eq_of_isConnectedSkew hD
    have hs' := span_eq_of_isConnectedSkew hD'
    have f1 := vH_fst D
    have f2 := vH_fst D'
    have hs'' : (span D : ℤ) = span D' := by rw [hspan]
    have hr : (numRows D : ℤ) = numRows D' := by rw [hrows]
    ext
    · omega
    · simp only [content] at c1 c2
      omega
  have := h1.symm.trans (hv ▸ h2)
  linear_combination this

/-- **In the mixed cases the origin shift reads only the span.** -/
theorem originShift_eq_of_mixed (hmix : μ.case.IsMixed) (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hspan : span D = span D') :
    μ.originShift D = μ.originShift D' := by
  unfold originShift
  rw [(origin_ends_mixed hmix hD).1, (origin_ends_mixed hmix hD).2,
    (origin_ends_mixed hmix hD').1, (origin_ends_mixed hmix hD').2, ← sub_smul, ← sub_smul]
  have hs := span_eq_of_isConnectedSkew hD
  have hs' := span_eq_of_isConnectedSkew hD'
  have : (span D : ℤ) = span D' := by rw [hspan]
  rw [show maxContent D - minContent D = maxContent D' - minContent D' by omega]

/-- **Schur-equal connected outers have the same origin shift**, in every attachment case. -/
theorem originShift_eq_of_cellSchur_eq (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hs : cellSchur D = cellSchur D') : μ.originShift D = μ.originShift D' := by
  have hspan := span_eq_of_cellSchur_eq hD hD' hs
  by_cases hmix : μ.case.IsMixed
  · exact originShift_eq_of_mixed hmix hD hD' hspan
  · exact originShift_eq_of_ordinary hmix hD hD' hspan (numRows_eq_of_cellSchur_eq hD hD' hs)

/-- Equal origin shifts give the same horizontal empty-overlap displacement. -/
theorem vH_compose_eq (hμ : μ.IsLegal) (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hsh : μ.originShift D = μ.originShift D') : vH (μ.compose D) = vH (μ.compose D') := by
  unfold vH
  rw [ne_compose hμ hD, sw_compose hμ hD, ne_compose hμ hD', sw_compose hμ hD']
  have : μ.origin D (ne D) - μ.origin D (sw D) = μ.origin D' (ne D') - μ.origin D' (sw D') := hsh
  linear_combination this

/-- **The mark transfer over a fiber** (`rt:preprocessing`, the full upper mark).  For a legal mark
`μ` of any attachment case and Schur-equal connected outers `V`, `V'` of span at least two, the
southwest-normalized composites carry the same legal marks of each width `0 ≤ u < q`, with the same
cells, displacement and attachment case. -/
theorem IsLegal.legal_transfer_of_cellSchur_eq (hμ : μ.IsLegal) (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hs : cellSchur D = cellSchur D') (hr : 2 ≤ span D) {u : ℕ}
    (huq : (u : ℤ) < μ.period) (W : Diagram) (v : ℤ × ℤ) (cs : AttachCase) (hW : span W = u) :
    (MarkedInner.mk (normalize (μ.compose D)) W v cs).IsLegal ↔
      (MarkedInner.mk (normalize (μ.compose D')) W v cs).IsLegal := by
  have hspan := span_eq_of_cellSchur_eq hD hD' hs
  have hsh := originShift_eq_of_cellSchur_eq (μ := μ) hD hD' hs
  have hF := hμ.isConnectedSkew_compose hD
  have hF' := hμ.isConnectedSkew_compose hD'
  rcases Nat.eq_zero_or_pos u with rfl | hu1
  · rw [legal_width_zero_iff (isConnectedSkew_normalize hF) hW,
      legal_width_zero_iff (isConnectedSkew_normalize hF') hW]
    unfold normalize
    rw [SkewGluing.MarkedInner.vH_translate, SkewGluing.MarkedInner.vH_translate,
      vH_compose_eq hμ hD hD' hsh]
  · have := hμ.legal_transfer_any hD hD' hspan hr hu1 huq W v cs hW
    rwa [hsh, sub_self, add_zero] at this

end MarkedInner

end SkewGluing
