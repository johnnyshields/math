-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/PrefixDomino.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/PrefixDomino.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/PrefixDomino.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.RibbonCharacter
import SkewGluing.Lines.Rows
import SkewGluing.Aligned.InnerFactor.Locality
import SkewMarkedFactor.TwoRowFormulas

/-!
# The prefix domino of a composition

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): "Choose a domino contained in \(D\).  Its composition is a translated strict
cell subset of \(F\)."

The domino chosen is the prefix of a ribbon: its cells on the two lowest contents.  The composition
of a prefix of an outer is contained in the composition of the outer, by the locality of the copy
origins and of the supplemental condition.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewGluing.MarkedInner

/-- **Prefix inclusion.**  If `D'` consists of the cells of `D` on the contents `≤ K`, the
composition through `D'` is contained in the composition through `D`. -/
theorem compose_prefix_subset (ω : MarkedInner) {D D' : Diagram} (hD' : D'.Nonempty) {K : ℤ}
    (h : ∀ x, content x ≤ K → (x ∈ D ↔ x ∈ D')) (hle : ∀ x ∈ D', content x ≤ K) :
    ω.compose D' ⊆ ω.compose D := by
  have hD : D.Nonempty := by
    obtain ⟨x, hx⟩ := hD'
    exact ⟨x, (h x (hle x hx)).mpr hx⟩
  intro x hx
  rw [mem_compose hD'] at hx
  rw [mem_compose hD]
  rcases hx with ⟨d, hd, hxd⟩ | ⟨d, hd, hr, hxd⟩
  · have hdK := hle d hd
    refine Or.inl ⟨d, (h d hdK).mpr hd, ?_⟩
    rw [origin_congr (ω := ω) (diagLo_congr h hdK) (diagHi_congr h hdK)]
    exact hxd
  · have hdK := hle d hd
    have hmem : (d.1 - 1, d.2) ∈ D' := hr.1
    have hK1 : content (d.1 - 1, d.2) ≤ K := hle _ hmem
    have hn : content (d.1 - 1, d.2) = content d + 1 := by simp only [content]; ring
    have hrib := sameRibbon_congr (ω := ω) (d := d)
      (show (d.1 - 1, d.2) ∈ D ↔ (d.1 - 1, d.2) ∈ D' from h _ hK1)
      (diagLo_congr h hdK) (diagHi_congr h hdK) (diagLo_congr h (by omega))
      (diagHi_congr h (by omega))
    refine Or.inr ⟨d, (h d hdK).mpr hd, hrib.mpr hr, ?_⟩
    rw [origin_congr (ω := ω) (diagLo_congr h hdK) (diagHi_congr h hdK)]
    exact hxd

theorem antitranspose_rowTwo : antitranspose (rowCells 0 2) = {((0 : ℤ), (0 : ℤ)), (-1, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_antitranspose, mem_rowCells, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, neg_eq_zero]
  omega

theorem rowTwo_eq : rowCells 0 2 = {((0 : ℤ), (0 : ℤ)), (0, 1)} := by
  ext ⟨a, b⟩
  simp only [mem_rowCells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- The prefix of a ribbon of at least two cells is a horizontal or a vertical domino. -/
theorem prefix_domino {D : Diagram} (hD : IsRibbon D) (h3 : 2 ≤ D.card) :
    ∃ t : ℤ × ℤ, D.filter (fun x => content x ≤ minContent D + 1) = translate t (rowCells 0 2) ∨
      D.filter (fun x => content x ≤ minContent D + 1) = translate t (antitranspose (rowCells 0 2)) := by
  classical
  have hsh := isConnectedSkew_iff_diagonal.mp hD.1
  have hDne : D.Nonempty := hD.1.2.1
  have hspan : (span D : ℤ) = maxContent D - minContent D + 1 := span_eq_of_isConnectedSkew hD.1
  have hcard : (D.card : ℤ) = span D := by rw [hD.2]
  set lo := minContent D with hlo
  have hhi : lo + 1 ≤ maxContent D := by omega
  have hc0 : lo ∈ contents D := minContent_mem hDne
  have hc1 : lo + 1 ∈ contents D := by
    rw [hsh.contents_eq, Finset.mem_Icc]; omega
  obtain ⟨x0, hx0, hx0c⟩ := exists_mem_of_mem_contents hc0
  obtain ⟨x1, hx1, hx1c⟩ := exists_mem_of_mem_contents hc1
  have hdl : ∀ {k : ℤ} {x : ℤ × ℤ}, x ∈ D → content x = k → diagLo D k = x.1 := by
    intro k x hx hxc
    have hk : k ∈ contents D := hxc ▸ mem_contents_of_mem hx
    have h1 := diagLo_mem hk
    have h2 : (diagLo D k, diagLo D k + k) ∈ D := h1
    exact (congrArg Prod.fst (ribbon_unique_content hD h2 hx (by simp only [content] at hxc ⊢; omega)))
  have ha := hsh.2.2.2.1 (lo + 1) hc1 (by simpa using hc0)
  have hA : (0 : ℤ) ≤ bitA D (lo + 1) ∧ bitA D (lo + 1) ≤ 1 := by
    have := ha.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  have hbit : bitA D (lo + 1) = x0.1 - x1.1 := by
    unfold bitA
    rw [show lo + 1 - 1 = lo by ring, hdl hx0 hx0c, hdl hx1 hx1c]
  have hfil : D.filter (fun x => content x ≤ lo + 1) = {x0, x1} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hyc⟩
      have hyl : lo ≤ content y := minContent_le (mem_contents_of_mem hy)
      rcases (by omega : content y = lo ∨ content y = lo + 1) with h | h
      · exact Or.inl (ribbon_unique_content hD hy hx0 (by omega))
      · exact Or.inr (ribbon_unique_content hD hy hx1 (by omega))
    · rintro (rfl | rfl)
      · exact ⟨hx0, by omega⟩
      · exact ⟨hx1, by omega⟩
  rw [hfil]
  obtain ⟨a, b⟩ := x0
  obtain ⟨a', b'⟩ := x1
  simp only [content] at hx0c hx1c hbit
  rcases (by omega : a - a' = 0 ∨ a - a' = 1) with h | h
  · refine ⟨(a, b), Or.inl ?_⟩
    have e1 : a' = a := by omega
    have e2 : b' = b + 1 := by omega
    subst e1 e2
    ext ⟨y1, y2⟩
    rw [rowTwo_eq]
    simp only [mem_translate, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk_sub_mk]
    omega
  · refine ⟨(a, b), Or.inr ?_⟩
    have e1 : a' = a - 1 := by omega
    have e2 : b' = b := by omega
    subst e1 e2
    ext ⟨y1, y2⟩
    rw [antitranspose_rowTwo]
    simp only [mem_translate, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk_sub_mk]
    omega

/-- A domino: a translate of a horizontal or of a vertical two-cell diagram. -/
def IsDomino (D : Diagram) : Prop :=
  ∃ t : ℤ × ℤ, D = translate t (rowCells 0 2) ∨ D = translate t (antitranspose (rowCells 0 2))

theorem cellSchur_rowTwo' : SkewGluing.cellSchur (rowCells 0 2) = hPos 2 := by
  have e : rowCells 0 2 = rowCells 0 ((2 : ℕ) : ℤ) := rfl
  rw [e, SkewMarkedFactor.cellSchur_rowCells]
  exact hh_natCast 2

theorem IsDomino.connected {D : Diagram} (h : IsDomino D) : IsConnectedSkew D := by
  obtain ⟨t, rfl | rfl⟩ := h
  · exact isConnectedSkew_translate t (isConnectedSkew_rowCells (by norm_num))
  · exact isConnectedSkew_translate t (isConnectedSkew_antitranspose
      (isConnectedSkew_rowCells (by norm_num)))

theorem IsDomino.card {D : Diagram} (h : IsDomino D) : D.card = 2 := by
  obtain ⟨t, rfl | rfl⟩ := h
  · rw [SkewGluing.card_translate]; exact SkewGluing.card_rowCells 2
  · rw [SkewGluing.card_translate, card_antitranspose]; exact SkewGluing.card_rowCells 2

theorem IsDomino.span {D : Diagram} (h : IsDomino D) : span D = 2 := by
  obtain ⟨t, rfl | rfl⟩ := h
  · rw [span_translate, span_rowCells]; simp
  · rw [span_translate, span_antitranspose, span_rowCells]; simp

theorem IsDomino.cellSchur {D : Diagram} (h : IsDomino D) :
    SkewGluing.cellSchur D = hPos 2 ∨ SkewGluing.cellSchur D = elem 2 := by
  obtain ⟨t, rfl | rfl⟩ := h
  · left
    rw [cellSchur_translate, cellSchur_rowTwo']
  · right
    rw [cellSchur_translate, cellSchur_antitranspose, cellSchur_rowTwo', schurInvolution_hPos]

theorem exists_domino_cellSchur (r : Lambda) (hr : r = hPos 2 ∨ r = elem 2) :
    ∃ D : Diagram, IsDomino D ∧ SkewGluing.cellSchur D = r := by
  rcases hr with rfl | rfl
  · refine ⟨rowCells 0 2, ⟨0, Or.inl ?_⟩, ?_⟩
    · rw [show translate (0 : ℤ × ℤ) (rowCells 0 2) = rowCells 0 2 from translate_zero]
    · exact cellSchur_rowTwo'
  · refine ⟨antitranspose (rowCells 0 2), ⟨0, Or.inr ?_⟩, ?_⟩
    · rw [show translate (0 : ℤ × ℤ) (antitranspose (rowCells 0 2)) = antitranspose (rowCells 0 2)
        from translate_zero]
    · rw [cellSchur_antitranspose, cellSchur_rowTwo', schurInvolution_hPos]


end SkewRibbonRecognition
