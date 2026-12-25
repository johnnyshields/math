/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonSpanDichotomy.lean (cited tensor)
import SkewRestorationTensor.RibbonNonspanning
import SkewRestorationTensor.RibbonMateHeads
import SkewRestorationClock.Operators.HeadsCornerStat
import SkewRestorationClock.Operators.HeadsHalfTurn

/-!
# The spanning dichotomy of the ribbon heads in tensor form

Formalizes `lem:ribbon`: "A head spans if a positive component runs from local zero to `w`."  At an
internal head the corner `(0, w)` of the principal block of the actual projection of the mate, in
the plus and the turned reading (`ribbonActualHead` of the profile of `H` and of `rotate H`), is the
corner of the window block of the padded inverse of the mate board
(`ribbon_head_corners_eq`, from `corner_projOp_blk` and `properPaddedInverse_rotate`).  Hence the
clock's `NoSpanMate` is equivalent to the vanishing of these two corners at every internal head
(`noSpanMate_iff_corners`).  The corners of the source readings and those of the mate form the same
unordered pair at each internal head, so "no internal head of the mate spans" is "no internal source
pair has a spanning member" (`ribbon_mate_head_inclusions`).

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino

/-- Transporting a board along an equality of spans does not change the corner of a projection
block. -/
theorem corner_projOp_cast {n m : ℕ} (h : n = m)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) (a w : ℕ) :
    blk (projOp m (h ▸ L) jtSeries) a a (w + 1) 0 (Fin.last w) =
      blk (projOp n L jtSeries) a a (w + 1) 0 (Fin.last w) := by
  subst h; rfl

/-- Transporting a board along an equality of spans does not change a window block. -/
theorem corner_blk_cast {n m : ℕ} (h : n = m)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) (a w : ℕ) :
    blk (h ▸ L) a a (w + 1) 0 (Fin.last w) = blk L a a (w + 1) 0 (Fin.last w) := by
  subst h; rfl

/-- The turn commutes with the transport of a board along an equality of spans. -/
theorem antiT_cast {n m : ℕ} (h : n = m)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    antiT (h ▸ L) = h ▸ antiT L := by
  subst h; rfl

/-- **The corners of the projection heads of the mate are the corners of the window blocks of its
padded inverse**, in both readings, at every head of the chart. -/
theorem ribbon_head_corners_eq {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF) {t : ℕ} (ht : t < span χ.D) :
    ribbonActualHead PH p χ.ω.width t 0 (Fin.last χ.ω.width) =
        blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ∧
      ribbonActualHead PH.rotate p χ.ω.width t 0 (Fin.last χ.ω.width) =
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) := by
  obtain ⟨hm', hcuts, hcuts'⟩ := chart_cuts_all hχ hF hD PF PH v hFeq hS
  obtain ⟨CF, IF, CH, IH, -, hH, -, h0H, -, hlH, -⟩ := span_head_boards PF PH hS hm
  have hspanF : Prof.span PF = span χ.D * p + χ.ω.width := by
    obtain ⟨hs, -, -, -, -⟩ := hχ.span_data hF
    rw [← hs, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hfit : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have hle := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hle
    have := hχ.span_data hF
    omega
  have c1 := (hcuts t ht.le).2.1
  have c1' := (hcuts t ht.le).2.2
  have c2 := (hcuts' t ht).2.1
  have c2' := (hcuts' t ht).2.2
  constructor
  · unfold ribbonActualHead
    exact (corner_projOp_cast hm _ _ _).symm.trans (corner_projOp_blk hH h0H hfit c1 c2)
  · have hA := (board_antiT hH h0H hlH)
    have hrot := properPaddedInverse_rotate PH
    unfold ribbonActualHead
    have e1 : blk (projOp (Prof.span PH.rotate) (Prof.properPaddedInverse PH.rotate) jtSeries)
        (t * p) (t * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) =
        blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (t * p) (t * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) := by
      rw [← hrot, corner_projOp_cast (span_rotate_eq PH)]
    rw [e1]
    have e2 := corner_projOp_cast hm (antiT (Prof.properPaddedInverse PH)) (t * p) χ.ω.width
    rw [← antiT_cast hm] at e2
    exact e2.symm.trans (corner_projOp_blk hA.1 hA.2.1 hfit c1' c2')

/-- **`NoSpanMate` is the vanishing of the tensor-form corners at every internal head.** -/
theorem noSpanMate_iff_corners {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF) :
    NoSpanMate PF PH hm p χ.ω.width (span χ.D) ↔
      ∀ t, 1 ≤ t → t < span χ.D →
        ribbonActualHead PH p χ.ω.width t 0 (Fin.last χ.ω.width) = 0 ∧
          ribbonActualHead PH.rotate p χ.ω.width t 0 (Fin.last χ.ω.width) = 0 := by
  constructor
  · intro h t h1 h2
    obtain ⟨e1, e2⟩ := ribbon_head_corners_eq hχ hF hD PF PH v hFeq hS hm h2
    obtain ⟨a, b⟩ := h t h1 h2
    exact ⟨e1.trans a, e2.trans b⟩
  · intro h t h1 h2
    obtain ⟨e1, e2⟩ := ribbon_head_corners_eq hχ hF hD PF PH v hFeq hS hm h2
    obtain ⟨a, b⟩ := h t h1 h2
    exact ⟨e1.symm.trans a, e2.symm.trans b⟩

/-- **The two directed head inclusions of a ribbon mate, as a dichotomy in tensor terms.**  At
positive overlap width, if some internal source pair has a spanning member (a nonzero corner `(0, w)`
of the actual head of the source in the plus or the turned reading), the hypothesis `hsp` supplies the
two head inequalities; otherwise they are proved here (`ribbon_mate_head_inclusions_of_nonspanning`). -/
theorem ribbon_mate_head_inclusions {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : 0 < χ.ω.width)
    (hsp : (∃ t, 1 ≤ t ∧ t < span χ.D ∧
        (ribbonActualHead (cellProfile F).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0 ∨
          ribbonActualHead (cellProfile (rotate F)).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0)) →
      (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
        support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
      (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
        support (wordX (rotate H)) (wordY (rotate H)) l k ≤
          support (wordX (rotate H)) (wordY (rotate H)) l (k % p))) :
    (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
      support (wordX (rotate H)) (wordY (rotate H)) l k ≤
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) := by
  by_cases hex : ∃ t, 1 ≤ t ∧ t < span χ.D ∧
      (ribbonActualHead (cellProfile F).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0 ∨
        ribbonActualHead (cellProfile (rotate F)).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0)
  · exact hsp hex
  push Not at hex
  have hχ' : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  have hD : IsRibbon χ.D := ⟨hχ.1, fun k hk => ribbon k hk⟩
  have mate : ∀ t, 1 ≤ t → t < span χ.D →
      ribbonActualHead (cellProfile H).2 p χ.ω.width t 0 (Fin.last χ.ω.width) = 0 ∧
        ribbonActualHead (cellProfile (rotate H)).2 p χ.ω.width t 0 (Fin.last χ.ω.width) = 0 := by
    intro t h1 h2
    obtain ⟨ha, hb⟩ := hex t h1 h2
    have hu := ribbon_mate_internal_corner_unordered hF hH hS hχ hch hp ribbon hw t (by omega) h2
    dsimp only at hu
    rcases hu with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1.symm.trans ha, e2.symm.trans hb⟩
    · exact ⟨e2.symm.trans hb, e1.symm.trans ha⟩
  apply ribbon_mate_head_inclusions_of_nonspanning hF hH hS hχ hch hp ribbon hw
  intro r PF PH v v' hFeq hHeq hm
  have hS' : PF.schur = PH.schur := by
    have h1 := cellSchur_translate v PF.cells
    have h2 := cellSchur_translate v' PH.cells
    rw [← hFeq] at h1
    rw [← hHeq] at h2
    rw [cellSchur_cells] at h1 h2
    rw [← h1, ← h2]
    exact hS
  have hcH : cellProfile H = ⟨r + 1, PH⟩ := cellProfile_of_eq_translate hHeq
  have hcR : cellProfile (rotate H) = ⟨r + 1, PH.rotate⟩ := by
    rw [cellProfile_rotate hH, hcH]
  rw [noSpanMate_iff_corners hχ' hch hD PF PH v hFeq hS' hm]
  intro t h1 h2
  have := mate t h1 h2
  rw [hcH, hcR] at this
  exact this

end SkewRestorationTensor
