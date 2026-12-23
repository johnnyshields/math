/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailReaderSupport
import SkewRestorationBash.Exit.OneTailNormalizedColumn
import SkewRestorationBash.Exit.OneTailEmbeddedEntry

/-!
# The last column of a normalized cap inverse

For an actual cap whose last square component starts at \(c\), the last column of the
normalized inverse vanishes below \(c\), and at output \(c\) equals minus a simple fraction in
\(h_{w-c}\).  A cap without a row at \(w\) has a zero last column.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewGluing SkewAreaInduction

local notation "Kphys" => PhysicalCoframeField

namespace BlockCorner

variable {D : Diagram} {w : ℕ}

/-- The last column of the normalized inverse of a cap with no row at \(w\) is zero. -/
theorem normalized_last_column_of_no_row (A : OneTailActualCap D w) (hrow : Fin.last w ∉ A.rows)
    (a : Fin (w + 1)) :
    liveCapNormalized A.physicalBoard.inverse A.no_zero a (Fin.last w) = 0 := by
  classical
  unfold liveCapNormalized physicalCapGauge
  have hP : ∀ b : Fin (w + 1), embeddedNegativeInverse (capFlag A.physicalBoard.rows)
      (capFlag A.physicalBoard.cols) A.physicalBoard.inverse b (Fin.last w) = 0 := fun b =>
    embeddedNegativeInverse_apply_of_notMem_rows _ _ _ b (fun ⟨r, hr⟩ => hrow (hr ▸ r.property))
  rw [normalizedInverse_toeplitzGaugeUnit_last _ _ a (fun b _ => hP b), hP a]

/-- **The last column of the normalized inverse of an actual cap.** -/
theorem reader_column (A : OneTailActualCap D w) (hw : 0 < w) (c : Fin (w + 1))
    (hc0 : 0 < c.val) (hcw : c.val < w) (hcol : c ∈ A.cols) (hrow : Fin.last w ∈ A.rows)
    (hb0 : LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding)
      c.val = 0)
    (hpos : ∀ k, c.val < k → k ≤ w →
      0 < LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding) k) :
    (∀ a : Fin (w + 1), a.val < c.val →
        liveCapNormalized A.physicalBoard.inverse A.no_zero a (Fin.last w) = 0) ∧
      ∃ α ∈ othersSubfield w (((w : ℤ) - c.val).toNat),
        liveCapNormalized A.physicalBoard.inverse A.no_zero c (Fin.last w) =
          -(algebraMap (markedCapLowerField w) Kphys (markedCapLowerRaw w ((w : ℤ) - c.val)) -
            algebraMap (markedCapLowerField w) Kphys α)⁻¹ := by
  classical
  obtain ⟨hzero, α, hα, hent⟩ := reader_last_block A hw c hc0 hcw hcol hrow hb0 hpos
  -- the entries of the embedded inverse in the last column vanish below `c`
  have hP : ∀ b : Fin (w + 1), b.val < c.val →
      embeddedNegativeInverse (capFlag A.physicalBoard.rows) (capFlag A.physicalBoard.cols)
        A.physicalBoard.inverse b (Fin.last w) = 0 := by
    intro b hb
    by_cases hbc : b ∈ A.cols
    · have e1 : embeddedNegativeInverse (capFlag A.physicalBoard.rows)
          (capFlag A.physicalBoard.cols) A.physicalBoard.inverse b (Fin.last w) =
          -(A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩) :=
        embeddedNegativeInverse_apply_flags (capFlag A.physicalBoard.rows)
          (capFlag A.physicalBoard.cols) A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩
      have e2 : A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩ = 0 := by
        change algebraMap (markedCapLowerField w) Kphys
          (A.lowerInverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩) = 0
        rw [hzero ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩ hb (by simp; omega), map_zero]
      rw [e1, e2, neg_zero]
    · exact embeddedNegativeInverse_apply_of_notMem_cols _ _ _
        (fun ⟨x, hx⟩ => hbc (hx ▸ x.property)) _
  have hnorm : ∀ i : Fin (w + 1), i.val ≤ c.val →
      liveCapNormalized A.physicalBoard.inverse A.no_zero i (Fin.last w) =
        embeddedNegativeInverse (capFlag A.physicalBoard.rows) (capFlag A.physicalBoard.cols)
          A.physicalBoard.inverse i (Fin.last w) := by
    intro i hi
    unfold liveCapNormalized physicalCapGauge
    exact normalizedInverse_toeplitzGaugeUnit_last _ _ i (fun b hb => hP b (by
      have : b.val < i.val := hb
      omega))
  refine ⟨fun a ha => ?_, α, hα, ?_⟩
  · rw [hnorm a ha.le]; exact hP a ha
  · rw [hnorm c le_rfl]
    have e1 : embeddedNegativeInverse (capFlag A.physicalBoard.rows)
          (capFlag A.physicalBoard.cols) A.physicalBoard.inverse c (Fin.last w) =
          -(A.physicalBoard.inverse ⟨c, hcol⟩ ⟨Fin.last w, hrow⟩) :=
      embeddedNegativeInverse_apply_flags (capFlag A.physicalBoard.rows)
        (capFlag A.physicalBoard.cols) A.physicalBoard.inverse ⟨c, hcol⟩ ⟨Fin.last w, hrow⟩
    rw [e1]
    change -(algebraMap (markedCapLowerField w) Kphys
      (A.lowerInverse ⟨c, hcol⟩ ⟨Fin.last w, hrow⟩)) = _
    rw [hent, map_inv₀, map_sub]

end BlockCorner

end SkewRestorationBash
