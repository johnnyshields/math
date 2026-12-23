/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameData

/-!
# The half-turned mate read at a bounding grid

The tangent identity of `rotate H` is `bounding_tangent_H` for the mirror frame (half-turned mark,
mate `rotate H`).  `tangent_rotate_transport` carries it to the frame's own `O.zeroModel` and gap row:
the widths `η.rotate.width` and `η.width` are equal natural numbers, so after abstracting the width to a
variable (`tangent_width_transport`) the transport is a substitution.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- The cell product of the half-turned mark is that of the mark. -/
theorem centralNativeCellProduct_rotate (η : MarkedInner) :
    centralNativeCellProduct η.rotate = centralNativeCellProduct η := by
  unfold centralNativeCellProduct
  have e : η.rotate.E = SkewGluing.rotate η.E := rfl
  rw [e, SkewGluing.rotate_rotate, mul_comm]

/-- **The tangent identity against a native read of another width, equal to it.**  The width is a
variable here, so the equality of the two widths is a substitution. -/
theorem tangent_width_transport {w w' p t n : ℕ} {D : Diagram}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (T : PowerSeries CohField)
    {ω : MarkedInner} {s s' : ℤ} (O : H8NativeRead w) (N' : H8NativeRead w') (hw : w' = w)
    (tO : NativeZeroTable ω s s' O) (tN : NativeZeroTable ω s s' N')
    (hpre : ∀ k ≤ w, PowerSeries.coeff k (N'.gauge : PowerSeries CohField) =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (hmirror : ∀ d' (hd' : d' < w' + 1), d' < w' →
      headWin hT p w' t *ᵥ tdVec w' d' hd' (gapRow w' T) =
        N'.zeroModel *ᵥ tdVec w' d' hd' (gapRow w' T)) :
    ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        O.zeroModel *ᵥ tdVec w d' hd' (gapRow w T) := by
  subst hw
  have hz : N'.zeroModel = O.zeroModel :=
    zeroModel_eq_of_tables tN tO (capSeriesGauge_congr_prefix _ _ hpre)
  intro d' hd' hlt
  rw [← hz]
  exact hmirror d' hd' hlt

/-- **`tangent_rotate_transport`: the tangent identity of `rotate H` from the mirror frame to the
frame.**  The mirror identity `hmirror` (`bounding_tangent_H` for the mirror data, against its native
read `Dm.N` and the gap row of the half-turned cell product) gives the identity against `D.O` and the
gap row of the cell product: the gauge prefixes of `Dm.N` and `D.O` are both the cap prefix of
`rotate H`, their native zero tables are those of the half-turned mark at the same phases, the cell
products agree, and the widths agree as natural numbers (`MarkedInner.width_rotate`). -/
theorem tangent_rotate_transport {η : MarkedInner} {s t : ℤ} {C C' H : Diagram}
    (D : CellsFrameData η s t C H)
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) C' (rotate H)) {n t' : ℕ}
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hmirror : ∀ d' (hd' : d' < η.rotate.width + 1), d' < η.rotate.width →
      headWin hHrT η.rotate.period.toNat η.rotate.width t' *ᵥ
          tdVec η.rotate.width d' hd' (gapRow η.rotate.width (centralNativeCellProduct η.rotate)) =
        Dm.N.zeroModel *ᵥ
          tdVec η.rotate.width d' hd' (gapRow η.rotate.width (centralNativeCellProduct η.rotate))) :
    ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHrT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.O.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
  rw [centralNativeCellProduct_rotate] at hmirror
  have hpre : ∀ k ≤ η.width, PowerSeries.coeff k (Dm.N.gauge : PowerSeries CohField) =
      PowerSeries.coeff k (D.O.gauge : PowerSeries CohField) := fun k hk => by
    rw [← (Dm.readH.gauge hHrT).1 k (by rw [MarkedInner.width_rotate]; exact hk),
      ← (D.readHr.gauge hHrT).1 k hk]
  exact tangent_width_transport hHrT (centralNativeCellProduct η) D.O Dm.N
    (MarkedInner.width_rotate η) D.tableZR Dm.tableZ hpre hmirror

end SkewRestorationBash
