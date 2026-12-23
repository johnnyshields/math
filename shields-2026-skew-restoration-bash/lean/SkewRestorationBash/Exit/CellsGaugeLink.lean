/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsChildCreation
import SkewRestorationBash.PureCellH8Assembly

/-!
# The whole creation coefficients are the physical coframe coefficients

On `[0, w]` the creation coefficients of a connected diagram's whole are the physical coframe
coefficients, so a gauge matching the coframe of the parent matches the creation coefficients of any
component with the same coframe prefix.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem cells_creation_coeff_eq_cellCoframe {D : Diagram} (hD : IsConnectedSkew D) {n w : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : w ≤ n) {k : ℕ} (hk : k ≤ w) :
    wholeCreationCoefficients (cellProfile D).2 hTop k =
      positiveRawEmbedding ((cellPhysicalCoframe D).coeff k) := by
  have h := marked_head_gauge_eq_creation hD hTop hw
  have he := congrFun (congrFun h ⟨k, Nat.lt_succ_of_le hk⟩) 0
  change Shields.toeplitzLower (fun j => positiveRawEmbedding ((cellPhysicalCoframe D).coeff j))
      (w + 1) ⟨k, Nat.lt_succ_of_le hk⟩ 0 =
    Shields.toeplitzLower (wholeCreationCoefficients (cellProfile D).2 hTop) (w + 1)
      ⟨k, Nat.lt_succ_of_le hk⟩ 0 at he
  simp only [Shields.toeplitzLower_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero] at he
  exact he.symm

/-- A gauge matching the whole cap of `D` on `[0, w]` matches the creation coefficients of any
connected `Y` whose physical coframe agrees with that of `D` on `[0, w]`. -/
theorem gauge_matches_component {D Y : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y)
    {n m w : ℕ} (hTopD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTopY : (cellProfile Y).2.xi 0 = ((m + 1 : ℕ) : ℤ)) (hwn : w ≤ n) (hwm : w ≤ m)
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hTopD).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (hDY : ∀ k ≤ w, (cellPhysicalCoframe D).coeff k = (cellPhysicalCoframe Y).coeff k) :
    ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) =
      wholeCreationCoefficients (cellProfile Y).2 hTopY k := by
  intro k hk
  rw [← hg k hk, whole_cap_coefficients_eq hTopD, cells_creation_coeff_eq_cellCoframe hD hTopD hwn hk,
    cells_creation_coeff_eq_cellCoframe hY hTopY hwm hk, hDY k hk]

end SkewRestorationBash
