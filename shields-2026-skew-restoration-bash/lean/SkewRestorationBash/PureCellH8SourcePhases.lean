/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8Assembly

/-!
# Actual source phases for the first-grid H8 comparison

The two original source coframe prefixes come from the source's own child
and its turn; the mate uses its separately synchronized and admitted child.
Both comparisons use the original physical head coordinates throughout.
-/

namespace SkewRestorationBash

open SkewGluing
open SkewAreaInduction (cellPhysicalCoframe profileBetaDiagram_connected)

/-- Pay the two source synchronization receipts by reading the original
composition on its genuine cuts. The mate inputs are the two directed
prefixes of the actual chosen child, not a comparison with the source. -/
theorem h8_cap_sync_of_original_compose {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H Z : Diagram} (hD : IsConnectedSkew D)
    (cutF : HasPhysicalSquareCutBefore (η.compose D) η.period.toNat)
    (cutFr : HasPhysicalSquareCutBefore (rotate (η.compose D)) η.period.toNat)
    (hMate : ∀ k < η.period.toNat,
      (cellPhysicalCoframe Z).coeff k = (cellCoframeBeforeCut H η.period.toNat).coeff k)
    (hMateTurn : ∀ k < η.period.toNat,
      (cellPhysicalCoframe (rotate Z)).coeff k =
        (cellCoframeBeforeCut (rotate H) η.period.toNat).coeff k) :
    H8PairedCapSynchronization (η.compose D) H η.E Z η.period.toNat := by
  let A := rowCells 0 (1 : ℤ)
  have hA : IsConnectedSkew A := isConnectedSkew_rowCells (by norm_num)
  have hProbe : η.compose A = η.E := by
    change η.compose (rowCells 0 1) = η.E
    rw [show rowCells 0 1 = ({(0, 0)} : Diagram) by decide]
    exact SkewAreaInduction.compose_zero_cell η
  refine ⟨?_, ?_, hMate, hMateTurn⟩
  · intro k hk
    have h := SkewAreaInduction.marked_compose_first_coframe_window hη hq hD hA hk
    rw [hProbe] at h
    exact h.symm.trans (physical_coframe_coeff_eq_before_cut
      (profileBetaDiagram_connected (cellProfile (η.compose D)).2) cutF hk)
  · intro k hk
    have h := SkewAreaInduction.marked_compose_last_coframe_window hη hq hD hA hk
    rw [hProbe] at h
    exact h.symm.trans (physical_coframe_coeff_eq_before_cut
      (profileBetaDiagram_connected (cellProfile (rotate (η.compose D))).2) cutFr hk)

/-- A literal free source table transfers to the actual translated source
with the same interior physical coordinates. Both closed flag words
are preserved; no separate normalization of the head is used. -/
theorem h8_first_native_words_translate {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) {p w : ℕ} (hp : 0 < p) (hTop : p + w < span D)
    (N : H8NativeRead w) (h : H8FirstNativeWords D p N) :
    H8FirstNativeWords (translate u D) p N := by
  obtain ⟨b, h⟩ := h
  refine ⟨b, ?_⟩
  dsimp only
  intro i
  let k : ℤ := (p + i.val : ℕ)
  have hk : 0 < k := by dsimp only [k]; omega
  have hk' : k < (span D : ℤ) := by
    dsimp only [k]
    exact_mod_cast (show p + i.val < span D by have := i.isLt; omega)
  have ht : k < (span (translate u D) : ℤ) := by rwa [span_translate]
  have hRows : Xw (translate u D) k = Xw D k := by
    rw [Xw_of_mem hk ht, Xw_of_mem hk hk']
    exact wordB_translate hD u hk hk'
  have hCols : Yw (translate u D) k = Yw D k := by
    rw [Yw_of_mem hk ht, Yw_of_mem hk hk']
    exact wordA_translate hD u hk hk'
  change (_ ↔ Xw (translate u D) k = 1) ∧ (_ ↔ Yw (translate u D) k = 1)
  rw [hRows, hCols]
  exact h i

end SkewRestorationBash
