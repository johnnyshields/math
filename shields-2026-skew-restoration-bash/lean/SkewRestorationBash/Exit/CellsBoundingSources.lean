/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsTangentNative
import SkewRestorationBash.Exit.CellsFrameNativeFirsts
import SkewRestorationBash.Exit.CellsFrameNativeW

/-!
# The free-or-ending dichotomy and the source reads at a bounding grid

A read with no child starting at the grid `t p` is free at `t` or holds the end of the child that
started at `(t - 1) p` (`read_free_or_ending`).  The head flags of a free source read are those of a native
table at any grid (`source_free_flags_at`, `source_free_flags_at_rotate`), and `bounding_tangent_sources`
gives the tangent-native identities of the two source reads at a bounding grid, i.e. `hFt` and `hFrt`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- **The flags of a free source head at any grid.**  A source read `η.compose C` free at the grid `g`
has the rows and columns of the native zero table or of the native one table as its closed words at
the head (the compiler words are the native words of the coarse bit). -/
theorem source_free_flags_at {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C X : Diagram} (hC : IsConnectedSkew C)
    (hX : X = η.compose C) (hXc : IsConnectedSkew X) {g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (hf : FreeAt X η.period.toNat η.width g) {w : ℕ} (hw : η.width = w) (N : H8NativeRead w)
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N) :
    (∀ i : Fin (w + 1),
      (i ∈ N.zero.rows ↔ Xw X (g * η.period.toNat + 0 + i.val : ℕ) = 1) ∧
      (i ∈ N.zero.cols ↔ Yw X (g * η.period.toNat + 0 + i.val : ℕ) = 1)) ∨
    (∀ i : Fin (w + 1),
      (i ∈ N.one.rows ↔ Xw X (g * η.period.toNat + 0 + i.val : ℕ) = 1) ∧
      (i ∈ N.one.cols ↔ Yw X (g * η.period.toNat + 0 + i.val : ℕ) = 1)) := by
  subst hw
  subst hX
  have hbit := source_bit_of_free hη hph hq hC hg1 hgC hXc hf
  obtain ⟨bit, hb⟩ := h8_native_words_at_of_compiler hη hph hq hC hgC.le hbit N (fun bit => by
    cases bit
    · exact hZ
    · exact hO)
  cases bit
  · exact Or.inl (fun i => hb i)
  · exact Or.inr (fun i => hb i)

/-- **The flags of a free half-turned source head at any grid**, against the native tables of the
half-turned mark. -/
theorem source_free_flags_at_rotate {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C X : Diagram} (hC : IsConnectedSkew C)
    (hCne : C.Nonempty) (hX : X = rotate (η.compose C)) (hXc : IsConnectedSkew X) {g : ℕ}
    (hg1 : 1 ≤ g) (hgC : g < span C) (hf : FreeAt X η.period.toNat η.width g)
    (N : H8NativeRead η.width)
    (hZ : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) N)
    (hO : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) N) :
    (∀ i : Fin (η.width + 1),
      (i ∈ N.zero.rows ↔ Xw X (g * η.period.toNat + 0 + i.val : ℕ) = 1) ∧
      (i ∈ N.zero.cols ↔ Yw X (g * η.period.toNat + 0 + i.val : ℕ) = 1)) ∨
    (∀ i : Fin (η.width + 1),
      (i ∈ N.one.rows ↔ Xw X (g * η.period.toNat + 0 + i.val : ℕ) = 1) ∧
      (i ∈ N.one.cols ↔ Yw X (g * η.period.toNat + 0 + i.val : ℕ) = 1)) :=
  source_free_flags_at hη.rotate (hη.isPhases_rotate hph) hq (isConnectedSkew_rotate hC)
    (hX.trans (MarkedInner.rotate_compose hCne η).symm) hXc hg1
    (by rw [span_rotate]; exact hgC) (by rw [MarkedInner.width_rotate]; exact hf)
    (MarkedInner.width_rotate η) N hZ hO

/-- **A read with no child starting at the grid `t p` is free there or holds the end of the child that
started at `(t - 1) p`.** -/
theorem read_free_or_ending {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {C Hm X : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hHm : IsConnectedSkew Hm)
    (hwhole : cellSchur (η.compose C) = cellSchur Hm) {t : ℕ} (ht1 : 1 ≤ t) (htC : t < span C)
    (hXcase : X = η.compose C ∨ X = rotate (η.compose C) ∨ X = Hm ∨ X = rotate Hm)
    (hX : IsConnectedSkew X) (hXw : cellSchur X = cellSchur (η.compose C)) {n : ℕ}
    (hT : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hnt : ¬ PlacedPositiveComponent (chartBeta X) (t * η.period.toNat)
      (t * η.period.toNat + (η.period.toNat + η.width))) :
    FreeAt X η.period.toNat η.width t ∨
      ∃ (hw : (t - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
        (AE : CentralOccupiedGridReceipt η (c := (t - 1) * η.period.toNat)
          (l := η.period.toNat) hT hw), True := by
  by_cases hpl : PlacedPositiveComponent (chartBeta X) ((t - 1) * η.period.toNat)
      ((t - 1) * η.period.toNat + (η.period.toNat + η.width))
  · right
    obtain ⟨-, hw, ⟨AE⟩⟩ := central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hdis hne hX hXw hT
      (c := (t - 1) * η.period.toNat) (l := η.period.toNat) (Or.inr rfl) hpl
    exact ⟨hw, AE, trivial⟩
  · left
    exact freeAt_of_no_start hη hq hC hC₂ hdis hne hHm hwhole ht1 htC hXcase hpl hnt

/-- **The tangent-native identities of the two source reads at a bounding grid.**  With no child of
either source read starting at the grid `t p`, each is free there or holds the end of the child that
started at `(t - 1) p`; in either case its head window is the native zero model of its side on every
tangent (`hFt` and `hFrt` of the entering and exit equations). -/
theorem bounding_tangent_sources {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameNativeW η s t C H)
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1) {n t' : ℕ} (ht1 : 1 ≤ t')
    (htC : t' < span C) (hk : t' * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hnF : ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)))
    (hnFr : ¬ PlacedPositiveComponent (chartBeta (rotate (η.compose C))) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width))) :
    (∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η))) ∧
    (∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFrT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.O.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η))) := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨?_, ?_⟩
  · refine tangent_native_read D.readF D.laws.left_gap hT0 hη.1 hF hFT ht1 hk ?_
    rcases read_free_or_ending hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC (Or.inl rfl) hF rfl hFT hnF
      with hf | ⟨hw, AE, -⟩
    · exact Or.inl ⟨hf, source_free_flags_at hη hph hq hC rfl hF ht1 htC hf rfl D.N D.tableZ D.tableO⟩
    · exact Or.inr ⟨hw, AE, trivial⟩
  · refine tangent_native_read D.readFr D.laws.right_gap hT0 hη.1 hFr hFrT ht1 hk ?_
    rcases read_free_or_ending hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC (Or.inr (Or.inl rfl)) hFr
      (cellSchur_rotate _) hFrT hnFr with hf | ⟨hw, AE, -⟩
    · exact Or.inl ⟨hf, source_free_flags_at_rotate hη hph hq hC hCne rfl hFr ht1 htC hf D.O
        D.tableZR D.tableOR⟩
    · exact Or.inr ⟨hw, AE, trivial⟩

end SkewRestorationBash
