/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceCapFlags
import SkewRestorationBash.OrdinaryOneTailCapFlags

/-!
# The first caps of the mixed (c) source against the flags of the mark

`mixed_c_source_cap_flags` states the two first caps of the source in integer flags.  Against the
closed flags of the mark and of its half-turn (`OneTailClosedFlags.ofSpan`) they give the
inclusions that `ordinary_one_tail_source_product_of_live_root` consumes: every row of a cap is a
row of its mark including the closing row, and every proper column of the mark is a column of the
cap.  The turned cap has one inserted column, which the inclusion allows.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (rowSet colSet)

private theorem mem_cast_iff {w : ℕ} (S : Finset (Fin (w + 1))) (x : Fin (w + 1)) :
    (x.val : ℤ) ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
    have : i = x := Fin.ext (by exact_mod_cast e)
    exact this ▸ hi
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

/-- **The inclusions of the two first caps of the mixed (c) source against the mark.** -/
theorem mixed_c_source_cap_inclusions {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {N : ℕ}
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    let w := χ.ω.width
    let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) w hcut
    let B := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hcutr
    A.rows.map Fin.valEmbedding ⊆
        insert w (rowSet (profileBetaDiagram (cellProfile χ.ω.W).2)) ∧
      colSet (profileBetaDiagram (cellProfile χ.ω.W).2) ⊆ A.cols.map Fin.valEmbedding ∧
      B.rows.map Fin.valEmbedding ⊆
        insert w (rowSet (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2)) ∧
      colSet (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2) ⊆
        B.cols.map Fin.valEmbedding := by
  classical
  intro w A B
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hWs : span χ.ω.W = w := rfl
  have hWr : span (rotate χ.ω.W) = w := span_rotate
  obtain ⟨hAr, hAc, hBr, hBc⟩ := mixed_c_source_cap_flags hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  let I := OneTailClosedFlags.ofSpan χ.ω.W hWc hWs
  let I' := OneTailClosedFlags.ofSpan (rotate χ.ω.W) (isConnectedSkew_rotate hWc) hWr
  have hI := I.full_row_labels hWc hWs
  have hI' := I'.full_row_labels (isConnectedSkew_rotate hWc) hWr
  have hP := I.proper_column_labels
  have hP' := I'.proper_column_labels
  have hsub : ∀ {S T : Finset (Fin (w + 1))} {X Y : Finset ℤ},
      S.image (fun i : Fin (w + 1) => (i.val : ℤ)) = X →
      T.image (fun i : Fin (w + 1) => (i.val : ℤ)) = Y → X ⊆ Y → S ⊆ T := by
    intro S T X Y hS hT hXY x hx
    have h1 : (x.val : ℤ) ∈ X := by rw [← hS]; exact (mem_cast_iff _ x).mpr hx
    have h2 := hXY h1
    rw [← hT] at h2
    exact (mem_cast_iff _ x).mp h2
  have hcolsub : ∀ {S T : Finset (Fin (w + 1))} {Y : Finset ℤ} {X : Finset ℤ},
      T.image (fun i : Fin (w + 1) => (i.val : ℤ)) = X →
      S.image (fun i : Fin (w + 1) => (i.val : ℤ)) = Y →
      (∀ x : ℤ, x ∈ X → x ≠ 0 → x ∈ Y) → T.erase 0 ⊆ S := by
    intro S T Y X hT hS h x hx
    obtain ⟨hx0, hxT⟩ := Finset.mem_erase.mp hx
    have h1 : (x.val : ℤ) ∈ X := by rw [← hT]; exact (mem_cast_iff _ x).mpr hxT
    have hne : (x.val : ℤ) ≠ 0 := fun e => hx0 (Fin.ext (by simpa using e))
    have h2 := h _ h1 hne
    rw [← hS] at h2
    exact (mem_cast_iff _ x).mp h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hI]
    exact Finset.map_subset_map.mpr (hsub hAr I.row_labels (Finset.erase_subset _ _))
  · rw [← hP]
    exact Finset.map_subset_map.mpr (hcolsub I.col_labels hAc fun x hx hx0 =>
      Finset.mem_erase.mpr ⟨hx0, hx⟩)
  · rw [← hI']
    refine Finset.map_subset_map.mpr (hsub hBr I'.row_labels ?_)
    intro k hk
    rw [mem_mixedReflectFlags] at hk
    rw [mem_betaX_rotate hWc]
    exact hk
  · rw [← hP']
    refine Finset.map_subset_map.mpr (hcolsub I'.col_labels hBc fun x hx hx0 => ?_)
    rw [mem_betaY_rotate hWc] at hx
    rw [mem_mixedReflectFlags, Finset.mem_erase, Finset.mem_insert]
    exact ⟨by intro e; apply hx0; omega, Or.inr hx⟩

private theorem card_cast {w : ℕ} (S : Finset (Fin (w + 1))) :
    (S.image (fun i : Fin (w + 1) => (i.val : ℤ))).card = S.card :=
  Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h))

/-- **The paired rank of the first caps of the mixed (c) source in the mark's profile size.**  With
`r` the first component of the profile of the mark, the forward cap has `r` columns and the turned
cap `r + 1`. -/
theorem mixed_c_source_cap_cols_card {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {N : ℕ}
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).cols.card = (cellProfile χ.ω.W).1 ∧
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).cols.card =
        (cellProfile χ.ω.W).1 + 1 := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨-, hAc, -, hBc⟩ := mixed_c_source_cap_flags hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  have hY : (betaY χ.ω.W).card = (cellProfile χ.ω.W).1 + 1 := by
    change (Finset.univ.image (cellProfile χ.ω.W).2.zeta).card = _
    rw [Finset.card_image_of_injective _ (cellProfile χ.ω.W).2.zeta_strictAnti.injective]
    simp
  have hX : (betaX χ.ω.W).card = (cellProfile χ.ω.W).1 + 1 := by
    rw [card_betaX_eq_card_betaY]; exact hY
  have h0 : (0 : ℤ) ∈ betaY χ.ω.W := by
    rw [mem_betaY_iff_Yw hWc]
    exact ⟨le_rfl, by exact_mod_cast span_pos hWc, Yw_zero _⟩
  have hwX : (χ.ω.width : ℤ) ∈ betaX χ.ω.W := by
    have hs0 := span_pos hWc
    have e : (χ.ω.width : ℤ) = (span χ.ω.W : ℤ) := rfl
    rw [mem_betaX_iff_Xw hWc, e]
    exact ⟨by omega, le_rfl, Xw_span hs0⟩
  obtain ⟨-, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have htX : t ∉ betaX χ.ω.W := fun h => by
    have := ((mem_betaX_iff_Xw hWc t).mp h).2.2
    omega
  constructor
  · have h1 := congrArg Finset.card hAc
    rw [card_cast, Finset.card_erase_of_mem h0, hY] at h1
    omega
  · have h1 := congrArg Finset.card hBc
    rw [card_cast] at h1
    have hinj : Function.Injective (fun i : ℤ => (χ.ω.width : ℤ) - i) := fun a b h => by
      simp only at h; omega
    rw [mixedReflectFlags, Finset.card_image_of_injective _ hinj] at h1
    have hmem : (χ.ω.width : ℤ) ∈ insert t (betaX χ.ω.W) := Finset.mem_insert_of_mem hwX
    rw [Finset.card_erase_of_mem hmem, Finset.card_insert_of_notMem htX, hX] at h1
    omega

end SkewRestorationBash
