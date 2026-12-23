/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitSource
import SkewRestorationBash.Exit.SplitZeroGeometry
import SkewRestorationBash.Exit.OneTailPairSupport

/-!
# The reader start of the forward cap of a split-zero source

The forward true cap of a two-tail source has the rows of its mark without `s` and the proper
columns of its mark.  Beyond the first component `[0, b]` of the native zero board, whose column
replacement lies inside `[0, b]`, its prefix heights are those of the zero board.  The last
positive component `[a, w]` of the zero board is therefore the last square component of the cap:
the cap has a reader start at `a`.

The paper (`subsec:uniform-entering-edge-e46`): "The source terminal proper cap is the genuine
physical reflection of the opposite true initial cap ... the actual first-output-row corrections
... with greatest upper displacement at most \(d=\max(d_L,d_R)\)."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod.Response (flagI flagC)

/-- Rows minus columns on a block, as a prefix height. -/
theorem bal_eq_height (S T : Finset ℕ) (X Y : Finset ℤ)
    (hX : X = S.image (fun x : ℕ => (x : ℤ))) (hY : Y = T.image (fun x : ℕ => (x : ℤ)))
    (hcard : S.card = T.card) (k : ℕ) :
    LastComponent.bal S T k = SkewRibbonPeriod.height X Y ((k : ℤ) - 1) := by
  have inj : Function.Injective (fun x : ℕ => (x : ℤ)) := Nat.cast_injective
  have key : ∀ U : Finset ℕ, (((U.filter (fun x => k ≤ x)).card : ℕ) : ℤ) =
      (U.card : ℤ) - ((U.image (fun x : ℕ => (x : ℤ))).filter (· ≤ (k : ℤ) - 1)).card := by
    intro U
    have h1 := Finset.card_filter_add_card_filter_not (s := U) (fun x => k ≤ x)
    have h2 : (U.image (fun x : ℕ => (x : ℤ))).filter (· ≤ (k : ℤ) - 1) =
        (U.filter (fun x => ¬ k ≤ x)).image (fun x : ℕ => (x : ℤ)) := by
      rw [Finset.filter_image]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩ <;> omega
    rw [h2, Finset.card_image_of_injective _ inj]
    omega
  unfold LastComponent.bal SkewRibbonPeriod.height
  rw [key S, key T, ← hX, ← hY, hcard]
  ring

/-- The contact row and column of a two-tail source are proper flags of its mark. -/
theorem tts_contacts_mem_flags {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t) (hs0 : s < χ.ω.widthZ) :
    s ∈ flagI χ.ω.W ∧ t ∈ flagC χ.ω.W := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hContacts := ordinary_source_hh_live_contacts hω hD hHH hp2 hph
  have hsW : s ∈ SkewRibbonPeriod.betaX χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨hph.1, by change s ≤ (χ.ω.width : ℤ); exact hph.2.1, hContacts.1⟩
  have htW : t ∈ SkewRibbonPeriod.betaY χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hWc]
    exact ⟨hph.2.2.1, hph.2.2.2.1, hContacts.2⟩
  have e1 : SkewRibbonPeriod.betaX χ.ω.W = ordinaryFullRows χ.ω.W := by
    ext i
    simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hWc, ordinaryFullRows,
      Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI]
  have e2 : SkewRibbonPeriod.betaY χ.ω.W = ordinaryFullCols χ.ω.W := by
    ext i
    simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hWc, ordinaryFullCols,
      Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC]
  refine ⟨?_, ?_⟩
  · rw [e1] at hsW
    rcases Finset.mem_insert.mp hsW with h | h
    · exfalso
      have : s < (span χ.ω.W : ℤ) := hs0
      omega
    · exact h
  · rw [e2] at htW
    rcases Finset.mem_insert.mp htW with h | h
    · omega
    · exact h

/-- Membership in the full row flags of a connected mark. -/
theorem mem_fullRows_iff {W : Diagram} (hW : IsConnectedSkew W) (z : ℤ) :
    z ∈ ordinaryFullRows W ↔ 1 ≤ z ∧ z ≤ (span W : ℤ) ∧ Xw W z = 1 := by
  have e1 : SkewRibbonPeriod.betaX W = ordinaryFullRows W := by
    ext i
    simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hW, ordinaryFullRows,
      Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI]
  rw [← e1, SkewRibbonPeriod.mem_betaX_iff_Xw hW]

/-- Membership in the full column flags of a connected mark. -/
theorem mem_fullCols_iff {W : Diagram} (hW : IsConnectedSkew W) (z : ℤ) :
    z ∈ ordinaryFullCols W ↔ 0 ≤ z ∧ z < (span W : ℤ) ∧ Yw W z = 1 := by
  have e2 : SkewRibbonPeriod.betaY W = ordinaryFullCols W := by
    ext i
    simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hW, ordinaryFullCols,
      Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC]
  rw [← e2, SkewRibbonPeriod.mem_betaY_iff_Yw hW]

/-- Swapping the deleted column `0` for `t` does not change the prefix heights from `t` on. -/
theorem height_swap_zero {W : Diagram} {s t k : ℤ} (hs : s ∈ ordinaryFullRows W)
    (ht : t ∈ ordinaryFullCols W) (h0 : (0 : ℤ) ∈ ordinaryFullCols W) (htk : t ≤ k)
    (hk0 : 0 ≤ k) :
    SkewRibbonPeriod.height ((ordinaryFullRows W).erase s) ((ordinaryFullCols W).erase 0) k =
      SkewRibbonPeriod.height ((ordinaryFullRows W).erase s) ((ordinaryFullCols W).erase t) k := by
  rw [ordinary_deleted_height hs h0, ordinary_deleted_height hs ht]
  split_ifs <;> omega

/-- **The forward cap of a split-zero source has a reader start at the last end component.** -/
theorem tts_split_readerStart {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t) (hs0 : s < χ.ω.widthZ)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width)
    (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      ∃ c : Fin (χ.ω.width + 1), (c.val : ℤ) = a ∧ BlockCorner.ReaderStart A c := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  obtain ⟨hts, bb, aa, hfirst, hlast, hba, haw⟩ := ordinary_split_zero_components hWc hsI htC hnon
  have hs' : s ∈ ordinaryFullRows χ.ω.W := Finset.mem_insert_of_mem hsI
  have ht' : t ∈ ordinaryFullCols χ.ω.W := Finset.mem_insert_of_mem htC
  have h0' : (0 : ℤ) ∈ ordinaryFullCols χ.ω.W := Finset.mem_insert_self _ _
  have hb0 : 0 ≤ bb := hfirst.ordered
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have htb : t ≤ bb := by
    have h1 := ordinary_flag_height_pos hWc hb0 (by omega : bb < (span χ.ω.W : ℤ))
    have h2 := hfirst.after_zero
    rw [ordinary_deleted_height hs' ht'] at h2
    split_ifs at h2 <;> omega
  obtain ⟨a_s, b_t, ha, hb, hAo, hBo, hAc, hBc⟩ := two_tail_source_cap_flags hω hHH hp2 hD hph ht
    hNF A B
  let Cc : OneTailClosedFlags χ.ω.W χ.ω.width := OneTailClosedFlags.ofSpan χ.ω.W hWc rfl
  have hCr : ∀ x : Fin (χ.ω.width + 1), x ∈ Cc.rows ↔ 1 ≤ (x.val : ℤ) ∧ Xw χ.ω.W (x.val : ℤ) = 1 :=
    ofSpan_rows_mem (w := χ.ω.width) hWc rfl
  have hCc : ∀ x : Fin (χ.ω.width + 1), x ∈ Cc.cols ↔ (x.val : ℤ) < χ.ω.width ∧
      Yw χ.ω.W (x.val : ℤ) = 1 := ofSpan_cols_mem (w := χ.ω.width) hWc rfl
  obtain ⟨haA, hrA, hcA⟩ := hAo
  dsimp only [OneTailActualCap.physicalBoard] at hrA hcA
  have hArows : ∀ x : Fin (χ.ω.width + 1), x ∈ A.rows ↔
      x ≠ a_s ∧ 1 ≤ (x.val : ℤ) ∧ Xw χ.ω.W (x.val : ℤ) = 1 := by
    intro x
    have hr : A.rows = Cc.rows.erase a_s := hrA
    rw [hr, Finset.mem_erase, hCr x]
  have hAcols : ∀ x : Fin (χ.ω.width + 1), x ∈ A.cols ↔
      x ≠ 0 ∧ (x.val : ℤ) < χ.ω.width ∧ Yw χ.ω.W (x.val : ℤ) = 1 := by
    intro x
    have hc : A.cols = Cc.cols.erase 0 := hcA
    rw [hc, Finset.mem_erase, hCc x]
  have hXimg : (A.rows.map Fin.valEmbedding).image (fun x : ℕ => (x : ℤ)) =
      (ordinaryFullRows χ.ω.W).erase s := by
    ext z
    simp only [Finset.mem_image, Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_erase]
    constructor
    · rintro ⟨n, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hxa, h1, h2⟩ := (hArows x).mp hx
      have hxl := x.isLt
      refine ⟨?_, (mem_fullRows_iff hWc _).mpr ⟨h1, by omega, h2⟩⟩
      intro h
      apply hxa
      apply Fin.ext
      have : (a_s.val : ℤ) = s := ha
      omega
    · rintro ⟨hzs, hz⟩
      obtain ⟨h1, h2, h3⟩ := (mem_fullRows_iff hWc z).mp hz
      have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
      have hlt : z.toNat < χ.ω.width + 1 := by omega
      refine ⟨z.toNat, ⟨⟨z.toNat, hlt⟩, ?_, rfl⟩, hzn⟩
      rw [hArows]
      refine ⟨?_, by simpa [hzn] using h1, by simpa [hzn] using h3⟩
      intro h
      apply hzs
      have : (a_s.val : ℤ) = s := ha
      have : ((⟨z.toNat, hlt⟩ : Fin (χ.ω.width + 1)).val : ℤ) = a_s.val := by rw [h]
      simp only [hzn] at this
      omega
  have hYimg : (A.cols.map Fin.valEmbedding).image (fun x : ℕ => (x : ℤ)) =
      (ordinaryFullCols χ.ω.W).erase 0 := by
    ext z
    simp only [Finset.mem_image, Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_erase]
    constructor
    · rintro ⟨n, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hx0, h1, h2⟩ := (hAcols x).mp hx
      refine ⟨?_, (mem_fullCols_iff hWc _).mpr ⟨by positivity, h1, h2⟩⟩
      intro h
      apply hx0
      apply Fin.ext
      simpa using h
    · rintro ⟨hz0, hz⟩
      obtain ⟨h1, h2, h3⟩ := (mem_fullCols_iff hWc z).mp hz
      have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h1
      have hlt : z.toNat < χ.ω.width + 1 := by omega
      refine ⟨z.toNat, ⟨⟨z.toNat, hlt⟩, ?_, rfl⟩, hzn⟩
      rw [hAcols]
      refine ⟨?_, by rw [hzn]; exact h2.trans_eq hwspan, by simpa [hzn] using h3⟩
      intro h
      apply hz0
      have : ((⟨z.toNat, hlt⟩ : Fin (χ.ω.width + 1)).val : ℤ) =
          ((0 : Fin (χ.ω.width + 1)).val : ℤ) := by rw [h]
      simp only [hzn, Fin.val_zero, Nat.cast_zero] at this
      exact this
  have hcardAB : (A.rows.map Fin.valEmbedding).card = (A.cols.map Fin.valEmbedding).card := by
    rw [Finset.card_map, Finset.card_map]
    exact A.physicalBoard.card_rows_eq_card_cols
  have hbalh : ∀ k : ℕ, LastComponent.bal (A.rows.map Fin.valEmbedding)
      (A.cols.map Fin.valEmbedding) k =
      SkewRibbonPeriod.height ((ordinaryFullRows χ.ω.W).erase s)
        ((ordinaryFullCols χ.ω.W).erase 0) ((k : ℤ) - 1) := fun k =>
    bal_eq_height _ _ _ _ hXimg.symm hYimg.symm hcardAB k
  have haN : 0 ≤ aa := by omega
  have haFin : aa.toNat < χ.ω.width + 1 := by omega
  have hann : ((aa.toNat : ℕ) : ℤ) = aa := Int.toNat_of_nonneg haN
  refine ⟨bb, aa, hfirst, hlast, htb, hba, haw, ⟨aa.toNat, haFin⟩, hann, ?_⟩
  have hacol : aa ∈ ordinaryFullCols χ.ω.W := (Finset.mem_erase.mp hlast.first_col).2
  obtain ⟨hc1, hc2, hc3⟩ := (mem_fullCols_iff hWc aa).mp hacol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < aa.toNat
    omega
  · change aa.toNat < χ.ω.width
    omega
  · rw [hAcols]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · change ((aa.toNat : ℕ) : ℤ) < χ.ω.width
      rw [hann]; omega
    · change Yw χ.ω.W ((aa.toNat : ℕ) : ℤ) = 1
      rw [hann]; exact hc3
  · rw [hArows]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : ((Fin.last χ.ω.width).val : ℤ) = (a_s.val : ℤ) := by rw [h]
      have hl : (Fin.last χ.ω.width).val = χ.ω.width := rfl
      have hs0' : s < (χ.ω.width : ℤ) := hs0
      have hasv : (a_s.val : ℤ) = s := ha
      rw [hl] at h1
      omega
    · change 1 ≤ ((χ.ω.width : ℕ) : ℤ)
      have := span_pos hWc
      omega
    · change Xw χ.ω.W ((χ.ω.width : ℕ) : ℤ) = 1
      exact Xw_span (span_pos hWc)
  · rw [hbalh]
    have e := height_swap_zero hs' ht' h0' (k := ((aa.toNat : ℕ) : ℤ) - 1) (by omega) (by omega)
    rw [e]
    have := hlast.before_zero
    rw [hann]
    exact this
  · intro k hk1 hk2
    rw [hbalh]
    have hk1' : aa < (k : ℤ) := by
      change aa.toNat < k at hk1
      omega
    have e := height_swap_zero hs' ht' h0' (k := (k : ℤ) - 1) (by omega) (by omega)
    rw [e]
    exact hlast.interior_pos _ (by omega) (by omega)

end SkewRestorationBash
