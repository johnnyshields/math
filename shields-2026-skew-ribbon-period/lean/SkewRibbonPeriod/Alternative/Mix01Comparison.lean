/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.Mix01Source
import SkewRibbonPeriod.Main.CapWindowFilterFinal

/-!
# The mixed state `01` of the alternative scalar on an actual comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`, mixed state `01`): "In mixed `01` the
right vector is the row-`r` contact and the left vector is its row-extension counterpart. ...
Mixed `01` follows from the row-extension mirror and the same outward exclusions."

`mixed_state01_data` collects, for an actual comparison in the hard domain with a mixed competing
chart in Boolean state `01` (`τ ∈ I_L`, `τ ∉ I_-`, the mixed one limit), the upper Boolean state
and the end-pole filter on the column windows.  `alt_mixed01_comparison` takes the Hall zero of the
mixed chart and gives `Z_Ê ⊆ Z_F̂` for the modified cofaces: every unit of `Ê` (rows
`{a + σ} ∪ (X ∩ [1, m])`, columns `Y ∩ [0, m]`) is a unit of `F̂` (the `q`-shifted rows with `τ`
deleted and the `q`-shifted columns of the source).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate Finset

section

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The state-`01` data of a mixed comparison.**  In the mixed one limit (`τ ∈ I_L`, `τ ∉ I_-`),
an upper return column is a cap column, and the end-pole filter holds on the column windows. -/
theorem mixed_state01_data (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed)
    (h01 : τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r) :
    (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r → σ ∈ Cplus F r) ∧ ColWindows F (B * g) r σ τ := by
  have hT : TypeCompat := typeCompat
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  have hmχ : χ.ω.case.IsMixed := (hT c x).mp hm
  have hcase : χ.ω.case = .c ∨ χ.ω.case = .d := by
    cases hc : χ.ω.case <;> simp [AttachCase.IsMixed, hc] at hmχ ⊢
  rcases hcase with hc | hd
  · -- case (c): the lists of `F` are those of a column frame below a row frame
    obtain ⟨T', d, -, k2⟩ := actualBase_AT c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hc)
    have hk := k2 hc
    have hspA : span (antitranspose F) = L * g + r := by rw [span_antitranspose]; exact x.hspan
    obtain ⟨n1, n2, n3, n4, n5⟩ := band_numerics hspA x.hr0 x.hrg x.hBA hAL hB1
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ :=
      hybrid_lists (isConnectedSkew_antitranspose hFc) d hk x.hr0 n5 n1 n2 n3
    rw [antitranspose_antitranspose] at l1 l2 l3 l4 l5 l6 l10 l11
    obtain ⟨e1, e2, e3, e4⟩ := d.dual_ref (isConnectedSkew_antitranspose hFc) hspA x.hr0 x.hrg
      x.hBA hAL hB1
    rw [antitranspose_antitranspose] at e1 e2 e3 e4
    have dB : ColBase F g r A σ τ T'.dual :=
      ⟨x.hr0, d.hc, e1, e2, e3, e4, l1, l2, l3, l4, l5, l7, l8, l6, l9, l10, l11⟩
    obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB.hc
      dB.e1 dB.e2 dB.e3 dB.e4
    have P := hallPair_col x dB
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    change ((σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) ∧
        ¬ (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r)) ∨
      (¬ (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) ∧
        (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r)) at h
    rcases h with ⟨-, hnv⟩ | ⟨hnu, hv⟩
    · exact absurd h01 hnv
    · have hσs : σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r → σ ∈ Cplus F r := fun h' => by
        by_contra hn; exact hnu ⟨h', hn⟩
      have e3' := (return_eq_core_union ⟨a3, a4⟩).1
      have hEL : τ ∈ T'.dual.ZrefL →
          τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∩ lowColsOf F ((B * g : ℕ) : ℤ) r := fun hz => by
        have hmem : τ ∈ T'.dual.I₀ ∪ retLow F B g r := by rw [← e3']; exact hv.1
        rcases Finset.mem_union.mp hmem with h1 | h1
        · exact absurd h1 (T'.dual.zrefL_vacant _ hz).2.2.1
        · exact h1
      have resp := colRespM_of_obs dB hEL hσs a1 a2 a3 a4 (colObs_state01 x hm dB hσs)
      exact ⟨hσs, colWindows_of_frameM hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB.hc dB.e1
        dB.e2 dB.e3 dB.e4
        (colFrame_of_lists dB.hr0 dB.hc dB.e1 dB.e2 dB.e3 dB.e4 dB.h1 dB.h2 dB.h3 dB.h4 dB.hσrow
          dB.hσ0 dB.hσc dB.hτrow dB.hτ0 dB.hU dB.hL) dB.h2 dB.h4 hσs resp⟩
  · -- case (d): the template is mixed on `F`
    obtain ⟨T, d, -, k2⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hd)
    have hk := k2 hd
    have dB : RowBase F g r A σ τ T :=
      ⟨x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2, d.e3,
        d.e4, d.hσ, d.hτ, x.hσc, x.hτ0⟩
    obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB.hc
      dB.e1 dB.e2 dB.e3 dB.e4
    have P := hallPair_row x dB
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    rw [dB.hσ, dB.hτ] at h
    have hkr : T.kind ≠ .ordinaryRow := by rw [hk]; decide
    have hσI : σ ∉ Cplus F r := by
      rw [← dB.h2, capCols_of_ne hkr, Finset.mem_erase, dB.hσ]; exact fun h' => h'.1 rfl
    rcases h with ⟨-, hnv⟩ | ⟨hnu, hv⟩
    · exact absurd h01 hnv
    · have hσq : σ ∉ refColsOf F ((B * g : ℕ) : ℤ) r := fun h' => hnu ⟨h', hσI⟩
      have hτI : τ ∉ Iminus F r := hv.2
      have hτr : τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∩ lowColsOf F ((B * g : ℕ) : ℤ) r := by
        have e3' := (return_eq_core_union ⟨a3, a4⟩).1
        have hmem : τ ∈ T.I₀ ∪ retLow F B g r := by rw [← e3']; exact hv.1
        rcases Finset.mem_union.mp hmem with h1 | h1
        · exfalso
          apply hτI
          rw [← dB.h3, lowCapRows_mixed hk]
          exact Finset.mem_union_left _ h1
        · exact h1
      have resp := rowResp01_of_obs dB hk hσq hτr a1 a2 a3 a4 (rowObs_state01 x hm dB hk hσq hτr)
      exact ⟨fun h' => absurd h' hσq,
        colWindows_of_rowResp01 hFc hPF x.hspan x.hr0 x.hrg x.hBA hAL hB1 dB hk hσq resp⟩

/-- **`prop:alternative-scalar`, mixed state `01`.**  At the cap profile of the source and the Hall
zero of the mixed competing chart, in the mixed one limit `τ ∈ I_L`, `τ ∉ I_-`, every unit of the
modified upper coface `Ê` (rows `{a + σ} ∪ (X ∩ [1, m])`, columns `Y ∩ [0, m]`, `m = N - q`,
`a = N - q - c`) is a unit of the modified lower coface `F̂` (the `q`-shifted rows with `τ` deleted
and the `q`-shifted columns of the source): `Z_Ê ⊆ Z_F̂`. -/
theorem alt_mixed01_comparison (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed)
    (h01 : τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r) :
    rowsEg (univ.image (cellProfile F).2.xi)
        ((cellProfile F).2.xi 0 - ((B * g : ℕ) : ℤ) - r + σ)
        ((cellProfile F).2.xi 0 - ((B * g : ℕ) : ℤ)) ∩
      colsE (univ.image (cellProfile F).2.zeta) ((cellProfile F).2.xi 0 - ((B * g : ℕ) : ℤ)) ⊆
    Alt.rowsF01 (univ.image (cellProfile F).2.xi) ((B * g : ℕ) : ℤ) τ ∩
      Alt.colsFs (univ.image (cellProfile F).2.zeta) ((B * g : ℕ) : ℤ) := by
  classical
  have hFc := connected_source x
  have hg : 0 < g := by have := x.hrg; omega
  have hq : 0 < B * g := Nat.mul_pos (by have := x.hB2; omega) hg
  have hAL := hAL_source x
  have hcM : (r : ℤ) + ((B * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by
    have : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by have := x.hBA; omega)
    have := x.hrg
    push_cast; nlinarith
  have hcq : (r : ℤ) + ((B * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := by
    have : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by have := x.hBA; omega)
    have := x.hrg
    push_cast; nlinarith
  obtain ⟨hb1, hw⟩ := mixed_state01_data x hm h01
  have hper : ∀ k : ℕ, (r : ℤ) < k → (k : ℤ) + ((B * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) →
      wordA F (k : ℤ) - wordB F (k : ℤ) =
        wordA F ((k + B * g : ℕ) : ℤ) - wordB F ((k + B * g : ℕ) : ℤ) := by
    intro k hk hkq
    have hk' : r < k := by exact_mod_cast hk
    have hkq' : k + B * g < L * g := by
      have : (k : ℤ) + ((B * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := hkq
      exact_mod_cast this
    have key := increment_q_periodic c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hB2 x.hcop x.hspan
      x.hr0 x.hrg hk' hkq'
    linarith
  have hspanZ : (span F : ℤ) = ((L * g : ℕ) : ℤ) + r := by rw [x.hspan]; push_cast; ring
  have hO := altMix01_of_source hFc hspanZ (q := B * g) (c := r) (σ := σ) (τ := τ)
    (by exact_mod_cast hq) (by positivity) hcq x.hσ0 x.hσc x.hτ0 x.hτc x.hpr hper hb1 h01.1 h01.2 hw
  set P := (cellProfile F).2 with hP
  have hNN : P.xi 0 = ((L * g : ℕ) : ℤ) + r := by rw [← span_eq_xi_zero hFc]; exact hspanZ
  have hNX : P.xi 0 ∈ univ.image P.xi := mem_image_of_mem _ (mem_univ _)
  have h0Y : (0 : ℤ) ∈ univ.image P.zeta := by
    rw [← P.zeta_last]; exact mem_image_of_mem _ (mem_univ _)
  have hc' : ((univ.image P.zeta).erase 0).card = ((univ.image P.xi).erase (P.xi 0)).card := by
    rw [card_erase_of_mem h0Y, card_erase_of_mem hNX,
      card_image_of_injective _ P.zeta_strictAnti.injective,
      card_image_of_injective _ P.xi_strictAnti.injective]
  have hne : ∀ k, P.zeta k < P.xi k := fun k => by
    have := P.xi_sub_zeta k; have := P.r_pos k; omega
  have hκ := kappa_ne_zero_profile P
  have hz' : Response.hallDer (B * g) (jtMatrix P.xi P.zeta).det = 0 := ctx_hall x hm
  have hDz0 := hall_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last hne
    (s := B * g) hq (P.xi_pos 0) hz' hκ
  rw [← srcF_desc_eq P hc'] at hDz0
  have := hO.hall hc' hDz0
  rwa [show P.xi 0 - ((B * g : ℕ) : ℤ) - r + σ = P.xi 0 - ((B * g : ℕ) : ℤ) - (r : ℤ) + σ from rfl]

end

end SkewRibbonPeriod
