-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedNormalizationActual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedNormalizationActual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedNormalizationActual.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedNormalization

/-!
# The mixed normalization on the actual finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, the mixed normalization), on the actual inner
`J = μ.E` of a legal case-(d) mark of period `r`, width `v` and phases `(s, t)`:
`g_t = χ Â / D_W`, `η = ψ N_W / Â`, `η g_t = ξ N_W / D_W` with `ξ = χ ψ`.

* `mixedGt J t`: the right coframe of `J` at the column `t`, normalized at the zero column
  (`G_t`; equal to `1` at `t = 0`).
* `keyedInv`, `mixedEta μ s t`: the entry of `Â⁻¹`, `Â = JT(X_W, Ŷ)` with
  `Ŷ = (Y_J ∩ [0, v]) \ {t}` (`markCols`), at the column `s` and the top mark row `v`: the inverse
  `s`-row of the replaced mark.
* `mixed_normalization`: there are signs `χ`, `ψ`, a nonzero `Â` and skew `N_W`, `D_W`, every
  component of span below `v`, with `g_t = χ Â / s_{D_W}` and `η = ψ s_{N_W} / Â`.  Here
  `D_W` is the low diagonal block `JT(X_W, (Y_W ∪ {s}) \ {0})` of the proper matrix of `J`, and
  `N_W` is the minor `JT(X_W \ {v}, Ŷ \ {s})`, which is also the high diagonal block, shifted
  down by `r`.
* `mixed_eta_gt`: `η g_t = ξ s_{N_W} / s_{D_W}`, `ξ = ±1`, the input of `mixed_cf0_clearing`.

The proper rows and columns of `J` are read by their ranks: the high block `r + (X_W \ {v})`,
`r + (Ŷ \ {s})` is read off `ph:mixed-flags` (`mixed_Xw_high`, `mixed_Yw_high`), the low block
is everything at most `v`, and the cut between them is the number of proper rows above `v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

/-- The right coframe of `J` at the column `t`, normalized at the zero column: `G_t` at a proper
column, and `1` otherwise. -/
noncomputable def mixedGt (J : Diagram) (t : ℤ) : FractionRing Lambda := by
  classical
  exact if h : ∃ j, properCols (cellProfile J).2 j = t then cofaceG (cellProfile J).2 h.choose
    else 1

/-- The entry of `JT(ρ, κ)⁻¹` at the column with value `y` and the row with value `x`, and `0` at
an absent value. -/
noncomputable def keyedInv {k : ℕ} (ρ κ : Fin k → ℤ) (x y : ℤ) : FractionRing Lambda := by
  classical
  exact if hy : ∃ j, κ j = y then
    if hx : ∃ i, ρ i = x then (jtF ρ κ)⁻¹ hy.choose hx.choose else 0
  else 0

/-- The inverse `s`-row of the replaced mark `Â = JT(X_W, Ŷ)` at the top mark row `v`. -/
noncomputable def mixedEta (μ : MarkedInner) (s t : ℤ) : FractionRing Lambda :=
  keyedInv (decList (markRows μ) (markRows μ).card) (decList (markCols μ t) (markRows μ).card)
    μ.width s

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **The mixed normalization.** -/
theorem mixed_normalization :
    ∃ (χ ψ : ℚ) (Ahat : FractionRing Lambda) (NW DW : Diagram),
      (χ = 1 ∨ χ = -1) ∧ (ψ = 1 ∨ ψ = -1) ∧ Ahat ≠ 0 ∧
      IsSkew NW ∧ IsSkew DW ∧ (∀ C ∈ edgeComponents NW, (span C : ℤ) < μ.width) ∧
      (∀ C ∈ edgeComponents DW, (span C : ℤ) < μ.width) ∧
      mixedGt μ.E t = χ * Ahat / algebraMap Lambda (FractionRing Lambda) (cellSchur DW) ∧
      mixedEta μ s t = ψ * algebraMap Lambda (FractionRing Lambda) (cellSchur NW) / Ahat := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hYs, hYt, -, -⟩ := mixed_slots hl hc hph
  have hXhigh := fun x (h0 : 0 ≤ x) (h1 : x ≤ (μ.width : ℤ)) => mixed_Xw_high hl hc hph h0 h1
  have hYhigh := fun x (h0 : 0 ≤ x) (h1 : x ≤ (μ.width : ℤ)) => mixed_Yw_high hl hc hph h0 h1
  have hlow := legal_low_card hl
  set r := μ.period with hrdef
  set v : ℤ := (μ.width : ℤ) with hvdef
  have hvr : v < r := by omega
  have hXv : Xw μ.E v = 1 := by
    rw [← hXhigh v (by omega) le_rfl, show r + v = (span μ.E : ℤ) by omega,
      Xw_span (P := μ.E) (by omega)]
  have hYv : Yw μ.E v = 1 → v = s := by
    intro h
    by_contra hne
    have := hYhigh v (by omega) le_rfl
    rw [ite_eq_right fun h' => (h'.elim hne (by omega)).elim, h,
      show r + v = (span μ.E : ℤ) by omega, Yw_span (P := μ.E) (by omega)] at this
    omega
  -- the beta lists of `μ.E`
  have hxi : ∀ y, (∃ i, (cellProfile μ.E).2.xi i = y) ↔ 1 ≤ y ∧ y ≤ r + v ∧ Xw μ.E y = 1 := by
    intro y
    rw [← hspan, ← mem_betaX_iff_Xw hJ]
    simp [betaX]
  have hze : ∀ y, (∃ j, (cellProfile μ.E).2.zeta j = y) ↔ 0 ≤ y ∧ y < r + v ∧ Yw μ.E y = 1 := by
    intro y
    rw [← hspan, ← mem_betaY_iff_Yw hJ]
    simp [betaY]
  have hxi0 : (cellProfile μ.E).2.xi 0 = r + v := by rw [← span_eq_xi_zero hJ, hspan]
  unfold mixedGt
  generalize cellProfile μ.E = σ at hxi hze hxi0 ⊢
  obtain ⟨N, P⟩ := σ
  dsimp only at hxi hze hxi0 ⊢
  -- the proper rows and columns as sets
  set PR : Finset ℤ := (Finset.Ico 1 (r + v)).filter fun y => Xw μ.E y = 1 with hPRdef
  set PC : Finset ℤ := (Finset.Ioo 0 (r + v)).filter fun y => Yw μ.E y = 1 with hPCdef
  have hPR : ∀ y, y ∈ PR ↔ ∃ i, properRows P i = y := by
    intro y
    simp only [hPRdef, Finset.mem_filter, Finset.mem_Ico, properRows]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨i, hi⟩ := (hxi y).mpr ⟨h1, h2.le, h3⟩
      have hi0 : i ≠ 0 := by rintro rfl; omega
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      exact ⟨j, hi⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hxi _).mp ⟨_, rfl⟩
      have := P.xi_strictAnti (Fin.succ_pos i)
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hPC : ∀ y, y ∈ PC ↔ ∃ j, properCols P j = y := by
    intro y
    simp only [hPCdef, Finset.mem_filter, Finset.mem_Ioo, properCols]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨j, hj⟩ := (hze y).mpr ⟨h1.le, h2, h3⟩
      have hjl : j ≠ Fin.last N := by rintro rfl; rw [P.zeta_last] at hj; omega
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
      exact ⟨k, hj⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hze _).mp ⟨_, rfl⟩
      exact ⟨⟨properCols_pos P j, h2⟩, h3⟩
  have hRa := properRows_strictAnti P
  have hCa := properCols_strictAnti P
  have hPRc : PR.card = N := by
    have : PR = Finset.univ.image (properRows P) := by
      ext y; rw [hPR]; simp
    rw [this, Finset.card_image_of_injective _ hRa.injective, Finset.card_univ, Fintype.card_fin]
  have hPCc : PC.card = N := by
    have : PC = Finset.univ.image (properCols P) := by
      ext y; rw [hPC]; simp
    rw [this, Finset.card_image_of_injective _ hCa.injective, Finset.card_univ, Fintype.card_fin]
  set XW := markRows μ with hXWdef
  set LY : Finset ℤ := (Finset.Icc 0 v).filter fun y => Yw μ.E y = 1 with hLYdef
  have hmXW : ∀ y, y ∈ XW ↔ (0 ≤ y ∧ y ≤ v) ∧ Xw μ.E y = 1 := fun y => by
    simp only [hXWdef, markRows, Finset.mem_filter, Finset.mem_Icc]; rfl
  have hmLY : ∀ y, y ∈ LY ↔ (0 ≤ y ∧ y ≤ v) ∧ Yw μ.E y = 1 := fun y => by
    simp only [hLYdef, Finset.mem_filter, Finset.mem_Icc]
  have hPRlow : PR.filter (· ≤ v) = XW := by
    ext y
    simp only [Finset.mem_filter, hPRdef, Finset.mem_Ico, hmXW]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨⟨by omega, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases h1.lt_or_eq with h1 | rfl
      · exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h2⟩
      · rw [Xw_zero] at h3; omega
  have hPClow : PC.filter (· ≤ v) = LY.erase 0 := by
    ext y
    simp only [Finset.mem_filter, hPCdef, Finset.mem_Ioo, Finset.mem_erase, hmLY]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨by omega, ⟨by omega, h4⟩, h3⟩
    · rintro ⟨h0, ⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h2⟩
  set c := (PR.filter (v < ·)).card with hcdef
  have hsplit : ∀ (S : Finset ℤ), (S.filter (v < ·)).card + (S.filter (· ≤ v)).card = S.card :=
    fun S => by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun y => v < y)
      rwa [Finset.filter_congr fun y _ => (not_lt : ¬ v < y ↔ y ≤ v)] at h
  have hN : N = c + XW.card := by
    have := hsplit PR; rw [hPRlow, hPRc] at this; omega
  have h0LY : 0 ∈ LY := (hmLY 0).mpr ⟨⟨le_rfl, by omega⟩, Yw_zero _⟩
  have hLYc : (LY.card : ℤ) = XW.card + 1 := hlow
  have hcPC : (PC.filter (v < ·)).card = c := by
    have := hsplit PC
    rw [hPClow, hPCc, Finset.card_erase_of_mem h0LY] at this
    omega
  have hvXW : v ∈ XW := (hmXW v).mpr ⟨⟨by omega, le_rfl⟩, hXv⟩
  obtain ⟨m, hm⟩ : ∃ m, XW.card = m + 1 :=
    ⟨XW.card - 1, by have := Finset.card_pos.mpr ⟨v, hvXW⟩; omega⟩
  rw [hm] at hN
  subst hN
  -- the ranks
  have rowLe : ∀ i, properRows P i ≤ v ↔ c ≤ i.val := fun i => le_iff_rank hRa hPR i v
  have colLe : ∀ j, properCols P j ≤ v ↔ c ≤ j.val := fun j => by
    rw [le_iff_rank hCa hPC j v, hcPC]
  have hnat : ∀ i : Fin (c + (m + 1)), c ≤ i.val → ∃ j : Fin (m + 1), Fin.natAdd c j = i :=
    fun i hi => ⟨⟨i.val - c, by omega⟩, Fin.ext (by simp; omega)⟩
  have hlowR : ∀ y, y ∈ XW ↔ ∃ j, lowRows P j = y := by
    intro y
    rw [← hPRlow, Finset.mem_filter, hPR]
    constructor
    · rintro ⟨⟨i, rfl⟩, hle⟩
      obtain ⟨j, rfl⟩ := hnat i ((rowLe i).mp hle)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨_, rfl⟩, (rowLe _).mpr (by simp)⟩
  have hlowC : ∀ y, y ∈ LY.erase 0 ↔ ∃ j, lowCols P j = y := by
    intro y
    rw [← hPClow, Finset.mem_filter, hPC]
    constructor
    · rintro ⟨⟨i, rfl⟩, hle⟩
      obtain ⟨j, rfl⟩ := hnat i ((colLe i).mp hle)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨_, rfl⟩, (colLe _).mpr (by simp)⟩
  have hlRa := lowRows_strictAnti P
  have hlCa := lowCols_strictAnti P
  have hlow0 : lowRows P 0 = v := by
    refine eq_of_rank hRa hPR (Fin.natAdd c 0) ?_ (by simp [hcdef])
    rw [← hPRlow] at hvXW
    exact (Finset.mem_filter.mp hvXW).1
  have hcut : ∀ (i : Fin (m + 1)) (j : Fin c),
      properRows P (Fin.natAdd c i) < properCols P (Fin.castAdd (m + 1) j) := by
    intro i j
    have h1 := (rowLe (Fin.natAdd c i)).mpr (by simp)
    have h2 : ¬ properCols P (Fin.castAdd (m + 1) j) ≤ v := by
      rw [colLe]; simp
    omega
  have hDW := lowBlock_skew P
  rw [hlow0] at hDW
  obtain ⟨hDWs, hDWc, hDWd⟩ := hDW
  have hDW0 : (jtF (lowRows P) (lowCols P)).det ≠ 0 :=
    det_jtF_ne_zero hlRa hlCa fun _ => properCols_le_rows P _
  -- the replaced mark `Ŷ` as a list `κ`, with the normalization `g_t`
  obtain ⟨κ, hκa, hκr, χ, hχ, hgt⟩ : ∃ κ : Fin (m + 1) → ℤ, StrictAnti κ ∧
      (∀ y, y ∈ LY.erase t ↔ ∃ j, κ j = y) ∧ ∃ χ : ℚ, (χ = 1 ∨ χ = -1) ∧
      (if h : ∃ j, properCols P j = t then cofaceG P h.choose else 1) =
        χ * (jtF (lowRows P) κ).det / (jtF (lowRows P) (lowCols P)).det := by
    rcases ht0.lt_or_eq with htp | ht
    · -- `t > 0`: `t` is a low column
      have htPC : t ∈ PC := by
        simp only [hPCdef, Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨htp, by omega⟩, hYt⟩
      obtain ⟨i₀, hi₀⟩ := (hPC t).mp htPC
      obtain ⟨k, rfl⟩ := hnat i₀ ((colLe i₀).mp (by omega))
      have hex : ∃ j, properCols P j = t := ⟨_, hi₀⟩
      have hch : hex.choose = Fin.natAdd c k := hCa.injective (hex.choose_spec.trans hi₀.symm)
      refine ⟨dropAppendZero (lowCols P) k,
        dropAppendZero_strictAnti hlCa (fun _ => properCols_pos P _) k, fun y => ?_,
        -(-1) ^ (m - k.val), ?_, ?_⟩
      · rw [dropAppendZero_range]
        constructor
        · intro hy
          rw [Finset.mem_erase] at hy
          by_cases hy0 : y = 0
          · exact Or.inl hy0
          · obtain ⟨x, rfl⟩ := (hlowC y).mp (Finset.mem_erase.mpr ⟨hy0, hy.2⟩)
            exact Or.inr ⟨x, fun hx => hy.1 (by rw [hx]; exact hi₀), rfl⟩
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact Finset.mem_erase.mpr ⟨by omega, h0LY⟩
          · have hmem := (hlowC _).mpr ⟨x, rfl⟩
            refine Finset.mem_erase.mpr ⟨fun h => hx (hlCa.injective (h.trans hi₀.symm)),
              (Finset.mem_erase.mp hmem).2⟩
      · rcases neg_one_pow_eq_or ℚ (m - k.val) with h | h <;> rw [h] <;> simp
      · rw [dite_eq_left hex, hch, cofaceG_low P hcut k]
        push_cast
        ring
    · -- `t = 0`: no proper column, and `Ŷ` is the low column list
      subst ht
      refine ⟨lowCols P, hlCa, hlowC, 1, Or.inl rfl, ?_⟩
      rw [dite_eq_right (by rintro ⟨j, hj⟩; have := properCols_pos P j; omega)]
      push_cast
      rw [one_mul, div_self hDW0]
  -- `Â ≠ 0`
  have hA0 : (jtF (lowRows P) κ).det ≠ 0 := by
    intro h0
    by_cases hex : ∃ j, properCols P j = t
    · have := cofaceG_ne_zero P hex.choose
      rw [dite_eq_left hex] at hgt
      rw [hgt, h0, mul_zero, zero_div] at this
      exact this rfl
    · rw [dite_eq_right hex, h0, mul_zero, zero_div] at hgt
      exact one_ne_zero hgt
  -- the decreasing lists of `mixedEta` are `lowRows` and `κ`
  have hmc : markCols μ t = LY.erase t := rfl
  have hmcc : (markCols μ t).card = m + 1 := by rw [markCols_card hl hc hph, ← hXWdef, hm]
  have hdr : decList (markRows μ) (m + 1) = lowRows P :=
    strictAnti_eq_of_range (decList_strictAnti _ hm) hlRa
      (fun y => ⟨fun hy => exists_decList _ hm hy, fun ⟨i, hi⟩ => hi ▸ decList_mem _ hm i⟩)
      hlowR
  have hdc : decList (markCols μ t) (m + 1) = κ :=
    strictAnti_eq_of_range (decList_strictAnti _ hmcc) hκa
      (fun y => ⟨fun hy => exists_decList _ hmcc hy, fun ⟨i, hi⟩ => hi ▸ decList_mem _ hmcc i⟩)
      (by rw [hmc]; exact hκr)
  -- the index of `s` in `Ŷ`
  have hsY : s ∈ LY.erase t := Finset.mem_erase.mpr ⟨by omega, (hmLY s).mpr ⟨⟨by omega, hsv⟩, hYs⟩⟩
  obtain ⟨p, hp⟩ := (hκr s).mp hsY
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => by
    have := (hκr _).mpr ⟨j, rfl⟩
    exact ((hmLY _).mp (Finset.mem_erase.mp this).2).1.1
  -- `κ ∘ p.succAbove` lists `Ŷ \ {s}`
  set HC := (LY.erase t).erase s with hHCdef
  have hκ' : ∀ y, y ∈ HC ↔ ∃ j, κ (p.succAbove j) = y := by
    intro y
    rw [succAbove_range, Finset.mem_erase, hκr]
    constructor
    · rintro ⟨hys, x, rfl⟩
      exact ⟨x, fun h => hys (by rw [h, hp]), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => hx (hκa.injective (h.trans hp.symm)), x, rfl⟩
  have hκ'a : StrictAnti fun j => κ (p.succAbove j) :=
    hκa.comp_strictMono (Fin.strictMono_succAbove p)
  have hHC : ∀ u ∈ HC, (0 ≤ u ∧ u < v) ∧ u ≠ s ∧ u ≠ t ∧ Yw μ.E u = 1 := by
    intro u hu
    simp only [hHCdef, Finset.mem_erase, hmLY] at hu
    obtain ⟨hus, hut, ⟨h0, h1⟩, h2⟩ := hu
    refine ⟨⟨h0, ?_⟩, hus, hut, h2⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (hYv (h1 ▸ h2)) (by rw [← h1]; exact hus)
  -- the high block
  have hR : ∀ i : Fin m, properRows P ⟨i.val, by omega⟩ = r + lowRows P i.succ := by
    intro i
    set x := lowRows P i.succ with hx
    have hxW : x ∈ XW := (hlowR x).mpr ⟨_, rfl⟩
    obtain ⟨⟨hx0, -⟩, hxX⟩ := (hmXW x).mp hxW
    have hxv : x < v := by rw [← hlow0]; exact hlRa (Fin.succ_pos i)
    have hset : PR.filter (r + x < ·) = (XW.filter fun z => x < z ∧ z < v).image (r + ·) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, hPRdef, Finset.mem_Ico, hmXW]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        refine ⟨z - r, ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega, by omega⟩, by ring⟩
        rw [← hXhigh (z - r) (by omega) (by omega), show r + (z - r) = z by ring]
        exact h3
      · rintro ⟨w, ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, by rw [hXhigh w h1 h2]; exact h3⟩, by omega⟩
    have hcnt : (XW.filter (x < ·)).card = i.val + 1 := by
      have := rank_filter hlRa hlowR i.succ
      simpa using this
    have hcnt' : (XW.filter fun z => x < z ∧ z < v).card = i.val := by
      have e : XW.filter (fun z => x < z ∧ z < v) = (XW.filter (x < ·)).erase v := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase, hmXW]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2⟩
        · rintro ⟨h0, h1, h2⟩; exact ⟨h1, h2, lt_of_le_of_ne h1.1.2 h0⟩
      rw [e, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hvXW, hxv⟩), hcnt]
      rfl
    refine eq_of_rank hRa hPR _ ?_ ?_
    · simp only [hPRdef, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, by rw [hXhigh x hx0 hxv.le]; exact hxX⟩
    · rw [hset, Finset.card_image_of_injective _ (add_right_injective r), hcnt']
  have hC : ∀ j : Fin m, properCols P ⟨j.val, by omega⟩ = r + κ (p.succAbove j) := by
    intro j
    set w := κ (p.succAbove j) with hw
    obtain ⟨⟨hw0, hwv⟩, hws, hwt, hwY⟩ := hHC w ((hκ' w).mpr ⟨j, rfl⟩)
    have hYr : ∀ u, 0 ≤ u → u ≤ v → u ≠ s → u ≠ t → Yw μ.E (r + u) = Yw μ.E u :=
        fun u h0 h1 h2 h3 =>
      by rw [hYhigh u h0 h1, ite_eq_right fun h => (h.elim h2 h3).elim]
    have hset : PC.filter (r + w < ·) = (HC.filter (w < ·)).image (r + ·) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, hPCdef, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        have hYz : Yw μ.E (r + (z - r)) = 1 := by rw [show r + (z - r) = z by ring]; exact h3
        rw [hYhigh (z - r) (by omega) (by omega)] at hYz
        have hns : ¬ (z - r = s ∨ z - r = t) := fun h => by rw [ite_eq_left h] at hYz; omega
        rw [ite_eq_right hns] at hYz
        refine ⟨z - r, ⟨?_, by omega⟩, by ring⟩
        simp only [hHCdef, Finset.mem_erase, hmLY]
        exact ⟨fun h => hns (Or.inl h), fun h => hns (Or.inr h), ⟨by omega, by omega⟩, hYz⟩
      · rintro ⟨u, ⟨hu, hwu⟩, rfl⟩
        obtain ⟨⟨hu0, huv⟩, hus, hut, huY⟩ := hHC u hu
        exact ⟨⟨⟨by omega, by omega⟩, by rw [hYr u hu0 huv.le hus hut]; exact huY⟩, by omega⟩
    refine eq_of_rank hCa hPC _ ?_ ?_
    · simp only [hPCdef, Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨by omega, by omega⟩, by rw [hYr w hw0 hwv.le hws hwt]; exact hwY⟩
    · rw [hset, Finset.card_image_of_injective _ (add_right_injective r),
        rank_filter hκ'a hκ' j]
  obtain ⟨hNWs, hNWc, hNWd⟩ := minor_skew P κ p hκ0 hR hC
  rw [hlow0] at hNWc
  -- the inverse entry
  have heta : mixedEta μ s t = (-1) ^ p.val *
      (jtF (fun i : Fin m => lowRows P i.succ) (fun j => κ (p.succAbove j))).det /
        (jtF (lowRows P) κ).det := by
    unfold mixedEta keyedInv
    rw [hm, hdr, hdc]
    have hy : ∃ j, κ j = s := ⟨p, hp⟩
    have hx : ∃ i, lowRows P i = μ.width := ⟨0, hlow0⟩
    rw [dite_eq_left hy, dite_eq_left hx]
    have e1 : hy.choose = p := hκa.injective (hy.choose_spec.trans hp.symm)
    have e2 : hx.choose = 0 := hlRa.injective (hx.choose_spec.trans hlow0.symm)
    rw [e1, e2, jtF_inv_entry_top _ _ p hA0]
  have hψ : ((-1 : ℚ) ^ p.val = 1 ∨ (-1 : ℚ) ^ p.val = -1) := neg_one_pow_eq_or ℚ p.val
  refine ⟨χ, (-1) ^ p.val, (jtF (lowRows P) κ).det,
    betaCellsG (fun i : Fin m => lowRows P i.succ + 1) (fun j : Fin m => κ (p.succAbove j) + 1),
    betaCellsG (lowRows P) (lowCols P), hχ, hψ, hA0, hNWs, hDWs, hNWc, hDWc, ?_, ?_⟩
  · rw [hgt, hDWd]
  · rw [heta, hNWd]
    push_cast
    ring

/-- **`η g_t = ξ N_W / D_W`**, the input of `mixed_cf0_clearing`: `ξ = ±1`, `N_W` and `D_W`
skew with every component of span below `v`, and `g_t ≠ 0`. -/
theorem mixed_eta_gt :
    ∃ (ξ : ℚ) (NW DW : Diagram), (ξ = 1 ∨ ξ = -1) ∧ IsSkew NW ∧ IsSkew DW ∧
      (∀ C ∈ edgeComponents NW, (span C : ℤ) < μ.width) ∧
      (∀ C ∈ edgeComponents DW, (span C : ℤ) < μ.width) ∧ mixedGt μ.E t ≠ 0 ∧
      mixedEta μ s t * mixedGt μ.E t =
        ξ * algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur DW) := by
  obtain ⟨χ, ψ, A, NW, DW, hχ, hψ, hA, hNWs, hDWs, hNWc, hDWc, hg, he⟩ :=
    mixed_normalization hl hc hph
  have hD : algebraMap Lambda (FractionRing Lambda) (cellSchur DW) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr
      (Plan.MarkFacts.cellSchur_ne_zero hDWs)
  have hχ0 : (χ : FractionRing Lambda) ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
  refine ⟨ψ * χ, NW, DW, ?_, hNWs, hDWs, hNWc, hDWc, ?_, ?_⟩
  · rcases hχ with rfl | rfl <;> rcases hψ with rfl | rfl <;> norm_num
  · rw [hg]; exact div_ne_zero (mul_ne_zero hχ0 hA) hD
  · rw [hg, he]
    push_cast
    field_simp

end Actual

end SkewRibbonRecognition
