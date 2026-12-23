-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ExitOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ExitOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ExitOne.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.WindowMatch
import SkewRibbonPeriod.Empty.SrcAnnihilator
import SkewRibbonPeriod.Empty.RowPower
import SkewRibbonPeriod.Empty.WittAnnihilator
import SkewRibbonPeriod.Empty.KappaLead
import SkewRibbonPeriod.Empty.SeamArithmetic
import SkewRibbonPeriod.Contacts.Leading.HeightsBridge

/-!
# The case `μ = 1` of the empty exit: from the two row powers to equal windows

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`, case `μ = 1`), through the literal equality of the first and last
windows.

For the profile `P` of the original parent (top row beta `N`), the two row-power identities
`𝓛_p s = 𝓛_q s = 0` give `𝓛_{ip+jq} f = 0` for the normalized function `f = h_N - w A⁻¹ b`
(`empty_exit_witt`).  At `s = ip + jq` and `m = N - s`, if the first window (rows below `m` with `m`
on top, columns at most `m`) and the last window (rows at least `s`, columns above `s` with `0`
at the bottom, shifted down by `s`) are restorations `Z_E`, `Z_F` of one core under the standing
data of the contact theorem at `r = m`, `t = 0`, then `Z_E = Z_F` (`empty_exit_windows`).
`empty_exit_windows_of_rows` reads both identities off the presentations
`F = Row_B ∘_∅ E` and `F' = Row_A ∘_∅ U` of the same function.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset SkewGluing Contacts Response

variable {n : ℕ} (P : Profile n)

/-- The proper minor of a connected profile is nonzero. -/
theorem kappa_ne_zero_profile :
    (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ≠ 0 :=
  (leadC_betaDet P.minor_strictAnti.1 P.minor_strictAnti.2
    (fun i => P.zeta_le_xi_succ i)).coeff_ne_zero one_ne_zero

/-- The height data of a profile. -/
theorem heights_profile :
    Heights (univ.image P.xi) (univ.image P.zeta) (P.xi 0) := by
  let D : SkewJacobiNegative.BetaDiagram (n + 1) :=
    ⟨P.xi, P.zeta, P.xi_strictAnti, P.zeta_strictAnti, fun i => by
      have := P.xi_sub_zeta i; have := P.r_pos i; omega⟩
  have hD : D.Connected := by
    refine ⟨by omega, fun i hi => ?_⟩
    have := P.zeta_le_xi_succ ⟨i.val, by omega⟩
    exact this
  exact heights_of_connected D hD P.zeta_last

/-- **The annihilator of the normalized function** (`prop:empty-exit`, `μ = 1`). -/
theorem empty_exit_witt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ q)
    (hP : clockDer p ((P.xi 0 - p : ℤ) : ℚ) P.schur = 0)
    (hQ : clockDer q ((P.xi 0 - q : ℤ) : ℚ) P.schur = 0) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    wittK (P.xi 0) (i * p + j * q)
      (srcF (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)) = 0 := by
  rw [clockDer_eq_wittDer _ hp] at hP
  rw [clockDer_eq_wittDer _ hq] at hQ
  have hs : 1 ≤ i * p + j * q := by nlinarith
  have hW := wittDer_comb_eq_zero (P.xi 0) hp hq hpq hP hQ (i + j) i j rfl hi hj
  rw [← clockDer_eq_wittDer _ hs] at hW
  exact wittK_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last
    (fun k => by have := P.xi_sub_zeta k; have := P.r_pos k; omega) hs (P.xi_pos 0) hW
    (kappa_ne_zero_profile P)

theorem srcF_cast {k k' : ℕ} (h : k = k') (I C : Fin k' → ℤ) (N : ℤ) :
    srcF (I ∘ Fin.cast h) (C ∘ Fin.cast h) N = srcF I C N := by
  subst h; rfl

theorem desc_eq_comp_cast (S : Finset ℤ) {k : ℕ} (h : S.card = k) :
    desc S rfl = desc S h ∘ Fin.cast h := by
  refine (desc_unique rfl ?_ fun i => desc_mem h _).symm
  exact (desc_strictAnti h).comp_strictMono (fun a b hab => by simpa using hab)

/-- The sorted lists of the parent with its top row and bottom column deleted are the profile's
minor lists. -/
theorem srcF_desc_eq (hc : ((univ.image P.zeta).erase 0).card =
      ((univ.image P.xi).erase (P.xi 0)).card) :
    srcF (desc ((univ.image P.xi).erase (P.xi 0)) rfl) (desc ((univ.image P.zeta).erase 0) hc)
      (P.xi 0) = srcF (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0) := by
  have hR : ((univ.image P.xi).erase (P.xi 0)).card = n := by
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)),
      card_image_of_injective _ P.xi_strictAnti.injective]
    simp
  have hC : ((univ.image P.zeta).erase 0).card = n := hc.trans hR
  have e1 : desc ((univ.image P.xi).erase (P.xi 0)) hR = P.xi ∘ Fin.succ := by
    refine (desc_unique hR P.minor_strictAnti.1 fun i => ?_).symm
    refine mem_erase.mpr ⟨(P.xi_strictAnti (Fin.succ_pos i)).ne, mem_image_of_mem _ (mem_univ _)⟩
  have e2 : desc ((univ.image P.zeta).erase 0) hC = P.zeta ∘ Fin.castSucc := by
    refine (desc_unique hC P.minor_strictAnti.2 fun i => ?_).symm
    refine mem_erase.mpr ⟨?_, mem_image_of_mem _ (mem_univ _)⟩
    have := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    rw [P.zeta_last] at this
    exact this.ne'
  have e3 : desc ((univ.image P.zeta).erase 0) hc = desc ((univ.image P.zeta).erase 0) hC ∘
      Fin.cast hR := by
    refine (desc_unique hc ?_ fun i => desc_mem hC _).symm
    exact (desc_strictAnti hC).comp_strictMono (fun a b hab => by simpa using hab)
  rw [desc_eq_comp_cast _ hR, e3, srcF_cast, e1, e2]

/-- **Equal windows** (`prop:empty-exit`, `μ = 1`, through the contact theorem). -/
theorem empty_exit_windows {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ q)
    (hP : clockDer p ((P.xi 0 - p : ℤ) : ℚ) P.schur = 0)
    (hQ : clockDer q ((P.xi 0 - q : ℤ) : ℚ) P.schur = 0) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hsN : ((i * p + j * q : ℕ) : ℤ) < P.xi 0) {X Y ZE ZF : Finset ℤ}
    (S : StandingF X Y ZE ZF (P.xi 0 - (i * p + j * q : ℕ)) (P.xi 0 - (i * p + j * q : ℕ)) 0)
    (hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, 0 < z ∧ z < P.xi 0 - (i * p + j * q : ℕ))
    (hEr : X ∪ ZE = rowsE (univ.image P.xi) (P.xi 0 - (i * p + j * q : ℕ)))
    (hEc : Y ∪ ZE = colsE (univ.image P.zeta) (P.xi 0 - (i * p + j * q : ℕ)))
    (hFr : X ∪ ZF = rowsF (univ.image P.xi) (i * p + j * q : ℕ))
    (hFc : Y ∪ ZF = colsF (univ.image P.zeta) (i * p + j * q : ℕ)) :
    ZE = ZF := by
  have hN : P.xi 0 ∈ univ.image P.xi := mem_image_of_mem _ (mem_univ _)
  have h0 : (0 : ℤ) ∈ univ.image P.zeta := by
    rw [← P.zeta_last]; exact mem_image_of_mem _ (mem_univ _)
  have hc : ((univ.image P.zeta).erase 0).card = ((univ.image P.xi).erase (P.xi 0)).card := by
    rw [card_erase_of_mem h0, card_erase_of_mem hN, card_image_of_injective _
      P.zeta_strictAnti.injective, card_image_of_injective _ P.xi_strictAnti.injective]
  have hs : 1 ≤ i * p + j * q := by nlinarith
  have hW := empty_exit_witt P hp hq hpq hP hQ hi hj
  rw [← srcF_desc_eq P hc] at hW
  exact window_match (heights_profile P) hN h0 hs hsN hc S hint hEr hEc hFr hFc hW

/-- The row-power identity read on the profile of a presentation `Row_B ∘_∅ E` (up to
translation) of a connected diagram with the function of `P`. -/
theorem clock_profile_of_row {E : Diagram} (hE : IsConnectedSkew E) {B : ℕ} (hB : 1 ≤ B)
    (hs : cellSchur ((emptyMarkH E).compose (rowCells 0 (B : ℤ))) = P.schur)
    (hN : P.xi 0 = ((B * span E : ℕ) : ℤ)) :
    clockDer (span E) ((P.xi 0 - span E : ℤ) : ℚ) P.schur = 0 := by
  rw [← hs, hN]
  exact row_power_clock hE hB

/-- **Equal windows from the two row presentations.**  If `Row_B ∘_∅ E` and `Row_A ∘_∅ U` (spans
`p = A g` and `q = B g` of the inners, `gcd (A, B) = 1`, `A > B ≥ 2`) both have the function of the
profile `P` with `N = A B g`, then at `s = N - (B - 1) g` the window hypotheses force `Z_E = Z_F`. -/
theorem empty_exit_windows_of_rows {E U : Diagram} (hE : IsConnectedSkew E)
    (hU : IsConnectedSkew U)
    {A B g : ℕ} (hAB : Nat.Coprime A B) (hBA : B < A) (hB : 2 ≤ B) (hg : 1 ≤ g)
    (hpE : span E = A * g) (hqU : span U = B * g)
    (hF : cellSchur ((emptyMarkH E).compose (rowCells 0 (B : ℤ))) = P.schur)
    (hH : cellSchur ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) = P.schur)
    (hN : P.xi 0 = ((A * B * g : ℕ) : ℤ)) {X Y ZE ZF : Finset ℤ}
    (S : StandingF X Y ZE ZF (((B - 1) * g : ℕ) : ℤ) (((B - 1) * g : ℕ) : ℤ) 0)
    (hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, 0 < z ∧ z < (((B - 1) * g : ℕ) : ℤ))
    (hEr : X ∪ ZE = rowsE (univ.image P.xi) (((B - 1) * g : ℕ) : ℤ))
    (hEc : Y ∪ ZE = colsE (univ.image P.zeta) (((B - 1) * g : ℕ) : ℤ))
    (hFr : X ∪ ZF = rowsF (univ.image P.xi) ((A * B * g - (B - 1) * g : ℕ) : ℤ))
    (hFc : Y ∪ ZF = colsF (univ.image P.zeta) ((A * B * g - (B - 1) * g : ℕ) : ℤ)) :
    ZE = ZF := by
  obtain ⟨i, j, hi1, hiB, hj1, hjA, hij⟩ := exists_cofactor hAB hB hBA
  have hcP := clock_profile_of_row P hE (by omega) hF
    (by rw [hN, hpE]; push_cast; ring)
  have hcQ := clock_profile_of_row P hU (by omega) hH
    (by rw [hN, hqU]; push_cast; ring)
  rw [hpE] at hcP
  rw [hqU] at hcQ
  have hidx : i * (A * g) + j * (B * g) = A * B * g - (B - 1) * g := by
    have := index_eq (g := g) hij
    omega
  have hle : (B - 1) * g ≤ A * B * g := by
    have : B - 1 ≤ A * B := by nlinarith
    exact Nat.mul_le_mul_right g this
  have hpq : A * g ≠ B * g := by
    intro h; have := Nat.eq_of_mul_eq_mul_right (by omega) h; omega
  have hm : P.xi 0 - ((i * (A * g) + j * (B * g) : ℕ) : ℤ) = (((B - 1) * g : ℕ) : ℤ) := by
    rw [hidx, hN]; push_cast [hle]; ring
  refine empty_exit_windows P (by nlinarith) (by nlinarith) hpq hcP hcQ hi1 hj1 ?_
    (hm ▸ S) (hm ▸ hint) (hm ▸ hEr) (hm ▸ hEc) (hidx ▸ hFr) (hidx ▸ hFc)
  rw [hidx, hN]
  have : 0 < (B - 1) * g := Nat.mul_pos (by omega) hg
  push_cast [hle]
  omega

end SkewRibbonPeriod
