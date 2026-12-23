/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# Contacts of the literal caps of a two-tail source

The weight of a cap that omits one row is the area minus that row.  With one tail the turned
source cap omits the terminal row; with two tails it omits an arbitrary seat, \(w-t\).  The
paired weight equality then reads \(a+b=s+b_0\) for the two mate omissions.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

section Weight

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)

-- TODO-COPIED from `OrdinaryOneTailCalibration` (private there): `zero_mem_cols`,
-- `OmitsRow.weight`.
private theorem OneTailClosedFlags.zero_mem_cols' {D : Diagram} (A : OneTailClosedFlags D w) :
    (0 : Seat) ∈ A.cols := by
  have hz : (0 : ℤ) ∈ betaY D := by
    change (0 : ℤ) ∈ Finset.univ.image (cellProfile D).2.zeta
    exact Finset.mem_image.mpr ⟨Fin.last (cellProfile D).1, Finset.mem_univ _,
      (cellProfile D).2.zeta_last⟩
  rw [← A.col_labels] at hz
  obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hz
  have hi₀ : i = 0 := Fin.ext (Int.ofNat_inj.mp e)
  exact hi₀ ▸ hi

private theorem OneTailClosedFlags.OmitsRow.weight' {D : Diagram} {A : OneTailClosedFlags D w}
    {C : OrdinaryGapBoard (rawBeforePole w)} {s : Seat} (h : A.OmitsRow C s)
    (hD : IsConnectedSkew D) : oneTailFlagWeight C.rows C.cols = (D.card : ℤ) - s.val := by
  have hr := Finset.sum_erase_add A.rows (fun i : Seat => (i.val : ℤ)) h.1
  have hc := Finset.sum_erase_add A.cols (fun i : Seat => (i.val : ℤ)) A.zero_mem_cols'
  have hA := A.weight_eq_area hD
  rw [h.2.1, h.2.2]
  unfold oneTailFlagWeight at *
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at hc
  omega

-- TODO-COPIED: `ordinary_one_tail_contacts_of_literal_caps`, with the source turned omission
-- an arbitrary seat `b₀`.
/-- The actual contact separation at a two-tail source. -/
theorem two_tail_contacts_of_literal_caps {W U : Diagram}
    (hW : IsConnectedSkew W) (hU : IsConnectedSkew U) (hwhole : cellSchur W = cellSchur U)
    (FW : OneTailClosedFlags W w) (FW' : OneTailClosedFlags (rotate W) w)
    (HW : OneTailClosedFlags U w) (HW' : OneTailClosedFlags (rotate U) w)
    (F₁ F₂ H₁ H₂ : OrdinaryGapBoard (rawBeforePole w)) (s a b b₀ : Seat)
    (hf₁ : FW.OmitsRow F₁ s) (hf₂ : FW'.OmitsRow F₂ b₀)
    (hh₁ : HW.OmitsRow H₁ a) (hh₂ : HW'.OmitsRow H₂ b)
    (hPair : liveCapNormalized H₁.inverse hh₁.no_zero + liveCapNormalized H₂.inverse hh₂.no_zero =
      liveCapNormalized F₁.inverse hf₁.no_zero + liveCapNormalized F₂.inverse hf₂.no_zero) :
    (a.val : ℤ) + b.val = s.val + b₀.val ∧ 0 ≤ (w : ℤ) - b.val ∧ (a.val : ℤ) ≤ w := by
  have hweight := ordinary_one_tail_paired_cap_weights F₁ F₂ H₁ H₂
    hf₁.no_zero hf₂.no_zero hh₁.no_zero hh₂.no_zero hPair
  rw [hf₁.weight' hW, hf₂.weight' (isConnectedSkew_rotate hW), hh₁.weight' hU,
    hh₂.weight' (isConnectedSkew_rotate hU), SkewGluing.Chart.card_rotate U,
    SkewGluing.Chart.card_rotate W] at hweight
  have he := SkewAreaInduction.card_eq_of_cellSchur_eq hW hU hwhole
  have ha := a.isLt
  have hb := b.isLt
  omega

end Weight

end SkewRestorationBash
