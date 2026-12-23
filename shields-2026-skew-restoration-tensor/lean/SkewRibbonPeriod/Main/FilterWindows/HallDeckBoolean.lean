-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HallDeckBoolean.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HallDeckBoolean.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HallDeckBoolean.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitMain
import SkewRibbonPeriod.Main.FilterWindows.TypeCompatReduction
import SkewRibbonPeriod.Main.FilterMixed.MixedEHallTop

/-!
# A Hall zero and an ordinary zero do not coexist on one deck

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, last sentence) and section "Type and clock compatibility"
(`prop:clocks`, first paragraph of the proof).

For an actual template of `S ∈ {F, AT F}`, the limits of the two ends of `lem:boolean` hold for the
same projections at every horizon whose lists are those of `q` (`lem:sum-horizon`).  The ordinary
zero at `q` gives `λ (1 - e_R - e_L) = a + σ - τ` (`horizon_top_identity`), and the Hall zero at the
sum horizon gives `X^u + Y^u = 1` (`horizon_top_identity_hall`), so `e_R + e_L = 1`: the two
contradict `a + σ - τ > 0` (`hall_ord_deck_ctx`).  The template of the larger chart may be ordinary
or mixed; only its cap and reference lists enter.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Ctx

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

set_option maxHeartbeats 800000 in
/-- **A Hall zero at the sum horizon and an ordinary zero at `q` cannot coexist on the actual
deck** (`lem:boolean`, last sentence): for an actual template `T` of `S ∈ {F, AT F}`, the ordinary
zero `𝔇_q(λ) s_S = 0` gives `λ (1 - e_R - e_L) = a + σ - τ > 0`, and the Hall zero
`δ_{p+q} s_S = 0`, whose return data are those of `q` (`lem:sum-horizon`), gives `e_R + e_L = 1`. -/
theorem hall_ord_deck_ctx (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) (T : CapTemplate) (d : ActualBase S r A g σ τ T) (lam : ℚ)
    (hW : clockDer (B * g) lam (cellProfile S).2.schur = 0)
    (hH : Response.hallDer ((A + B) * g) (cellProfile S).2.schur = 0) : False := by
  classical
  obtain ⟨hSc, hPS, hspS⟩ := source_data x S hS
  have hAL := hAL_source x
  have hB1 : 1 ≤ B := by have := x.hB2; omega
  have hcr : T.c = r := d.hc
  obtain ⟨hIZ, hCZ⟩ := upper_disjoint x S hS T d
  obtain ⟨hIZ', hCZ'⟩ := lower_disjoint x S hS T d
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 d.hc d.e1 d.e2
    d.e3 d.e4
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  have hTl := template_lists hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 (horizon_lists_pair x S hS) d
    hIZ hCZ hIZ' hCZ' B (Or.inl rfl)
  have hg : 0 < g := by have := x.hr0; have := x.hrg; omega
  have hLB : B + 1 ≤ L := by have := x.hBA; omega
  have hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ) := by
    have h1 : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ hLB
    have h2 : (r : ℤ) < g := by exact_mod_cast x.hrg
    have h3 : (((B + 1) * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    nlinarith
  have hcS : (r : ℤ) ≤ span S := by rw [hspS]; push_cast; have := x.hr0; omega
  have hZR : ∀ z ∈ refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r,
      0 ≤ z ∧ z ≤ T.c := fun z hz => by
    have := refColsOf_range (Finset.mem_inter.mp hz).2
    omega
  have hZL : ∀ z ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r,
      0 ≤ z ∧ z ≤ T.c := fun z hz => by
    have := lowRowsOf_range (Finset.mem_inter.mp hz).1
    omega
  obtain ⟨yR, hyR, hup⟩ := upper_end_data hSc hcS x.hr0 T d x.hσc _ hast _ hIZ hCZ hZR
  obtain ⟨yLR, hyLR, hlow⟩ := lower_end_data' hSc x.hr0 T d x.hτ0 _ hast _ hIZ' hCZ' hZL
  have eR' : (fun x : ℤ => readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eL' : (fun x : ℤ => readNu ((rightBase (srcRows S) (srcCols S)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eR0 : (fun x : ℤ => obsReadNu 0 ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => obsReadNu 0
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eL0 : (fun x : ℤ => obsReadNu 0 ((rightBase (srcRows S) (srcCols S)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => obsReadNu 0
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  obtain ⟨xr0, yr0, hxr0, hyr0, hid⟩ := horizon_top_identity hSc hPS hspS x.hr0 x.hrg hB1
    (by omega) lam hW _ _ _ hast hTl.1.1 hTl.1.2 hTl.2.1 hTl.2.2 yR yLR (by rw [← eR']; exact hyR)
    (by rw [← eL']; exact hyLR)
  obtain ⟨hx1, hx2⟩ := hup xr0 (by rw [eR0]; exact hxr0)
  obtain ⟨hy1, hy2⟩ := hlow yr0 (by rw [eL0]; exact hyr0)
  -- the two Boolean limits
  set eR : ℚ := if σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r then 1 else 0 with heR
  set eL : ℚ := if τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r then 1 else 0 with heL
  have hEU : (T.σ ∈ T.C₀ ∪ refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r ∧
      T.σ ∉ T.capCols) ↔ (σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r) := by
    rw [d.hσ, d.h2, ← e2]
  have hEL : (T.reflectT.σ ∈ T.reflectT.C₀ ∪ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∧
      T.reflectT.σ ∉ T.reflectT.capCols) ↔
      (τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r) := by
    have e : T.c - T.reflectT.σ = τ := by
      change T.c - (T.c - T.τ) = τ
      rw [d.hτ]; ring
    have h1 : T.reflectT.σ ∈ T.reflectT.C₀ ∪ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ↔
        τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r := by
      change T.reflectT.σ ∈ T.I₀.map (ProjSetup.refl T.c) ∪ _ ↔ _
      rw [← Finset.map_union, ProjSetup.mem_map_refl, e]
      exact (Iff.of_eq (congrArg (fun A => τ ∈ A) e3)).symm
    have h2 : T.reflectT.σ ∈ T.reflectT.capCols ↔ τ ∈ Iminus S r := by
      rw [reflectT_capCols, ProjSetup.mem_map_refl, e, d.h3]
    rw [h1, h2]
  have nR : (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ
      hCZ).numer T.c yR = (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩
        refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR :=
    congrArg (fun c' => ProjSetup.numer _ c' yR) hcr
  have nL : (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.c yLR = (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩
        lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        r yLR :=
    congrArg (fun c' => ProjSetup.numer _ c' yLR) hcr
  have hXu : Small 1 (PowerSeries.coeff 0 ((coreSetup T
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR) -
      cK (algebraMap ℚ LamK eR)) := by
    rw [← nR]
    convert hx2 using 3
    by_cases hE : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r
    · rw [heR, if_pos hE, if_pos (hEU.mpr hE)]; simp
    · rw [heR, if_neg hE, if_neg (fun h => hE (hEU.mp h))]; simp
  have hXl : Small 1 (PowerSeries.coeff 0 ((coreSetup T.reflectT
      ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
      (Finset.disjoint_map _ |>.mpr hIZ')).numer r yLR) - cK (algebraMap ℚ LamK eL)) := by
    rw [← nL]
    convert hy2 using 3
    by_cases hE : τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r
    · rw [heL, if_pos hE, if_pos (hEL.mpr hE)]; simp
    · rw [heL, if_neg hE, if_neg (fun h => hE (hEL.mp h))]; simp
  have hx1' : Small 1 (xr0 r - cK (algebraMap ℚ LamK (((r - σ : ℤ) : ℤ) : ℚ))) := by
    have e : T.c - T.σ = (r : ℤ) - σ := by rw [hcr, d.hσ]
    rw [e, hcr] at hx1
    simpa using hx1
  have hy1' : Small 1 (yr0 r - cK (algebraMap ℚ LamK ((τ : ℤ) : ℚ))) := by
    have e : T.c - T.reflectT.σ = τ := by
      change T.c - (T.c - T.τ) = τ
      rw [d.hτ]; ring
    rw [e, hcr] at hy1
    simpa using hy1
  -- the Hall identity at the sum horizon, on the same projections
  have hTl2 := template_lists hSc hPS hspS x.hr0 x.hrg x.hBA hAL hB1 (horizon_lists_pair x S hS) d
    hIZ hCZ hIZ' hCZ' (A + B) (Or.inr rfl)
  have hAB : A + B < L := by have := x.hBA; omega
  have hH' := horizon_top_identity_hall hSc hPS hspS x.hr0 x.hrg (k := A + B) (by omega) hAB hH
    (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ)
    (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
        (Finset.disjoint_map _ |>.mpr hIZ'))
    (coreSetup_det_ne_zero T d.hA.up d.hU _ hIZ hCZ)
    (coreSetup_det_ne_zero T.reflectT (T.reflectT_activeUp d.hA)
      (reflectT_upperHeight_pos T d.hL) _ _ _)
    _ hast hTl2.1.1 hTl2.1.2 hTl2.2.1 hTl2.2.2 yR yLR (by rw [← eR']; exact hyR)
    (by rw [← eL']; exact hyLR)
  -- the constant coefficient of `eq:cap-high`
  have hN : (((span S : ℤ) - ((B * g : ℕ) : ℤ) : ℤ) : ℚ) =
      (L : ℚ) * g + r - (B : ℚ) * g := by
    rw [hspS]; push_cast; ring
  set ρ : ℚ := (((span S : ℤ) - ((B * g : ℕ) : ℤ) : ℤ) : ℚ) - lam -
    ((((r - σ : ℤ) : ℤ) : ℚ) - lam * eR + ((τ : ℤ) : ℚ) - lam * eL) with hρdef
  have key : ratHS ρ = (xr0 r - cK (algebraMap ℚ LamK (((r - σ : ℤ) : ℤ) : ℚ))) -
      ratHS lam * (PowerSeries.coeff 0 ((coreSetup T
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR) -
        cK (algebraMap ℚ LamK eR)) +
      (yr0 r - cK (algebraMap ℚ LamK ((τ : ℤ) : ℚ))) -
      ratHS lam * (PowerSeries.coeff 0 ((coreSetup T.reflectT
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
        (Finset.disjoint_map _ |>.mpr hIZ')).numer r yLR) - cK (algebraMap ℚ LamK eL)) := by
    have h := hid
    rw [ratCast_eq, hint_ratHS] at h
    simp only [hρdef, map_sub, map_add, map_mul, cK_ratHS]
    linear_combination h
  have hsm : Small 1 (ratHS ρ) := by
    rw [key]
    have hl : Small 0 (ratHS lam) := small_const _
    have t1 := (hl.mul hXu)
    have t2 := (hl.mul hXl)
    rw [zero_add] at t1 t2
    exact ((hx1'.sub t1).add hy1').sub t2
  have h0 := hsm 0 (by norm_num)
  rw [coeff_zero_ratHS] at h0
  have hsm2 : Small 1 (ratHS (1 - eR - eL)) := by
    have e : ratHS (1 - eR - eL) =
        (PowerSeries.coeff 0 ((coreSetup T
          (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR) -
          cK (algebraMap ℚ LamK eR)) +
        (PowerSeries.coeff 0 ((coreSetup T.reflectT
          ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
            (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).numer r yLR) - cK (algebraMap ℚ LamK eL)) := by
      rw [map_sub, map_sub, map_one, ← cK_ratHS eR, ← cK_ratHS eL]
      linear_combination (-1 : HahnSeries ℤ LamK) * hH'
    rw [e]
    exact hXu.add hXl
  have h2 := hsm2 0 (by norm_num)
  rw [coeff_zero_ratHS] at h2
  have hsum : (1 - eR - eL : ℚ) = 0 := (map_eq_zero_iff _ (algebraMap ℚ LamK).injective).mp h2
  have hρ : ρ = 0 := (map_eq_zero_iff _ (algebraMap ℚ LamK).injective).mp (by
    have h0 := hsm 0 (by norm_num)
    rw [coeff_zero_ratHS] at h0
    exact h0)
  rw [hρdef, hN] at hρ
  push_cast at hρ
  have h1 : lam * (1 - eR - eL) = 0 := by rw [hsum]; ring
  have hcp : (0 : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ) + σ - τ := by
    have := x.hσ0; have := x.hτc; omega
  have hcq : (0 : ℚ) < capClock B g L σ τ := by
    unfold capClock; exact_mod_cast hcp
  unfold capClock at hcq
  push_cast at hcq
  nlinarith [hρ, h1, hcq]

end Ctx

end SkewRibbonPeriod
