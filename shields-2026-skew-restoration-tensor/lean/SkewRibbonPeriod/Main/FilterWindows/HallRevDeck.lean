-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevDeck.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevDeck.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevDeck.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HallRevLists
import SkewRibbonPeriod.Main.FilterWindows.HallDeckBoolean

/-!
# A Hall zero and an ordinary zero do not coexist on one deck, reverse ordered case

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, last sentence) and section "Type and clock compatibility"
(`prop:clocks`, "interchange parents").

For an actual template of the parent of the smaller chart (template period `a g`), the ordinary
zero at the larger horizon `h g` gives `λ (1 - e_R - e_L) = (L - h) g + σ - τ`, and the Hall zero at
the sum horizon `(a + h) g`, whose lists are those of `h g` (`horizon_lists_rev`), gives
`e_R + e_L = 1` (`hall_ord_deck_rev`).

**Differs from the paper's route.**  The statement is proved for the data of one parent
(connected, `𝒫(g, c)`, boundary words periodic at the template period) rather than for a
`CapCtx`, because the interchanged pair is not a `Comparison`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Rev

variable {S : Diagram} {g L r a h : ℕ} {σ τ : ℤ}

set_option maxHeartbeats 800000 in
-- the body is the forward argument with the roles of the two periods interchanged
/-- **A Hall zero at the sum horizon and an ordinary zero at a horizon above the template period
cannot coexist on the actual deck** (`lem:boolean`, last sentence, interchanged parents). -/
theorem hall_ord_deck_rev (hSc : IsConnectedSkew S) (hPS : HasPHeights S g r)
    (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g) (hah : a < h) (hhL : 2 * h ≤ L)
    (ha : 1 ≤ a)
    (hper : ∀ k : ℤ, (r : ℤ) < k → k + ((a * g : ℕ) : ℤ) < (span S : ℤ) - r →
      wordA S (k + ((a * g : ℕ) : ℤ)) = wordA S k ∧ wordB S (k + ((a * g : ℕ) : ℤ)) = wordB S k)
    (hσ0 : 0 ≤ σ) (hσr : σ ≤ r) (hτ0 : 0 ≤ τ) (hτc : τ ≤ r)
    (T : CapTemplate) (d : ActualBase S r a g σ τ T) (lam : ℚ)
    (hW : clockDer (h * g) lam (cellProfile S).2.schur = 0)
    (hH : Response.hallDer ((a + h) * g) (cellProfile S).2.schur = 0) : False := by
  classical
  have hh1 : 1 ≤ h := by omega
  have hcr : T.c = r := d.hc
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict_rev hSc hPS hspS hr0 hrg hah hhL ha d.hc d.e1 d.e2
    d.e3 d.e4
  have hIZ : Disjoint T.I₀ (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    rw [← a1] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hm).2
  have hCZ : Disjoint T.C₀ (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    rw [← a2] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hm).1
  have hIZ' : Disjoint T.I₀ (lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    rw [← a3] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hm).2
  have hCZ' : Disjoint T.C₀ (lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r) := by
    rw [Finset.disjoint_left]
    intro i hi hm
    rw [← a4] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hm).1
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  have hTl := template_lists_rev hSc hPS hspS hr0 hrg hah hhL ha (horizon_lists_rev hspS hper hr0 hrg hah hhL ha) d
    hIZ hCZ hIZ' hCZ' h (Or.inl rfl)
  have hg : 0 < g := by omega
  have hLB : h + 1 ≤ L := by omega
  have hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (h * g : ℕ) := by
    have h1 : (h + 1) * g ≤ L * g := Nat.mul_le_mul_right _ hLB
    have h2 : (r : ℤ) < g := by exact_mod_cast hrg
    have h3 : (((h + 1) * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h3 ⊢
    nlinarith
  have hcS : (r : ℤ) ≤ span S := by rw [hspS]; push_cast; have := hr0; omega
  have hZR : ∀ z ∈ refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r,
      0 ≤ z ∧ z ≤ T.c := fun z hz => by
    have := refColsOf_range (Finset.mem_inter.mp hz).2
    omega
  have hZL : ∀ z ∈ lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r,
      0 ≤ z ∧ z ≤ T.c := fun z hz => by
    have := lowRowsOf_range (Finset.mem_inter.mp hz).1
    omega
  obtain ⟨yR, hyR, hup⟩ := upper_end_data hSc hcS hr0 T d hσr _ hast _ hIZ hCZ hZR
  obtain ⟨yLR, hyLR, hlow⟩ := lower_end_data' hSc hr0 T d hτ0 _ hast _ hIZ' hCZ' hZL
  have eR' : (fun x : ℤ => readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
      (((L * g : ℕ) : ℤ) - (h * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (h * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eL' : (fun x : ℤ => readNu ((rightBase (srcRows S) (srcCols S)
      (((L * g : ℕ) : ℤ) - (h * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (h * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eR0 : (fun x : ℤ => obsReadNu 0 ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
      (((L * g : ℕ) : ℤ) - (h * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => obsReadNu 0
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (h * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  have eL0 : (fun x : ℤ => obsReadNu 0 ((rightBase (srcRows S) (srcCols S)
      (((L * g : ℕ) : ℤ) - (h * g : ℕ))).map nuScaleK) (T.c - x)) = fun x : ℤ => obsReadNu 0
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (h * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcr]
  obtain ⟨xr0, yr0, hxr0, hyr0, hid⟩ := horizon_top_identity hSc hPS hspS hr0 hrg hh1
    (by omega) lam hW _ _ _ hast hTl.1.1 hTl.1.2 hTl.2.1 hTl.2.2 yR yLR (by rw [← eR']; exact hyR)
    (by rw [← eL']; exact hyLR)
  obtain ⟨hx1, hx2⟩ := hup xr0 (by rw [eR0]; exact hxr0)
  obtain ⟨hy1, hy2⟩ := hlow yr0 (by rw [eL0]; exact hyr0)
  -- the two Boolean limits
  set eR : ℚ := if σ ∈ refColsOf S ((h * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r then 1 else 0 with heR
  set eL : ℚ := if τ ∈ lowRowsOf S ((h * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r then 1 else 0 with heL
  have hEU : (T.σ ∈ T.C₀ ∪ refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r ∧
      T.σ ∉ T.capCols) ↔ (σ ∈ refColsOf S ((h * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r) := by
    rw [d.hσ, d.h2, ← e2]
  have hEL : (T.reflectT.σ ∈ T.reflectT.C₀ ∪ (lowRowsOf S ((h * g : ℕ) : ℤ) r ∩
        lowColsOf S ((h * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∧
      T.reflectT.σ ∉ T.reflectT.capCols) ↔
      (τ ∈ lowRowsOf S ((h * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r) := by
    have e : T.c - T.reflectT.σ = τ := by
      change T.c - (T.c - T.τ) = τ
      rw [d.hτ]; ring
    have h1 : T.reflectT.σ ∈ T.reflectT.C₀ ∪ (lowRowsOf S ((h * g : ℕ) : ℤ) r ∩
        lowColsOf S ((h * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ↔
        τ ∈ lowRowsOf S ((h * g : ℕ) : ℤ) r := by
      change T.reflectT.σ ∈ T.I₀.map (ProjSetup.refl T.c) ∪ _ ↔ _
      rw [← Finset.map_union, ProjSetup.mem_map_refl, e]
      exact (Iff.of_eq (congrArg (fun a => τ ∈ a) e3)).symm
    have h2 : T.reflectT.σ ∈ T.reflectT.capCols ↔ τ ∈ Iminus S r := by
      rw [reflectT_capCols, ProjSetup.mem_map_refl, e, d.h3]
    rw [h1, h2]
  have nR : (coreSetup T (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ
      hCZ).numer T.c yR = (coreSetup T (refRowsOf S ((h * g : ℕ) : ℤ) r ∩
        refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR :=
    congrArg (fun c' => ProjSetup.numer _ c' yR) hcr
  have nL : (coreSetup T.reflectT ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩
        lowColsOf S ((h * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        T.c yLR = (coreSetup T.reflectT ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩
        lowColsOf S ((h * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ')).numer
        r yLR :=
    congrArg (fun c' => ProjSetup.numer _ c' yLR) hcr
  have hXu : Small 1 (PowerSeries.coeff 0 ((coreSetup T
      (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR) -
      cK (algebraMap ℚ LamK eR)) := by
    rw [← nR]
    convert hx2 using 3
    by_cases hE : σ ∈ refColsOf S ((h * g : ℕ) : ℤ) r ∧ σ ∉ Cplus S r
    · rw [heR, if_pos hE, if_pos (hEU.mpr hE)]; simp
    · rw [heR, if_neg hE, if_neg (fun h => hE (hEU.mp h))]; simp
  have hXl : Small 1 (PowerSeries.coeff 0 ((coreSetup T.reflectT
      ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
      (Finset.disjoint_map _ |>.mpr hIZ')).numer r yLR) - cK (algebraMap ℚ LamK eL)) := by
    rw [← nL]
    convert hy2 using 3
    by_cases hE : τ ∈ lowRowsOf S ((h * g : ℕ) : ℤ) r ∧ τ ∉ Iminus S r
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
  have hTl2 := template_lists_rev hSc hPS hspS hr0 hrg hah hhL ha (horizon_lists_rev hspS hper hr0 hrg hah hhL ha) d
    hIZ hCZ hIZ' hCZ' (a + h) (Or.inr rfl)
  have hAB : a + h < L := by omega
  have hH' := horizon_top_identity_hall hSc hPS hspS hr0 hrg (k := a + h) (by omega) hAB hH
    (coreSetup T (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ)
    (coreSetup T.reflectT ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
        (Finset.disjoint_map _ |>.mpr hIZ'))
    (coreSetup_det_ne_zero T d.hA.up d.hU _ hIZ hCZ)
    (coreSetup_det_ne_zero T.reflectT (T.reflectT_activeUp d.hA)
      (reflectT_upperHeight_pos T d.hL) _ _ _)
    _ hast hTl2.1.1 hTl2.1.2 hTl2.2.1 hTl2.2.2 yR yLR (by rw [← eR']; exact hyR)
    (by rw [← eL']; exact hyLR)
  -- the constant coefficient of `eq:cap-high`
  have hN : (((span S : ℤ) - ((h * g : ℕ) : ℤ) : ℤ) : ℚ) =
      (L : ℚ) * g + r - (h : ℚ) * g := by
    rw [hspS]; push_cast; ring
  set ρ : ℚ := (((span S : ℤ) - ((h * g : ℕ) : ℤ) : ℤ) : ℚ) - lam -
    ((((r - σ : ℤ) : ℤ) : ℚ) - lam * eR + ((τ : ℤ) : ℚ) - lam * eL) with hρdef
  have key : ratHS ρ = (xr0 r - cK (algebraMap ℚ LamK (((r - σ : ℤ) : ℤ) : ℚ))) -
      ratHS lam * (PowerSeries.coeff 0 ((coreSetup T
        (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR) -
        cK (algebraMap ℚ LamK eR)) +
      (yr0 r - cK (algebraMap ℚ LamK ((τ : ℤ) : ℚ))) -
      ratHS lam * (PowerSeries.coeff 0 ((coreSetup T.reflectT
        ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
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
          (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ).numer r yR) -
          cK (algebraMap ℚ LamK eR)) +
        (PowerSeries.coeff 0 ((coreSetup T.reflectT
          ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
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
  have hcp : (0 : ℤ) < ((L * g : ℕ) : ℤ) - (h * g : ℕ) + σ - τ := by
    have := hσ0; have := hτc; omega
  have hcq : (0 : ℚ) < capClock h g L σ τ := by
    unfold capClock; exact_mod_cast hcp
  unfold capClock at hcq
  push_cast at hcq
  nlinarith [hρ, h1, hcq]

end Rev

end SkewRibbonPeriod
