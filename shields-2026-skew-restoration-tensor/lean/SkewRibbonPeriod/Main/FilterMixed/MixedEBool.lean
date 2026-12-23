-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEBool.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEBool.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEBool.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEPair
import SkewRibbonPeriod.Main.FilterWindows.TemplateSum

/-!
# The Boolean values of the two ends of a mixed pair

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`: "A Hall zero would instead require `e_R + e_L = 1`") and
section "Type and clock compatibility" (`prop:clocks`).

For a pair of ends of a source with the Hall zero `δ_{B g} s_S = 0`, the two limits of
`lem:boolean` (`upper_end_dataU`, `lower_end_dataW`) and the exact Hall identity `X + Y = 1`
(`mixed_hall_sum`) give `e_R + e_L = 1` (`mixed_pair_dichotomy`): exactly one of the two ends has
the value `1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- The upper return units at `q = B g`. -/
abbrev retUp (S : Diagram) (B g r : ℕ) : Finset ℤ :=
  refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r

/-- The lower return units at `q = B g`. -/
abbrev retLow (S : Diagram) (B g r : ℕ) : Finset ℤ :=
  lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r

/-- If `X + Y = 1` and the two constant terms agree with `a`, `b` to order `ν⁻¹`, then
`a + b = 1`. -/
theorem small_one_sum {X Y : HahnSeries ℤ LamK} {a b : LamK} (hX : Small 1 (X - cK a))
    (hY : Small 1 (Y - cK b)) (hs : X + Y = 1) : a + b = 1 := by
  have h := (hX.add hY) 0 (by norm_num)
  have e : X - cK a + (Y - cK b) = 1 - cK (a + b) := by
    rw [map_add]; linear_combination hs
  rw [e, HahnSeries.coeff_sub, HahnSeries.coeff_one] at h
  have hc : (cK (a + b)).coeff 0 = a + b := by
    unfold cK; rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]
  rw [hc, if_pos rfl] at h
  linear_combination -h

/-- **`e_R + e_L = 1` for a pair of ends of a source with the Hall zero at `q = B g`**
(`lem:boolean`, `prop:clocks`): exactly one of the two ends has the value `1`. -/
theorem mixed_pair_dichotomy {S : Diagram} {g L r B : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hB1 : 1 ≤ B) (hBL : B < L)
    (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (T : CapTemplate) (hc : T.c = r)
    (a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀)
    (a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀)
    (Tu : CapTemplate) (hAu : Tu.ActiveUp) (hcu : Tu.c = r) (h1u : Tu.capRows = Ucap S r)
    (h2u : Tu.capCols = Cplus S r) (hUu : ∀ u, 0 ≤ u → u < Tu.c → 1 ≤ Tu.upperHeight u)
    (hσu : Tu.σ ≤ r) (hIu : Tu.I₀ = T.I₀) (hCu : Tu.C₀ = T.C₀)
    (T2 : CapTemplate) (hAv : T2.reflectT.ActiveUp) (hcv : T2.c = r)
    (hUv : ∀ u, 0 ≤ u → u < T2.c → 1 ≤ T2.reflectT.upperHeight u)
    (h3v : T2.lowCapRows = Iminus S r) (h4v : T2.lowCapCols = Vcap S r) (hτ0 : 0 ≤ T2.τ)
    (hIv : T2.I₀ = T.I₀) (hCv : T2.C₀ = T.C₀) :
    ((Tu.σ ∈ Tu.C₀ ∪ retUp S B g r ∧ Tu.σ ∉ Tu.capCols) ∧
        ¬ (T2.reflectT.σ ∈ T2.reflectT.C₀ ∪ (retLow S B g r).map (ProjSetup.refl T2.c) ∧
          T2.reflectT.σ ∉ T2.reflectT.capCols)) ∨
      (¬ (Tu.σ ∈ Tu.C₀ ∪ retUp S B g r ∧ Tu.σ ∉ Tu.capCols) ∧
        (T2.reflectT.σ ∈ T2.reflectT.C₀ ∪ (retLow S B g r).map (ProjSetup.refl T2.c) ∧
          T2.reflectT.σ ∉ T2.reflectT.capCols)) := by
  classical
  have hcS : (r : ℤ) ≤ span S := by rw [hspS]; push_cast; have := hr0; omega
  obtain ⟨hIZ, hCZ⟩ := inter_disjoint_strict ⟨a1, a2⟩
  obtain ⟨hIZ', hCZ'⟩ := inter_disjoint_strict ⟨a3, a4⟩
  have hIZu : Disjoint Tu.I₀ (retUp S B g r) := by rw [hIu]; exact hIZ
  have hCZu : Disjoint Tu.C₀ (retUp S B g r) := by rw [hCu]; exact hCZ
  have hIZv : Disjoint T2.I₀ (retLow S B g r) := by rw [hIv]; exact hIZ'
  have hCZv : Disjoint T2.C₀ (retLow S B g r) := by rw [hCv]; exact hCZ'
  have hZR : ∀ z ∈ retUp S B g r, 0 ≤ z ∧ z ≤ Tu.c := fun z hz => by
    have := refColsOf_range (Finset.mem_inter.mp hz).2
    omega
  have hZL : ∀ z ∈ retLow S B g r, 0 ≤ z ∧ z ≤ T2.c := fun z hz => by
    have := lowRowsOf_range (Finset.mem_inter.mp hz).1
    omega
  obtain ⟨yR, hyR, hup⟩ := upper_end_dataU hSc hcS hr0 Tu hAu hcu h1u h2u hUu hσu _ hast
    (retUp S B g r) hIZu hCZu hZR
  obtain ⟨yLR, hyLR, hlow⟩ := lower_end_dataW hSc hr0 T2 hAv hcv hUv h3v h4v hτ0 _ hast
    (retLow S B g r) hIZv hCZv hZL
  have hdu := coreSetup_det_ne_zero Tu hAu hUu (retUp S B g r) hIZu hCZu
  have hdl := coreSetup_det_ne_zero T2.reflectT hAv hUv ((retLow S B g r).map (ProjSetup.refl T2.c))
    (Finset.disjoint_map _ |>.mpr hCZv) (Finset.disjoint_map _ |>.mpr hIZv)
  obtain ⟨xr0, -, hxr0, -⟩ := (coreSetup Tu (retUp S B g r) hIZu hCZu).proj_exists hdu
    (fun x => obsReadNu 0 ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (Tu.c - x))
  obtain ⟨yr0, -, hyr0, -⟩ := (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c))
    (Finset.disjoint_map _ |>.mpr hCZv) (Finset.disjoint_map _ |>.mpr hIZv)).proj_exists hdl
    (fun x => obsReadNu 0 ((rightBase (srcRows S) (srcCols S)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T2.c - x))
  obtain ⟨-, hx2⟩ := hup xr0 hxr0
  obtain ⟨-, hy2⟩ := hlow yr0 hyr0
  have eR' : (fun x : ℤ => readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (Tu.c - x)) = fun x : ℤ => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcu]
  have eL' : (fun x : ℤ => readNu ((rightBase (srcRows S) (srcCols S)
      (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) (T2.c - x)) = fun x : ℤ => readNu
      ((rightBase (srcRows S) (srcCols S)
        (((L * g : ℕ) : ℤ) - (B * g : ℕ))).map nuScaleK) ((r : ℤ) - x) := by rw [hcv]
  rw [eR'] at hyR
  rw [eL'] at hyLR
  have hall := mixed_hall_sum hSc hPS hspS hr0 hrg hB1 hBL hW T hc a1 a2 a3 a4
    (coreSetup Tu (retUp S B g r) hIZu hCZu)
    (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c))
      (Finset.disjoint_map _ |>.mpr hCZv) (Finset.disjoint_map _ |>.mpr hIZv))
    hIu hCu rfl (by change T2.C₀.map (ProjSetup.refl T2.c) = _; rw [hCv, hcv, hc])
    (by change T2.I₀.map (ProjSetup.refl T2.c) = _; rw [hIv, hcv, hc])
    (by change Finset.map (ProjSetup.refl T2.c) (retLow S B g r) =
          Finset.map (ProjSetup.refl T.c) (retLow S B g r)
        rw [hcv, hc]) hdu hdl _ hast yR yLR hyR hyLR
  have nR : (coreSetup Tu (retUp S B g r) hIZu hCZu).numer Tu.c yR =
      (coreSetup Tu (retUp S B g r) hIZu hCZu).numer r yR :=
    congrArg (fun c' => ProjSetup.numer _ c' yR) hcu
  have nL : (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c))
      (Finset.disjoint_map _ |>.mpr hCZv) (Finset.disjoint_map _ |>.mpr hIZv)).numer T2.c yLR =
      (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c))
      (Finset.disjoint_map _ |>.mpr hCZv) (Finset.disjoint_map _ |>.mpr hIZv)).numer r yLR :=
    congrArg (fun c' => ProjSetup.numer _ c' yLR) hcv
  rw [nR] at hx2
  have hy2' := hy2
  rw [nL] at hy2'
  by_cases hEu : Tu.σ ∈ Tu.C₀ ∪ retUp S B g r ∧ Tu.σ ∉ Tu.capCols <;>
    by_cases hEv : T2.reflectT.σ ∈ T2.reflectT.C₀ ∪ (retLow S B g r).map (ProjSetup.refl T2.c) ∧
      T2.reflectT.σ ∉ T2.reflectT.capCols
  · exfalso
    rw [if_pos hEu] at hx2
    rw [if_pos hEv] at hy2'
    have := small_one_sum hx2 hy2' hall
    have h2 : (1 : LamK) + 1 = 1 := this
    have : (1 : LamK) = 0 := by linear_combination h2
    exact one_ne_zero this
  · exact Or.inl ⟨hEu, hEv⟩
  · exact Or.inr ⟨hEu, hEv⟩
  · exfalso
    rw [if_neg hEu] at hx2
    rw [if_neg hEv] at hy2'
    have := small_one_sum hx2 hy2' hall
    have h2 : (0 : LamK) + 0 = 1 := this
    have : (1 : LamK) = 0 := by linear_combination -h2
    exact one_ne_zero this

end SkewRibbonPeriod
