-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HighPair.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HighPair.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HighPair.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HorizonPair
import SkewRibbonPeriod.Main.Filter.CapHighScalar
import SkewRibbonPeriod.Main.FilterWindows.ScalarSum

/-!
# The sum of the constant coefficients of an actual template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:sum-horizon`, `prop:clocks`, `eq:complementary`).

For an actual template `T` of `S ∈ {F, AT F}` with clocked zeros of `S` at `q = B g` (the clock `λ`),
at `p = A g` (the clock `α`), the return setups `R_u = coreSetup T Z_R`, `R_l = coreSetup T.reflectT Z_L`
carry the lists of `S` at the horizons `q` and `p + q` (`qReturn_strict`, `horizon_lists`).  The
projections `yR`, `yLR` of the readings of the first-window coframes then satisfy
`p + (γ - λ)(1 - X^u - Y^u) = 0` (`template_pair_identity`), with `γ (p - q) = p α - q λ` the clock
at `p + q` (`clockDer_sum_horizon`), and `X^u + Y^u = 0` follows as soon as it is `O(ν⁻¹)`
(`template_sum_zero`).  Here `X^u`, `Y^u` are the constant coefficients of the numerators of the
projections.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Pair

variable {S : Diagram} {r A B g L : ℕ} {σ τ : ℤ} {T : CapTemplate}

/-- The lists of the two return setups of an actual template, at the horizons `B g` and
`(A + B) g`. -/
theorem template_lists (hSc : IsConnectedSkew S) (hPS : HasPHeights S g r)
    (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g) (hBA : B < A) (hAL : 2 * A ≤ L)
    (hB1 : 1 ≤ B) (hlist : ∀ k : ℕ, k = B ∨ k = A + B →
      refRowsOf S ((k * g : ℕ) : ℤ) r = refRowsOf S ((B * g : ℕ) : ℤ) r ∧
      refColsOf S ((k * g : ℕ) : ℤ) r = refColsOf S ((B * g : ℕ) : ℤ) r ∧
      lowRowsOf S ((k * g : ℕ) : ℤ) r = lowRowsOf S ((B * g : ℕ) : ℤ) r ∧
      lowColsOf S ((k * g : ℕ) : ℤ) r = lowColsOf S ((B * g : ℕ) : ℤ) r)
    (d : ActualBase S r A g σ τ T)
    (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
    (k : ℕ) (hk : k = B ∨ k = A + B) :
    ((coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).I₀ ∪
        (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).Z
        = window (flagI S) (((L * g : ℕ) : ℤ) - (k * g : ℕ)) ((span S : ℤ) - ((k * g : ℕ) : ℤ))
            (((L * g : ℕ) : ℤ) - (k * g : ℕ)) ∧
      (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).C₀ ∪
        (coreSetup T (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ).Z
        = window (flagC S) (((L * g : ℕ) : ℤ) - (k * g : ℕ)) ((span S : ℤ) - ((k * g : ℕ) : ℤ))
            (((L * g : ℕ) : ℤ) - (k * g : ℕ))) ∧
    ((coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).I₀ ∪
        (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).Z
        = (window (flagC S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r) ((k * g : ℕ) : ℤ)).map
            (ProjSetup.refl r) ∧
      (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).C₀ ∪
        (coreSetup T.reflectT ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).Z
        = (window (flagI S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r) ((k * g : ℕ) : ℤ)).map
            (ProjSetup.refl r)) := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hSc hPS hspS hr0 hrg hBA hAL hB1 d.hc d.e1 d.e2 d.e3 d.e4
  obtain ⟨l1, l2, l3, l4⟩ := hlist k hk
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have eL : ((span S : ℤ) - ((k * g : ℕ) : ℤ) - r) = ((L * g : ℕ) : ℤ) - (k * g : ℕ) := by
    push_cast; rw [hNz]; ring
  have e1 := (return_eq_core_union ⟨a1, a2⟩).1
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  have e4 := (return_eq_core_union ⟨a3, a4⟩).2
  have hc : T.c = r := d.hc
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change T.I₀ ∪ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) = _
    rw [← e1, ← l1]
    unfold refRowsOf
    rw [eL]
  · change T.C₀ ∪ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) = _
    rw [← e2, ← l2]
    unfold refColsOf
    rw [eL]
  · change T.C₀.map (ProjSetup.refl T.c) ∪
      (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c) = _
    rw [← Finset.map_union, ← e4, ← l4, hc]
    rfl
  · change T.I₀.map (ProjSetup.refl T.c) ∪
      (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c) = _
    rw [← Finset.map_union, ← e3, ← l3, hc]
    rfl

end Pair

end SkewRibbonPeriod

namespace SkewRibbonPeriod.Response

open SkewGluing SkewRibbonPeriod

/-- **The sum of the constant coefficients vanishes** (`prop:clocks`, `eq:complementary`).  Let
`S` have clocked zeros at `q = B g` (clock `lam`) and at `p = A g` (clock `alp`), and let the
return setups `Ru`, `Rl` carry the lists of `S` at the horizons `q` and `p + q`.  If the constant
coefficients `X^u`, `Y^u` of the numerators of the projections of the heads of the first-window
coframes have a sum that is `O(ν⁻¹)`, the sum is zero. -/
theorem source_sum_zero {S : Diagram} {g L r A B : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hB1 : 1 ≤ B) (hAL : 2 * A ≤ L) (lam alp : ℚ)
    (hW : clockDer (B * g) lam (cellProfile S).2.schur = 0)
    (hWp : clockDer (A * g) alp (cellProfile S).2.schur = 0)
    (Ru Rl : ProjSetup) (hdu : Ru.A.det ≠ 0) (hdl : Rl.A.det ≠ 0) (astar : ℤ)
    (hast : (r : ℤ) < astar)
    (hur : ∀ k : ℕ, (k = B ∨ k = A + B) → Ru.I₀ ∪ Ru.Z = window (flagI S)
      (((L * g : ℕ) : ℤ) - (k * g : ℕ)) ((span S : ℤ) - ((k * g : ℕ) : ℤ))
      (((L * g : ℕ) : ℤ) - (k * g : ℕ)))
    (huc : ∀ k : ℕ, (k = B ∨ k = A + B) → Ru.C₀ ∪ Ru.Z = window (flagC S)
      (((L * g : ℕ) : ℤ) - (k * g : ℕ)) ((span S : ℤ) - ((k * g : ℕ) : ℤ))
      (((L * g : ℕ) : ℤ) - (k * g : ℕ)))
    (hlr : ∀ k : ℕ, (k = B ∨ k = A + B) → Rl.I₀ ∪ Rl.Z =
      (window (flagC S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r) ((k * g : ℕ) : ℤ)).map
        (ProjSetup.refl r))
    (hlc : ∀ k : ℕ, (k = B ∨ k = A + B) → Rl.C₀ ∪ Rl.Z =
      (window (flagI S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r) ((k * g : ℕ) : ℤ)).map
        (ProjSetup.refl r))
    (yR yLR : ℤ → HahnSeries ℤ LamK)
    (hyR : Ru.IsProj (fun x => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) ((r : ℤ) - x)) yR)
    (hyL : Rl.IsProj (fun x => readNu
      ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) ((r : ℤ) - x)) yLR)
    (hsmall : Small 1 (PowerSeries.coeff 0 (Ru.numer r yR) + PowerSeries.coeff 0 (Rl.numer r yLR))) :
    PowerSeries.coeff 0 (Ru.numer r yR) + PowerSeries.coeff 0 (Rl.numer r yLR) = 0 := by
  have hAB : A + B < L := by omega
  have hA0 : 0 < A * g := Nat.mul_pos (by omega) (by omega)
  have hB0 : 0 < B * g := Nat.mul_pos (by omega) (by omega)
  have hne : A * g ≠ B * g := by
    have : B * g < A * g := Nat.mul_lt_mul_of_pos_right hBA (by omega)
    omega
  set gam : ℚ := (((A * g : ℕ) : ℚ) * alp - ((B * g : ℕ) : ℚ) * lam) /
    (((A * g : ℕ) : ℚ) - ((B * g : ℕ) : ℚ)) with hgam
  have hden : ((A * g : ℕ) : ℚ) - ((B * g : ℕ) : ℚ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne)
  have hγ : gam * (((A * g : ℕ) : ℚ) - ((B * g : ℕ) : ℚ)) =
      ((A * g : ℕ) : ℚ) * alp - ((B * g : ℕ) : ℚ) * lam := by
    rw [hgam]; field_simp
  have hWs := clockDer_sum_horizon hA0 hB0 hne hγ hWp hW
  have hWs' : clockDer ((A + B) * g) gam (cellProfile S).2.schur = 0 := by
    rw [show (A + B) * g = A * g + B * g by ring]; exact hWs
  have E := horizon_pair_identity hSc hPS hspS hr0 hrg hB1 (by omega : B < A + B) hAB lam gam hW
    hWs' Ru Rl hdu hdl astar hast (hur B (Or.inl rfl)) (huc B (Or.inl rfl)) (hlr B (Or.inl rfl))
    (hlc B (Or.inl rfl)) (hur (A + B) (Or.inr rfl)) (huc (A + B) (Or.inr rfl))
    (hlr (A + B) (Or.inr rfl)) (hlc (A + B) (Or.inr rfl)) yR yLR hyR hyL
  have e1 : (((A * g : ℕ) : ℚ) : HahnSeries ℤ LamK) =
      ((((A + B) * g : ℕ) : ℤ) : HahnSeries ℤ LamK) - (((B * g : ℕ) : ℤ) : HahnSeries ℤ LamK) := by
    rw [ratCast_eq, map_natCast]
    push_cast; ring
  have hp : ((A * g : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hA0.ne'
  refine sum_zero_of_horizon_pair (p := ((A * g : ℕ) : ℚ)) (q := ((B * g : ℕ) : ℚ))
    (α := alp) (β := lam) (γ := gam) hp hden hγ ?_ hsmall
  rw [e1]
  exact E

end SkewRibbonPeriod.Response
