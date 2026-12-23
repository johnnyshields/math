-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/DistinctGenerators.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/DistinctGenerators.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/DistinctGenerators.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LeadingTools
import SkewMarkedFactor.TwoRowFormulas
import SkewRibbonPeriod.Aligned.SourceCurrent

/-!
# The generator formula of `lem:distinct-leading`

Formalizes the generator step of `lem:distinct-leading` in `shields-2026-skew-ribbon-period.tex`
(`app:aligned`): under the marked-core composition identity
`Core(D ∘_η U) = (γ D) ∘_{η₀} U₀` for every connected `D` of span at least two, there is a sign
`ε` with `in_ord Φ_η(h_j) = ε^j Φ_{η₀}(ι_γ h_j)` and `ord_ord Φ_η(h_j) = j r(U₀)` for every `j ≥ 1`.

For every such `D`, `𝓝_{η₀}(γD) · in_ord Φ_η(s_D) = ℓ_D · Φ_{η₀}(ι_γ s_D)` with `ℓ_D` a nonzero
polynomial below the period (`core_probe`).  Apply it to the row `Row_j` and to the hook
`(j - 1, 1)`, whose function is `h_1 h_{j-1} - h_j`.  The initial form of the difference
`Φ_η(h_1) Φ_η(h_{j-1}) - Φ_η(h_j)` falls in one of four cases, and independence of
`Φ_{η₀}(ι_γ(h_1 h_{j-1}))` and `Φ_{η₀}(ι_γ h_j)` over the low polynomials excludes three of them
and calibrates the fourth.

**Differs from the paper's route.**  The paper first computes the two-cell ratios `ϑ, ϑ'` through a
degree comparison and `lem:faithful`, and then uses the hook for `j ≥ 3`.  Here the hook does all of
it, including `j = 2`, where the hook `(1, 1)` is the column of two cells: the ratio of the mark
factors never has to be named, so neither its degree nor `lem:faithful` is needed.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The hook `(j - 1, 1)`: rows of length `j - 1` and `1`, overlap one. -/
def hookProf (j : ℕ) (hj : 2 ≤ j) : Profile 1 where
  r := ![j - 1, 1]
  g := ![0]
  r_pos := by intro i; fin_cases i <;> simp; omega
  g_lt_castSucc := by intro i; fin_cases i; simp; omega
  g_lt_succ := by intro i; fin_cases i; simp

theorem hookProf_zeta0 (j : ℕ) (hj : 2 ≤ j) : (hookProf j hj).zeta 0 = 1 := by
  have h := (hookProf j hj).zeta_castSucc 0
  have h1 := (hookProf j hj).zeta_last
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, h1] at h
  rw [h]; simp [hookProf]

theorem hookProf_schur (j : ℕ) (hj : 2 ≤ j) :
    (hookProf j hj).schur = hPos 1 * hPos (j - 1) - hPos j := by
  have z0 := hookProf_zeta0 j hj
  have z1 : (hookProf j hj).zeta 1 = 0 := (hookProf j hj).zeta_last
  have x0 : (hookProf j hj).xi 0 = j := by
    unfold Profile.xi; rw [z0]; simp [hookProf]; omega
  have x1 : (hookProf j hj).xi 1 = 1 := by
    unfold Profile.xi; rw [z1]; simp [hookProf]
  rw [Profile.schur, Matrix.det_fin_two]
  simp only [Matrix.of_apply, x0, x1, z0, z1]
  have e1 : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by omega
  rw [e1, sub_self, sub_zero, sub_zero, hh_zero, hh_natCast, hh_natCast,
    show ((1 : ℤ)) = ((1 : ℕ) : ℤ) by rfl, hh_natCast]
  ring

theorem hookProf_span (j : ℕ) (hj : 2 ≤ j) : span (hookProf j hj).cells = j := by
  have h := Profile.span_cells (hookProf j hj)
  have x0 : (hookProf j hj).xi 0 = j := by
    unfold Profile.xi; rw [hookProf_zeta0]; simp [hookProf]; omega
  omega

theorem span_rowCells_j (j : ℕ) : span (rowCells 0 (j : ℤ)) = j := span_rowCells'

/-- **The core probe.**  For a connected `D` of span at least two, the initial form of the fine
image of `s_D` is a low multiple of the core image of `ι_γ s_D`. -/
theorem core_probe {η η₀ : MarkedInner} (hη : η.IsLegal) (hη₀ : η₀.IsLegal) (γ : Bool)
    (hper : η₀.period = η.period)
    (hcore : ∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D → ∃ v : ℤ × ℤ,
      coreDiagram (η.compose D) = translate v (η₀.compose (if γ then antitranspose D else D)))
    {D : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D) :
    ∃ N ℓ : Lambda, N ≠ 0 ∧ ℓ ≠ 0 ∧
      N ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat} ∧
      ℓ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat} ∧
      N * inOrd (compositionMap η (cellSchur D)) =
        ℓ * compositionMap η₀ (carriedInvolution γ (cellSchur D)) := by
  set D' := if γ then antitranspose D else D with hD'
  have hD'c : IsConnectedSkew D' := by
    rw [hD']; split_ifs
    · exact isConnectedSkew_antitranspose hD
    · exact hD
  have hιD : carriedInvolution γ (cellSchur D) = cellSchur D' := by
    rw [hD']; unfold carriedInvolution; split_ifs
    · rw [cellSchur_antitranspose]
    · rfl
  obtain ⟨v, hv⟩ := hcore D hD hD2
  have hcomp := hη.isConnectedSkew_compose hD
  obtain ⟨ε, hε, hin, -⟩ := inOrd_cellSchur_core hcomp
  rw [hv, cellSchur_translate] at hin
  have hΦ := compositionMap_cellSchur hη hD
  have hΨ := compositionMap_cellSchur hη₀ hD'c
  have hN0 := fullNormalizer_ne_zero hη D
  have hS0 : cellSchur (η.compose D) ≠ 0 := (irreducible_cellSchur_connected hcomp).ne_zero
  have hq : η₀.period.toNat = η.period.toNat := by rw [hper]
  refine ⟨fullNormalizer η₀ D', (ε : Lambda) * inOrd (fullNormalizer η D),
    fullNormalizer_ne_zero hη₀ D', mul_ne_zero (sign_ne_zero hε) (inOrd_ne_zero hN0),
    fullNormalizer_mem_supported hη₀ D', Subalgebra.mul_mem _ (sign_mem_supported hε) ?_, ?_⟩
  · rw [hq]; exact homogeneousComponent_mem_supported _ (fullNormalizer_mem_supported hη D)
  · rw [hΦ, (inOrd_mul hN0 hS0).1, hin, hιD, hΨ]
    ring

/-- The order of `in_ord Φ_η(h_1)` and its form. -/
theorem generator_one {η η₀ : MarkedInner} (γ : Bool) (hη : η.IsLegal) (hE : η₀.E = coreDiagram η.E) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      inOrd (compositionMap η (hPos 1)) = ε * compositionMap η₀ (carriedInvolution γ (hPos 1)) ∧
      ordLow (compositionMap η (hPos 1)) = numRows η₀.E := by
  obtain ⟨ε, hε, hin, hord⟩ := inOrd_cellSchur_core hη.1.1
  have h1 : carriedInvolution γ (hPos 1) = hPos 1 := by
    unfold carriedInvolution; split_ifs
    · rw [hPos_one]; exact schurInvolution_X_one
    · rfl
  refine ⟨ε, hε, ?_, ?_⟩
  · rw [compositionMap_h_one, hin, h1, compositionMap_h_one, hE]
  · rw [compositionMap_h_one, hord, hE]

/-- **The hook step.**  `f = Φ_η(h_1) Φ_η(h_{j-1})`, `g = Φ_η(h_j)`, `A = Ψ(ι(h_1 h_{j-1}))`,
`B = Ψ(ι h_j)`: from the initial form of `f`, the row and hook probes and independence of `A, B`
over the low polynomials, `in_ord g = s B` and `ord_ord g = ord_ord f`. -/
theorem hook_step {f g A B s NR NH ℓR ℓH : Lambda} {lo : Set ℕ+}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f - g ≠ 0)
    (hNR : NR ≠ 0) (hNH : NH ≠ 0) (hℓR : ℓR ≠ 0) (hℓH : ℓH ≠ 0)
    (hs : s ∈ supported ℚ lo) (hNRl : NR ∈ supported ℚ lo) (hNHl : NH ∈ supported ℚ lo)
    (hℓRl : ℓR ∈ supported ℚ lo) (hℓHl : ℓH ∈ supported ℚ lo)
    (hind : ∀ ℓ₁ ℓ₂ : Lambda, ℓ₁ ∈ supported ℚ lo → ℓ₂ ∈ supported ℚ lo →
      ℓ₁ * A = ℓ₂ * B → ℓ₁ = 0 ∧ ℓ₂ = 0)
    (hinf : inOrd f = s * A) (hrow : NR * inOrd g = ℓR * B)
    (hhook : NH * inOrd (f - g) = ℓH * (A - B)) :
    inOrd g = s * B ∧ ordLow g = ordLow f := by
  have m := fun a b (ha : a ∈ supported ℚ lo) (hb : b ∈ supported ℚ lo) =>
    Subalgebra.mul_mem _ ha hb
  have sb := fun a b (ha : a ∈ supported ℚ lo) (hb : b ∈ supported ℚ lo) =>
    Subalgebra.sub_mem _ ha hb
  have ng := fun a (ha : a ∈ supported ℚ lo) => Subalgebra.neg_mem _ ha
  rcases inOrd_sub_cases hf hg hfg with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hfo, h, -⟩
  · -- `in(f - g) = in f`
    rw [h, hinf] at hhook
    have := (hind (NH * s - ℓH) (-ℓH) (sb _ _ (m _ _ hNHl hs) hℓHl) (ng _ hℓHl)
      (by linear_combination hhook)).2
    exact absurd (neg_eq_zero.1 this) hℓH
  · -- `in(f - g) = -in g`
    rw [h] at hhook
    have := (hind (NR * ℓH) (NR * ℓH - NH * ℓR) (m _ _ hNRl hℓHl)
      (sb _ _ (m _ _ hNRl hℓHl) (m _ _ hNHl hℓRl))
      (by linear_combination (-NR) * hhook - NH * hrow)).1
    exact absurd this (mul_ne_zero hNR hℓH)
  · -- `in f = in g`
    rw [← h, hinf] at hrow
    have := (hind (NR * s) ℓR (m _ _ hNRl hs) hℓRl (by linear_combination hrow)).2
    exact absurd this hℓR
  · -- equal orders, the difference of the initial forms
    rw [h, hinf] at hhook
    obtain ⟨h1, h2⟩ := hind (NR * NH * s - NR * ℓH) (NH * ℓR - NR * ℓH)
      (sb _ _ (m _ _ (m _ _ hNRl hNHl) hs) (m _ _ hNRl hℓHl))
      (sb _ _ (m _ _ hNHl hℓRl) (m _ _ hNRl hℓHl))
      (by linear_combination NR * hhook + NH * hrow)
    have e1 : ℓH = NH * s := by
      have : NR * (NH * s - ℓH) = 0 := by linear_combination h1
      linear_combination -((mul_eq_zero.1 this).resolve_left hNR)
    have e2 : ℓR = NR * s := by
      have : NH * (ℓR - NR * s) = 0 := by linear_combination h2 + NR * e1
      linear_combination (mul_eq_zero.1 this).resolve_left hNH
    refine ⟨?_, hfo.symm⟩
    apply mul_left_cancel₀ hNR
    rw [hrow, e2]; ring

theorem hPos_ne_zero (k : ℕ) : hPos k ≠ 0 := by
  unfold hPos; split_ifs
  · exact X_ne_zero _
  · exact one_ne_zero

theorem compositionMap_ne_zero {η : MarkedInner} (hη : η.IsLegal) {f : Lambda} (hf : f ≠ 0) :
    compositionMap η f ≠ 0 := fun h => hf (compositionMap_injective hη (h.trans (map_zero _).symm))

/-- **The generator formula.** -/
theorem generator_formula {η η₀ : MarkedInner} (γ : Bool) (hη : η.IsLegal) (hη₀ : η₀.IsLegal)
    (hE : η₀.E = coreDiagram η.E) (hper : η₀.period = η.period)
    (hcore : ∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D → ∃ v : ℤ × ℤ,
      coreDiagram (η.compose D) = translate v (η₀.compose (if γ then antitranspose D else D))) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ j : ℕ, 1 ≤ j →
      inOrd (compositionMap η (hPos j)) =
          (ε : Lambda) ^ j * compositionMap η₀ (carriedInvolution γ (hPos j)) ∧
        ordLow (compositionMap η (hPos j)) = j * numRows η₀.E := by
  obtain ⟨ε, hε, hin1, hord1⟩ := generator_one γ hη hE
  refine ⟨ε, hε, fun j hj => ?_⟩
  set lo := {k : ℕ+ | (k : ℕ) < η₀.period.toNat}
  set Ψ := fun f => compositionMap η₀ (carriedInvolution γ f)
  induction j, hj using Nat.le_induction with
  | base => simpa using ⟨hin1, hord1⟩
  | succ k hk ih =>
    obtain ⟨ihin, ihord⟩ := ih
    set j := k + 1
    have hj2 : 2 ≤ j := by omega
    -- the row probe
    have hrc := isConnectedSkew_rowCells (s := 0) (e := (j : ℤ)) (by omega)
    obtain ⟨NR, ℓR, hNR, hℓR, hNRl, hℓRl, hrow⟩ := core_probe hη hη₀ γ hper hcore hrc
      (by rw [span_rowCells_j]; exact hj2)
    rw [cellSchur_rowCells, hh_natCast] at hrow
    -- the hook probe
    have hhc := (hookProf j hj2).isConnectedSkew_cells
    obtain ⟨NH, ℓH, hNH, hℓH, hNHl, hℓHl, hhook⟩ := core_probe hη hη₀ γ hper hcore hhc
      (by rw [hookProf_span]; exact hj2)
    rw [cellSchur_cells, hookProf_schur, show j - 1 = k by omega, map_sub, map_mul] at hhook
    rw [show (carriedInvolution γ) (hPos 1 * hPos k - hPos j) =
      carriedInvolution γ (hPos 1 * hPos k) - carriedInvolution γ (hPos j) from map_sub _ _ _,
      map_sub] at hhook
    -- the initial form of `f = Φ(h_1) Φ(h_k)`
    have hf1 := compositionMap_ne_zero hη (hPos_ne_zero 1)
    have hfk := compositionMap_ne_zero hη (hPos_ne_zero k)
    have hfg : compositionMap η (hPos 1) * compositionMap η (hPos k) -
        compositionMap η (hPos j) ≠ 0 := by
      rw [← map_mul, ← map_sub]
      refine compositionMap_ne_zero hη ?_
      rw [← show j - 1 = k by omega, ← hookProf_schur j hj2, ← cellSchur_cells]
      exact (irreducible_cellSchur_connected hhc).ne_zero
    obtain ⟨hmul, hmulo⟩ := inOrd_mul hf1 hfk
    have hinf : inOrd (compositionMap η (hPos 1) * compositionMap η (hPos k)) =
        (ε : Lambda) ^ j * Ψ (hPos 1 * hPos k) := by
      rw [hmul, ihin, hin1]
      simp only [Ψ, map_mul]
      ring
    -- independence of `h_1 h_k` and `h_j`
    have hind : ∀ ℓ₁ ℓ₂ : Lambda, ℓ₁ ∈ supported ℚ lo → ℓ₂ ∈ supported ℚ lo →
        ℓ₁ * Ψ (hPos 1 * hPos k) = ℓ₂ * Ψ (hPos j) → ℓ₁ = 0 ∧ ℓ₂ = 0 := by
      intro ℓ₁ ℓ₂ h1 h2 h
      refine ratio_zero_of_independent hη₀ γ (hPos_ne_zero j) (fun r hr => ?_) h1 h2 h
      have hk1 : 0 < k := by omega
      rw [hPos_one, show hPos k = X ⟨k, hk1⟩ from hPos_pnat ⟨k, hk1⟩,
        show hPos j = X ⟨j, by omega⟩ from hPos_pnat ⟨j, by omega⟩] at hr
      refine pair_ne_mul_single (a := 1) (b := ⟨k, hk1⟩) (c := ⟨j, by omega⟩) ⟨?_, ?_⟩ r hr
      · intro h; have := congrArg PNat.val h; simp at this; omega
      · intro h; have := congrArg PNat.val h; simp at this; omega
    obtain ⟨hin, hord⟩ := hook_step (lo := lo) (mul_ne_zero hf1 hfk)
      (compositionMap_ne_zero hη (hPos_ne_zero j)) hfg hNR hNH hℓR hℓH
      (Subalgebra.pow_mem _ (sign_mem_supported hε) _) hNRl hNHl hℓRl hℓHl hind hinf hrow
      (by simpa [Ψ] using hhook)
    refine ⟨hin, ?_⟩
    rw [hord, hmulo, ihord, hord1]
    ring

end SkewRibbonPeriod
