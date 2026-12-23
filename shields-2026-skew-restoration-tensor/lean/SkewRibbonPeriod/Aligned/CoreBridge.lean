-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/CoreBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CoreBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/CoreBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.InitialForm
import SkewRibbonPeriod.Core.CoreZeroFree
import SkewRibbonPeriod.Core.CoreSlotsA
import SkewGluing.Irreducibility

/-!
# The zero-free core diagram and the deleted-beta board

Supports `lem:distinct-leading` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

For a connected diagram `S` with profile `P` and a core `coreDiagram S` with profile `R`, the row
beta set of `R` is the row beta set of `P` minus the common betas, and the column beta set of `R`
is the column beta set of `P` minus the common betas.  Consequently the skew Schur function of
the core is the retained determinant `retDetH` of the board `(P.ξ, P.ζ)`, and the initial
ordinary-degree form of `s_S` is, up to sign, `s_{core S}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation SkewJacobiNegative MarkedInnerFacts

section Sets

variable {n m : ℕ}

theorem wordA_of_cells {S : Diagram} {P : SkewClassInflation.Profile n} {u : ℤ × ℤ}
    (h : S = translate u (profileCells P)) {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k < P.xi 0) :
    wordA S k = SkewClassInflation.Profile.wordA P k := by
  subst h
  rw [wordA_translate (profileCells_connected P) u hk1 (by rw [profileCells_span]; exact hk2)]
  unfold wordA
  rw [SkewClassInflation.Profile.minContent_profileCells, zero_add]
  exact SkewClassInflation.Profile.bitA_profileCells P hk1 hk2

theorem wordB_of_cells {S : Diagram} {P : SkewClassInflation.Profile n} {u : ℤ × ℤ}
    (h : S = translate u (profileCells P)) {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k < P.xi 0) :
    wordB S k = SkewClassInflation.Profile.wordB P k := by
  subst h
  rw [wordB_translate (profileCells_connected P) u hk1 (by rw [profileCells_span]; exact hk2)]
  unfold wordB
  rw [SkewClassInflation.Profile.minContent_profileCells, zero_add]
  exact SkewClassInflation.Profile.bitB_profileCells P hk1 hk2

theorem zeta_lt_xi_zero (P : SkewClassInflation.Profile n) (i : Fin (n + 1)) :
    P.zeta i < P.xi 0 := by
  have h := P.zeta_strictAnti.antitone (Fin.zero_le i)
  have hr := P.xi_sub_zeta 0
  have hp := P.r_pos 0
  omega

theorem xi_le_xi_zero (P : SkewClassInflation.Profile n) (i : Fin (n + 1)) :
    P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)

/-- The span of the core agrees with that of the diagram. -/
theorem core_xi_zero {S : Diagram} (hS : IsConnectedSkew S) {P : SkewClassInflation.Profile n}
    {u : ℤ × ℤ} (hP : S = translate u (profileCells P)) {R : SkewClassInflation.Profile m}
    {v : ℤ × ℤ} (hR : coreDiagram S = translate v (profileCells R)) : R.xi 0 = P.xi 0 := by
  have h1 := span_coreDiagram hS
  have e1 : (span (coreDiagram S) : ℤ) = R.xi 0 := by
    rw [hR, span_translate]; exact profileCells_span R
  have e2 : (span S : ℤ) = P.xi 0 := by
    rw [hP, span_translate]; exact profileCells_span P
  omega

/-- **Beta sets of the core, column side.** -/
theorem core_zeta_iff {S : Diagram} (hS : IsConnectedSkew S) {P : SkewClassInflation.Profile n}
    {u : ℤ × ℤ} (hP : S = translate u (profileCells P)) {R : SkewClassInflation.Profile m}
    {v : ℤ × ℤ} (hR : coreDiagram S = translate v (profileCells R)) (z : ℤ) :
    (∃ k, R.zeta k = z) ↔ (∃ k, P.zeta k = z) ∧ ¬ ∃ i, P.xi i = z := by
  have hN := core_xi_zero hS hP hR
  by_cases hz0 : z < 0
  · constructor
    · rintro ⟨k, hk⟩; have := R.zeta_nonneg k; omega
    · rintro ⟨⟨k, hk⟩, _⟩; have := P.zeta_nonneg k; omega
  by_cases hzN : P.xi 0 ≤ z
  · constructor
    · rintro ⟨k, hk⟩; have := zeta_lt_xi_zero R k; omega
    · rintro ⟨⟨k, hk⟩, _⟩; have := zeta_lt_xi_zero P k; omega
  push Not at hz0 hzN
  by_cases hz1 : z = 0
  · subst hz1
    constructor
    · intro _
      exact ⟨⟨Fin.last n, P.zeta_last⟩, fun ⟨i, hi⟩ => by have := P.xi_pos i; omega⟩
    · intro _; exact ⟨Fin.last m, R.zeta_last⟩
  have hz1' : 1 ≤ z := by omega
  have hspan := span_coreDiagram hS
  have hk2 : z < (span S : ℤ) := by
    have e2 : (span S : ℤ) = P.xi 0 := by
      rw [hP, span_translate]; exact profileCells_span P
    omega
  have hkN : z.toNat < span S := by omega
  have hz' : ((z.toNat : ℕ) : ℤ) = z := by omega
  have hwa := wordA_coreDiagram hS (k := z.toNat) (by omega) hkN
  have hwb := wordB_coreDiagram hS (k := z.toNat) (by omega) hkN
  unfold coreA at hwa
  unfold coreB at hwb
  rw [hz'] at hwa hwb
  rw [wordA_of_cells hR hz1' (by omega)] at hwa
  rw [wordA_of_cells hP hz1' (by omega), wordB_of_cells hP hz1' (by omega)] at hwa
  unfold SkewClassInflation.Profile.wordA SkewClassInflation.Profile.wordB at hwa
  by_cases h1 : ∃ k, R.zeta k = z <;> by_cases h2 : ∃ k, P.zeta k = z <;>
    by_cases h3 : ∃ i, P.xi i = z <;> simp [h1, h2, h3] at hwa ⊢ <;> tauto

/-- **Beta sets of the core, row side.** -/
theorem core_xi_iff {S : Diagram} (hS : IsConnectedSkew S) {P : SkewClassInflation.Profile n}
    {u : ℤ × ℤ} (hP : S = translate u (profileCells P)) {R : SkewClassInflation.Profile m}
    {v : ℤ × ℤ} (hR : coreDiagram S = translate v (profileCells R)) (z : ℤ) :
    (∃ i, R.xi i = z) ↔ (∃ i, P.xi i = z) ∧ ¬ ∃ k, P.zeta k = z := by
  have hN := core_xi_zero hS hP hR
  by_cases hz0 : z < 1
  · constructor
    · rintro ⟨k, hk⟩; have := R.xi_pos k; omega
    · rintro ⟨⟨k, hk⟩, _⟩; have := P.xi_pos k; omega
  by_cases hzN : P.xi 0 < z
  · constructor
    · rintro ⟨k, hk⟩; have := xi_le_xi_zero R k; omega
    · rintro ⟨⟨k, hk⟩, _⟩; have := xi_le_xi_zero P k; omega
  push Not at hz0 hzN
  by_cases hzt : z = P.xi 0
  · subst hzt
    constructor
    · intro _
      exact ⟨⟨0, rfl⟩, fun ⟨k, hk⟩ => by have := zeta_lt_xi_zero P k; omega⟩
    · intro _; exact ⟨0, hN⟩
  have hz2 : z < P.xi 0 := lt_of_le_of_ne hzN hzt
  have hspan := span_coreDiagram hS
  have hk2 : z < (span S : ℤ) := by
    have e2 : (span S : ℤ) = P.xi 0 := by
      rw [hP, span_translate]; exact profileCells_span P
    omega
  have hkN : z.toNat < span S := by omega
  have hz' : ((z.toNat : ℕ) : ℤ) = z := by omega
  have hwa := wordA_coreDiagram hS (k := z.toNat) (by omega) hkN
  have hwb := wordB_coreDiagram hS (k := z.toNat) (by omega) hkN
  unfold coreA at hwa
  unfold coreB at hwb
  rw [hz'] at hwa hwb
  rw [wordB_of_cells hR (by omega) (by omega)] at hwb
  rw [wordA_of_cells hP (by omega) hz2, wordB_of_cells hP (by omega) hz2] at hwb
  unfold SkewClassInflation.Profile.wordA SkewClassInflation.Profile.wordB at hwb
  by_cases h1 : ∃ k, R.xi k = z <;> by_cases h2 : ∃ k, P.zeta k = z <;>
    by_cases h3 : ∃ i, P.xi i = z <;> simp [h1, h2, h3] at hwb ⊢ <;> tauto

end Sets

section Retained

theorem strictAnti_eq_of_range {a b : ℕ} {f : Fin a → ℤ} {g : Fin b → ℤ} (hf : StrictAnti f)
    (hg : StrictAnti g) (h : Set.range f = Set.range g) :
    ∃ hab : a = b, ∀ i, f i = g (Fin.cast hab i) := by
  have h1 : Finset.univ.image f = Finset.univ.image g := by
    ext x
    have := Set.ext_iff.mp h x
    simpa using this
  have h2 := congrArg Finset.card h1
  rw [Finset.card_image_of_injective _ hf.injective,
    Finset.card_image_of_injective _ hg.injective] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  subst h2
  refine ⟨rfl, fun i => ?_⟩
  have := (StrictAnti.range_inj hf hg).mp h
  exact congrFun this i

theorem det_complete_congr {a b : ℕ} (f1 g1 : Fin a → ℤ) (f2 g2 : Fin b → ℤ) (h : a = b)
    (hf : ∀ i, f1 i = f2 (Fin.cast h i)) (hg : ∀ i, g1 i = g2 (Fin.cast h i)) :
    (Matrix.of fun i j => complete (f1 i - g1 j)).det =
      (Matrix.of fun i j => complete (f2 i - g2 j)).det := by
  subst h
  congr 1
  ext i j
  simp [hf, hg]

variable {n m : ℕ}

open Classical in
/-- **The core determinant is the retained determinant.**  For a connected diagram `S` with profile
`P` and core profile `R`: `s_{core S} = det (h_{x_i - y_j})` over the rows and columns of `P`
outside its common betas, and the core has `|Z|` fewer rows. -/
theorem core_schur_eq_retDetH {S : Diagram} (hS : IsConnectedSkew S)
    {P : SkewClassInflation.Profile n} {u : ℤ × ℤ} (hP : S = translate u (profileCells P))
    {R : SkewClassInflation.Profile m} {v : ℤ × ℤ}
    (hR : coreDiagram S = translate v (profileCells R)) :
    m + 1 = (n + 1) - (unitRows P.xi P.zeta).card ∧
      profileSchur R = retDetH P.xi P.zeta (unitRows P.xi P.zeta) := by
  set X := P.xi with hXdef
  set Y := P.zeta with hYdef
  have hX : StrictAnti X := P.xi_strictAnti
  have hY : StrictAnti Y := P.zeta_strictAnti
  set Z := unitRows X Y with hZ
  have hS' : Matched X Y Z := matched_unitRows X Y
  have hc := card_compl_image_uMap hX hY Z hS'
  have hr : Zᶜ.card = (n + 1) - Z.card := by rw [Finset.card_compl, Fintype.card_fin]
  set ρ := Zᶜ.orderEmbOfFin hr with hρ
  set γ := (Z.image (uMap X Y))ᶜ.orderEmbOfFin hc with hγ
  have hXρ : StrictAnti (fun a => X (ρ a)) := hX.comp_strictMono ρ.strictMono
  have hYγ : StrictAnti (fun a => Y (γ a)) := hY.comp_strictMono γ.strictMono
  have hrangeX : Set.range (fun a => X (ρ a)) = Set.range R.xi := by
    ext z
    simp only [Set.mem_range]
    rw [core_xi_iff hS hP hR z]
    constructor
    · rintro ⟨a, rfl⟩
      have hnot : ρ a ∉ Z := by
        exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Zᶜ hr a)
      refine ⟨⟨ρ a, rfl⟩, ?_⟩
      rintro ⟨k, hk⟩
      apply hnot
      show _ ∈ unitRows X Y
      unfold unitRows
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨k, hk⟩
    · rintro ⟨⟨i, rfl⟩, hno⟩
      have hi : i ∉ Z := by
        intro hi
        change i ∈ unitRows X Y at hi
        unfold unitRows at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨k, hk⟩ := hi
        exact hno ⟨k, hk⟩
      have : i ∈ Set.range ρ := by
        rw [hρ, Finset.range_orderEmbOfFin]; simpa using hi
      obtain ⟨a, rfl⟩ := this
      exact ⟨a, rfl⟩
  have hrangeY : Set.range (fun a => Y (γ a)) = Set.range R.zeta := by
    ext z
    simp only [Set.mem_range]
    rw [core_zeta_iff hS hP hR z]
    constructor
    · rintro ⟨a, rfl⟩
      have hnot : γ a ∉ Z.image (uMap X Y) := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ hc a)
      refine ⟨⟨γ a, rfl⟩, ?_⟩
      rintro ⟨i, hi⟩
      have hiZ : i ∈ Z := by
        show i ∈ unitRows X Y
        unfold unitRows
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨γ a, hi.symm⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨i, hiZ, ?_⟩
      apply hY.injective
      rw [Y_uMap (hS' i hiZ)]
      exact hi
    · rintro ⟨⟨j, rfl⟩, hno⟩
      have hj : j ∉ Z.image (uMap X Y) := by
        intro hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact hno ⟨i, (Y_uMap (hS' i hi)).symm⟩
      have : j ∈ Set.range γ := by
        rw [hγ, Finset.range_orderEmbOfFin]; simpa using hj
      obtain ⟨a, rfl⟩ := this
      exact ⟨a, rfl⟩
  obtain ⟨hab, hx⟩ := strictAnti_eq_of_range hXρ R.xi_strictAnti hrangeX
  obtain ⟨hab', hy⟩ := strictAnti_eq_of_range hYγ R.zeta_strictAnti hrangeY
  refine ⟨by omega, ?_⟩
  unfold retDetH
  rw [dif_pos hc]
  unfold profileSchur
  exact (det_complete_congr _ _ _ _ hab hx hy).symm

end Retained

/-- **The initial form of a connected diagram's function** (`lem:distinct-leading`, geometric
core formula): the lowest ordinary-degree component of `s_E` is `±` the function of the zero-free
core, and the lowest ordinary degree is the number of rows of the core. -/
theorem inOrd_cellSchur_core {E : Diagram} (hE : IsConnectedSkew E) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ inOrd (cellSchur E) = (ε : Lambda) * cellSchur (coreDiagram E) ∧
      ordLow (cellSchur E) = numRows (coreDiagram E) := by
  obtain ⟨n, P, u, hP⟩ := exists_profile_cells hE
  have hC : IsConnectedSkew (coreDiagram E) := coreDiagram_isConnectedSkew hE
  obtain ⟨m, R, v, hR⟩ := exists_profile_cells hC
  obtain ⟨hcard, hschur⟩ := core_schur_eq_retDetH hE hP hR
  have hsE : cellSchur E = boardDet P.xi P.zeta := by
    rw [hP, cellSchur_profileCells]; rfl
  have hsC : cellSchur (coreDiagram E) = retDetH P.xi P.zeta (unitRows P.xi P.zeta) := by
    rw [hR, cellSchur_profileCells]; exact hschur
  have hne : retDetH P.xi P.zeta (unitRows P.xi P.zeta) ≠ 0 := by
    rw [← hsC, cellSchur_of_isConnectedSkew hC]
    exact (irreducible_schur _ _).ne_zero
  obtain ⟨ho, hi⟩ := ordLow_inOrd_core P.xi_strictAnti P.zeta_strictAnti hne
  have hrows : numRows (coreDiagram E) = m + 1 := by
    rw [hR]
    have : profileCells R = (gluingProfile R).cells := rfl
    rw [this]; exact numRows_translate_cells _ _
  refine ⟨(-1) ^ (∑ i ∈ unitRows P.xi P.zeta, ((i : ℕ) + (uMap P.xi P.zeta i : ℕ))), ?_, ?_, ?_⟩
  · rcases neg_one_pow_eq_or ℤ (∑ i ∈ unitRows P.xi P.zeta, ((i : ℕ) + (uMap P.xi P.zeta i : ℕ)))
      with h | h <;> simp [h]
  · rw [hsE, hsC, hi]; simp
  · rw [hsE, ho, hrows]; omega

end SkewRibbonPeriod
