-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/TopUnit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/TopUnit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/TopUnit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.TopFeas
import SkewRibbonPeriod.Coincident.Clock.MarkedUnit
import SkewRibbonPeriod.Coincident.Clock.PrivateUnit

/-!
# The top matrix is nonsingular at one physical specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "the marked block ... is nonzero", "every private
block ... is nonzero".

`marked_block_chart` identifies the marked block of the top matrix, in a band-preserving pairing,
with the bordered band matrix `chartMatV`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix BandLists MarkedChart Finset Contacts

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **The marked block of the top matrix is the bordered band matrix.** -/
theorem marked_block_chart {A L g u τ κ : ℕ} {n : ℕ} {P : Profile n} {φ : Lambda}
    {Jv Kv : ℕ → Fin (κ + 1) → ℕ} (ML : MarkedLists A L g u P φ τ κ Jv Kv)
    (hu : u < g) (ρ κ' : Fin (n + 1) → ℕ) (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ j, P.zeta j = κ' j)
    (hρle : ∀ i, ρ i ≤ L * g + u) (hκle : ∀ i, κ' i ≤ L * g + u)
    (hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L)
    (e : Fin (n + 1) ≃ Fin (n + 1)) (hmark : ∀ i, κ' (e i) % g ≤ u ↔ ρ i % g ≤ u)
    (lo x : ℕ → K) :
    ∃ (eR eC : (Fin (L + 1) × Fin (κ + 1)) ⊕ Unit ≃
        {i : Fin (n + 1) // splitBand g u L ρ i = Fin.last L}),
      (((Matrix.of fun i j => topE g u lo x (ρ i) (κ' (e j))).submatrix id id).toSquareBlock
          (splitBand g u L ρ) (Fin.last L)).submatrix eR eC =
        chartMatV g u L τ Jv Kv lo x := by
  obtain ⟨hτ0, hτu, hJa, hKa, hlt, hov, hJu, hJ0, hK0, hdet, hmid, hbot, hKτ, htop, hJτ, hcap⟩ :=
    ML
  have hKu : ∀ a t, Kv a t ≤ u := fun a t => by have := hlt a t; have := hJu a t; omega
  have hρinj : Function.Injective ρ := fun i i' h =>
    P.xi_strictAnti.injective (by rw [hρ, hρ, h])
  have hκinj : Function.Injective κ' := fun i i' h =>
    P.zeta_strictAnti.injective (by rw [hκ, hκ, h])
  have rows := fun {x : ℕ} (hx : x ≤ L * g + u) =>
    marked_rows_iff (P := P) (Jv := Jv) hu hτu hJu (fun a h1 h2 d hd => (hmid a h1 h2 d hd).1)
      (fun d hd => (hbot d hd).1) (fun d hd => (htop d hd).1) hx
  have cols := fun {x : ℕ} (hx : x ≤ L * g + u) =>
    marked_cols_iff (P := P) (Kv := Kv) hu hτu hKu (fun a h1 h2 d hd => (hmid a h1 h2 d hd).2)
      (fun d hd => (hbot d hd).2) (fun d hd => (htop d hd).2) hx
  have hRw : ∀ i, ((ρ i : ℕ) : ℤ) ∈ Finset.univ.image P.xi :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hρ i⟩
  have hCw : ∀ i, ((κ' i : ℕ) : ℤ) ∈ Finset.univ.image P.zeta :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hκ i⟩
  have hsl : ∀ i, splitBand g u L ρ i = Fin.last L ↔ ρ i % g ≤ u :=
    fun i => splitBand_eq_last ρ i (hbdρ i)
  obtain ⟨eR, heR⟩ := exists_equiv_of_range
    (ι := {i : Fin (n + 1) // splitBand g u L ρ i = Fin.last L}) (f := fun i => ρ i.1)
    (F := rowBetaV (n := Fin (κ + 1)) g L τ Jv)
    (fun i i' h => Subtype.ext (hρinj h))
    (rowBetaV_injective hu hτu (fun a => (hJa a).injective) hJu hJτ)
    (fun i => (rows (hρle i.1)).mp ⟨hRw i.1, (hsl i.1).mp i.2⟩)
    (fun p => by
      obtain ⟨hm, hr⟩ := (rows (rowBetaV_le hτu hJu p)).mpr ⟨p, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      have e1 : ρ i = rowBetaV g L τ Jv p := by rw [hρ] at hi; exact_mod_cast hi
      exact ⟨⟨i, (hsl i).mpr (by rw [e1]; exact hr)⟩, e1⟩)
  obtain ⟨eC, heC⟩ := exists_equiv_of_range
    (ι := {i : Fin (n + 1) // splitBand g u L ρ i = Fin.last L}) (f := fun i => κ' (e i.1))
    (F := colBetaV (n := Fin (κ + 1)) g τ Kv L)
    (fun i i' h => Subtype.ext (e.injective (hκinj h)))
    (colBetaV_injective hu hτu (fun a => (hKa a).injective) hKu hKτ)
    (fun i => (cols (hκle _)).mp ⟨hCw _, (hmark i.1).mpr ((hsl i.1).mp i.2)⟩)
    (fun q => by
      obtain ⟨hm, hr⟩ := (cols (colBetaV_le hτu hKu q)).mpr ⟨q, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      have e1 : κ' i = colBetaV g τ Kv L q := by rw [hκ] at hi; exact_mod_cast hi
      refine ⟨⟨e.symm i, (hsl _).mpr ?_⟩, by simp only [Equiv.apply_symm_apply]; exact e1⟩
      rw [← hmark, Equiv.apply_symm_apply, e1]; exact hr)
  refine ⟨eR, eC, ?_⟩
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, id, chartMatV]
  rw [heR p, heC q]


section Unit

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

theorem sdet_ne_of_pos {R C : Finset ℤ} {hr : ℤ → ℝ}
    (h : 0 < (-1 : ℝ) ^ seta R C * sdet hr R C) : sdet hr R C ≠ 0 := by
  intro h0; rw [h0, mul_zero] at h; exact lt_irrefl _ h

/-- **The top matrix is nonsingular at the physical specialization.**  For the profile data of a
reader source there is a finite family of feasible sorted minors such that every generator `hr`
making them nonzero gives the band setup and a nonsingular top matrix at `loS hr u`, `xS`. -/
theorem top_unit_family (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n) (v : ℤ × ℤ)
    (ρ κ' : Fin (n + 1) → ℕ) {φ : Lambda} {τ κ : ℕ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ}
    (hSv : S = translate v P.cells) (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ j, P.zeta j = κ' j)
    (ML : MarkedLists A L g u P φ τ κ Jv Kv) :
    ∃ F : Finset (Finset ℤ × Finset ℤ), (∀ q ∈ F, Feas q.1 q.2) ∧
      ∀ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) → (∀ q ∈ F, sdet hr q.1 q.2 ≠ 0) →
        BandSetup hr g u L τ κ Jv Kv φ ∧
          IsUnit (Matrix.of fun i j => topE g u (loS hr u) xS (ρ i) (κ' j)).det := by
  classical
  have hu2 := hR.width_two
  have hug := hR.width_lt
  have hg : 0 < g := by omega
  have hL : 0 < L := by
    have := hR.outer_two; have := hR.A_two; rw [hR.L_eq]; positivity
  obtain ⟨hS, -, -, -, hsing⟩ := hR.heights
  have SH0 := source_seamHeights hSv hR.heights hu2 hL hR.span_eq
  have hρN : ρ = natXi P := funext fun i => by
    have := natXi_eq P i; rw [hρ] at this; exact_mod_cast this
  have hκN : κ' = natZeta P := funext fun i => by
    have := natZeta_eq P i; rw [hκ] at this; exact_mod_cast this
  have SH : SeamHeights ρ κ' g u L := by rw [hρN, hκN]; exact SH0
  have hρinj := SH.ρinj
  have hκinj := SH.κinj
  have hρle := SH.ρle
  have hκle : ∀ i, κ' i ≤ L * g + u := fun i => (SH.κlt i).le
  have hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L := fun i h => private_band_lt hug (hρle i) h
  have hbdκ : ∀ i, ¬ κ' i % g ≤ u → κ' i / g < L := fun i h => private_band_lt hug (hκle i) h
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    rw [← hR.span_eq, hSv, span_translate, Profile.span_cells]
  have hsing' : ∀ b < L, IsSingletonAt (translate v P.cells) ((u + b * g : ℕ) : ℤ) ∧
      IsSingletonAt (translate v P.cells) ((((b + 1) * g - 1 : ℕ)) : ℤ) := fun b hb => by
    rw [← hSv]; exact hsing b (by rw [hR.span_div]; exact hb)
  have hpr := private_count_profile P v g u L hug hsp hsing' ρ κ' hρ hκ
  have hmk := marked_card_eq g u L ρ κ' hbdρ hbdκ hpr
  -- the feasible family
  have hτ0 := ML.tau_pos
  have hτu := ML.tau_lt
  have hJanti : ∀ a, StrictAnti ((fun t => ((Jv a t : ℕ) : ℤ))) := fun a =>
    fun s t h => by dsimp only; exact_mod_cast ML.J_anti a h
  have hKanti : ∀ a, StrictAnti ((fun t => ((Kv a t : ℕ) : ℤ))) := fun a =>
    fun s t h => by dsimp only; exact_mod_cast ML.K_anti a h
  have hov : ∀ a, ∀ i : Fin κ, ((Kv a i.castSucc : ℕ) : ℤ) ≤ ((Jv a i.succ : ℕ) : ℤ) :=
    fun a i => by exact_mod_cast ML.overlap a i
  have fPort : Feas (portRows (Jv 0)) (portCols (Kv 0)) :=
    port_feas (hJanti 0) (hKanti 0) (hov 0)
  have fCapR : Feas (insert (τ : ℤ) (portRows (Jv L))) (allCols (Kv L)) := by
    have := caprow_feas (hJanti L) (hKanti L) (hov L) (τ := (τ : ℤ))
      (by
        simp only [mem_image, mem_univ, true_and, Function.comp_apply, not_exists]
        intro i h; exact ML.JL_ne _ (by exact_mod_cast h))
      (by simp [ML.K_last L])
    exact this
  have fCapL : Feas (allRows (Jv 0)) (insert (τ : ℤ) (portCols (Kv 0))) := by
    have := capcol_feas (hJanti 0) (hKanti 0) (hov 0) (τ := (τ : ℤ))
      (by
        simp only [mem_image, mem_univ, true_and, Function.comp_apply, not_exists]
        intro i h; exact ML.K0_ne _ (by exact_mod_cast h))
      (by simp [ML.J_zero 0]; omega)
    exact this
  have fPriv : ∀ b < L, Feas (privRes ρ g u b) (privRes κ' g u b) := fun b hb =>
    feas_private_window ρ κ' hug hρinj hκinj (SH.sing b hb).1 (SH.sing b hb).2
      (fun t _ h2 => SH.pos t (by
        have : (b + 1) * g - 1 < L * g + u := by
          have := Nat.mul_le_mul_right g (show b + 1 ≤ L by omega); omega
        omega))
  set F : Finset (Finset ℤ × Finset ℤ) :=
    {(portRows (Jv 0), portCols (Kv 0)), (insert (τ : ℤ) (portRows (Jv L)), allCols (Kv L)),
      (allRows (Jv 0), insert (τ : ℤ) (portCols (Kv 0)))} ∪
      (Finset.range L).image (fun b => (privRes ρ g u b, privRes κ' g u b)) with hF
  have hFfeas : ∀ q ∈ F, Feas q.1 q.2 := by
    intro q hq
    rw [hF, Finset.mem_union] at hq
    rcases hq with hq | hq
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact fPort
      · exact fCapR
      · exact fCapL
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      exact fPriv b (Finset.mem_range.mp hb)
  refine ⟨F, hFfeas, fun hr hneg ne => ?_⟩
  have BS : BandSetup hr g u L τ κ Jv Kv φ :=
    { hneg := hneg
      hug := hug
      hu := by omega
      hL := hL
      ok := fun a => ⟨ML.J_anti a, ML.K_anti a, ML.K_lt a, ML.overlap a, ML.J_le a, ML.J_zero a,
        ML.K_last a⟩
      det_eq := ML.det_eq
      tau_pos := hτ0
      tau_lt := hτu
      K0_ne := ML.K0_ne
      JL_ne := ML.JL_ne
      port := ne _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      capR := ne _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      capL := ne _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) }
  refine ⟨BS, ?_⟩
  -- the determinant
  obtain ⟨e, ε, hε, he, hdet⟩ := det_split_exposed g u L hg (loS hr u) xS ρ κ' hbdρ hbdκ hmk hpr
    (Equiv.refl (Fin (n + 1)))
  have hmark : ∀ i, κ' (e i) % g ≤ u ↔ ρ i % g ≤ u := fun i => by
    rw [← splitBand_eq_last κ' (e i) (hbdκ _), ← splitBand_eq_last ρ i (hbdρ _), he]
  have hM : (Matrix.of fun i j => topE g u (loS hr u) xS (ρ i) (κ' j)).det =
      ε * (((Matrix.of fun i j => topE g u (loS hr u) xS (ρ i) (κ' j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) (Fin.last L)).det *
          ∏ k : Fin L, (((Matrix.of fun i j => topE g u (loS hr u) xS (ρ i) (κ' j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) k.castSucc).det := by
    rw [← hdet]; simp
  rw [hM]
  have hsl : ∀ (k : Fin L) (f : Fin (n + 1) → ℕ) (hbd : ∀ i, ¬ f i % g ≤ u → f i / g < L)
      (i : Fin (n + 1)), splitBand g u L f i = k.castSucc ↔
        (¬ f i % g ≤ u ∧ f i / g = L - 1 - k) := fun k f hbd i =>
    splitBand_eq_of_lt f i k.castSucc (by simp) (hbd i)
  have priv : ∀ k : Fin L, (((Matrix.of fun i j => topE g u (loS hr u) xS (ρ i) (κ' j)).submatrix
      id e).toSquareBlock (splitBand g u L ρ) k.castSucc).det ≠ 0 := by
    intro k
    have hkL : (k : ℕ) < L := k.2
    have hbL : L - 1 - (k : ℕ) < L := by omega
    have hρm : ∀ s : {i // splitBand g u L ρ i = k.castSucc},
        ¬ ρ s.1 % g ≤ u ∧ ρ s.1 / g = L - 1 - k := fun s => (hsl k ρ hbdρ s.1).mp s.2
    have hκm : ∀ s : {i // splitBand g u L ρ i = k.castSucc},
        ¬ κ' (e s.1) % g ≤ u ∧ κ' (e s.1) / g = L - 1 - k := fun s =>
      (hsl k κ' hbdκ _).mp (by rw [he]; exact s.2)
    have himgR : (Finset.univ.image fun s : {i // splitBand g u L ρ i = k.castSucc} =>
        ((ρ s.1 % g : ℕ) : ℤ)) = privRes ρ g u (L - 1 - k) := by
      ext y
      simp only [privRes, mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨s.1, hρm s, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, (hsl k ρ hbdρ i).mpr hi⟩, rfl⟩
    have himgC : (Finset.univ.image fun s : {i // splitBand g u L ρ i = k.castSucc} =>
        ((κ' (e s.1) % g : ℕ) : ℤ)) = privRes κ' g u (L - 1 - k) := by
      ext y
      simp only [privRes, mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨e s.1, hκm s, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨e.symm i, ?_⟩, by simp⟩
        rw [← he (e.symm i), e.apply_symm_apply]
        exact (hsl k κ' hbdκ i).mpr hi
    have hs : sdet hr (Finset.univ.image fun s : {i // splitBand g u L ρ i = k.castSucc} =>
        ((ρ s.1 % g : ℕ) : ℤ)) (Finset.univ.image fun s :
          {i // splitBand g u L ρ i = k.castSucc} => ((κ' (e s.1) % g : ℕ) : ℤ)) ≠ 0 := by
      rw [himgR, himgC]
      exact ne _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨L - 1 - k, Finset.mem_range.mpr hbL, rfl⟩))
    have := private_det_ne hr hneg (g := g) (u := u) hg (by omega)
      (fun s : {i // splitBand g u L ρ i = k.castSucc} => ρ s.1)
      (fun s => κ' (e s.1)) (a := L - 1 - k) (fun s => (hρm s).2) (fun s => (hκm s).2)
      (fun s t h => Subtype.ext (privRes_inj ρ g (u) _ hρinj (hρm s) (hρm t) h))
      (fun s t h => Subtype.ext (e.injective (privRes_inj κ' g u _ hκinj (hκm s) (hκm t) h)))
      hs
    exact this
  have hmarked : (((Matrix.of fun i j => topE g u (loS hr u) xS (ρ i) (κ' j)).submatrix
      id e).toSquareBlock (splitBand g u L ρ) (Fin.last L)).det ≠ 0 := by
    obtain ⟨eR, eC, hsub⟩ := marked_block_chart ML hug ρ κ' hρ hκ hρle hκle hbdρ e hmark
      (loS hr u) xS
    have hd := marked_det_ne BS
    set Mb := (((Matrix.of fun i j => topE g u (loS hr u) xS (ρ i) (κ' j)).submatrix
      id e).toSquareBlock (splitBand g u L ρ) (Fin.last L)) with hMb
    have e1 : Mb.submatrix eR eC = (Mb.submatrix id (eR.symm.trans eC)).submatrix eR eR := by
      ext p q; simp
    have e2 : Mb.submatrix eR eC = chartMatV g u L τ Jv Kv (loS hr u) xS := hsub
    rw [e2] at e1
    rw [e1, Matrix.det_submatrix_equiv_self, Matrix.det_permute'] at hd
    intro h0; apply hd; rw [h0]; simp
  refine (IsUnit.mul ?_ (IsUnit.mk0 _ hmarked)).mul
    (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun k _ => priv k))
  rcases hε with rfl | rfl <;> simp

end Unit

end SkewRibbonPeriod
