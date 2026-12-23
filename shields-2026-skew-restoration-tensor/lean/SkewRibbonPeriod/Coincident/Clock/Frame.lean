-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Frame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Frame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Frame.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.MarkedChart

/-!
# The frame of the clock trace, with the profile fixed before the specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Apply the appropriate equation to the complete
normalized marked-band quotient in `eq:marked-floor` before specializing any high variable."

`ClockEquation.chart_trace` quantifies the specialization before the profile of the source, so the
profile cannot be consulted when the specialization is chosen.  `reader_frame` fixes the profile
`(n, P, v)`, its beta lists `ρ`, `κ'`, the clock `lam` and the band lists of `reader_marked_lists`
first, and only then quantifies over specializations `(lo, x)` of the low and port variables:
at every one with nonsingular top matrix the bordered band matrix is nonsingular and the clock
trace of it vanishes.  `MarkedLists` names the conjuncts of `reader_marked_lists`.

**Differs from the paper's route.**  None; this is the order of quantifiers only.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix BandLists MarkedChart

/-- The band lists of a reader source, as `reader_marked_lists` produces them. -/
structure MarkedLists {n : ℕ} (A L g u : ℕ) (P : Profile n) (φ : Lambda) (τ κ : ℕ)
    (Jv Kv : ℕ → Fin (κ + 1) → ℕ) : Prop where
  tau_pos : 0 < τ
  tau_lt : τ < u
  J_anti : ∀ a, StrictAnti (Jv a)
  K_anti : ∀ a, StrictAnti (Kv a)
  K_lt : ∀ a t, Kv a t < Jv a t
  overlap : ∀ a (t : Fin κ), Kv a t.castSucc ≤ Jv a t.succ
  J_le : ∀ a t, Jv a t ≤ u
  J_zero : ∀ a, Jv a 0 = u
  K_last : ∀ a, Kv a (Fin.last κ) = 0
  det_eq : ∀ a, betaDet (fun t => (Jv a t : ℤ)) (fun t => (Kv a t : ℤ)) = φ
  mem_mid : ∀ a, 1 ≤ a → a < L → ∀ d : ℕ, d ≤ u →
    ((((a * g + d : ℕ) : ℤ) ∈ Finset.univ.image P.xi ↔ ∃ t, Jv a t = d) ∧
      (((a * g + d : ℕ) : ℤ) ∈ Finset.univ.image P.zeta ↔ ∃ t, Kv a t = d))
  mem_bot : ∀ d : ℕ, d ≤ u →
    (((d : ℕ) : ℤ) ∈ Finset.univ.image P.xi ↔ ∃ t, Jv 0 t = d) ∧
      (((d : ℕ) : ℤ) ∈ Finset.univ.image P.zeta ↔ (∃ t, Kv 0 t = d) ∨ d = τ)
  K0_ne : ∀ t, Kv 0 t ≠ τ
  mem_top : ∀ d : ℕ, d ≤ u →
    ((((L * g + d : ℕ) : ℤ) ∈ Finset.univ.image P.xi ↔ (∃ t, Jv L t = d) ∨ d = τ) ∧
      (((L * g + d : ℕ) : ℤ) ∈ Finset.univ.image P.zeta ↔ ∃ t, Kv L t = d))
  JL_ne : ∀ t, Jv L t ≠ τ
  cap : ∀ a, Jv a = Jv (capBand A L a) ∧ Kv a = Kv (capBand A L a)

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

/-- **The clock trace on the bordered band matrix, profile first.**  There are a profile of `S`
with beta lists `ρ`, `κ'`, band lists `J_a`, `K_a` and a clock `λ` such that, for every
specialization `(lo, x)` of the low and port variables at which the top matrix is nonsingular, the
bordered band matrix is nonsingular and its clock trace vanishes. -/
theorem reader_frame (hR : ReaderData S χ A B g u m j k L r) (hc : ClockEquation S B g r) :
    ∃ (n : ℕ) (P : Profile n) (v : ℤ × ℤ) (ρ κ' : Fin (n + 1) → ℕ) (φ : Lambda) (τ κ : ℕ)
      (Jv Kv : ℕ → Fin (κ + 1) → ℕ),
      S = translate v P.cells ∧ (∀ i, P.xi i = ρ i) ∧ (∀ j, P.zeta j = κ' j) ∧
      phaseS χ.ω = τ ∧ MarkedLists A L g u P φ τ κ Jv Kv ∧
      ∃ lam ∈ ({some ((r * g : ℕ) : ℚ), some (-((r * g : ℕ) : ℚ)), none} : Finset (Option ℚ)),
        ∀ (K : Type) [Field K] [Algebra ℚ K] (lo x : ℕ → K),
          IsUnit (Matrix.of fun i j => topE g u lo x (ρ i) (κ' j)).det →
            IsUnit (chartMatV g u L τ Jv Kv lo x).det ∧
            ∑ p, ∑ q, shiftE B g u lo x lam (rowBetaV g L τ Jv p) (colBetaV g τ Kv L q) *
              (chartMatV g u L τ Jv Kv lo x)⁻¹ q p = 0 := by
  have hu := hR.width_lt
  have hg : 0 < g := by omega
  have hB : 1 ≤ B := by have := hR.B_two; omega
  obtain ⟨hS, -, -, -, hsing⟩ := hR.heights
  obtain ⟨n, P, v, ρ, κ', hSv, hρ, hκ, lam, hlam, hcof⟩ := hc.top_cofactor hS hg (by omega)
  obtain ⟨φ, τ, κ, Jv, Kv, hτ0, hτu, hph, hJa, hKa, hlt, hov, hJu, hJ0, hK0, hdet, hmid, hbot,
    hKτ, htop, hJτ, hcap⟩ := reader_marked_lists hR P v hSv
  refine ⟨n, P, v, ρ, κ', φ, τ, κ, Jv, Kv, hSv, hρ, hκ, hph,
    ⟨hτ0, hτu, hJa, hKa, hlt, hov, hJu, hJ0, hK0, hdet, hmid, hbot, hKτ, htop, hJτ, hcap⟩,
    lam, hlam, ?_⟩
  intro K _ _ lo x hU
  -- the clock trace on the specialized top matrix
  have hKu : ∀ a t, Kv a t ≤ u := fun a t => by have := hlt a t; have := hJu a t; omega
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    rw [← hR.span_eq, hSv, span_translate, Profile.span_cells]
  have hρle : ∀ i, ρ i ≤ L * g + u := fun i => by
    have := P.xi_strictAnti.antitone (Fin.zero_le i)
    rw [hρ, hsp] at this; exact_mod_cast this
  have hκle : ∀ i, κ' i ≤ L * g + u := fun i => by
    have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 := P.xi_sub_zeta i
    have h3 := P.r_pos i
    have : (κ' i : ℤ) ≤ ((L * g + u : ℕ) : ℤ) := by rw [← hκ i, ← hsp]; omega
    exact_mod_cast this
  have hρinj : Function.Injective ρ := fun i i' h =>
    P.xi_strictAnti.injective (by rw [hρ, hρ, h])
  have hκinj : Function.Injective κ' := fun i i' h =>
    P.zeta_strictAnti.injective (by rw [hκ, hκ, h])
  have hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L := fun i h => private_band_lt hu (hρle i) h
  have hbdκ : ∀ i, ¬ κ' i % g ≤ u → κ' i / g < L := fun i h => private_band_lt hu (hκle i) h
  have hsing' : ∀ b < L, IsSingletonAt (translate v P.cells) ((u + b * g : ℕ) : ℤ) ∧
      IsSingletonAt (translate v P.cells) ((((b + 1) * g - 1 : ℕ)) : ℤ) := fun b hb => by
    rw [← hSv]; exact hsing b (by rw [hR.span_div]; exact hb)
  have hpr := private_count_profile P v g u L hu hsp hsing' ρ κ' hρ hκ
  have hmk := marked_card_eq g u L ρ κ' hbdρ hbdκ hpr
  -- the cofactor sum, specialized
  set M := Matrix.of fun i j => topE g u lo x (ρ i) (κ' j) with hM
  have hmap : (evalHn g u lo x).toRingHom.mapMatrix (topMat g ρ κ') = M :=
    evalHn_topMat g u lo x ρ κ'
  have h1 := congrArg (evalHn g u lo x) hcof
  rw [map_zero, map_sum] at h1
  simp only [map_sum, map_mul] at h1
  have h2 : ∑ i, ∑ j, shiftE B g u lo x lam (ρ i) (κ' j) * cof M i j = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [evalHn_clockEntry, ← hmap]
    congr 1
    exact (cof_map (evalHn g u lo x).toRingHom (topMat g ρ κ') i j).symm
  have h0 : M.det * ∑ i, ∑ j, shiftE B g u lo x lam (ρ i) (κ' j) * M⁻¹ j i = 0 := by
    have e := sum_cof_eq_det_mul_trace M
      (Matrix.of fun i j => shiftE B g u lo x lam (ρ i) (κ' j)) hU
    simp only [Matrix.of_apply] at e
    rw [← e]; exact h2
  have hd : M.det ≠ 0 := hU.ne_zero
  have htr0 : ∑ i, ∑ j, shiftE B g u lo x lam (ρ i) (κ' j) * M⁻¹ j i = 0 :=
    (mul_eq_zero.mp h0).resolve_left hd
  -- the trace lives on the marked block
  obtain ⟨e, hmark, hpriv, htr⟩ :=
    clock_trace_marked (B := B) hg hB lo x lam ρ κ' hbdρ hbdκ hmk hpr
  obtain ⟨hUb, htrb⟩ := htr hU
  rw [htr0] at htrb
  have htrb' := htrb.symm
  -- the marked rows and columns
  have rows := fun {x : ℕ} (hx : x ≤ L * g + u) =>
    marked_rows_iff (P := P) (Jv := Jv) hu hτu hJu (fun a h1 h2 d hd => (hmid a h1 h2 d hd).1)
      (fun d hd => (hbot d hd).1) (fun d hd => (htop d hd).1) hx
  have cols := fun {x : ℕ} (hx : x ≤ L * g + u) =>
    marked_cols_iff (P := P) (Kv := Kv) hu hτu hKu (fun a h1 h2 d hd => (hmid a h1 h2 d hd).2)
      (fun d hd => (hbot d hd).2) (fun d hd => (htop d hd).2) hx
  set R := {i : Fin (n + 1) // ρ i % g ≤ u}
  have hRw : ∀ i, ((ρ i : ℕ) : ℤ) ∈ Finset.univ.image P.xi :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hρ i⟩
  have hCw : ∀ i, ((κ' i : ℕ) : ℤ) ∈ Finset.univ.image P.zeta :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hκ i⟩
  obtain ⟨eR, heR⟩ := exists_equiv_of_range (ι := R) (f := fun i => ρ i.1)
    (F := rowBetaV (n := Fin (κ + 1)) g L τ Jv)
    (fun i i' h => Subtype.ext (hρinj h))
    (rowBetaV_injective hu hτu (fun a => (hJa a).injective) hJu hJτ)
    (fun i => (rows (hρle i.1)).mp ⟨hRw i.1, i.2⟩)
    (fun p => by
      obtain ⟨hm, hr⟩ := (rows (rowBetaV_le hτu hJu p)).mpr ⟨p, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      have e1 : ρ i = rowBetaV g L τ Jv p := by rw [hρ] at hi; exact_mod_cast hi
      exact ⟨⟨i, by rw [e1]; exact hr⟩, e1⟩)
  obtain ⟨eC, heC⟩ := exists_equiv_of_range (ι := R) (f := fun i => κ' (e i.1))
    (F := colBetaV (n := Fin (κ + 1)) g τ Kv L)
    (fun i i' h => Subtype.ext (e.injective (hκinj h)))
    (colBetaV_injective hu hτu (fun a => (hKa a).injective) hKu hKτ)
    (fun i => (cols (hκle _)).mp ⟨hCw _, (hmark i.1).mpr i.2⟩)
    (fun q => by
      obtain ⟨hm, hr⟩ := (cols (colBetaV_le hτu hKu q)).mpr ⟨q, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      have e1 : κ' i = colBetaV g τ Kv L q := by rw [hκ] at hi; exact_mod_cast hi
      refine ⟨⟨e.symm i, ?_⟩, by simp only [Equiv.apply_symm_apply]; exact e1⟩
      rw [← hmark, Equiv.apply_symm_apply, e1]; exact hr)
  set Mb := (Matrix.of fun i j => topE g u lo x (ρ i) (κ' (e j))).toSquareBlockProp
    fun i => ρ i % g ≤ u with hMb
  have hsub : Mb.submatrix eR eC = chartMatV g u L τ Jv Kv lo x := by
    ext p q
    simp only [hMb, Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, Matrix.of_apply,
      chartMatV]
    rw [heR p, heC q]
  have hdetU : IsUnit (chartMatV g u L τ Jv Kv lo x).det := by
    rw [← hsub, ← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_submatrix_equiv,
      Matrix.isUnit_iff_isUnit_det]
    exact hUb
  refine ⟨hdetU, ?_⟩
  have key := trace_submatrix Mb
    (Matrix.of fun i j : R => shiftE B g u lo x lam (ρ i.1) (κ' (e j.1))) eR eC
  rw [hsub] at key
  simp only [Matrix.submatrix_apply, Matrix.of_apply, heR, heC] at key
  rw [key]
  exact htrb'

end SkewRibbonPeriod
