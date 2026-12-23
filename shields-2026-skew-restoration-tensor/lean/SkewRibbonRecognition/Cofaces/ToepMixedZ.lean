-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedZRecords
import SkewRibbonRecognition.Cofaces.ToepMixedLam
import SkewRibbonRecognition.Cofaces.EmptyToepCoframe
import SkewRibbonRecognition.Cofaces.TwoCopyNorm

/-!
# The coframes of the mixed two-copy diagram over the letters of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: `coframes_twoCopy_d`,
`coframes_twoCopy_d_inv` and `Z_right_coframe_lower` over the fraction field of `Λ` with the
letters `fracLetters`, the nonvanishing of the baseline determinant and of the proper determinant
coming from the interlaced Jacobi-Trudi determinants over `Λ`.

* `baselineΛ_ne_zero`, `letterOf_fracΛ`.
* `coframes_twoCopy_dΛ`, `coframes_twoCopy_d_invΛ`, `Z_right_coframe_lowerΛ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

theorem letterOf_fracΛ : letterOf Endpoints.fracLetters = hΛ := by
  funext k; exact (hΛ_eq_letterOf k).symm

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem baselineΛ_ne_zero {m : ℕ} (hX : (mixRows ω).card = m) (hY : (mixCols ω s t).card = m) :
    (jtG hΛ (decEnum (mixRows ω) hX) (decEnum (mixCols ω s t) hY)).det ≠ 0 := by
  obtain rfl : m = (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) +
      ((ordBm ω).card + (ordBp ω).card)) := hX.symm.trans (mixRows_card hl hc hph)
  have e := det_baseline hΛ hΛ_neg ω.period ω.width (ordBp ω) (mixCs ω s t) (ordBm ω) (ordCm ω)
    rfl (card_mixCs hl hc hph) rfl (card_ordBm_eq_ordCm hl hc hph).symm
    (by obtain ⟨hr, hsp⟩ := period_span hl; omega)
    (by obtain ⟨hr, hsp⟩ := period_span hl; have := hl.2.2.1; unfold MarkedInner.IsNarrow at this; omega)
    (ordBp_bounds (ω := ω)) (mixCs_bounds hl hc hph) (ordBm_bounds (ω := ω))
    (ordCm_bounds (ω := ω)) (mixRows_card hl hc hph) hY
  have hne := mul_ne_zero (pow_ne_zero 3 (detA_gen hΛ (fun {k} {ξ ζ} => hΛ_detK) hl hc hph))
    (pow_ne_zero 2 (detC_gen hΛ (fun {k} {ξ ζ} => hΛ_detK) hl hc hph))
  exact fun h0 => hne (by rw [← e]; exact h0)

theorem coframes_twoCopy_dΛ {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧
      Function.Injective cB ∧ IsUnit (jtLab (letterOf Endpoints.fracLetters) P.xi cB).det ∧
      (jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t)).det ≠ 0 ∧
      (∀ j : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        (jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t)).adjugate
          (e.symm (Fin.last n)) 0 ≠ 0 ∧
        coframeVecOf Endpoints.fracLetters (betaDiagramOf P) j =
          (jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t)).adjugate (e.symm j.castSucc) 0 /
            (jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t)).adjugate
              (e.symm (Fin.last n)) 0) ∧
      (∀ i : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        (jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t)).adjugate
          (e.symm (Fin.last n)) 0 ≠ 0 ∧
        leftVecOf Endpoints.fracLetters (betaDiagramOf P) i =
          (jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t)).adjugate
              (e.symm (Fin.last n)) i.succ /
            (jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t)).adjugate
              (e.symm (Fin.last n)) 0) := by
  have hZc : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hXset : betaX (twoCopy ω) = Finset.univ.image P.xi := by
    ext k; rw [mem_betaX_profile hP]; simp
  have hX : (mixRows ω).card = n + 1 := by
    rw [← betaX_twoCopy_d_eq hl hc hph, hXset, Finset.card_image_of_injective _ P.xi_strictAnti.injective]
    simp
  have hY : (mixCols ω s t).card = n + 1 := by
    rw [← hX, mixRows_card hl hc hph, mixCols_card hl hc hph]
  have hxi : P.xi = decEnum (mixRows ω) hX := by
    refine decEnum_eq_of_strictAnti _ _ _ P.xi_strictAnti fun i => ?_
    rw [← betaX_twoCopy_d_eq hl hc hph, mem_betaX_profile hP]; exact ⟨i, rfl⟩
  obtain ⟨α, hα⟩ := exists_decEnum (mixCols ω s t) hY (x := 2 * ω.period + s) (by
    unfold mixCols mixCs
    simp only [Finset.mem_union, mem_image_add, Finset.mem_insert]
    left; left; ring)
  set cB := decEnum (mixCols ω s t) hY with hcB
  have hcBinj : Function.Injective cB := (decEnum_strictAnti _ _).injective
  have htm := t_notMem_mixCols hl hc hph
  have hcZinj : Function.Injective (Function.update cB α t) := by
    intro a b hab
    by_cases ha : a = α <;> by_cases hb : b = α
    · rw [ha, hb]
    · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      have hm : cB b ∈ mixCols ω s t := decEnum_mem (mixCols ω s t) hY b
      rw [← hab] at hm
      exact absurd hm htm
    · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      have hm : cB a ∈ mixCols ω s t := decEnum_mem (mixCols ω s t) hY a
      rw [hab] at hm
      exact absurd hm htm
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hcBinj hab
  have hmem : ∀ j, ∃ i, P.zeta i = Function.update cB α t j := by
    intro j
    by_cases hj : j = α
    · subst hj
      rw [Function.update_self]
      have : t ∈ betaY (twoCopy ω) := by
        rw [betaY_twoCopy_d_eq hl hc hph]; exact Finset.mem_insert_self _ _
      exact (mem_betaY_profile hP t).mp this
    · rw [Function.update_of_ne hj]
      have : cB j ∈ betaY (twoCopy ω) := by
        rw [betaY_twoCopy_d_eq hl hc hph]
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, decEnum_mem _ _ j⟩)
        intro h; apply hj; apply hcBinj; rw [h, ← hα]
      exact (mem_betaY_profile hP _).mp this
  have hT : IsUnit (properMatrixOf Endpoints.fracLetters (betaDiagramOf P)).det :=
    Endpoints.properDet_frac_isUnit (Endpoints.betaDiagramOf_connected P)
  have hF : (fullMatrixOf Endpoints.fracLetters (betaDiagramOf P)).det ≠ 0 := by
    change schurOf Endpoints.fracLetters (betaDiagramOf P) ≠ 0
    rw [Endpoints.schurOf_frac]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (Endpoints.schurOf_lambda_ne_zero _)
  have hdetZ : (jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t)).det ≠ 0 := by
    obtain ⟨e0, he0⟩ := exists_equiv_of_col_labels (betaDiagramOf P).col (Function.update cB α t)
      hcZinj hmem
    have hM : jtLab (letterOf Endpoints.fracLetters) P.xi (Function.update cB α t) =
        (fullMatrixOf Endpoints.fracLetters (betaDiagramOf P)).submatrix id e0 := by
      ext i k
      simp only [jtLab, fullMatrixOf, Matrix.of_apply, Matrix.submatrix_apply, id]
      rw [he0 k]
      rfl
    rw [hM, Matrix.det_permute']
    exact mul_ne_zero (by simp) hF
  refine ⟨hX, hY, cB, α, rfl, hxi, hα, hcBinj, ?_, hdetZ, fun j => ?_, fun i => ?_⟩
  · have : jtLab (letterOf Endpoints.fracLetters) P.xi cB = jtG hΛ (decEnum (mixRows ω) hX) cB := by
      rw [letterOf_fracΛ, hxi]; rfl
    rw [this]
    exact isUnit_iff_ne_zero.mpr (baselineΛ_ne_zero hl hc hph hX hY)
  · obtain ⟨e, he, h⟩ := coframeVecOf_label Endpoints.fracLetters (betaDiagramOf P) (Function.update cB α t) hcZinj hmem hT j
    exact ⟨e, he, h⟩
  · obtain ⟨e, he, h⟩ := leftVecOf_label Endpoints.fracLetters (betaDiagramOf P) (Function.update cB α t) hcZinj hmem hT i
    exact ⟨e, he, h⟩

theorem coframes_twoCopy_d_invΛ {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧
      ∀ hf : ((jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters (P.xi i - t)) α ≠ 0,
      let B := jtLab (letterOf Endpoints.fracLetters) P.xi cB
      let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (FractionRing Lambda) :=
        (B⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters (P.xi i - t)) α • B⁻¹ -
          vecMulVec (B⁻¹ *ᵥ (fun i => letterOf Endpoints.fracLetters (P.xi i - t)) - Pi.single α 1)
            (Pi.single α 1 ᵥ* B⁻¹)
      (∀ j : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        Q (e.symm (Fin.last n)) 0 ≠ 0 ∧
        coframeVecOf Endpoints.fracLetters (betaDiagramOf P) j =
          Q (e.symm j.castSucc) 0 / Q (e.symm (Fin.last n)) 0) ∧
      (∀ i : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        Q (e.symm (Fin.last n)) 0 ≠ 0 ∧
        leftVecOf Endpoints.fracLetters (betaDiagramOf P) i =
          Q (e.symm (Fin.last n)) i.succ / Q (e.symm (Fin.last n)) 0) := by
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, hinj, hB, -, hco, hleft⟩ := coframes_twoCopy_dΛ hl hc hph hP
  refine ⟨hX, hY, cB, α, hcB, hxi, hα, fun hf => ?_⟩
  have hadj := adjugate_jtLab_update (letterOf Endpoints.fracLetters) P.xi cB α t hB hf
  have hdet : (jtLab (letterOf Endpoints.fracLetters) P.xi cB).det ≠ 0 := hB.ne_zero
  refine ⟨fun j => ?_, fun i => ?_⟩
  · obtain ⟨e, he, hne, h⟩ := hco j
    refine ⟨e, he, ?_, ?_⟩
    · rw [hadj] at hne
      simp only [Matrix.smul_apply, smul_eq_mul] at hne
      exact fun h0 => hne (by rw [h0, mul_zero])
    rw [h, hadj]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hdet]
  · obtain ⟨e, he, hne, h⟩ := hleft i
    refine ⟨e, he, ?_, ?_⟩
    · rw [hadj] at hne
      simp only [Matrix.smul_apply, smul_eq_mul] at hne
      exact fun h0 => hne (by rw [h0, mul_zero])
    rw [h, hadj]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hdet]

theorem Z_right_coframe_lowerΛ {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧ α.val < (ordBp ω).card ∧
      ∀ hf : ((jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters (P.xi i - t)) α ≠ 0,
      ∀ j : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        ((ordBp ω).card ≤ (e.symm j.castSucc).val →
          (e.symm (Fin.last n) = α →
            coframeVecOf Endpoints.fracLetters (betaDiagramOf P) j =
              -(((jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters (P.xi i - t))
                (e.symm j.castSucc))) ∧
          (e.symm (Fin.last n) ≠ α →
            coframeVecOf Endpoints.fracLetters (betaDiagramOf P) j =
              ((jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters (P.xi i - t))
                (e.symm j.castSucc) /
              ((jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters (P.xi i - t))
                (e.symm (Fin.last n)))) := by
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, H⟩ := coframes_twoCopy_d_invΛ hl hc hph hP
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have ha0 : 0 < (ordBp ω).card := by
    rw [card_ordBp_eq_mixCp hl hc hph]; omega
  have hfilt : ((mixCols ω s t).filter (2 * ω.period ≤ ·)).card = (ordBp ω).card :=
    card_filter_two_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
  have hαlt : α.val < (ordBp ω).card := by
    obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
    have := (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) α).mp (by
      rw [← hcB, hα]; omega)
    rwa [hfilt] at this
  refine ⟨hX, hY, cB, α, hcB, hxi, hα, hαlt, fun hf j => ?_⟩
  obtain ⟨hall, -⟩ := H hf
  obtain ⟨e, he, hQ, hco⟩ := hall j
  refine ⟨e, he, fun hcj => ?_⟩
  have hdet := baselineΛ_ne_zero hl hc hph hX hY
  have hB0 : ∀ c : Fin (n + 1), (ordBp ω).card ≤ c.val →
      (jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ c 0 = 0 := by
    intro c hcc
    have := mixBaseline_inv_zero_two hl hc hph hΛ hΛ_neg hX hY hdet c 0 hcc (by simpa using ha0)
    rw [hxi, hcB, letterOf_fracΛ]
    exact this
  set B := jtLab (letterOf Endpoints.fracLetters) P.xi cB with hBdef
  set bt : Fin (n + 1) → (FractionRing Lambda) := fun i => letterOf Endpoints.fracLetters (P.xi i - t) with hbt
  set c := e.symm j.castSucc with hcdef
  set d := e.symm (Fin.last n) with hddef
  have hco' : coframeVecOf Endpoints.fracLetters (betaDiagramOf P) j = zQ B bt α c 0 / zQ B bt α d 0 := hco
  have hQ' : zQ B bt α d 0 ≠ 0 := hQ
  have hcα : c ≠ α := fun h => by rw [h] at hcj; omega
  have hQc : zQ B bt α c 0 = -((B⁻¹ *ᵥ bt) c * B⁻¹ α 0) :=
    Q_col_lower B bt α c 0 hcα (hB0 c hcj)
  refine ⟨fun hdα => ?_, fun hdα => ?_⟩
  · have hQd : zQ B bt α d 0 = B⁻¹ α 0 := by rw [hdα]; exact Q_col_alpha B bt α 0
    rw [hQd] at hQ'
    rw [hco', hQc, hQd, neg_div, mul_div_assoc, div_self hQ', mul_one]
  · have hda : (ordBp ω).card ≤ d.val := by
      by_contra hlt
      push_neg at hlt
      have hk : (ordBp ω).card < n + 1 := by
        have h1 := mixRows_card hl hc hph
        rw [hX] at h1
        have h2 := card_ordBp_eq_mixCp hl hc hph
        omega
      set k : Fin (n + 1) := ⟨(ordBp ω).card, hk⟩ with hkdef
      have hkα : k ≠ α := fun h => by have := congrArg Fin.val h; simp [hkdef] at this; omega
      have hk2 : cB k < 2 * ω.period := by
        by_contra hge
        push_neg at hge
        have := (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) k).mp (by rw [← hcB]; exact hge)
        rw [hfilt] at this
        simp [hkdef] at this
      have hd2 : 2 * ω.period ≤ cB d := by
        rw [hcB]
        exact (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) d).mpr (by rw [hfilt]; exact hlt)
      have hz1 := he k
      have hz2 := he d
      rw [Function.update_of_ne hkα] at hz1
      rw [Function.update_of_ne hdα] at hz2
      have hlast : e d = Fin.last n := by simp [hddef]
      have := P.zeta_strictAnti.antitone (Fin.le_last (e k))
      rw [hz1, ← hlast, hz2] at this
      omega
    have hdα' : d ≠ α := hdα
    have hQd : zQ B bt α d 0 = -((B⁻¹ *ᵥ bt) d * B⁻¹ α 0) := Q_col_lower B bt α d 0 hdα (hB0 d hda)
    rw [hQd] at hQ'
    have hX0 : B⁻¹ α 0 ≠ 0 := fun h0 => hQ' (by rw [h0, mul_zero, neg_zero])
    have hd0 : (B⁻¹ *ᵥ bt) d ≠ 0 := fun h0 => hQ' (by rw [h0, zero_mul, neg_zero])
    rw [hco', hQc, hQd, neg_div_neg_eq, mul_div_mul_right _ _ hX0]

omit hl hc hph in
theorem hf_of_dets {K : Type*} [Field K] {m : ℕ} (B : Matrix (Fin m) (Fin m) K) (b : Fin m → K)
    (α : Fin m) (hB : IsUnit B.det) (hupd : (B.updateCol α b).det ≠ 0) : (B⁻¹ *ᵥ b) α ≠ 0 := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.cramer_eq_adjugate_mulVec,
    Matrix.cramer_apply, smul_eq_mul]
  obtain ⟨u, hu⟩ := hB
  rw [← hu, Ring.inverse_unit]
  exact mul_ne_zero u⁻¹.ne_zero hupd

/-- **`f = (r₀)_α ≠ 0`**: the value at the replaced column of the baseline solve is nonzero over
the letters of `Λ`. -/
theorem Z_f_ne_zero {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧
      ((jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ *ᵥ
        fun i => letterOf Endpoints.fracLetters (P.xi i - t)) α ≠ 0 := by
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, hinj, hB, hupd, -⟩ := coframes_twoCopy_dΛ hl hc hph hP
  refine ⟨hX, hY, cB, α, hcB, hxi, hα, hf_of_dets _ _ α hB ?_⟩
  rwa [← jtLab_update]

/-- **The right coframe of `Z` at a column of a lower copy, from the baseline solution `g`.**  If
`g` is supported on `mixCols` and solves the baseline rows, then at a labelled column `c` of index at
least `|X_W|` the coframe of `Z` is `g (c_B c)` when the last column of `Z` is the replaced one, and
`g (c_B c) / g (c_B d)` when the last column is the baseline column `d`. -/
theorem Z_right_coframe_g {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩)
    (g : ℤ → FractionRing Lambda) (hg0 : ∀ y, y ∉ mixCols ω s t → g y = 0)
    (hrow : ∀ x ∈ mixRows ω, hΛ (x - t) + ∑ y ∈ mixCols ω s t, g y * hΛ (x - y) = 0) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧ α.val < (ordBp ω).card ∧
      g (2 * ω.period + s) ≠ 0 ∧
      ∀ j : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        ((ordBp ω).card ≤ (e.symm j.castSucc).val →
          (e.symm (Fin.last n) = α → cofaceG P j = g (cB (e.symm j.castSucc))) ∧
          (e.symm (Fin.last n) ≠ α →
            cofaceG P j = g (cB (e.symm j.castSucc)) / g (cB (e.symm (Fin.last n))))) := by
  classical
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, hαlt, H⟩ := Z_right_coframe_lowerΛ hl hc hph hP
  subst hcB
  obtain ⟨hX2, hY2, cB2, α2, hcB2, hxi2, hα2, hinj2, hB, hupd, -⟩ :=
    coframes_twoCopy_dΛ hl hc hph hP
  subst hcB2
  have hαα : α2 = α := hinj2 (by rw [hα2, hα])
  subst hαα
  have hf := hf_of_dets _ _ α2 hB (by rwa [← jtLab_update])
  have hsol : (fun j => g (decEnum (mixCols ω s t) hY2 j)) =
      -((jtLab (letterOf Endpoints.fracLetters) P.xi (decEnum (mixCols ω s t) hY2))⁻¹ *ᵥ
        fun i => letterOf Endpoints.fracLetters (P.xi i - t)) := by
    refine eq_neg_inv_of_row_equations _ hB _ _ ?_
    funext i
    have hxr : P.xi i ∈ mixRows ω := by
      rw [← betaX_twoCopy_d_eq hl hc hph]
      exact (mem_betaX_profile hP _).mpr ⟨i, rfl⟩
    have h1 := hrow _ hxr
    have hcol : ∑ y ∈ mixCols ω s t, g y * hΛ (P.xi i - y) =
        ∑ j, g (decEnum (mixCols ω s t) hY2 j) * hΛ (P.xi i - decEnum (mixCols ω s t) hY2 j) :=
      (sum_decEnum (mixCols ω s t) hY2 (fun y => g y * hΛ (P.xi i - y))).symm
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, jtLab, Matrix.of_apply,
      letterOf_fracΛ]
    rw [hcol] at h1
    rw [add_comm]
    refine Eq.trans ?_ h1
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsol' : ∀ c, g (decEnum (mixCols ω s t) hY2 c) = -(((jtLab (letterOf Endpoints.fracLetters) P.xi
      (decEnum (mixCols ω s t) hY2))⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters (P.xi i - t)) c) :=
    fun c => by simpa using congrFun hsol c
  have hgα : g (2 * ω.period + s) ≠ 0 := by
    rw [← hα, hsol']
    exact neg_ne_zero.mpr hf
  refine ⟨hX, hY2, _, α2, rfl, hxi, hα, hαlt, hgα, fun j => ?_⟩
  obtain ⟨e, he, H2⟩ := H hf j
  refine ⟨e, he, fun hc' => ⟨fun hlast => ?_, fun hlast => ?_⟩⟩
  · rw [← coframeVec_frac_eq, (H2 hc').1 hlast, hsol']
  · rw [← coframeVec_frac_eq, (H2 hc').2 hlast, hsol', hsol', neg_div_neg_eq]

end Z

end SkewRibbonRecognition
