-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Corner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Corner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Corner.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Pack

/-!
# The core determinant of a mixed source from its corner

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` and `ph:activation`
(`sec:comparison`).  With `Δ = ∂_{h_S} e` the top coefficient of the source and `ε = sM` the
sorting sign of the block matrix `M`:

* `corner_adj`: `adj M` at the column of value `0` and the port row equals `ε Δ`;
* `lamKt_zero`: at `t = 0`, `k_t = det (core M) = ε Δ`;
* `lamKt_ne`: at `t ≠ 0`, `k_t · det G_0 = - ε · det G_t · Δ`, where `G_0` is `G_t` with the
  column of value `0` replaced by the column of value `t`.

Both right-hand sides involve only the window lists and `Δ`, so `k_t` is common to two sources that
agree on the windows and have the same top coefficient.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open SkewGluing Matrix SkewCoframeRigidity.Coframe Endpoints

/-! ### The adjugate at the port over `Λ` -/

section Port

variable {γ κ β : Type*} [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ] [DecidableEq κ]
  [DecidableEq β]

theorem lamCore_map (M : Matrix (MxI γ κ β) (MxI γ κ β) Lambda) :
    mxCore ((algebraMap Lambda (FractionRing Lambda)).mapMatrix M) =
      (algebraMap Lambda (FractionRing Lambda)).mapMatrix (lamCore M) := by
  ext x y; rfl

/-- The port entry of the adjugate is the determinant of the core. -/
theorem adj_lam_port_port (M : Matrix (MxI γ κ β) (MxI γ κ β) Lambda) (hN : (lamCore M).det ≠ 0) :
    adjugate M (Sum.inr ()) (Sum.inr ()) = (lamCore M).det := by
  set φ := algebraMap Lambda (FractionRing Lambda) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective Lambda (FractionRing Lambda)
  apply hinj
  have h0 : (mxCore (φ.mapMatrix M)).det ≠ 0 := by
    rw [lamCore_map, ← RingHom.map_det]
    intro h
    exact hN (hinj (h.trans (map_zero φ).symm))
  have := adjugate_portBordered (mxCore (φ.mapMatrix M))
    (fun x => (φ.mapMatrix M) (Sum.inl x) (Sum.inr ()))
    (fun y => (φ.mapMatrix M) (Sum.inr ()) (Sum.inl y))
    ((φ.mapMatrix M) (Sum.inr ()) (Sum.inr ())) h0
  rw [← eq_portBordered_mx (φ.mapMatrix M), ← RingHom.map_adjugate] at this
  have h1 : φ (adjugate M (Sum.inr ()) (Sum.inr ())) = (mxCore (φ.mapMatrix M)).det :=
    (congrFun (congrFun this (Sum.inr ())) (Sum.inr ())).trans rfl
  rw [h1, lamCore_map, ← RingHom.map_det]

/-- Cramer's rule at the port, over `Λ`. -/
theorem adj_lam_port_core (M : Matrix (MxI γ κ β) (MxI γ κ β) Lambda) (hN : (lamCore M).det ≠ 0)
    (y : MxJ γ κ β) :
    adjugate M (Sum.inl y) (Sum.inr ()) =
      -((lamCore M).updateCol y (fun x => M (Sum.inl x) (Sum.inr ()))).det := by
  set φ := algebraMap Lambda (FractionRing Lambda) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective Lambda (FractionRing Lambda)
  apply hinj
  have h0 : (mxCore (φ.mapMatrix M)).det ≠ 0 := by
    rw [lamCore_map, ← RingHom.map_det]
    intro h
    exact hN (hinj (h.trans (map_zero φ).symm))
  have := adj_portBordered_inl_inr (mxCore (φ.mapMatrix M))
    (fun x => (φ.mapMatrix M) (Sum.inl x) (Sum.inr ()))
    (fun y => (φ.mapMatrix M) (Sum.inr ()) (Sum.inl y))
    ((φ.mapMatrix M) (Sum.inr ()) (Sum.inr ())) h0 y
  rw [← eq_portBordered_mx (φ.mapMatrix M), ← RingHom.map_adjugate] at this
  have h1 : φ (adjugate M (Sum.inl y) (Sum.inr ())) =
      -((mxCore (φ.mapMatrix M)).updateCol y
        (fun x => (φ.mapMatrix M) (Sum.inl x) (Sum.inr ()))).det :=
    this
  rw [h1, map_neg, RingHom.map_det]
  congr 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, updateCol_apply, mxCore, Matrix.of_apply,
    lamCore]
  split_ifs <;> rfl

end Port

/-! ### The blocks over `Λ` -/

section Blocks

variable {γ κ β : Type*} [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ] [DecidableEq κ]
  [DecidableEq β]

/-- The private block `N` over `Λ`. -/
noncomputable def lamN (ρ c : MxI γ κ β → ℤ) : Matrix κ κ Lambda :=
  Matrix.of fun i j => hh (ρ (Sum.inl (Sum.inl (Sum.inr i))) - c (Sum.inl (Sum.inl (Sum.inr j))))

/-- The low block `G_t` over `Λ`. -/
noncomputable def lamG (ρ c : MxI γ κ β → ℤ) : Matrix β β Lambda :=
  Matrix.of fun i j => hh (ρ (Sum.inl (Sum.inr i)) - c (Sum.inl (Sum.inr j)))

/-- The block `G_t` with its column of value `0` replaced by the column of value `t`. -/
noncomputable def lamG0 (ρ c : MxI γ κ β → ℤ) (t : ℤ) : Matrix β β Lambda :=
  Matrix.of fun i j => hh (ρ (Sum.inl (Sum.inr i)) -
    (if c (Sum.inl (Sum.inr j)) = 0 then t else c (Sum.inl (Sum.inr j))))

theorem lamKt_blocks {ρ c : MxI γ κ β → ℤ}
    (hkg : ∀ m g, ρ (Sum.inl (Sum.inl (Sum.inr m))) < c (Sum.inl (Sum.inl (Sum.inl g))))
    (hbl : ∀ b (y : γ ⊕ κ), ρ (Sum.inl (Sum.inr b)) < c (Sum.inl (Sum.inl y))) :
    lamKt ρ c = (lamH ρ c).det * (lamN ρ c).det * (lamG ρ c).det :=
  det_core_blocks (lamCore (lamM ρ c))
    (fun m g => SkewGluing.hh_of_neg (by have := hkg m g; omega))
    (fun b y => SkewGluing.hh_of_neg (by have := hbl b y; omega))

end Blocks

/-! ### The corner -/

section Corner

variable {μ : MarkedInner} {s t : ℤ}

theorem rho_le_top (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
    (i : MxI (mxG μ) (mxK μ) (mxB μ)) :
    mxRho μ i ≤ μ.period + μ.width ∧ (mxRho μ i = μ.period + μ.width → i = Sum.inr ()) := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, -⟩ := mixedWords hl hc hph
  rcases i with ((g | m) | b) | ⟨⟩
  · have := rho_gam hl hc hph g; exact ⟨by omega, fun h => by omega⟩
  · have := rho_kap hl hc hph m; exact ⟨by omega, fun h => by omega⟩
  · have := rho_low hl hc hph b; exact ⟨by omega, fun h => by omega⟩
  · exact ⟨(rho_port (μ := μ)).le, fun _ => rfl⟩

theorem col_nonneg (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
    (j : MxI (mxG μ) (mxK μ) (mxB μ)) : 0 ≤ mxColV μ s t j := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, -⟩ := mixedWords hl hc hph
  rcases j with ((g | m) | b) | ⟨⟩
  · have := col_gam hl hc hph g; omega
  · have := col_kap hl hc hph m; omega
  · have := col_low hl hc hph b; omega
  · rw [col_port]; omega

theorem exists_col_zero (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t) :
    ∃ y, mxColV μ s t y = 0 := by
  have hE := hl.1.1
  have := (mxColV_range hl hc hph 0).mpr
  obtain ⟨y, hy⟩ := this ((mem_betaY_iff_Yw hE 0).mpr ⟨le_rfl, by
    have := span_pos hE; omega, Yw_zero _⟩)
  exact ⟨y, hy⟩

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

/-- **The corner entry of the adjugate.** -/
theorem corner_adj (P : MxPack μ s t) : ∃ y, mxColV μ s t y = 0 ∧
    adjugate (lamM (mxRho μ) (mxColV μ s t)) y (Sum.inr ()) =
      (P.sM : Lambda) * dh (cornerIdx (cellProfile μ.E).2) (cellSchur μ.E) := by
  have hE := hl.1.1
  obtain ⟨y0, hy0⟩ := exists_col_zero hl hc hph
  have hinj := mxColV_inj hl hc hph
  set D := dh (cornerIdx (cellProfile μ.E).2) with hD
  have hdet := valMat_det_perm hE (mxRho μ) (mxColV μ s t) P.er P.ec P.her P.hec
  have hS : ((cornerIdx (cellProfile μ.E).2 : ℕ+) : ℤ) = μ.period + μ.width := by
    rw [cornerIdx_coe, ← span_eq_xi_zero hE]; exact (period_span hl).2
  have h1 : D (lamM (mxRho μ) (mxColV μ s t)).det =
      ∑ i, ∑ j, D (lamM (mxRho μ) (mxColV μ s t) i j) *
        cof (lamM (mxRho μ) (mxColV μ s t)) i j := derivation_det D _
  have h2 : D (lamM (mxRho μ) (mxColV μ s t)).det = (P.sM : Lambda) * D (cellSchur μ.E) := by
    have : (lamM (mxRho μ) (mxColV μ s t)).det = (P.sM : Lambda) * cellSchur μ.E := hdet
    rw [this, Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, smul_eq_mul]
    ring
  have h3 : ∑ i, ∑ j, D (lamM (mxRho μ) (mxColV μ s t) i j) *
        cof (lamM (mxRho μ) (mxColV μ s t)) i j =
      cof (lamM (mxRho μ) (mxColV μ s t)) (Sum.inr ()) y0 := by
    rw [Finset.sum_eq_single (Sum.inr ())]
    · rw [Finset.sum_eq_single y0]
      · simp only [lamM, Matrix.of_apply, hD, dh_hh, hS, hy0, rho_port, sub_zero, if_true, one_mul]
      · intro j _ hj
        have hpos : 0 < mxColV μ s t j :=
          lt_of_le_of_ne (col_nonneg hl hc hph j) (fun h => hj (hinj (h.symm.trans hy0.symm)))
        simp only [lamM, Matrix.of_apply, hD, dh_hh, hS, rho_port]
        rw [if_neg (by omega), zero_mul]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have h4 := rho_le_top hl hc hph i
      have h5 := col_nonneg hl hc hph j
      have h6 : mxRho μ i < μ.period + μ.width := lt_of_le_of_ne h4.1 (fun h => hi (h4.2 h))
      simp only [lamM, Matrix.of_apply, hD, dh_hh, hS]
      rw [if_neg (by omega), zero_mul]
    · simp
  refine ⟨y0, hy0, ?_⟩
  rw [← cof_eq_adjugate, ← h3, ← h1, h2]

/-- The determinant of the core is nonzero. -/
theorem lamKt_ne_zero (P : MxPack μ s t) : lamKt (mxRho μ) (mxColV μ s t) ≠ 0 := by
  set φ := algebraMap Lambda (FractionRing Lambda) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective Lambda (FractionRing Lambda)
  obtain ⟨hH, hN, hG⟩ := mxBlocks_ne_zero hl hc hph
  have hB := P.vals.blocks hH hN hG (mxDetM_ne_zero hl hc hph)
  have h0 := hB.core_ne
  rw [lamM_map, lamCore_map, ← RingHom.map_det] at h0
  intro h
  apply h0
  unfold lamKt at h
  rw [h, map_zero]

/-- **`k_t` at `t = 0`.** -/
theorem lamKt_zero (P : MxPack μ s t) (ht : t = 0) :
    lamKt (mxRho μ) (mxColV μ s t) =
      (P.sM : Lambda) * dh (cornerIdx (cellProfile μ.E).2) (cellSchur μ.E) := by
  obtain ⟨y, hy, hadj⟩ := corner_adj hl hc hph P
  have hinj := mxColV_inj hl hc hph
  have hyp : y = Sum.inr () := hinj (hy.trans (by rw [col_port, ht]))
  subst hyp
  rw [adj_lam_port_port _ (lamKt_ne_zero hl hc hph P)] at hadj
  exact hadj

/-- **`k_t` at `t ≠ 0`.** -/
theorem lamKt_ne (P : MxPack μ s t) (ht : t ≠ 0) :
    lamKt (mxRho μ) (mxColV μ s t) * (lamG0 (mxRho μ) (mxColV μ s t) t).det =
      -(P.sM : Lambda) * (lamG (mxRho μ) (mxColV μ s t)).det *
        dh (cornerIdx (cellProfile μ.E).2) (cellSchur μ.E) := by
  obtain ⟨y, hy, hadj⟩ := corner_adj hl hc hph P
  have hinj := mxColV_inj hl hc hph
  obtain ⟨ht0, hts, hsv, hv1, hvr, -⟩ := mixedWords hl hc hph
  have hne := lamKt_ne_zero hl hc hph P
  have hkg := P.vals.kg_lt
  have hbl := P.vals.bl_lt
  obtain ⟨b0, rfl⟩ : ∃ b0, y = Sum.inl (Sum.inr b0) := by
    rcases y with ((g | m) | b) | ⟨⟩
    · have := col_gam hl hc hph g; omega
    · have := col_kap hl hc hph m; omega
    · exact ⟨b, rfl⟩
    · rw [col_port] at hy; omega
  rw [adj_lam_port_core _ hne] at hadj
  set X := (lamCore (lamM (mxRho μ) (mxColV μ s t))).updateCol (Sum.inr b0)
      (fun x => lamM (mxRho μ) (mxColV μ s t) (Sum.inl x) (Sum.inr ())) with hX
  have hkg' : ∀ m g, X (Sum.inl (Sum.inr m)) (Sum.inl (Sum.inl g)) = 0 := by
    intro m g
    rw [hX, updateCol_ne (by simp)]
    show hh (mxRho μ (Sum.inl (Sum.inl (Sum.inr m))) -
      mxColV μ s t (Sum.inl (Sum.inl (Sum.inl g)))) = 0
    exact SkewGluing.hh_of_neg (by have := hkg m g; omega)
  have hbl' : ∀ b y, X (Sum.inr b) (Sum.inl y) = 0 := by
    intro b y
    rw [hX, updateCol_ne (by simp)]
    show hh (mxRho μ (Sum.inl (Sum.inr b)) - mxColV μ s t (Sum.inl (Sum.inl y))) = 0
    exact SkewGluing.hh_of_neg (by have := hbl b y; omega)
  have eH : (Matrix.of fun i j : mxG μ => X (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))) =
      lamH (mxRho μ) (mxColV μ s t) := by
    ext i j
    rw [hX, Matrix.of_apply, updateCol_ne (by intro h; cases h)]
    rfl
  have eN : (Matrix.of fun i j : mxK μ => X (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j))) =
      lamN (mxRho μ) (mxColV μ s t) := by
    ext i j
    rw [hX, Matrix.of_apply, updateCol_ne (by intro h; cases h)]
    rfl
  have eG : (Matrix.of fun i j : mxB μ => X (Sum.inr i) (Sum.inr j)) =
      lamG0 (mxRho μ) (mxColV μ s t) t := by
    ext i j
    rw [hX, Matrix.of_apply]
    simp only [updateCol_apply, lamCore, lamM, lamG0, Matrix.of_apply, Sum.inr.injEq]
    by_cases hj : j = b0
    · subst hj
      rw [if_pos rfl, if_pos hy, col_port]
    · rw [if_neg hj, if_neg]
      intro h0; exact hj (Sum.inr.inj (Sum.inl.inj (hinj (h0.trans hy.symm))))
  have hupd : X.det = (lamH (mxRho μ) (mxColV μ s t)).det * (lamN (mxRho μ) (mxColV μ s t)).det *
        (lamG0 (mxRho μ) (mxColV μ s t) t).det := by
    rw [det_core_blocks X hkg' hbl', eH, eN, eG]
  rw [hupd] at hadj
  rw [lamKt_blocks hkg hbl]
  linear_combination (lamG (mxRho μ) (mxColV μ s t)).det * (-hadj)

end Corner

end SkewRibbonRecognition.Comparison
