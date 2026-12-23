-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpCoframeMatch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpCoframeMatch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpCoframeMatch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpZFlags
import SkewRibbonRecognition.Cofaces.AmpFixedSolve

/-!
# The chart vector is the right coframe of `Z` below `2r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the solution of the
extended system over the fraction field of `Λ` (rows `ampRows`, columns `ampCols μ t t`) is the
null vector `v₀ = (-D₂⁻¹ b, 1)` of the bordered two-copy matrix, read through the reindexings
`tcRow`, `tcCol`.  By `ordinary_twoCopy_coframes` the right coframe of `Z` on the first two
periods is `(v₀)_x / (v₀)_o`.

* `ampChart_coframe`: there is a vector `g` solving the extended system with
  `g(0) + [t = 0] ≠ 0`, and on every column of the first two periods the coframe entry of `Z`
  is `g(column) / (g(0) + [t = 0])`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hW hca hph

/-- **The chart vector is the right coframe of `Z` on the first two periods.** -/
theorem ampChart_coframe :
    ∃ g : ℤ → FractionRing Lambda,
      (∀ y, y ∉ ampCols μ t t → g y = 0) ∧
      (∀ x ∈ ampRows μ s, letterOf Endpoints.fracLetters (x - t) +
        ∑ y ∈ ampCols μ t t, g y * letterOf Endpoints.fracLetters (x - y) = 0) ∧
      (g 0 + (if t = 0 then 1 else 0) ≠ 0) ∧
      ∃ er ec : OrdIdx μ ≃ Fin ((cellProfile (twoCopy μ)).1 + 1),
        (∀ x, (cellProfile (twoCopy μ)).2.xi (er x) = tcRow μ s x) ∧
        (∀ x, (cellProfile (twoCopy μ)).2.zeta (ec x) = tcCol μ t x) ∧
        ∀ (j : Fin (cellProfile (twoCopy μ)).1) x,
          ec (Sum.inl (Sum.inl x)) = j.castSucc →
          coframeVecOf Endpoints.fracLetters (betaDiagramOf (cellProfile (twoCopy μ)).2) j =
            g (tcCol μ t (Sum.inl (Sum.inl x))) / (g 0 + (if t = 0 then 1 else 0)) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  have hdet : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
      (jtK (fun k => letterOf Endpoints.fracLetters k) ξ ζ).det ≠ 0 :=
    fun {k} {ξ ζ} h1 h2 h3 => det_letterMatrix_ne_zero h1 h2 h3
  have ht : t ∈ betaY μ.E :=
    (mem_betaY_iff_Yw hJ t).mpr ⟨ht0, by omega, (ordWords hl hW hca hph).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨g, hg0, hgeq, hgne⟩ :=
    fixed_solution_amp (fun k => letterOf Endpoints.fracLetters k) hdet hl hW hca hph ht
  obtain ⟨er, ec, her, hec, hsub, uA, uB, uK, o, τ, ho0, hτN, ho', hτ', hvo, hwτ, hR, hL⟩ :=
    ordinary_twoCopy_coframes hl hW hca hph
  set ρ := tcRow μ s with hρ
  set κ := tcCol μ t with hκ
  set P := (cellProfile (twoCopy μ)).2 with hP
  set Dm := twoCopyBlocks (fromBlocks (valA Endpoints.fracLetters ρ κ) 0
      (valX Endpoints.fracLetters ρ κ) (valB Endpoints.fracLetters ρ κ))
      (valD₁ Endpoints.fracLetters ρ κ) (valE₂ Endpoints.fracLetters ρ κ)
      (valE₁ Endpoints.fracLetters ρ κ) (valK₀ Endpoints.fracLetters ρ κ) with hDm
  set bb := valb Endpoints.fracLetters ρ κ with hbb
  have hunit : IsUnit Dm.det := by
    rw [hDm, det_two_copy_blocks, det_fromBlocks_zero₁₂]
    exact ((uA.mul uB).pow 2).mul uK
  -- entries of `Dm`
  have hentry : ∀ x y, Dm x y = letterOf Endpoints.fracLetters (ρ (Sum.inl x) - κ (Sum.inl y)) := by
    intro x y
    have := congrFun (congrFun hsub (Sum.inl x)) (Sum.inl y)
    simp only [Matrix.submatrix_apply, fullMatrixOf, Matrix.of_apply, betaDiagramOf, her, hec,
      bordered, fromBlocks_apply₁₁] at this
    exact this.symm
  -- the vector
  set vg : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card))
      ⊕ Fin (ordBp μ).card) → FractionRing Lambda := fun x => g (κ (Sum.inl x)) with hvg
  have hsol : Dm *ᵥ vg = -bb := by
    ext x
    have hrow : ρ (Sum.inl x) ∈ ampRows μ s := by
      rw [ampRows_eq_betaX_twoCopy hl hW hca hph, ← tcRow_range hl hW hca hph]
      refine ⟨⟨_, rfl⟩, fun he => ?_⟩
      have : ρ (Sum.inl x) = ρ (Sum.inr ()) := by rw [he]; rfl
      exact Sum.inl_ne_inr (tcRow_injective hl hW hca hph this)
    have := hgeq _ hrow
    have himg : (Finset.univ.image fun y => κ (Sum.inl y)) = ampCols μ t t := by
      ext e
      rw [ampCols_eq_betaY_twoCopy hl hW hca hph, ← tcCol_range hl hW hca hph]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨⟨_, rfl⟩, fun he => ?_⟩
        have : κ (Sum.inl y) = κ (Sum.inr ()) := by rw [he]; rfl
        exact Sum.inl_ne_inr (tcCol_injective hl hW hca hph this)
      · rintro ⟨⟨(y | u), rfl⟩, hne⟩
        · exact ⟨y, rfl⟩
        · exact absurd rfl hne
    rw [← himg, Finset.sum_image (fun a _ b _ hab =>
      Sum.inl_injective (tcCol_injective hl hW hca hph hab))] at this
    simp only [Matrix.mulVec, dotProduct, hentry, hvg, Pi.neg_apply, hbb, valb]
    have e : ρ (Sum.inl x) - κ portIdx = ρ (Sum.inl x) - t := rfl
    rw [e]
    rw [eq_neg_iff_add_eq_zero, add_comm]
    convert this using 2
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hv0 : ∀ x, borderRight Dm bb (Sum.inl x) = vg x := by
    intro x
    have h1 : Dm⁻¹ *ᵥ (Dm *ᵥ vg) = vg := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    rw [hsol, Matrix.mulVec_neg] at h1
    simp only [borderRight, Sum.elim_inl, Pi.neg_apply]
    rw [← h1]; simp
  have hno : borderRight Dm bb o = g 0 + (if t = 0 then 1 else 0) := by
    rcases ho' with rfl | ⟨a, rfl⟩
    · have ht' : t = 0 := by
        have := ho0; simp only [hκ, tcCol, portIdx, Sum.elim_inr] at this; omega
      rw [if_pos ht']
      have : g 0 = 0 := hg0 0 (fun hm => by
        have := (ampCols_eq_betaY_twoCopy hl hW hca hph 0).mp hm; omega)
      rw [this, zero_add]; rfl
    · have ht' : t ≠ 0 := by
        intro h
        have : κ (firstIdx (Sum.inl a)) = κ portIdx := by
          rw [ho0]; simp only [hκ, tcCol, portIdx, Sum.elim_inr]; omega
        exact absurd (tcCol_injective hl hW hca hph this) (by simp [firstIdx, portIdx])
      rw [if_neg ht', add_zero]
      have := hv0 (Sum.inl (Sum.inl (Sum.inl a)))
      rw [show (firstIdx (Sum.inl a) : OrdIdx μ) = Sum.inl (Sum.inl (Sum.inl (Sum.inl a))) from rfl,
        this]
      simp only [hvg]
      rw [show κ (Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) = 0 from ho0]
  refine ⟨g, hg0, hgeq, hno ▸ hvo, er, ec, her, hec, fun j x hx => ?_⟩
  rw [hR j x hx, hno, hv0 (Sum.inl x)]

end SkewRibbonRecognition
