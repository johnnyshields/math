-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ZRightData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ZRightData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ZRightData.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpCoframeMatch
import SkewRibbonRecognition.Cofaces.TwoCopyActualNorm

/-!
# The right coframe of `Z` at a private column, from an extended solution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: for any solution
`g` of the extended system on `ampRows`, supported on `ampCols μ t t`, the right null vector of
the bordered two-copy matrix is `g` on the first two periods and `(v₀)_o = g 0 + [t = 0]`.  The right
coframe of `Z` at the column `r + c`, `c` a private column, is `g (r + c) / (g 0 + [t = 0])`, and
`(v₀)_o · g_t = 1`.

* `zRight`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hW hca hph

theorem zRight (g : ℤ → FractionRing Lambda) (hg0 : ∀ y, y ∉ ampCols μ t t → g y = 0)
    (hgeq : ∀ x ∈ ampRows μ s, letterOf Endpoints.fracLetters (x - t) +
      ∑ y ∈ ampCols μ t t, g y * letterOf Endpoints.fracLetters (x - y) = 0) :
    (g 0 + (if t = 0 then 1 else 0)) * mixedGt (twoCopy μ) t = 1 ∧
    ∀ c ∈ ordCm μ, ∃ jZ : Fin (cellProfile (twoCopy μ)).1,
      properCols (cellProfile (twoCopy μ)).2 jZ = μ.period + c ∧
      cofaceG (cellProfile (twoCopy μ)).2 jZ =
        g (μ.period + c) / (g 0 + (if t = 0 then 1 else 0)) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  obtain ⟨er, ec, her, hec, hsub, uA, uB, uK, o, τ, ho0, hτN, ho', hτ', hvo, hwτ, hR, hL, hprodR, -⟩ :=
    ordinary_twoCopy_coframes_norm hl hW hca hph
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
  refine ⟨hno ▸ hprodR, fun c hc => ?_⟩
  obtain ⟨k, hk⟩ := exists_decList (ordCm μ) (card_ordCm hl hW hca hph) hc
  set x : (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) :=
    Sum.inr (Sum.inr k) with hx
  have hκx : κ (Sum.inl (Sum.inl x)) = μ.period + c := by
    simp only [hκ, tcCol, hx, Sum.elim_inl, Sum.elim_inr]
    rw [hk]
  have hne : ec (Sum.inl (Sum.inl x)) ≠ Fin.last _ := by
    intro h
    have := hec (Sum.inl (Sum.inl x))
    rw [h, Profile.zeta_last, hκx] at this
    have hcm := (mem_ordCm.mp hc).1
    omega
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hne
  refine ⟨j, ?_, ?_⟩
  · simp only [properCols]
    rw [hj, hec, hκx]
  · rw [← coframeVec_frac_eq P j, hR j x hj.symm, hno, hv0 (Sum.inl x)]
    simp only [hvg, hκx]

end SkewRibbonRecognition
