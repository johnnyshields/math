/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryPairAssemble
import SkewRibbonRecognition.Cofaces.LandingThetaOrd

/-!
# The G-side target of an active ordinary pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: the first response
`F_{1,G_j} = (∑_{x ∈ X_J} cf_x h_{x-(j-δ)}) / cf_{r+s}` vanishes identically when `j - δ` is a
column of `J`, because the left coframe annihilates the columns of the profile
(`cfK_relation_det`).  By skew symmetry of the first matrix a nonzero `PG` entry therefore has
`j - δ ∉ Y_J`.

* `landingF₁_inr_zero_of_mem`: `F₁(G_g) = 0` when `g - δ ∈ Y_J`, `v < g - δ`.
* `ordinary_active_G_target`: a nonzero `PG` entry has `g - δ ∉ Y_J`, given skew symmetry.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData}

theorem landingF₁_inr_zero_of_mem {s t : ℤ} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) (hg : (L.μ.width : ℤ) < g.val - L.δ)
    (hY : g.val - L.δ ∈ betaY L.μ.E) : landingF₁ L s.toNat t.toNat σ (.inr g) = 0 := by
  rw [landingF₁_inr_closed hc hW hph σ g hg]
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hY
  have hw : (0 : ℤ) ≤ L.μ.width := by positivity
  have hne : m ≠ Fin.last _ := by
    rintro rfl
    rw [Profile.zeta_last] at hm
    omega
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
  have h := cfK_relation_det (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2
    (base_rotate_det_ne_zero hc hW hph) k
  have hβ : betaX L.μ.E = Finset.univ.image (cellProfile L.μ.E).2.xi := rfl
  rw [hβ, ← hm, h]
  simp

theorem ordinary_active_G_target {s t : ℕ} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hg : (L.μ.width : ℤ) < g.val - L.δ)
    (hskew : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inl p) =
      -firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g))
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    g.val - L.δ ∉ betaY L.μ.E := by
  intro hY
  apply hne
  have h0 := landingF₁_inr_zero_of_mem (s := (s : ℤ)) (t := (t : ℤ)) hc hW hph σ g hg hY
  simp only [Int.toNat_natCast] at h0
  have : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inl p) = 0 := by
    unfold firstMatrix
    rw [h0]
    exact map_zero _
  rw [this] at hskew
  exact neg_eq_zero.mp hskew.symm

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The empty-finer identities from the ordinary pair at the phases `(0, 0)`.**  With
`v = 0` and `δ = -w`, the conjuncts of `OrdinaryPairRat` at `s = t = 0` are the conjuncts of
`EmptyFirstResponse`. -/
theorem emptyConj_of_ordinaryPairRat {L : LandingData} (hw0 : L.μ.width = 0)
    {jk : Fin (cellProfile L.μ.E).1} {jk' : Fin (cellProfile L.μ.rotate.E).1} {i : ℤ}
    (h : OrdinaryPairRat L.μ 0 0 L.δ jk jk' i) :
    properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk ∧
      0 < i ∧ 0 < properCols (cellProfile L.μ.E).2 jk ∧
      (∀ x, (cellProfile L.μ.E).2.xi x ≠ i) ∧ (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i) ∧
      (∃ σ : ℚ,
        cofaceG (cellProfile L.μ.rotate.E).2 jk' =
          (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
        cofaceP (cellProfile L.μ.rotate.E).2 i =
          (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i) ∧
      i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w := by
  obtain ⟨h1, -, h3, -, h5, -, ⟨σ, hG, hP⟩, -, -, h10, h11, h12⟩ := h
  have hδ : L.δ = -(L.w : ℤ) := by
    unfold LandingData.δ
    rw [hw0]
    simp
  have e : ((L.μ.width : ℤ) - ((0 : ℤ)) - ((0 : ℤ))) = 0 := by rw [hw0]; simp
  rw [e] at h1
  rw [e] at h5
  rw [e] at hP
  rw [e] at h12
  simp only [add_zero] at h1 h5 hP
  refine ⟨h1, by rw [hw0] at h10; simpa using h10, by rw [hw0] at h11; simpa using h11, h3, h5,
    ⟨σ, hG, hP⟩, ?_⟩
  rw [hw0] at h12
  simp at h12
  omega

end SkewRibbonRecognition
