/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.ZRightData
import SkewRibbonRecognition.Cofaces.AmpZFlagsH
import SkewRibbonRecognition.Cofaces.CofaceSolveUnique
import SkewRibbonRecognition.Cofaces.FinePointExists
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer

/-!
# The right coframe of `Z` at an empty finer from the extended solution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer: a vector
`g` supported on the unknown columns `ampCols μ 0 0` and solving the extended system on
`ampRows μ 0` is the right coframe of `Z`: `G_{Z, r + c} = g (r + c)` at every private column
`c ∈ C`, and the normalizer `(g 0 + 1) · mixedGt Z 0 = 1` is one.

* `zRightE`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe Matrix

variable {μ : MarkedInner}

/-- **A solution of the extended system on the rows of a profile is its right coframe**, when the
normalizing column is the zero column. -/
theorem cofaceG_of_ext_solution {n : ℕ} (P : Profile n) (g : ℤ → FractionRing Lambda)
    (A R : Finset ℤ) (hA : ∀ y, y ∈ A ↔ ((∃ i, P.zeta i = y) ∧ y ≠ 0))
    (hg0 : ∀ y, y ∉ A → g y = 0) (hR : ∀ i : Fin n, P.xi i.succ ∈ R)
    (hgeq : ∀ x ∈ R, hΛ (x - 0) + ∑ y ∈ A, g y * hΛ (x - y) = 0) (j : Fin n) :
    cofaceG P j = g (properCols P j) := by
  classical
  have h0 : g 0 = 0 := hg0 0 (fun hm => ((hA 0).mp hm).2 rfl)
  have h0not : (0 : ℤ) ∉ A := fun hm => ((hA 0).mp hm).2 rfl
  have hYc : Finset.univ.image P.zeta = insert 0 A := by
    ext y
    rw [Finset.mem_image, Finset.mem_insert, hA]
    simp only [Finset.mem_univ, true_and]
    by_cases hy : y = 0
    · subst hy; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨Fin.last _, P.zeta_last⟩⟩
    · simp [hy]
  have hdet : (jtK hΛ (properRows P) (properCols P)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)
  set Gf : ℤ → FractionRing Lambda := fun y => g y + if y = 0 then 1 else 0 with hGf
  have hGf0 : Gf 0 = 1 := by simp [hGf, h0]
  have hGfa : ∀ y ∈ A, Gf y = g y := fun y hy => by
    have : y ≠ 0 := fun h => h0not (h ▸ hy)
    simp [hGf, this]
  have hsol : ∀ i : Fin n, ∑ j : Fin (n + 1), Gf (P.zeta j) * hΛ (P.xi i.succ - P.zeta j) = 0 := by
    intro i
    have h1 := hgeq _ (hR i)
    have himg : ∑ j : Fin (n + 1), Gf (P.zeta j) * hΛ (P.xi i.succ - P.zeta j) =
        ∑ y ∈ Finset.univ.image P.zeta, Gf y * hΛ (P.xi i.succ - y) :=
      (Finset.sum_image (f := fun y => Gf y * hΛ (P.xi i.succ - y))
        fun a _ b _ hab => P.zeta_strictAnti.injective hab).symm
    have hcong : ∑ y ∈ A, Gf y * hΛ (P.xi i.succ - y) = ∑ y ∈ A, g y * hΛ (P.xi i.succ - y) :=
      Finset.sum_congr rfl fun y hy => by rw [hGfa y hy]
    rw [himg, hYc, Finset.sum_insert h0not, hGf0, one_mul, hcong]
    exact h1
  have := cofaceGK_eq_of_solve hΛ P hdet (fun j => Gf (P.zeta j)) hsol
    (by rw [P.zeta_last, hGf0]; exact one_ne_zero) j
  rw [cofaceGK_hΛ_eq, P.zeta_last, hGf0, div_one] at this
  rw [this]
  have hpos : properCols P j ≠ 0 := (properCols_pos P j).ne'
  have hpos' : P.zeta j.castSucc ≠ 0 := hpos
  simp [hGf, hpos']
  rfl

theorem zRightE (hl : μ.IsLegal) (hW : μ.W = ∅) (g : ℤ → FractionRing Lambda)
    (hg0 : ∀ y, y ∉ ampCols μ 0 0 → g y = 0)
    (hgeq : ∀ x ∈ ampRows μ 0, hΛ (x - 0) + ∑ y ∈ ampCols μ 0 0, g y * hΛ (x - y) = 0) :
    (g 0 + 1) * mixedGt (twoCopy μ) 0 = 1 ∧
    ∀ c ∈ ordCm μ, ∃ jZ : Fin (cellProfile (twoCopy μ)).1,
      properCols (cellProfile (twoCopy μ)).2 jZ = μ.period + c ∧
      cofaceG (cellProfile (twoCopy μ)).2 jZ = g (μ.period + c) / (g 0 + 1) := by
  classical
  obtain ⟨hca, hv0, hph0, hsp, hr⟩ := empty_words hl hW
  have hph : μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  have hZ : IsConnectedSkew (twoCopy μ) := hl.isConnectedSkew_compose row2_connected
  have hspZ : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hXZ := span_eq_xi_zero hZ
  have h0 : g 0 = 0 := hg0 0 (fun hm =>
    ((ampCols_eq_betaY_twoCopyH hl hca hph 0).mp hm).2 rfl)
  have hcoef := cofaceG_of_ext_solution (cellProfile (twoCopy μ)).2 g (ampCols μ 0 0)
    (ampRows μ 0)
    (fun y => by
      rw [ampCols_eq_betaY_twoCopyH hl hca hph, Endpoints.mem_betaY_iff])
    hg0
    (fun i => by
      rw [ampRows_eq_betaX_twoCopyH hl hca hph]
      refine ⟨Endpoints.mem_betaX_iff.mpr ⟨i.succ, rfl⟩, ?_⟩
      have := (cellProfile (twoCopy μ)).2.xi_strictAnti (Fin.succ_pos i)
      omega)
    hgeq
  refine ⟨?_, fun c hc => ?_⟩
  · rw [h0, zero_add, one_mul, mixedGt_eq_P]
    unfold mixedGtP
    rw [dif_neg]
    rintro ⟨j, hj⟩
    exact (properCols_pos _ j).ne' hj
  · have hcm := mem_ordCm.mp hc
    have hcol : μ.period + c ∈ ampCols μ 0 0 := by
      rw [ampCols_eq_betaY_twoCopyH hl hca hph, empty_betaY_twoCopy hl hW]
      refine ⟨Or.inr (Or.inr ?_), ?_⟩
      · rw [show μ.period + c - μ.period = c by ring]; exact hc
      · omega
    have := (ampCols_eq_betaY_twoCopyH hl hca hph _).mp hcol
    obtain ⟨j, hj⟩ := (properCols_ex_iff (cellProfile (twoCopy μ)).2 (μ.period + c)).mpr
      ⟨Endpoints.mem_betaY_iff.mp this.1, this.2⟩
    refine ⟨j, hj, ?_⟩
    rw [hcoef, hj, h0, zero_add, div_one]

end SkewRibbonRecognition
