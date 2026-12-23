-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepLeft.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepLeft.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepLeft.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepCoframe

/-!
# The right coframe of the rotation of `Z` at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer: the
Toeplitz vector `W` of the left record, with `W (2r) = 1`, solves the row equations of the
rotation of `Z`, so it is the coframe of the rotation: `cofaceG (rot Z)` at the column `2r - b`
of a native row `b` is `-[u²] rowRecordAt b`.

* `empty_toep_left_coframe`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe Matrix

variable {μ : MarkedInner}

section Generic

/-- **A column-equation solution on the rows of a profile is the coframe of its rotation.** -/
theorem cofaceG_rotate_of_rows {n : ℕ} (P : Profile n) (R : Finset ℤ) (N : ℤ)
    (hN : P.xi 0 = N) (hrows : Finset.univ.image P.xi = insert N R) (hNR : N ∉ R)
    (Wz : ℤ → FractionRing Lambda) (hWN : Wz N = 1) (Cs : Finset ℤ)
    (hC : ∀ i : Fin n, P.zeta i.castSucc ∈ Cs)
    (hsol : ∀ ζ ∈ Cs, ∑ x ∈ insert N R, Wz x * hΛ (x - ζ) = 0) (i : Fin n) :
    cofaceG P.rotate i.rev = Wz (P.xi i.succ) := by
  classical
  have hdet : (jtK hΛ (properRows P.rotate) (properCols P.rotate)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.rotate.zeta_le_xi_succ i)
  have hg : ∀ l : Fin n, ∑ m : Fin (n + 1), Wz (P.xi m.rev) *
      hΛ (P.rotate.xi l.succ - P.rotate.zeta m) = 0 := by
    intro l
    have hsum : ∑ m : Fin (n + 1), Wz (P.xi m.rev) *
        hΛ (P.rotate.xi l.succ - P.rotate.zeta m) =
        ∑ m : Fin (n + 1), Wz (P.xi m) * hΛ (P.xi m - P.zeta l.rev.castSucc) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, Profile.xi_rotate, Profile.zeta_rotate,
        Fin.rev_succ]
      congr 2; ring
    rw [hsum, ← Finset.sum_image (f := fun x => Wz x * hΛ (x - P.zeta l.rev.castSucc))
      (fun a _ b _ hab => P.xi_strictAnti.injective hab), hrows]
    exact hsol _ (hC _)
  have h0 : Wz (P.xi (Fin.last n).rev) ≠ 0 := by
    rw [Fin.rev_last, hN, hWN]; exact one_ne_zero
  have := cofaceGK_eq_of_solve hΛ P.rotate hdet (fun m => Wz (P.xi m.rev)) hg h0 i.rev
  rw [← cofaceGK_hΛ_eq, this]
  simp only [Fin.rev_castSucc, Fin.rev_rev, Fin.rev_last, hN, hWN, div_one]

end Generic

section Main

variable (hμ : μ.IsLegal) (hW : μ.W = ∅)
include hμ hW

/-- **The left coframe of `Z` at an empty finer, from the left record.** -/
theorem empty_toep_left_coframe (h : ℤ → FractionRing Lambda)
    (hag : ∀ m, m < 2 * μ.period → h m = hΛ m)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBm μ) (hCr : Finset.univ.image C₀ = ordCm μ)
    {b : ℤ} (hb : b ∈ ordBm μ) :
    mixedGt (SkewGluing.rotate (twoCopy μ)) (2 * μ.period - b) =
      -toepEllH h μ 0 B₀ C₀ b 2 := by
  classical
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hZ := isConnectedSkew_twoCopy hμ
  have hN : (cellProfile (twoCopy μ)).2.xi 0 = 2 * μ.period := by
    have h1 := span_twoCopy hμ (μ := μ)
    have h2 := span_eq_xi_zero hZ
    omega
  have hbr := mem_ordBm.mp hb
  have hrows : Finset.univ.image (cellProfile (twoCopy μ)).2.xi =
      insert (2 * μ.period) (toeplitzRows μ.period ∅ (ordBm μ)) := by
    ext x
    rw [Finset.mem_image, Finset.mem_insert]
    have := empty_betaX_twoCopy hμ hW x
    rw [Endpoints.mem_betaX_iff] at this
    simp only [Finset.mem_univ, true_and]
    rw [this]
    simp only [toeplitzRows, Finset.mem_union, Finset.mem_image, Finset.image_empty,
      Finset.notMem_empty, or_false]
    constructor
    · rintro (h1 | h1 | h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨_, h1, by ring⟩)
      · exact Or.inl h1
    · rintro (h1 | h1 | ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by simpa using ha))
  have h2r : 2 * μ.period ∉ toeplitzRows μ.period ∅ (ordBm μ) := by
    simp only [toeplitzRows, Finset.mem_union, Finset.mem_image, Finset.image_empty,
      Finset.notMem_empty, or_false, not_or, not_exists, not_and]
    refine ⟨fun h1 => ?_, fun a ha => ?_⟩
    · rw [mem_ordBm] at h1; omega
    · rw [mem_ordBm] at ha; omega
  set ℓ := toepEllH h μ 0 B₀ C₀ with hℓ
  set Wz : ℤ → FractionRing Lambda := fun x =>
    if x = 2 * μ.period then 1 else toeplitzW ℓ μ.period x with hWz
  have hcol : ∀ i : Fin (cellProfile (twoCopy μ)).1,
      (cellProfile (twoCopy μ)).2.zeta i.castSucc ∈ toeplitzCols μ.period (ordCm μ) ∅ := by
    intro i
    have h1 : (cellProfile (twoCopy μ)).2.zeta i.castSucc ∈ betaY (twoCopy μ) :=
      Endpoints.mem_betaY_iff.mpr ⟨_, rfl⟩
    rw [empty_betaY_twoCopy hμ hW] at h1
    simp only [toeplitzCols, Finset.mem_union, Finset.mem_image, Finset.image_empty,
      Finset.notMem_empty, or_false]
    rcases h1 with h1 | h1 | h1
    · exact absurd h1 (zeta_castSucc_ne_zero _ i)
    · exact Or.inl h1
    · exact Or.inr ⟨_, h1, by ring⟩
  have hsol : ∀ ζ ∈ toeplitzCols μ.period (ordCm μ) ∅,
      ∑ x ∈ insert (2 * μ.period) (toeplitzRows μ.period ∅ (ordBm μ)), Wz x * hΛ (x - ζ) = 0 := by
    intro ζ hζ
    have hsys := empty_toep_system hμ hW h hag B₀ C₀ hB hBr hCr ζ hζ
    rw [Finset.sum_insert h2r]
    have hrw : ∑ x ∈ toeplitzRows μ.period ∅ (ordBm μ), Wz x * hΛ (x - ζ) =
        ∑ x ∈ toeplitzRows μ.period ∅ (ordBm μ), toeplitzW ℓ μ.period x * hΛ (x - ζ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have : x ≠ 2 * μ.period := fun e => h2r (e ▸ hx)
      simp only [hWz, if_neg this]
    rw [hrw, hsys]
    simp [hWz]
  -- the row `b`
  have hbX : b ∈ betaX (twoCopy μ) := (empty_betaX_twoCopy hμ hW b).mpr (Or.inl hb)
  obtain ⟨m, hm⟩ := Endpoints.mem_betaX_iff.mp hbX
  have hm0 : m ≠ 0 := by
    rintro rfl; omega
  obtain ⟨i0, rfl⟩ := Fin.exists_succ_eq.mpr hm0
  have key := cofaceG_rotate_of_rows (cellProfile (twoCopy μ)).2 (toeplitzRows μ.period ∅ (ordBm μ))
    (2 * μ.period) hN hrows h2r Wz (by simp [hWz]) _ hcol hsol i0
  have hcolv : properCols (cellProfile (twoCopy μ)).2.rotate i0.rev = 2 * μ.period - b := by
    simp only [properCols]
    rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev, hm, hN]
  rw [mixedGt_rotate_eq_P hZ, ← hcolv, mixedGtP_castSucc, key, hm]
  simp only [hWz, if_neg (show b ≠ 2 * μ.period by omega), toeplitzW]
  rw [if_pos hbr.1.2]

end Main

end SkewRibbonRecognition
