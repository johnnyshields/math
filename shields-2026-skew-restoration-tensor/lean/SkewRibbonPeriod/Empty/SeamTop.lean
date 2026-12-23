-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamBands
import SkewRibbonPeriod.CellCut.Sorting
import SkewRibbonPeriod.BetaHeights
import SkewGluing.RowInvariants

/-!
# Nonvanishing and support of the band blocks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`, `eq:empty-floor`): the factors `κ(B_i)` of the top band
are nonzero polynomials in `h_1, …, h_{g-1}`, and the residue-zero factor is a Jacobi--Trudi
determinant in `h_g, h_{2g}, …`.

* `boardDet_ne_zero_of_count`: a board whose column labels dominate its row labels from below
  (`#{y ≤ t} ≥ #{x ≤ t}` for every `t`) has nonzero determinant; sorted, it has `ζ_i ≤ ξ_i`, and
  the diagonal monomial survives (`betaDet_extremal`).
* `boardDet_mem_supported`: a board whose entries `x - y` avoid the multiples of `g` (or are not
  positive) is a polynomial in the variables off the multiples of `g`.
* `boardDet_scale`: a board on multiples of `g` is the rename `h_k ↦ h_{gk}` of the divided board.
* `schur_eq_of_eq_C_mul`: two Schur functions of profiles that are proportional are equal.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

/-- The Jacobi--Trudi determinant of `SkewGluing` is the board determinant. -/
theorem boardDet_eq_betaDet {k : ℕ} (ξ ζ : Fin k → ℤ) :
    boardDet ξ ζ = SkewGluing.betaDet ξ ζ := by
  unfold boardDet boardMat SkewGluing.betaDet
  simp only [hh_eq_complete]

/-- A sorted board with `ζ_i ≤ ξ_i` has nonzero determinant. -/
theorem boardDet_ne_zero_of_le {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) : boardDet ξ ζ ≠ 0 := by
  have h := (SkewGluing.betaDet_extremal hξ hζ hle).1
  intro h0
  rw [boardDet_eq_betaDet] at h0
  rw [h0] at h
  simp at h

/-- In a strictly decreasing list, the entries at most `ξ i` are exactly those from `i` on. -/
theorem card_filter_le_of_strictAnti {k : ℕ} {ξ : Fin k → ℤ} (hξ : StrictAnti ξ) (i : Fin k) :
    (univ.filter fun j => ξ j ≤ ξ i).card = k - i := by
  have : (univ.filter fun j => ξ j ≤ ξ i) = Finset.Ici i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    exact hξ.le_iff_ge
  rw [this, Fin.card_Ici]

/-- **Domination gives a nonzero board.** -/
theorem boardDet_ne_zero_of_count {k : ℕ} (X Y : Fin k → ℤ) (hX : Function.Injective X)
    (hY : Function.Injective Y)
    (hdom : ∀ t, (univ.filter fun i => X i ≤ t).card ≤ (univ.filter fun j => Y j ≤ t).card) :
    boardDet X Y ≠ 0 := by
  obtain ⟨σ, τ, ε, hε, hσ, hτ, he⟩ := boardDet_sorted X Y hX hY
  rw [he]
  refine mul_ne_zero (by rcases hε with rfl | rfl <;> simp) (boardDet_ne_zero_of_le hσ hτ ?_)
  intro i
  by_contra hlt
  push Not at hlt
  have h1 := hdom (X (σ i))
  have e1 : (univ.filter fun j => X j ≤ X (σ i)).card = k - i := by
    rw [← card_filter_le_of_strictAnti hσ i]
    refine Finset.card_bij (fun j _ => σ.symm j) (fun j hj => ?_) (fun a _ b _ h => ?_)
      (fun j hj => ⟨σ j, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hj ⊢
      simpa using hj
    · exact σ.symm.injective h
    · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hj ⊢
      exact hj
    · simp
  have e2 : (univ.filter fun j => Y j ≤ X (σ i)).card ≤ k - i - 1 := by
    simp only [Function.comp_apply] at hlt
    have hsub : (univ.filter fun j => Y j ≤ X (σ i)) ⊆
        ((univ.filter fun j => (Y ∘ τ) j ≤ (Y ∘ τ) i ∧ j ≠ i).image τ) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine mem_image.mpr ⟨τ.symm j, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply]
      refine ⟨by omega, fun h => ?_⟩
      have : j = τ i := by rw [← h]; simp
      rw [this] at hj
      omega
    refine (card_le_card hsub).trans ((card_image_le).trans ?_)
    have hc := card_filter_le_of_strictAnti hτ i
    have : (univ.filter fun j => (Y ∘ τ) j ≤ (Y ∘ τ) i ∧ j ≠ i) =
        (univ.filter fun j => (Y ∘ τ) j ≤ (Y ∘ τ) i).erase i := by
      ext j; simp [and_comm]
    rw [this, card_erase_of_mem (by simp), hc]
  have hik : (i : ℕ) < k := i.2
  omega

/-- The variables `h_k` with `k` off the multiples of `g`. -/
def offGrid (g : ℕ) : Set ℕ+ := {k | ¬ g ∣ (k : ℕ)}

theorem complete_mem_supported {S : Set ℕ+} {m : ℤ}
    (h : ∀ hm : 0 < m, (⟨m.toNat, by omega⟩ : ℕ+) ∈ S) :
    complete m ∈ supported ℚ S := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [complete_of_neg hm]; exact Subalgebra.zero_mem _
  · rw [complete_zero]; exact Subalgebra.one_mem _
  · rw [complete_of_pos hm]
    exact X_mem_supported.mpr (h hm)

/-- A determinant with entries in a subalgebra lies in it. -/
theorem det_mem_subalgebra {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Subalgebra ℚ CompleteRing}
    (M : Matrix ι ι CompleteRing) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => h _ _) _

/-- The scaling `h_k ↦ h_{gk}` of the variables. -/
def scaleG (g : ℕ) (hg : 0 < g) : ℕ+ → ℕ+ := fun k => ⟨g * k, Nat.mul_pos hg k.2⟩

theorem scaleG_injective {g : ℕ} (hg : 0 < g) : Function.Injective (scaleG g hg) := by
  intro a b h
  have : g * (a : ℕ) = g * b := congrArg Subtype.val h
  exact PNat.coe_injective (Nat.eq_of_mul_eq_mul_left hg this)

theorem rename_scaleG_complete {g : ℕ} (hg : 0 < g) (m : ℤ) :
    rename (scaleG g hg) (complete m) = complete ((g : ℤ) * m) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [complete_of_neg hm, complete_of_neg (by nlinarith [(by exact_mod_cast hg : (0 : ℤ) < g)]),
      map_zero]
  · rw [mul_zero, complete_zero, map_one]
  · have hg' : (0 : ℤ) < g := by exact_mod_cast hg
    rw [complete_of_pos hm, complete_of_pos (by positivity)]
    erw [rename_X]
    congr 1
    apply PNat.coe_injective
    have : ((g : ℤ) * m).toNat = g * m.toNat := by
      rw [Int.toNat_mul (by omega) hm.le]; simp
    change g * m.toNat = ((g : ℤ) * m).toNat
    rw [this]

/-- **A board on multiples of `g`** is the rename `h_k ↦ h_{gk}` of the divided board. -/
theorem boardDet_scale {g : ℕ} (hg : 0 < g) {k : ℕ} (U V : Fin k → ℤ) :
    boardDet (fun i => (g : ℤ) * U i) (fun j => (g : ℤ) * V j) =
      rename (scaleG g hg) (boardDet U V) := by
  unfold boardDet
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [boardMat, Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
    rename_scaleG_complete]
  ring_nf

theorem rename_scaleG_mem {g : ℕ} (hg : 0 < g) (p : CompleteRing) :
    rename (scaleG g hg) p ∈ supported ℚ (offGrid g)ᶜ := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro k hk
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hk
  obtain ⟨a, -, rfl⟩ := hk
  change ¬ ¬ g ∣ g * (a : ℕ)
  exact not_not.mpr (dvd_mul_right _ _)

/-! ### Proportional Schur functions -/

/-- **Proportional Schur functions are equal.** -/
theorem schur_eq_of_eq_C_mul {m n : ℕ} {P : SkewGluing.Profile m} {Q : SkewGluing.Profile n}
    {c : ℚ} (h : P.schur = C c * Q.schur) : P.schur = Q.schur := by
  have hP := SkewGluing.betaDet_extremal P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega)
  have hQ := SkewGluing.betaDet_extremal Q.xi_strictAnti Q.zeta_strictAnti
    (fun i => by have := Q.xi_sub_zeta i; have := Q.r_pos i; omega)
  rw [← SkewGluing.Profile.schur_eq_betaDet] at hP hQ
  set mP := SkewGluing.betaMon P.xi P.zeta
  set mQ := SkewGluing.betaMon Q.xi Q.zeta
  have hcoef : ∀ m, P.schur.coeff m = c * Q.schur.coeff m := by
    intro m; rw [h, coeff_C_mul]
  have hc : c ≠ 0 := by
    intro hc0
    have := hcoef mP
    rw [hc0, zero_mul, hP.1] at this
    exact one_ne_zero this
  have hmm : mP = mQ := by
    by_contra hne
    have a := hP.2 mQ (by rw [hcoef, hQ.1]; simpa using hc) (Ne.symm hne)
    have b := hQ.2 mP (by
      have := hcoef mP
      rw [hP.1] at this
      intro h0; rw [h0, mul_zero] at this; exact one_ne_zero this) hne
    omega
  have h1 := hcoef mP
  rw [hP.1, hmm, hQ.1, mul_one] at h1
  rw [h, ← h1, C_1, one_mul]

end SkewRibbonPeriod
