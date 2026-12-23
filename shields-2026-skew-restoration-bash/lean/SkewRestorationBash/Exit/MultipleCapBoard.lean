/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkRegular

/-!
# The cap link at the top of the parent

The last link of the Hessenberg chain keeps the original top row `ξ_0` in place of the largest row
of the topmost occurrence: with the occurrence's flags `f, ..., l`, the rows of the cap are
`ξ_0, ..., ξ_f, ξ_{f+2}, ..., ξ_{l+1}` and its columns `ζ_0, ..., ζ_l`.  As for the internal link,
this is a sub-board of the parent's beta diagram on two increasing index lists, a connected board
given the genuine flags of the occurrence and the absence of cuts between its flags.  The cap at the
bottom is the same construction for the half-turned parent.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- Row indices of the top cap: `ξ_0, ..., ξ_f` and `ξ_{f+2}, ..., ξ_{l+1}`. -/
def capRowIndex (f i : ℕ) : ℕ := if i ≤ f then i else i + 1

theorem capRowIndex_strictMono (f : ℕ) : StrictMono (capRowIndex f) := by
  intro i j hij
  unfold capRowIndex
  split_ifs <;> omega

/-- The hypotheses of the top cap: the occurrence has flags `f, ..., l`, genuine rows after the
first flag and no cut between consecutive flags. -/
structure CapHyps {m : ℕ} (P : SkewGluing.Profile m) (f l : ℕ) : Prop where
  hfl : f ≤ l
  hl : l < m
  hA : ∀ (j : ℕ) (hj : j + 1 < m + 1), f < j → j ≤ l →
    P.zeta ⟨j, by omega⟩ < P.xi ⟨j + 1, hj⟩
  hcut : ∀ (j : ℕ) (hj : j + 2 < m + 1), f ≤ j → j + 1 ≤ l →
    P.zeta ⟨j, by omega⟩ ≤ P.xi ⟨j + 2, hj⟩

section Cap

variable {m : ℕ} (P : SkewGluing.Profile m) {f l : ℕ}

/-- The row index list of the top cap. -/
def capRho (m f l : ℕ) (hl : l < m) : Fin (l + 1) → Fin (m + 1) :=
  fun i => ⟨capRowIndex f i.val, by unfold capRowIndex; split_ifs <;> omega⟩

/-- The column index list of the top cap. -/
def capKappa (m l : ℕ) (hl : l < m) : Fin (l + 1) → Fin (m + 1) :=
  fun i => ⟨i.val, by omega⟩

theorem capRho_strictMono (m f l : ℕ) (hl : l < m) : StrictMono (capRho m f l hl) :=
  fun i j hij => capRowIndex_strictMono f (show i.val < j.val from hij)

theorem capKappa_strictMono (m l : ℕ) (hl : l < m) : StrictMono (capKappa m l hl) :=
  fun i j hij => show i.val < j.val from hij

theorem cap_hne (h : CapHyps P f l) (i : Fin (l + 1)) :
    (profileBetaDiagram P).col (capKappa m l h.hl i) < (profileBetaDiagram P).row (capRho m f l h.hl i) := by
  change P.zeta ⟨i.val, _⟩ < P.xi ⟨capRowIndex f i.val, _⟩
  unfold capRowIndex
  have hl := h.hl
  have hi := i.isLt
  by_cases h1 : i.val ≤ f
  · simp only [h1, ↓reduceIte]
    have := P.xi_sub_zeta ⟨i.val, by omega⟩
    have hr : (0 : ℤ) < P.r ⟨i.val, by omega⟩ := by exact_mod_cast P.r_pos _
    omega
  · simp only [h1, ↓reduceIte]
    exact h.hA i.val (by omega) (by omega) (by omega)

theorem cap_hconn (h : CapHyps P f l) (i : Fin (l + 1)) (hi : i.val + 1 < l + 1) :
    (profileBetaDiagram P).col (capKappa m l h.hl i) ≤
      (profileBetaDiagram P).row (capRho m f l h.hl ⟨i.val + 1, hi⟩) := by
  change P.zeta ⟨i.val, _⟩ ≤ P.xi ⟨capRowIndex f (i.val + 1), _⟩
  unfold capRowIndex
  have hl := h.hl
  have hfl := h.hfl
  have hi' := i.isLt
  by_cases h1 : i.val + 1 ≤ f
  · simp only [h1, ↓reduceIte]
    exact P.zeta_le_xi_succ ⟨i.val, by omega⟩
  · have h2 : ¬ (i.val + 1 ≤ f) := h1
    simp only [h2, ↓reduceIte]
    have := h.hcut i.val (by omega) (by omega) (by omega)
    have e : (⟨i.val + 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨i.val + 2, by omega⟩ :=
      Fin.ext rfl
    rw [e]
    exact this

/-- The cap board. -/
noncomputable def capBoard (h : CapHyps P f l) : BetaDiagram (l + 1) :=
  sublistBoard (profileBetaDiagram P) (capRho m f l h.hl) (capKappa m l h.hl)
    (capRho_strictMono m f l h.hl) (capKappa_strictMono m l h.hl) (cap_hne P h)

/-- **The top cap is the beta diagram of a profile.** -/
theorem exists_cap_profile (h : CapHyps P f l) :
    ∃ Q : SkewGluing.Profile l, Q.xi = (capBoard P h).row ∧ Q.zeta = (capBoard P h).col :=
  exists_profile_of_sublist_board _ _ _ _ _ _ (cap_hconn P h)

end Cap

end SkewRestorationBash
