/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHprod
import SkewRestorationBash.Exit.SingleSpliceRealize

/-!
# From residue equality of diagram heads to the heads

Bridge from `Diagram` heads, through their profiles and boards, to the board-level cap-product
equality.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity

theorem profileBetaDiagram_schur' {r : ℕ} (P : SkewGluing.Profile r) :
    (profileBetaDiagram P).schur = P.schur := by
  rw [schur_eq_det_jtMatrix]
  unfold BetaDiagram.schur BetaDiagram.matrix
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, jtMatrix, profileBetaDiagram]
  exact Faithful.complete_eq_hh _

/-- Equal wholes force equal row counts. -/
theorem profile_r_eq_of_schur_eq {r₀ r₁ : ℕ} (P₀ : SkewGluing.Profile r₀)
    (P₁ : SkewGluing.Profile r₁) (h : P₀.schur = P₁.schur) : r₀ = r₁ := by
  have h0 := BetaDiagram.rowDegree (profileBetaDiagram P₀)
  have h1 := BetaDiagram.rowDegree (profileBetaDiagram P₁)
  rw [profileBetaDiagram_schur'] at h0 h1
  rw [h] at h0
  omega

/-- The splice board has a profile with the same lists. -/
theorem exists_splice_profile {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q) (hBc : B.Connected) (hQc : Q.Connected) :
    ∃ P : SkewGluing.Profile (b + q), P.xi = (splice B Q hB hQ).row ∧
      P.zeta = (splice B Q hB hQ).col :=
  exists_profile_of_beta _ (splice_connected B Q hB hQ hBc hQc) (splice_norm B Q hB hQ)

/-- The head board of a profile is normalized. -/
theorem profileBetaDiagram_isNorm {r : ℕ} (P : SkewGluing.Profile r) :
    IsNorm (profileBetaDiagram P) := P.zeta_last

/-- The head board of a profile is connected. -/
theorem profileBetaDiagram_connected {r : ℕ} (P : SkewGluing.Profile r) :
    (profileBetaDiagram P).Connected :=
  ⟨Nat.succ_pos _, fun i hi => by
    have := P.zeta_le_xi_succ ⟨i.val, by omega⟩
    exact this⟩

end Bridge

end SkewRestorationBash
