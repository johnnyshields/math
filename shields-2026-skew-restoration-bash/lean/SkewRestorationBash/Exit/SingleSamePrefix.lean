/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.FixedCap.CapDescent
import SkewCoframeRigidity.FixedCap.Factor

/-!
# Same-prefix rigidity from fixed-cap rigidity

The half-turn of a diagram of span `d` sends the lists `(X, Y)` to `(d - Y, d - X)`.  It preserves
the skew Schur function, and it turns the splice with the prefix first into the `00`-splice with
the prefix as the cap.  Fixed-cap rigidity therefore gives: for connected normalized `R`, `S`, `T`
with `s_S = s_T` and `s_{R ⋆ S} = s_{R ⋆ T}`, the diagrams `S` and `T` are equal.  In the sibling
convention `R ⋆ S` is `splice S R`.
-/

namespace SkewRestorationBash

namespace SamePrefix

open SkewCofactorIndependence SkewCoframeRigidity

variable {n a b : ℕ}

/-- The half-turn of a beta diagram. -/
def halfTurn (D : BetaDiagram (n + 1)) : BetaDiagram (n + 1) where
  row i := D.row 0 - D.col (Fin.rev i)
  col i := D.row 0 - D.row (Fin.rev i)
  row_strictAnti := fun i j hij => by
    have := D.col_strictAnti (Fin.rev_lt_rev.mpr hij)
    show _ - _ < _ - _
    omega
  col_strictAnti := fun i j hij => by
    have := D.row_strictAnti (Fin.rev_lt_rev.mpr hij)
    show _ - _ < _ - _
    omega
  row_nonempty := fun i => by
    have := D.row_nonempty (Fin.rev i)
    show _ - _ < _ - _
    omega

theorem schur_halfTurn (D : BetaDiagram (n + 1)) : (halfTurn D).schur = D.schur := by
  unfold BetaDiagram.schur
  have : (halfTurn D).matrix = (D.matrix.submatrix Fin.revPerm Fin.revPerm).transpose := by
    ext i j
    simp [BetaDiagram.matrix, halfTurn]
  rw [this, Matrix.det_transpose, Matrix.det_submatrix_equiv_self]

theorem halfTurn_isNorm (D : BetaDiagram (n + 1)) : IsNorm (halfTurn D) := by
  show D.row 0 - D.row (Fin.rev (Fin.last n)) = 0
  simp

theorem halfTurn_connected (D : BetaDiagram (n + 1)) (hD : D.Connected) :
    (halfTurn D).Connected := by
  refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
  have := hD.2 (Fin.rev ⟨i.val + 1, hi⟩) (by simp [Fin.val_rev]; omega)
  show D.row 0 - D.row (Fin.rev i) ≤ D.row 0 - D.col (Fin.rev ⟨i.val + 1, hi⟩)
  have e : (⟨(Fin.rev (⟨i.val + 1, hi⟩ : Fin (n + 1))).val + 1, by simp [Fin.val_rev]; omega⟩ :
      Fin (n + 1)) = Fin.rev i := Fin.ext (by simp [Fin.val_rev]; omega)
  rw [e] at this
  omega

theorem beta_ext (D E : BetaDiagram n) (h1 : D.row = E.row) (h2 : D.col = E.col) : D = E := by
  cases D; cases E; simp_all

theorem halfTurn_halfTurn (D : BetaDiagram (n + 1)) (hD : IsNorm D) :
    halfTurn (halfTurn D) = D := by
  have h0 : D.row 0 - D.col (Fin.rev 0) = D.row 0 := by
    have : Fin.rev (0 : Fin (n + 1)) = Fin.last n := by simp
    rw [this]; show D.row 0 - D.col (Fin.last n) = D.row 0
    rw [show D.col (Fin.last n) = 0 from hD]; simp
  refine beta_ext _ _ ?_ ?_
  · funext i
    show (halfTurn D).row 0 - (halfTurn D).col (Fin.rev i) = D.row i
    show D.row 0 - D.col (Fin.rev 0) - (D.row 0 - D.row (Fin.rev (Fin.rev i))) = D.row i
    rw [h0]; simp
  · funext i
    show (halfTurn D).row 0 - (halfTurn D).row (Fin.rev i) = D.col i
    show D.row 0 - D.col (Fin.rev 0) - (D.row 0 - D.col (Fin.rev (Fin.rev i))) = D.col i
    rw [h0]; simp

theorem halfTurn_row_zero (D : BetaDiagram (n + 1)) (hD : IsNorm D) :
    (halfTurn D).row 0 = D.row 0 := by
  show D.row 0 - D.col (Fin.rev 0) = D.row 0
  have : Fin.rev (0 : Fin (n + 1)) = Fin.last n := by simp
  rw [this, show D.col (Fin.last n) = 0 from hD]; simp

theorem col_congr (D : BetaDiagram n) (x y : Fin n) (h : x.val = y.val) : D.col x = D.col y := by
  rw [Fin.ext h]

theorem row_congr (D : BetaDiagram n) (x y : Fin n) (h : x.val = y.val) : D.row x = D.row y := by
  rw [Fin.ext h]

theorem halfTurn_splice_row (S : BetaDiagram (b + 1)) (R : BetaDiagram (a + 1))
    (hS : IsNorm S) (hR : IsNorm R) (i : Fin (b + a + 1)) :
    (halfTurn (splice S R hS hR)).row i =
      spliceRow (halfTurn R) (halfTurn S) (Fin.cast (by omega) i) := by
  have hS0 := halfTurn_row_zero S hS
  show spliceRow S R 0 - spliceCol S R (Fin.rev i) = _
  by_cases h1 : i.val < a + 1
  · rw [spliceRow_top _ _ _ (by simp)]
    rw [spliceRow_top _ _ _ (show (Fin.cast (by omega) i : Fin (a + b + 1)).val < a + 1 from h1)]
    rw [spliceCol_bot _ _ _ (by simp [Fin.val_rev]; omega), hS0]
    have := col_congr R ⟨(Fin.rev i).val - b, by simp [Fin.val_rev]; omega⟩
      (Fin.rev ⟨i.val, by omega⟩) (by simp [Fin.val_rev]; omega)
    simp only [halfTurn]
    rw [this]
    show R.row 0 + S.row 0 - _ = S.row 0 + (R.row 0 - R.col (Fin.rev ⟨i.val, h1⟩))
    ring
  · rw [spliceRow_top _ _ _ (by simp)]
    rw [spliceRow_bot _ _ _ (show ¬ (Fin.cast (by omega) i : Fin (a + b + 1)).val < a + 1 from h1)]
    rw [spliceCol_top _ _ _ (by simp [Fin.val_rev]; omega)]
    have := col_congr S ⟨(Fin.rev i).val, by simp [Fin.val_rev]; omega⟩
      (Fin.rev ⟨i.val - a, by omega⟩) (by simp [Fin.val_rev]; omega)
    simp only [halfTurn]
    rw [this]
    show R.row 0 + S.row 0 - (R.row 0 + _) =
      S.row 0 - S.col (Fin.rev ⟨i.val - a, by omega⟩)
    ring

theorem halfTurn_splice_col (S : BetaDiagram (b + 1)) (R : BetaDiagram (a + 1))
    (hS : IsNorm S) (hR : IsNorm R) (i : Fin (b + a + 1)) :
    (halfTurn (splice S R hS hR)).col i =
      spliceCol (halfTurn R) (halfTurn S) (Fin.cast (by omega) i) := by
  have hS0 := halfTurn_row_zero S hS
  show spliceRow S R 0 - spliceRow S R (Fin.rev i) = _
  by_cases h1 : i.val < a
  · rw [spliceRow_top _ _ _ (by simp)]
    rw [spliceCol_top _ _ _ (show (Fin.cast (by omega) i : Fin (a + b + 1)).val < a from h1)]
    rw [spliceRow_bot _ _ _ (by simp [Fin.val_rev]; omega), hS0]
    have := row_congr R ⟨(Fin.rev i).val - b, by simp [Fin.val_rev]; omega⟩
      (Fin.rev ⟨i.val, by omega⟩) (by simp [Fin.val_rev]; omega)
    simp only [halfTurn]
    rw [this]
    show R.row 0 + S.row 0 - _ = S.row 0 + (R.row 0 - R.row (Fin.rev ⟨i.val, by omega⟩))
    ring
  · rw [spliceRow_top _ _ _ (by simp)]
    rw [spliceCol_bot _ _ _ (show ¬ (Fin.cast (by omega) i : Fin (a + b + 1)).val < a from h1)]
    rw [spliceRow_top _ _ _ (by simp [Fin.val_rev]; omega)]
    have := row_congr S ⟨(Fin.rev i).val, by simp [Fin.val_rev]; omega⟩
      (Fin.rev ⟨i.val - a, by omega⟩) (by simp [Fin.val_rev]; omega)
    simp only [halfTurn]
    rw [this]
    show R.row 0 + S.row 0 - (R.row 0 + _) =
      S.row 0 - S.row (Fin.rev ⟨i.val - a, by omega⟩)
    ring

theorem schur_splice_halfTurn (S : BetaDiagram (b + 1)) (R : BetaDiagram (a + 1))
    (hS : IsNorm S) (hR : IsNorm R) :
    (splice S R hS hR).schur =
      (splice (halfTurn R) (halfTurn S) (halfTurn_isNorm R) (halfTurn_isNorm S)).schur := by
  rw [← schur_halfTurn (splice S R hS hR)]
  unfold BetaDiagram.schur
  rw [← Matrix.det_reindex_self (finCongr (show a + b + 1 = b + a + 1 by omega))]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [BetaDiagram.matrix, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [halfTurn_splice_row, halfTurn_splice_col]
  rfl

/-- Same-prefix rigidity: for connected normalized `R`, `S`, `T`, equal functions `s_S = s_T` and
equal spliced functions `s_{R ⋆ S} = s_{R ⋆ T}` force `S = T`.  In the sibling convention `R ⋆ S`
is `splice S R`. -/
theorem same_prefix_rigidity {b' : ℕ} (R : BetaDiagram (a + 1)) (S : BetaDiagram (b + 1))
    (T : BetaDiagram (b' + 1)) (hR : IsNorm R) (hS : IsNorm S) (hT : IsNorm T)
    (hRc : R.Connected) (hSc : S.Connected) (hTc : T.Connected)
    (h1 : S.schur = T.schur)
    (h2 : (splice S R hS hR).schur = (splice T R hT hR).schur) : b = b' ∧ HEq S T := by
  obtain ⟨hb, hheq⟩ := FixedCap.fixed_cap_rigidity_unconditional (halfTurn R)
    (halfTurn_isNorm R) (halfTurn_connected R hRc) (halfTurn S) (halfTurn T)
    (halfTurn_isNorm S) (halfTurn_isNorm T) (halfTurn_connected S hSc) (halfTurn_connected T hTc)
    (by rw [schur_halfTurn, schur_halfTurn, h1])
    (by rw [← schur_splice_halfTurn S R hS hR, ← schur_splice_halfTurn T R hT hR, h2])
  subst hb
  refine ⟨rfl, heq_of_eq ?_⟩
  rw [← halfTurn_halfTurn S hS, eq_of_heq hheq, halfTurn_halfTurn T hT]

theorem largestLabel_norm (D : BetaDiagram (n + 1)) (hD : IsNorm D) :
    D.largestLabel = D.row 0 := by
  unfold BetaDiagram.largestLabel
  rw [show D.col (Fin.last n) = 0 from hD]; simp

/-- The positive-heads step of the head decoder: two connected normalized heads whose responses
in the context `K` agree, `s_{B₀} s_{K ⋆ B₁} = s_{K ⋆ B₀} s_{B₁}`, are the same diagram.  In the
sibling convention `K ⋆ B` is `splice B K`. -/
theorem head_decoder_pos {k b b' : ℕ} (K : BetaDiagram (k + 1)) (B₀ : BetaDiagram (b + 1))
    (B₁ : BetaDiagram (b' + 1)) (hK : IsNorm K) (hB₀ : IsNorm B₀) (hB₁ : IsNorm B₁)
    (hKc : K.Connected) (hB₀c : B₀.Connected) (hB₁c : B₁.Connected)
    (h : B₀.schur * (splice B₁ K hB₁ hK).schur = (splice B₀ K hB₀ hK).schur * B₁.schur) :
    b = b' ∧ HEq B₀ B₁ := by
  have hlt : ∀ {c : ℕ} (B : BetaDiagram (c + 1)) (hB : IsNorm B),
      B.largestLabel < (splice B K hB hK).largestLabel := by
    intro c B hB
    rw [largestLabel_norm B hB, largestLabel_norm _ (splice_norm B K hB hK), splice_span]
    have := top_pos K hK
    omega
  obtain ⟨h1, h2⟩ := FixedCap.factor_eq (splice B₀ K hB₀ hK) (splice B₁ K hB₁ hK) B₀ B₁
    (splice_connected B₀ K hB₀ hK hB₀c hKc) (splice_connected B₁ K hB₁ hK hB₁c hKc) hB₀c hB₁c
    (hlt B₀ hB₀) (hlt B₁ hB₁) (by linear_combination -h)
  exact same_prefix_rigidity K B₀ B₁ hK hB₀ hB₁ hKc hB₀c hB₁c h1 h2

end SamePrefix

end SkewRestorationBash
