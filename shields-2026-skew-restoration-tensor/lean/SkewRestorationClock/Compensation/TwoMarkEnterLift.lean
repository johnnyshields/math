/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkEnterLift.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkEnterCancel
import SkewRestorationClock.Grid.PrivateBands
import SkewRestorationClock.Operators.Motion
import SkewRestorationClock.Ribbon.Letters

/-!
# Local board motion for entering lifts

The shifted convolution and the after-cut reduce the board derivative to the three terms
of `eq:local-motion`.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

section LocalMotion

private theorem mulVec_shifted {m w a p : ℕ} (ha : a + (w + 1) ≤ m + 1)
    (hap : a + p + (w + 1) ≤ m + 1) (f g : LambdaField⟦X⟧)
    (v : Fin (m + 1) → LambdaField) (y : Fin (w + 1) → LambdaField)
    (hf : ∀ k < p, coeff k f = 0) (hg : ∀ q : Fin (w + 1), coeff (p + q) f = coeff q g)
    (hv : ∀ k : Fin (m + 1), (k : ℕ) < a → v k = 0)
    (hy : ∀ q : Fin (w + 1), v ⟨a + q, by have := q.2; omega⟩ = y q) :
    (∀ k : Fin (m + 1), (k : ℕ) < a + p → (mulMat m f *ᵥ v) k = 0) ∧
    (∀ q : Fin (w + 1), (mulMat m f *ᵥ v) ⟨a + p + q, by have := q.2; omega⟩ =
      (mulMat w g *ᵥ y) q) := by
  have hfv : (X : LambdaField⟦X⟧) ^ p ∣ f := by rwa [PowerSeries.X_pow_dvd_iff]
  have hvv : (X : LambdaField⟦X⟧) ^ a ∣ ofVec m v := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    have hm : k < m + 1 := by omega
    rw [coeff_ofVec_of_lt _ hm, hv ⟨k, hm⟩ hk]
  obtain ⟨F, hF⟩ := hfv
  obtain ⟨V, hV⟩ := hvv
  have hprod : mulMat m f *ᵥ v = coeffVec m (X ^ (a + p) * (F * V)) := by
    rw [← show f * ofVec m v = X ^ (a + p) * (F * V) by rw [hF, hV, pow_add]; ring,
      ← mulMat_mulVec, coeffVec_ofVec]
  refine ⟨fun k hk => ?_, fun q => ?_⟩
  · rw [hprod, coeffVec_apply, coeff_X_pow_mul', if_neg (by omega)]
  · rw [hprod, coeffVec_apply, Fin.val_mk, coeff_X_pow_mul', if_pos (by omega),
      Nat.add_sub_cancel_left, ← coeffVec_ofVec y, mulMat_mulVec, coeffVec_apply]
    refine Operators.coeff_mul_congr (B := w + 1) (fun k hk => ?_) (fun k hk => ?_) q.2
    · have h := hg ⟨k, hk⟩
      rwa [hF, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left] at h
    · have h : coeff (a + k) (ofVec m v) = y ⟨k, hk⟩ := by
        rw [coeff_ofVec_of_lt _ (by omega)]
        exact hy ⟨k, hk⟩
      rw [hV, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left] at h
      simpa only [coeff_ofVec_of_lt _ hk] using h

private theorem mulVec_cut_head {m w a : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (ha : a + (w + 1) ≤ m + 1)
    (hc : CutAt P (a + (w + 1))) (v : Fin (m + 1) → LambdaField)
    (hv : ∀ k : Fin (m + 1), (k : ℕ) < a → v k = 0) (q : Fin (w + 1)) :
    (P *ᵥ v) (winEmb a w ha q) = (blk P a a (w + 1) *ᵥ (v ∘ winEmb a w ha)) q := by
  classical
  let s := Finset.univ.image (winEmb a w ha)
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => ?_)]
  · change ∑ k ∈ Finset.univ.image (winEmb a w ha), P (winEmb a w ha q) k * v k = _
    rw [Finset.sum_image (fun x _ y _ hxy => winEmb_injective a w ha hxy)]
    simp only [blk_apply_win P ha]
  · rcases lt_or_ge (k : ℕ) a with h | h
    · rw [hv k h, mul_zero]
    · have he : a + (w + 1) ≤ (k : ℕ) := by
        by_contra hn
        refine hk (Finset.mem_image.mpr ⟨⟨(k : ℕ) - a, by omega⟩, Finset.mem_univ _, ?_⟩)
        apply Fin.ext
        change a + ((k : ℕ) - a) = (k : ℕ)
        omega
      rw [hc _ _ (by change a + (q : ℕ) < _; have := q.2; omega) he, zero_mul]

/-- **Local motion on a cut target head `i`**: if `IsVariation D m jtSeries f` with `f` starting
at `p` (`∀ k < p, coeff k f = 0`, `∀ k ≤ w, coeff (p + k) f = coeff k u`), `(P f)` starting at `p`
with head `c₁` at `J₁`, `(P ξ)` starting at `(i - 1) p` with head `y` at `J_{i-1}`, and
`IsCut L (i * p + (w + 1))`, then `((matD D (projOp m L jtSeries)) *ᵥ ξ)_{J_i} = localMotionVec (blk P (i p)) y c₁ u x`. -/
theorem local_motion_of_cuts {m w M p i : ℕ} (hm : m = M * p + w) (hp : 0 < p) (hwp : w < p)
    (hi2 : 2 ≤ i) (hiM : i < M) {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hlast : Fin.last m ∉ I)
    (hcut_i : IsCut L (i * p + (w + 1))) (D : DerOn LambdaField) {f ξ : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries f) (u x : LambdaField⟦X⟧)
    (hf_lt : ∀ k < p, coeff k f = 0)
    (hf_head : ∀ r : Fin (w + 1), coeff (p + r) f = coeff r u)
    (hξ_lt : ∀ k < (i - 1) * p, coeff k ξ = 0)
    (hξ_head : ∀ r : Fin (w + 1), coeff ((i - 1) * p + r) ξ = coeff r x)
    (y c₁ : Fin (w + 1) → LambdaField)
    (hPf_lt : ∀ k (hk : k < m + 1), k < p →
      (projOp m L jtSeries *ᵥ coeffVec m f) ⟨k, hk⟩ = 0)
    (hPf_head : ∀ r : Fin (w + 1),
      (projOp m L jtSeries *ᵥ coeffVec m f) ⟨p + r, by
        have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega); have := r.2; omega⟩ = c₁ r)
    (hPξ_lt : ∀ k (hk : k < m + 1), k < (i - 1) * p →
      (projOp m L jtSeries *ᵥ coeffVec m ξ) ⟨k, hk⟩ = 0)
    (hPξ_head : ∀ r : Fin (w + 1),
      (projOp m L jtSeries *ᵥ coeffVec m ξ) ⟨(i - 1) * p + r, by
        have : i * p ≤ M * p := Nat.mul_le_mul_right p hiM.le
        have : (i - 1) * p ≤ i * p := Nat.mul_le_mul_right p (Nat.sub_le i 1)
        have := r.2; omega⟩ = y r) :
    (fun q : Fin (w + 1) =>
      (matD D (projOp m L jtSeries) *ᵥ coeffVec m ξ) ⟨i * p + q, by
        have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hiM
        rw [Nat.add_mul, one_mul] at this; have := q.2; omega⟩) =
      localMotionVec (blk (projOp m L jtSeries) (i * p) (i * p) (w + 1)) y (ofVec w c₁) u x := by
  let a := (i - 1) * p
  have hstart : a + p = i * p := by
    change (i - 1) * p + p = i * p
    calc
      _ = (i - 1 + 1) * p := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have hiw : i * p + (w + 1) ≤ m + 1 := by
    have : i * p ≤ M * p := Nat.mul_le_mul_right p hiM.le
    omega
  have ha : a + (w + 1) ≤ m + 1 := by omega
  have hap : a + p + (w + 1) ≤ m + 1 := by rwa [hstart]
  let P := projOp m L jtSeries
  let Pf := projSeries m L jtSeries f
  let vx := coeffVec m ξ
  let vy := P *ᵥ vx
  have hPf_lt' : ∀ k, k < p → coeff k Pf = 0 := by
    intro k hk
    change coeff k (ofVec m (P *ᵥ coeffVec m f)) = 0
    have hkm : k < m + 1 := by omega
    rw [coeff_ofVec_of_lt _ hkm, hPf_lt _ _ hk]
  have hPf_head' : ∀ r : Fin (w + 1), coeff (p + r) Pf = coeff r (ofVec w c₁) := by
    intro r
    change coeff (p + r) (ofVec m (P *ᵥ coeffVec m f)) = _
    rw [coeff_ofVec_of_lt _ (by have := r.2; omega), coeff_ofVec_fin]
    exact hPf_head r
  have hvx : ∀ k : Fin (m + 1), (k : ℕ) < a → vx k = 0 := fun k hk => hξ_lt k hk
  have hvy : ∀ k : Fin (m + 1), (k : ℕ) < a → vy k = 0 := fun k hk => hPξ_lt k k.2 hk
  have hvx_head : ∀ q : Fin (w + 1), vx ⟨a + q, by have := q.2; omega⟩ = coeffVec w x q :=
    hξ_head
  have hvy_head : ∀ q : Fin (w + 1), vy ⟨a + q, by have := q.2; omega⟩ = y q :=
    hPξ_head
  have hx := mulVec_shifted ha hap Pf (ofVec w c₁) vx (coeffVec w x)
    hPf_lt' hPf_head' hvx hvx_head
  have hy := mulVec_shifted ha hap Pf (ofVec w c₁) vy y hPf_lt' hPf_head' hvy hvy_head
  have hxy := mulVec_shifted ha hap f u (vx - vy) (coeffVec w x - y) hf_lt hf_head
    (fun k hk => by simp only [Pi.sub_apply, hvx k hk, hvy k hk, sub_self])
    (fun q => by simp only [Pi.sub_apply, hvx_head q, hvy_head q])
  have hcut := cutAt_projOp_of_isCut L jtSeries hcut_i
  have at_target (v : Fin (m + 1) → LambdaField) (b : Fin (w + 1) → LambdaField)
      (hv : ∀ k : Fin (m + 1), (k : ℕ) < a + p → v k = 0)
      (hb : ∀ q : Fin (w + 1), v ⟨a + p + q, by have := q.2; omega⟩ = b q)
      (q : Fin (w + 1)) :
      (P *ᵥ v) ⟨i * p + q, by have := q.2; omega⟩ =
        (blk P (i * p) (i * p) (w + 1) *ᵥ b) q := by
    have he := mulVec_cut_head P hiw hcut v (fun k hk => hv k (by rwa [hstart])) q
    have hvec : (v ∘ winEmb (i * p) w hiw) = b := by
      funext r
      have hfin : winEmb (i * p) w hiw r = ⟨a + p + r, by have := r.2; omega⟩ := by
        apply Fin.ext
        change i * p + (r : ℕ) = a + p + (r : ℕ)
        rw [hstart]
      exact (congrArg v hfin).trans (hb r)
    change (P *ᵥ v) ⟨i * p + q, by have := q.2; omega⟩ = _ at he
    rwa [hvec] at he
  have hmot := partial_proj D hL hlast h0 hD
  funext q
  rw [hmot]
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply,
    Pi.sub_apply, Matrix.one_mulVec]
  have hfin : (⟨i * p + q, by have := q.2; omega⟩ : Fin (m + 1)) =
      ⟨a + p + q, by have := q.2; omega⟩ := by
    apply Fin.ext
    change i * p + (q : ℕ) = a + p + (q : ℕ)
    rw [hstart]
  have h₁ := (congrArg (mulMat m Pf *ᵥ vy) hfin).trans (hy.2 q)
  have h₂ := at_target _ _ hx.1 hx.2 q
  have h₃ := at_target _ _ hxy.1 hxy.2 q
  change ((mulMat m Pf *ᵥ vy) ⟨i * p + q, _⟩ - (P *ᵥ (mulMat m Pf *ᵥ vx)) ⟨i * p + q, _⟩) +
    (P *ᵥ (mulMat m f *ᵥ (vx - vy))) ⟨i * p + q, _⟩ = _
  rw [h₁, h₂, h₃]
  simp only [localMotionVec, Pi.add_apply, Pi.sub_apply]
  abel

end LocalMotion

end SkewRestorationClock.Compensation
