/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.BottomWord
import SkewExistenceAyb.CenterWitness.Inputs
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# The bottom equality with openings after the start of the gap

The whole touching `w` may follow a cut: its item opens at `g ≤ δ` and ends before `g + 2z`.

* `Opened`: the alignment of a window at `w`.
* `postRow_opened`: past the opening, the post row is that of the window started there.
* `rows_end_or_supp`: the two post rows vanish from column `τ + δ` on, or agree from column `δ` on.
* `postRow_eq_of_supp`: rows agreeing from column `δ` on are equal (`lem:head-rank`).
* `bottom_row_eq_opened`: the bottom equation of `lem:whole-force`.
* `alignedBefore_of_interior`: a cut of the first item gives the alignment.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.History SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

variable {A : Diagram} {N n : ℕ}

/-- **The alignment of a window** starting at `s`, at the row `w`: the whole touching `w` starts at
`g ≤ δ`, after a cut when `g > 0`; it ends before `z + δ`, or its proper interior returns to the
base height before `z + δ`; and when `g > 0` it ends before `2z`. -/
def Opened (A : Diagram) (s n z δ w : ℕ) : Prop :=
  ∃ g, g ≤ δ ∧ g ≤ w ∧ (g = 0 ∨ IsCut A (s + g - 1)) ∧
    AlignedBefore A (s + g) (n - g) (z + δ - g) (w - g) ∧
    (g = 0 ∨ ∃ k, w ≤ k ∧ k < 2 * z ∧ k ≤ n ∧ IsCut A (s + k))

theorem opened_of_alignedBefore {s z δ w : ℕ} (h : AlignedBefore A s n (z + δ) w) :
    Opened A s n z δ w :=
  ⟨0, Nat.zero_le _, Nat.zero_le _, Or.inl rfl, by simpa using h, Or.inl rfl⟩

/-- A cut of the first item gives the alignment through its proper interior. -/
theorem alignedBefore_of_interior {s K b w k : ℕ} {D : Diagram} (I : ItemOf A s K D)
    (nocut : ∀ i < w, ¬IsCut A (s + i)) (wk : w ≤ k) (kb : k < b)
    (kK : k < K) (cut : IsCut D k) : AlignedBefore A s n b w := by
  refine Or.inr ⟨nocut, k, wk, kb, ?_⟩
  have h : heightB A (s + k) = heightB A (s - 1) + heightB D k := by
    have s1 := I.one_le
    unfold heightB wordHeight
    rw [show s + k + 1 = s + (k + 1) by omega, sum_range_add, show s - 1 + 1 = s by omega]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    have := mem_range.1 hi
    rw [I.wordX_eq i (by omega), I.wordY_eq i (by omega)]
  rw [h, I.cut_left.2, cut.2]
  rfl

/-- **Past the opening** the post row is that of the window started there. -/
theorem postRow_opened (hA : IsConnectedSkew A) (hN : span A = N) {s g : ℕ} (s0 : 0 < s)
    (g0 : 0 < g) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (h : s + n < N)
    (opening : IsCut A (s + g - 1)) (w : Fin (n + 1)) (gw : g ≤ w.val) (η : HField)
    (s0' : 0 < s + g) (cut₁' : IsCut A (s + g + (n - g))) (w' : Fin (n - g + 1))
    (hw' : w'.val = w.val - g) (y : Fin (n + 1)) (y' : Fin (n - g + 1)) (hy : y.val = g + y'.val) :
    postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η y
      = postRow (uS hA) (gapMask hA s0' opening cut₁').inverse w' 0 y' := by
  have wn := w.isLt
  have gn : g ≤ n := by omega
  have h' : s + g + (n - g) < N := by omega
  set W := gapMask hA s0 cut₀ cut₁ with hW
  set V := gapMask hA s0' opening cut₁' with hV
  have gk : g - 1 < n + 1 := by omega
  have stop : W.IsStop ⟨g - 1, gk⟩ := by
    refine (gapMask_isStop_iff hA s0 cut₀ cut₁ _).2 ?_
    change IsCut A (s + (g - 1))
    rwa [show s + (g - 1) = s + g - 1 by omega]
  have zero : ∀ x : Fin (n + 1), x.val < g → W.inverse x y = 0 := fun x hx =>
    inverse_eq_zero_of_stop W _ stop x y (Fin.le_def.2 (by change x.val ≤ g - 1; omega))
      (Fin.lt_def.2 (by change g - 1 < y.val; omega))
  have same : ∀ (x : Fin (n + 1)) (x' : Fin (n - g + 1)), x.val = g + x'.val →
      W.inverse x y = V.inverse x' y' := by
    intro x x' hx
    rw [hW, hV, gapMask_inverse hA hN s0 cut₀ cut₁ h,
      gapMask_inverse hA hN s0' opening cut₁' h']
    congr 2 <;> omega
  have factor : ∀ (x : Fin (n + 1)) (x' : Fin (n - g + 1)), x.val = g + x'.val →
      rowFactor (uS hA) w η x = rowFactor (uS hA) w' 0 x' := by
    intro x x' hx
    have x0 : x ≠ 0 := fun c => by
      have := congrArg Fin.val c
      rw [Fin.val_zero] at this
      omega
    rw [rowFactor, rowFactor, ite_eq_right x0, sub_zero]
    simp only [ite_self, sub_zero, toep, of_apply, Fin.le_def]
    refine if_congr (by omega) (congrArg (fun k => coeff k (uS hA)⁻¹) (by omega)) rfl
  rw [postRow_eq_sum, postRow_eq_sum]
  set f : ℕ → HField := fun x => if h : x < n + 1 then
    rowFactor (uS hA) w η ⟨x, h⟩ * W.inverse ⟨x, h⟩ y else 0 with hf
  set f' : ℕ → HField := fun x => if h : x < n - g + 1 then
    rowFactor (uS hA) w' 0 ⟨x, h⟩ * V.inverse ⟨x, h⟩ y' else 0 with hf'
  have a : ∑ x, rowFactor (uS hA) w η x * W.inverse x y = ∑ x ∈ range (n + 1), f x := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun x _ => ?_
    simp only [hf, x.isLt, dite_true]
  have b : ∑ x, rowFactor (uS hA) w' 0 x * V.inverse x y' = ∑ x ∈ range (n - g + 1), f' x := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun x _ => ?_
    simp only [hf', x.isLt, dite_true]
  rw [a, b, show n + 1 = g + (n - g + 1) by omega, sum_range_add,
    sum_eq_zero fun x hx => ?_, zero_add]
  · refine sum_congr rfl fun x hx => ?_
    have xr := mem_range.1 hx
    have xl : g + x < n + 1 := by omega
    simp only [hf, hf', dite_eq_left xl, dite_eq_left xr]
    rw [factor ⟨g + x, xl⟩ ⟨x, xr⟩ rfl, same ⟨g + x, xl⟩ ⟨x, xr⟩ rfl]
  · have xr := mem_range.1 hx
    have xl : x < n + 1 := by omega
    simp only [hf, dite_eq_left xl]
    rw [zero ⟨x, xl⟩ xr, mul_zero]

/-- **Rows agreeing from column `δ` on are equal**: the rank argument of `lem:stopped-suffix`,
with the earlier rows, the scalar equation and first-item separation. -/
theorem postRow_eq_of_supp {L₁ L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {z δ : ℕ} (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (w : Fin (n + 1)) (η : HField)
    (supp : ∀ l : Fin (n + 1), δ ≤ l.val → postRow u L₂ w η l - postRow u L₁ w η l = 0)
    (scalar : ∑ l, (postRow u L₂ w η l - postRow u L₁ w η l) * postForce u z l = 0)
    (V : Fin (n + 1) → Fin (n + 1) → Prop)
    (minimal : ∀ W : Matrix (Fin (n + 1)) (Fin (n + 1)) HField,
      (∀ i j, V i j → W i j = (toep n u⁻¹ * (L₂ - L₁)) i j) →
        (toep n u⁻¹ * (L₂ - L₁)).rank ≤ W.rank)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ → (toep n u⁻¹ * (L₂ - L₁)) i = 0)
    (visible : ∀ i j : Fin (n + 1), δ ≤ i.val → V i j → δ ≤ j.val)
    (zeroth : ((L₂ - L₁) *ᵥ fun l => postForce u z l) 0 ≠ 0
      ∨ (toep n u⁻¹ * (L₂ - L₁)) 0 = 0) :
    postRow u L₁ w η = postRow u L₂ w η := by
  set f : Fin (n + 1) → HField := fun l => postForce u z l with hf
  set B : Fin (n + 1) → HField := fun l => postRow u L₂ w η l - postRow u L₁ w η l with hB
  set Z := toep n u⁻¹ * (L₂ - L₁) with hZ
  have row0 : ∀ j, (toep n u⁻¹ : Matrix _ _ HField) 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [toep, of_apply]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
    · rw [ite_eq_right (by rwa [Fin.le_zero_iff]), ite_eq_right hj]
  have Z0 : Z 0 = (L₂ - L₁) 0 := by
    funext j
    rw [hZ, mul_apply, sum_eq_single 0]
    · rw [row0, ite_eq_left rfl, one_mul]
    · exact fun b _ hb => by rw [row0, ite_eq_right hb, zero_mul]
    · exact fun c => absurd (mem_univ _) c
  have Bdef : (fun j => Z w j - η * Z 0 j) = B := by
    funext j
    have e : (toep n u⁻¹ : Matrix _ _ HField) * (L₂ - L₁)
        = toep n u⁻¹ * L₂ - toep n u⁻¹ * L₁ := Matrix.mul_sub _ _ _
    have e2 : Z 0 j = L₂ 0 j - L₁ 0 j := by rw [Z0]; rfl
    rw [e2, hB, hZ, e, Matrix.sub_apply]
    simp only [postRow]
    ring
  obtain ⟨c, hc⟩ := mem_span_of_visible_minimal Z V minimal δ rows visible w η fun j hj => by
    have := supp j hj
    change B j = 0 at this
    rwa [← Bdef] at this
  rw [Bdef] at hc
  have B0 : B = 0 := by
    rcases zeroth with h0 | h0
    · have : c * ((L₂ - L₁) *ᵥ f) 0 = 0 := by
        have e : B ⬝ᵥ f = 0 := scalar
        rw [hc, smul_dotProduct, smul_eq_mul, Z0] at e
        exact e
      rw [hc, (mul_eq_zero.1 this).resolve_right h0, zero_smul]
    · rw [hc, h0, smul_zero]
  funext l
  have := congrFun B0 l
  exact (sub_eq_zero.1 this).symm

/-- **A nonzero row past column `τ + δ` of a window opening at `a`** is read from the first item of
the window started there: from column `a` on it is a proper row plus a multiple of the turned
input of the item. -/
theorem opened_item (hA : IsConnectedSkew A) (hN : span A = N) {s n τ δ : ℕ}
    (s0 : 0 < s) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (g : s + n < N)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (_δτ : δ < τ) (w : Fin (n + 1)) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ)) (M : Fin (n + 1)) (Mτ : τ + δ ≤ M.val)
    (a : ℕ) (aδ : a ≤ δ) (aw : a ≤ w.val) (opening : a = 0 ∨ IsCut A (s + a - 1))
    (al : AlignedBefore A (s + a) (n - a) (τ + δ - a) (w.val - a))
    (atM : postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η M ≠ 0)
    (past : ∀ y : Fin (n + 1), M.val < y.val →
      postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η y = 0) :
      ∃ (D : Diagram) (I : ItemOf A (s + a) (M.val - a) D) (R : ℕ → HField) (ν : HField),
        ν ≠ 0 ∧ ν ∈ lettersBefore (M.val - a) ∧ (∀ y, R y ∈ lettersBefore (M.val - a)) ∧
        (∀ y : Fin (n + 1), a ≤ y.val → y.val ≤ M.val →
          postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η y
            = R y.val + ν * (uA (isConnectedSkew_rotate I.connected) (M.val - y.val)
              / chi I.connected)) ∧
        postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η M = ν / chi I.connected := by
  classical
  set u := uS hA with hu_def
  have Mn : M.val ≤ n := Nat.lt_succ_iff.1 M.isLt
  have an : a ≤ n := by omega
  have s0' : 0 < s + a := by omega
  have cut₀' : IsCut A (s + a - 1) := by
    rcases opening with rfl | h
    · simpa using cut₀
    · exact h
  have cut₁' : IsCut A (s + a + (n - a)) := by rwa [show s + a + (n - a) = s + n by omega]
  have g' : s + a + (n - a) < N := by omega
  set η' : HField := if a = 0 then η else 0 with hη'
  set w' : Fin (n - a + 1) := ⟨w.val - a, by omega⟩ with hw'
  have shift : ∀ (y : Fin (n + 1)) (y' : Fin (n - a + 1)), y.val = a + y'.val →
      postRow u (gapMask hA s0 cut₀ cut₁).inverse w η y
        = postRow u (gapMask hA s0' cut₀' cut₁').inverse w' η' y' := by
    intro y y' hy
    by_cases a0 : a = 0
    · have e : η' = η := by rw [hη', ite_eq_left a0]
      rw [e, postRow_eq_sum, postRow_eq_sum]
      subst a0
      have e₀ : y' = y := Fin.ext (by omega)
      rw [e₀]
      rfl
    · have e : η' = 0 := by rw [hη', ite_eq_right a0]
      rw [e]
      exact postRow_opened hA hN s0 (Nat.pos_of_ne_zero a0) cut₀ cut₁ g cut₀' w aw η s0' cut₁'
        w' rfl y y' hy
  set M' : Fin (n - a + 1) := ⟨M.val - a, by omega⟩ with hM'
  have Mv : M'.val = M.val - a := rfl
  have atM' : postRow u (gapMask hA s0' cut₀' cut₁').inverse w' η' M' ≠ 0 := by
    rwa [← shift M M' (by omega)]
  have past' : ∀ y' : Fin (n - a + 1), M'.val < y'.val →
      postRow u (gapMask hA s0' cut₀' cut₁').inverse w' η' y' = 0 := by
    intro y' hy'
    have yl := y'.isLt
    rw [← shift ⟨a + y'.val, by omega⟩ y' rfl]
    exact past _ (by change M.val < a + y'.val; omega)
  have η'low : η' ∈ lettersBefore (τ + (δ - a)) := by
    rw [hη']
    split_ifs with c
    · rwa [c, Nat.sub_zero]
    · exact zero_mem _
  obtain ⟨m, rfl, D, I, R, ν, ν0, -, νlow, Rlow, -, rowzero, split, atm⟩ :=
    long_first_item hA hN (n := n - a) (τ := τ) (δ := δ - a) s0' cut₀' cut₁' g' τ0 before w'
      (by change w.val - a < τ; omega) η' η'low M' (by omega)
      (by rwa [show τ + (δ - a) = τ + δ - a by omega]) atM' past'
  refine ⟨D, I, fun y => if h : y - a < n - a + 1 then R ⟨y - a, h⟩ else 0, ν, ν0, νlow,
    fun y => ?_, fun y ay yM => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Rlow _
    · exact zero_mem _
  · have yl : y.val - a < n - a + 1 := by omega
    dsimp only
    rw [dite_eq_left yl, shift y ⟨y.val - a, yl⟩ (by change y.val = a + (y.val - a); omega)]
    rw [split, rowzero, ite_eq_left (show y.val - a ≤ M'.val by rw [Mv]; omega),
      show M'.val - (y.val - a) = M.val - y.val by rw [Mv]; omega]
  · rw [shift M M' (by omega)]
    exact atm

/-- Borders of different widths with low numerators vanish. -/
theorem widths_separate {K L : ℕ} (LK : L < K) (K0 : 0 < K) {ν₁ ν₂ χ₁ χ₂ : HField}
    (l₁ : ν₁ ∈ lettersBefore K) (l₂ : ν₂ ∈ lettersBefore L) (γ₁ : χ₁ - hK K ∈ lettersBefore K)
    (γ₂ : χ₂ - hK L ∈ lettersBefore L) (c₁ : χ₁ ≠ 0) (c₂ : χ₂ ≠ 0) (e : ν₁ / χ₁ = ν₂ / χ₂) :
    ν₂ = 0 := by
  set ℓ : ℕ+ := ⟨K, K0⟩ with hℓ
  have hℓv : (ℓ : ℕ) = K := rfl
  have cross : ν₁ * χ₂ = ν₂ * χ₁ := (div_eq_div_iff c₁ c₂).1 e
  have d := congrArg (dh ℓ) cross
  have a : dh ℓ χ₁ = 1 := by
    have : χ₁ = hK K + (χ₁ - hK K) := by ring
    rw [this, dh_add, γ₁ ℓ (by omega), add_zero, show K = (ℓ : ℕ) from rfl, dh_hK_self]
  have b : dh ℓ χ₂ = 0 := by
    have : χ₂ = hK L + (χ₂ - hK L) := by ring
    rw [this, dh_add, γ₂ ℓ (by omega), add_zero, dh_hK, ite_eq_right (by omega)]
  rw [dh_mul, dh_mul, l₁ ℓ (by omega), l₂ ℓ (by omega), a, b] at d
  simpa using d.symm

/-- **The rows vanish from column `τ + δ` on, or agree from column `δ` on.** -/
theorem rows_end_or_supp (hA : IsConnectedSkew A) (hN : span A = N) {s₁ s₂ n τ δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) (g₁ : s₁ + n < N) (g₂ : s₂ + n < N)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (δτ : δ < τ) (w : Fin (n + 1)) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ))
    (scalar : ∑ y, (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y
        - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y)
          * postForce (uS hA) τ y.val = 0)
    (al₁ : Opened A s₁ n τ δ w.val) (al₂ : Opened A s₂ n τ δ w.val) :
    (∀ l : Fin (n + 1), τ + δ ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l = 0 ∧
        postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l = 0) ∨
      ∀ l : Fin (n + 1), δ ≤ l.val →
        postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l
          = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l := by
  classical
  obtain ⟨a₁, a₁δ, a₁w, o₁, b₁, e₁⟩ := al₁
  obtain ⟨a₂, a₂δ, a₂w, o₂, b₂, e₂⟩ := al₂
  by_cases zero : a₁ = 0 ∧ a₂ = 0
  · obtain ⟨rfl, rfl⟩ := zero
    rcases rows_end_or_eq hA hN s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ τ0 before w wτ η hη
      scalar (by simpa using b₁) (by simpa using b₂) with far | equal
    · exact Or.inl far
    · exact Or.inr fun l _ => congrFun equal l
  refine or_iff_not_imp_left.2 fun far => ?_
  push Not at far
  obtain ⟨l₀, hl₀, ne₀⟩ := far
  set u := uS hA with hu_def
  set H₁ : Fin (n + 1) → HField :=
    fun y => postRow u (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y with hH₁
  set H₂ : Fin (n + 1) → HField :=
    fun y => postRow u (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y with hH₂
  change ∀ l : Fin (n + 1), δ ≤ l.val → H₁ l = H₂ l
  change ∑ y, (H₂ y - H₁ y) * postForce u τ y.val = 0 at scalar
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  have hu : ∀ k < τ, coeff k u ∈ lettersBefore τ := by
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
    intro k hk a ha
    rw [hu_def, uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  have inv := unit_inv_low u u0 hu
  obtain ⟨M, hM, max⟩ := (univ.filter fun y : Fin (n + 1) => τ + δ ≤ y.val ∧
      ¬(H₁ y = 0 ∧ H₂ y = 0)).exists_max_image (fun y => y.val)
    ⟨l₀, mem_filter.2 ⟨mem_univ _, hl₀, fun c => ne₀ c.1 c.2⟩⟩
  obtain ⟨-, Mτ, Mne⟩ := mem_filter.1 hM
  have beyond : ∀ y : Fin (n + 1), M.val < y.val → H₁ y = 0 ∧ H₂ y = 0 := fun y hy => by
    by_contra c
    have := max y (mem_filter.2 ⟨mem_univ _, by omega, c⟩)
    omega
  have supp : ∀ y : Fin (n + 1), M.val - τ + 1 ≤ y.val → H₂ y - H₁ y = 0 := by
    have U0 : coeff 0 (PowerSeries.trunc τ u : PowerSeries HField) = 1 := by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left τ0, u0]
    refine support_below_of_suffix (z := M.val + 1) U0 (fun y => H₂ y - H₁ y)
      (fun y hy => by
        have := beyond y (by omega)
        simp only [this.1, this.2, sub_self]) fun s hs hsz => ?_
    set ℓ : ℕ+ := ⟨τ + s.val, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = τ + s.val := rfl
    have low : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0 := fun k hk =>
      inv k (by omega) ℓ (by omega)
    have still : ∀ (W : WeakMask n), (∀ y : Fin (n + 1), M.val < y.val →
        postRow u W.inverse w η y = 0) → ∀ y, dh ℓ (postRow u W.inverse w η y) = 0 := by
      intro W e y
      rw [dh_etaRow W.isPaddedInverse u w η ℓ low (hη ℓ (by omega)), neg_eq_zero]
      refine sum_eq_zero fun q _ => ?_
      rw [sum_eq_zero fun p _ => ?_, zero_mul]
      rw [toep_X_pow]
      split_ifs with c
      · rw [e p (by omega), zero_mul]
      · rw [mul_zero]
    have d := congrArg (dh ℓ) scalar
    rw [dh_sum, dh_zero] at d
    refine Eq.trans (sum_congr rfl fun y _ => ?_) d
    have dB : dh ℓ (H₂ y - H₁ y) = 0 := by
      simp only [hH₁, hH₂]
      rw [sub_eq_add_neg, dh_add, dh_neg,
        still _ (fun y hy => (beyond y hy).2), still _ (fun y hy => (beyond y hy).1), neg_zero,
        add_zero]
    rw [dh_mul, dB, zero_mul, zero_add, dh_postForce u hu ℓ hℓv y s rfl]
    rfl
  have equalM : H₁ M = H₂ M := (sub_eq_zero.1 (supp M (by omega))).symm
  have M1 : H₁ M ≠ 0 := fun c => Mne ⟨c, equalM ▸ c⟩
  have M2 : H₂ M ≠ 0 := equalM ▸ M1
  have Mn : M.val ≤ n := Nat.lt_succ_iff.1 M.isLt
  have item := fun (s a : ℕ) (s0 : 0 < s) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n))
      (g : s + n < N) (aδ : a ≤ δ) (aw : a ≤ w.val) => opened_item hA hN s0 cut₀ cut₁ g τ0 before
    δτ w wτ η hη M Mτ a aδ aw
  obtain ⟨D₁, I₁, R₁, ν₁, ν₁0, ν₁low, R₁low, row₁, at₁⟩ :=
    item s₁ a₁ s₁0 cut₁₀ cut₁₁ g₁ a₁δ a₁w o₁ b₁ M1 fun y hy => (beyond y hy).1
  obtain ⟨D₂, I₂, R₂, ν₂, ν₂0, ν₂low, R₂low, row₂, at₂⟩ :=
    item s₂ a₂ s₂0 cut₂₀ cut₂₁ g₂ a₂δ a₂w o₂ b₂ M2 fun y hy => (beyond y hy).2
  have γlow : ∀ {D : Diagram} (hD : IsConnectedSkew D) {K : ℕ}, span D = K → 0 < K →
      chi hD - hK K ∈ lettersBefore K := by
    intro D hD K sp K0 b hb
    rw [sub_eq_add_neg, dh_add, dh_neg, dh_chi hD (by omega), dh_hK, sp]
    by_cases e : (b : ℕ) = K
    · rw [ite_eq_left e, ite_eq_left e.symm, add_neg_cancel]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e), neg_zero, add_zero]
  have borders : ν₁ / chi I₁.connected = ν₂ / chi I₂.connected := by
    rw [← at₁, ← at₂]
    exact equalM
  have same : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with h | h | h
    · exact absurd (widths_separate (K := M.val - a₁) (L := M.val - a₂) (by omega) (by omega)
        ν₁low ν₂low (γlow I₁.connected I₁.span_eq (by omega))
        (γlow I₂.connected I₂.span_eq (by omega)) (chi_ne_zero _) (chi_ne_zero _) borders) ν₂0
    · exact h
    · exact absurd (widths_separate (K := M.val - a₂) (L := M.val - a₁) (by omega) (by omega)
        ν₂low ν₁low (γlow I₂.connected I₂.span_eq (by omega))
        (γlow I₁.connected I₁.span_eq (by omega)) (chi_ne_zero _) (chi_ne_zero _)
        borders.symm) ν₁0
  subst same
  have a0 : 0 < a₁ := Nat.pos_of_ne_zero fun c => zero ⟨c, c⟩
  obtain ⟨k, wk, k2, kn, cutk⟩ := e₁.resolve_left a0.ne'
  -- the item ends before `2τ`
  have Mk : M.val < 2 * τ := by
    by_contra c
    refine M1 ?_
    have h := gapMask_stopFrom_lt hA s₁0 cut₁₀ cut₁₁ w ⟨k, by omega⟩ (Fin.le_def.2 wk)
      (b := 2 * τ) k2 cutk
    change postRow u (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η M = 0
    rw [← stopPostRow_eq]
    exact stopPostRow_eq_zero _ u w η M (Fin.lt_def.2 (by omega))
  set K := M.val - a₁ with hKv
  have K0 : 0 < K := by omega
  set ℓ : ℕ+ := ⟨K, K0⟩ with hℓ
  have hℓv : (ℓ : ℕ) = K := rfl
  have sp₁ : span D₁ = K := I₁.span_eq
  have sp₂ : span D₂ = K := I₂.span_eq
  set χ := chi I₁.connected with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  have dlow : ∀ x ∈ lettersBefore K, dh ℓ x = 0 := fun x hx => hx ℓ (by omega)
  have eqs : χ = chi I₂.connected ∧ ν₁ = ν₂ := by
    have e : ν₁ / (hK ℓ + (χ - hK K)) - ν₂ / (hK ℓ + (chi I₂.connected - hK K)) = 0 := by
      rw [hℓv, add_sub_cancel, add_sub_cancel]
      exact sub_eq_zero.2 borders
    have := (borders_separate ℓ ν₁ ν₂ _ _ 0 (dlow _ ν₁low) (dlow _ ν₂low)
      (dlow _ (γlow I₁.connected sp₁ K0)) (dlow _ (γlow I₂.connected sp₂ K0)) (dh_zero ℓ) e).2
    rcases this with ⟨p, q⟩ | ⟨-, q, -⟩
    · exact ⟨sub_left_injective p, q⟩
    · exact absurd q ν₁0
  obtain ⟨χe, νe⟩ := eqs
  subst νe
  have tlow : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K → ∀ j,
      uA (isConnectedSkew_rotate hD) j ∈ lettersBefore K := by
    intro D hD sp j b hb
    exact dh_uA _ (by rw [span_rotate]; omega) j
  have near : ∀ j < τ, uA (isConnectedSkew_rotate I₁.connected) j
      = uA (isConnectedSkew_rotate I₂.connected) j := by
    intro j hj
    set y : Fin (n + 1) := ⟨M.val - j, by omega⟩ with hy
    have yv : y.val = M.val - j := rfl
    have far : H₁ y = H₂ y := (sub_eq_zero.1 (supp y (by omega))).symm
    have a : H₁ y = R₁ y.val + ν₁ * (uA (isConnectedSkew_rotate I₁.connected) j / χ) := by
      have r := row₁ y (by omega) (by omega)
      rwa [show M.val - y.val = j by omega] at r
    have b : H₂ y = R₂ y.val + ν₁ * (uA (isConnectedSkew_rotate I₂.connected) j / χ) := by
      have r := row₂ y (by omega) (by omega)
      rwa [show M.val - y.val = j by omega, ← χe] at r
    set t₁ := uA (isConnectedSkew_rotate I₁.connected) j with ht₁
    set t₂ := uA (isConnectedSkew_rotate I₂.connected) j with ht₂
    have e : χ * (R₂ y.val - R₁ y.val) + ν₁ * (t₂ - t₁) = 0 := by
      rw [a, b] at far
      field_simp at far
      linear_combination -far
    have d := congrArg (dh ℓ) e
    have dχ : dh ℓ χ = 1 := by
      rw [dh_chi I₁.connected (by omega), ite_eq_left (by omega)]
    have dR : dh ℓ (R₂ y.val - R₁ y.val) = 0 := dlow _ (sub_mem (R₂low _) (R₁low _))
    have dt : dh ℓ (t₂ - t₁) = 0 :=
      dlow _ (sub_mem (tlow I₂.connected sp₂ j) (tlow I₁.connected sp₁ j))
    rw [dh_add, dh_mul, dh_mul, dχ, dR, dlow _ ν₁low, dt, dh_zero, one_mul, mul_zero,
      add_zero, zero_mul, mul_zero, add_zero, add_zero] at d
    rw [d, mul_zero, zero_add] at e
    exact (sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left ν₁0)).symm
  have sch : cellSchur D₁ = cellSchur D₂ :=
    cellSchur_eq_of_chi_eq I₁.connected I₂.connected (sp₁.trans sp₂.symm) χe
  have all : ∀ j, uA (isConnectedSkew_rotate I₂.connected) j
      = uA (isConnectedSkew_rotate I₁.connected) j := by
    by_contra c
    push Not at c
    have ex : ∃ j, uA (isConnectedSkew_rotate I₁.connected) j
        ≠ uA (isConnectedSkew_rotate I₂.connected) j :=
      let ⟨j, h⟩ := c
      ⟨j, h.symm⟩
    set t := Nat.find ex with ht
    have td : uA (isConnectedSkew_rotate I₁.connected) t
        ≠ uA (isConnectedSkew_rotate I₂.connected) t := Nat.find_spec ex
    have tbig : τ ≤ t := by
      by_contra q
      exact td (near t (by omega))
    have low' : ∀ i < t, uA (isConnectedSkew_rotate I₁.connected) i
        = uA (isConnectedSkew_rotate I₂.connected) i :=
      fun i hi => not_not.1 (Nat.find_min ex hi)
    have ne : ¬IsTranslate (rotate D₁) (rotate D₂) := by
      rintro ⟨v, hv⟩
      exact td (congrFun (CenterWitness.uA_translate (isConnectedSkew_rotate I₁.connected)
        (isConnectedSkew_rotate I₂.connected) v hv) t)
    have half := eq_half (isConnectedSkew_rotate I₁.connected)
      (isConnectedSkew_rotate I₂.connected)
      (by rw [cellSchur_rotate, cellSchur_rotate, sch]) ne (show 0 < t by omega) low' td
    rw [span_rotate, sp₁] at half
    omega
  -- the two windows started at the opening agree
  have cut₀₁ : IsCut A (s₁ + a₁ - 1) := o₁.resolve_left a0.ne'
  have cut₀₂ : IsCut A (s₂ + a₁ - 1) := o₂.resolve_left a0.ne'
  have an : a₁ ≤ n := by omega
  have cut₁₁' : IsCut A (s₁ + a₁ + (n - a₁)) := by
    rwa [show s₁ + a₁ + (n - a₁) = s₁ + n by omega]
  have cut₂₁' : IsCut A (s₂ + a₁ + (n - a₁)) := by
    rwa [show s₂ + a₁ + (n - a₁) = s₂ + n by omega]
  set w' : Fin (n - a₁ + 1) := ⟨w.val - a₁, by omega⟩ with hw'
  have equal := rows_eq_of_equal_items hA hN (n := n - a₁) (K := K) (by omega) (by omega) cut₀₁
    cut₁₁' cut₀₂ cut₂₁' (by omega) (by omega) I₁ I₂ K0 (by omega) all w' 0
    (by change w.val - a₁ ≤ K; omega)
  intro l hl
  have ll := l.isLt
  set l' : Fin (n - a₁ + 1) := ⟨l.val - a₁, by omega⟩ with hl'
  have p := postRow_opened hA hN s₁0 a0 cut₁₀ cut₁₁ g₁ cut₀₁ w a₁w η (by omega) cut₁₁' w' rfl l l'
    (by change l.val = a₁ + (l.val - a₁); omega)
  have q := postRow_opened hA hN s₂0 a0 cut₂₀ cut₂₁ g₂ cut₀₂ w a₁w η (by omega) cut₂₁' w' rfl l l'
    (by change l.val = a₁ + (l.val - a₁); omega)
  exact p.trans ((congrFun equal l').trans q.symm)

/-- **The bottom equality of `lem:whole-force`** with openings after the start of the gaps. -/
theorem bottom_row_eq_opened (hA : IsConnectedSkew A) (hN : span A = N) {s₁ s₂ n z δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) (g₁ : s₁ + n < N) (g₂ : s₂ + n < N)
    (z0 : 0 < z) (before : IsCut A (z - 1)) (δz : δ < z) (w : Fin (n + 1)) (wz : w.val < z)
    (η : HField) (hη : η ∈ lettersBefore (z + δ))
    (al₁ : Opened A s₁ n z δ w.val) (al₂ : Opened A s₂ n z δ w.val)
    (scalar : ∑ y, (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y
        - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y)
          * postForce (uS hA) z y.val = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ →
      (toep n (uS hA)⁻¹ * ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
        - (gapMask hA s₁0 cut₁₀ cut₁₁).inverse)) i = 0)
    (zeroth : (((gapMask hA s₂0 cut₂₀ cut₂₁).inverse - (gapMask hA s₁0 cut₁₀ cut₁₁).inverse)
          *ᵥ fun l => postForce (uS hA) z l.val) 0 = 0 →
      (gapMask hA s₁0 cut₁₀ cut₁₁).inverse 0 = (gapMask hA s₂0 cut₂₀ cut₂₁).inverse 0) :
    postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η
      = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η := by
  have dich := rows_end_or_supp hA hN s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ z0 before δz w wz η
    hη scalar al₁ al₂
  set u := uS hA with hu_def
  set W₁ := gapMask hA s₁0 cut₁₀ cut₁₁ with hW₁
  set W₂ := gapMask hA s₂0 cut₂₀ cut₂₁ with hW₂
  set f : Fin (n + 1) → HField := fun l => postForce u z l.val with hf
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
  have hu : ∀ k < z, coeff k u ∈ lettersBefore z := fun k hk a ha => by
    rw [hu_def, uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  have D0 : ∀ i j : Fin (n + 1), i < j → toep n u⁻¹ i j = 0 := fun i j h => by
    rw [toep, of_apply, ite_eq_right (not_le.2 h)]
  have D1 : ∀ i : Fin (n + 1), toep n u⁻¹ i i ≠ 0 := fun i => by
    rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
    exact one_ne_zero
  have inv := unit_inv_low u u0 hu
  have minimal := fun (W : Matrix (Fin (n + 1)) (Fin (n + 1)) HField)
      (agree : ∀ i j, i ≤ j → W i j = (toep n u⁻¹ * (W₂.inverse - W₁.inverse)) i j) =>
    rank_le_of_visible W₁.isPaddedInverse W₂.isPaddedInverse W₁.card_eq D0 D1 W agree
  have zero : ((W₂.inverse - W₁.inverse) *ᵥ f) 0 ≠ 0
      ∨ (toep n u⁻¹ * (W₂.inverse - W₁.inverse)) 0 = 0 := by
    by_cases h0 : ((W₂.inverse - W₁.inverse) *ᵥ f) 0 = 0
    · refine Or.inr (funext fun j => ?_)
      have e := zeroth h0
      rw [mul_apply]
      refine sum_eq_zero fun x _ => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · rw [Matrix.sub_apply, e, sub_self, mul_zero]
      · rw [D0 0 x (Fin.pos_of_ne_zero hx), zero_mul]
    · exact Or.inl h0
  rcases dich with far | agree
  · exact postRow_eq_of_data W₁.isPaddedInverse W₂.isPaddedInverse z0 u u0 hu w η
      (fun k hk => inv k (by omega)) hη δz (fun l hl => (far l (by omega)).1)
      (fun l hl => (far l (by omega)).2) scalar
      (fun t ht _ p q hp => by rw [(far p (by omega)).1, zero_mul]) (fun i j => i ≤ j) minimal
      rows (fun i j hi hij => le_trans hi hij) zero
  · exact postRow_eq_of_supp u u0 w η (fun l hl => sub_eq_zero.2 (agree l hl).symm) scalar
      (fun i j => i ≤ j) minimal rows (fun i j hi hij => le_trans hi hij) zero

end SkewExistenceAyb.Forces
