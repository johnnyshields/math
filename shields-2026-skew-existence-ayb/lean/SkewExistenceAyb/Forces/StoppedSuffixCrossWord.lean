/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: lean/SkewExistenceAyb/Forces/StoppedSuffixCurrent.lean (rank-to-span step)
import SkewExistenceAyb.Forces.StoppedSuffixContinuation

/-!
# Stopped suffix on separate actual words

The two gap masks are realized in independently connected diagrams. Their
post rows and force use one shared unit, namely the first word's unit; only
its coefficients below the prefix date matter. No equal padded rows or
separate-word support are assumed.
-/
namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.History SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

/-- The short-item hypothesis survives a real continuation: an item through
`w` cannot cross its old height-one cut. -/
theorem cross_shortItems_of_prefix {A E : Diagram} (hE : IsConnectedSkew E)
    {s n N τ δ w : ℕ} (s0 : 0 < s) (wn : w ≤ n)
    (stop : IsCut E (s + n))
    (words : ∀ k ≤ s + n, wordX E k = wordX A k ∧ wordY E k = wordY A k)
    (short : ShortItems A s n τ δ w) : ShortItems E s N τ δ w := by
  have height : ∀ k ≤ s + n, heightB E k = heightB A k := by
    intro k hk
    change wordHeight (wordX E) (wordY E) k = wordHeight (wordX A) (wordY A) k
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(words i (by omega)).1, (words i (by omega)).2]
  intro g j g0 gw wj jN threshold equal interior
  by_cases jn : j ≤ n
  · apply short g j g0 gw wj jn threshold
    · rw [← height (s + j) (by omega), ← height (s + g - 1) (by omega)]
      exact equal
    · intro k gk kj
      rw [← height (s + g - 1) (by omega), ← height (s + k) (by omega)]
      exact interior k gk kj
  · have gn : g ≤ n := by omega
    have nj : n < j := by omega
    have inside : s + g - 1 < span E := by have := stop.1; omega
    have pos := (closedWord_wordX_wordY hE).height_pos (s + g - 1) inside
    change 0 < heightB E (s + g - 1) at pos
    have h := interior n gn nj
    rw [stop.2] at h
    omega

/-- A realized unequal pair: the first word extends the short stop and the
second word supplies the long stop. Support is obtained on the full retained
window and mapped back to the original short post row. -/
theorem unequal_cross_support {A E B : Diagram}
    (hA : IsConnectedSkew A) (hE : IsConnectedSkew E) (hB : IsConnectedSkew B)
    {s s₂ n N τ δ : ℕ} (s0 : 0 < s) (s₂0 : 0 < s₂) (nN : n < N)
    (a0 : IsCut A (s - 1)) (a1 : IsCut A (s + n))
    (e0 : IsCut E (s - 1)) (e1 : IsCut E (s + n)) (eN : IsCut E (s + N))
    (b0 : IsCut B (s₂ - 1)) (bN : IsCut B (s₂ + N))
    (words : ∀ i ≤ s + n, wordX E i = wordX A i ∧ wordY E i = wordY A i)
    (τ0 : 0 < τ) (before : IsCut E (τ - 1)) (w : Fin (n + 1))
    (δw : δ ≤ w.val) (wτ : w.val < τ) (η : HField)
    (hη : η ∈ lettersBefore (τ + δ))
    (low : ∑ y : Fin (N + 1),
      (postRow (uS hE) (gapMask hB s₂0 b0 bN).inverse ⟨w.val, by omega⟩ η y -
       postRow (uS hE) (gapMask hE s0 e0 eN).inverse ⟨w.val, by omega⟩ η y) *
       postForce (uS hE) τ y.val ∈ lettersBefore (τ + δ))
    (al₁ : ShortItems A s n τ δ w.val)
    (al₂ : ShortItems B s₂ N τ δ w.val) :
    (∀ l : Fin (N + 1), δ ≤ l.val →
      postRow (uS hE) (gapMask hE s0 e0 eN).inverse ⟨w.val, by omega⟩ η l =
      postRow (uS hE) (gapMask hB s₂0 b0 bN).inverse ⟨w.val, by omega⟩ η l) ∧
    (∀ l : Fin (n + 1), δ ≤ l.val →
      postRow (uS hE) (gapMask hA s0 a0 a1).inverse w η l =
      postRow (uS hE) (gapMask hB s₂0 b0 bN).inverse
        ⟨w.val, by omega⟩ η ⟨l.val, by omega⟩) := by
  have al₁E : ShortItems E s N τ δ w.val :=
    cross_shortItems_of_prefix hE s0 (Nat.le_of_lt_succ w.isLt) e1 words al₁
  have supp := stopped_rows_agree_cross hE hB s0 s₂0 e0 eN b0 bN eN.1 bN.1 τ0 before
    ⟨w.val, by omega⟩ δw wτ η hη low al₁E al₂
  refine ⟨supp, ?_⟩
  intro l hl
  have eq := supp ⟨l.val, by omega⟩ hl
  rw [continuation_postRow hA hE s0 nN a0 a1 e0 e1 eN words] at eq
  exact eq

/-- Actual two-word hypotheses for the stopped-suffix support statement. -/
structure CrossSuffix (n : ℕ) where
  A₁ : Diagram
  A₂ : Diagram
  h₁ : IsConnectedSkew A₁
  h₂ : IsConnectedSkew A₂
  s₁ : ℕ
  s₂ : ℕ
  τ : ℕ
  δ : ℕ
  s₁0 : 0 < s₁
  s₂0 : 0 < s₂
  cut₁₀ : IsCut A₁ (s₁ - 1)
  cut₁₁ : IsCut A₁ (s₁ + n)
  cut₂₀ : IsCut A₂ (s₂ - 1)
  cut₂₁ : IsCut A₂ (s₂ + n)
  g₁ : s₁ + n < span A₁
  g₂ : s₂ + n < span A₂
  τ0 : 0 < τ
  before : IsCut A₁ (τ - 1)
  w : Fin (n + 1)
  δw : δ ≤ w.val
  wτ : w.val < τ
  η : HField
  hη : η ∈ lettersBefore (τ + δ)
  low : ∑ y : Fin (n + 1),
    (postRow (uS h₁) (gapMask h₂ s₂0 cut₂₀ cut₂₁).inverse w η y -
      postRow (uS h₁) (gapMask h₁ s₁0 cut₁₀ cut₁₁).inverse w η y) *
        postForce (uS h₁) τ y.val ∈ lettersBefore (τ + δ)
  al₁ : ShortItems A₁ s₁ n τ δ w.val
  al₂ : ShortItems A₂ s₂ n τ δ w.val

namespace CrossSuffix
variable {n : ℕ} (C : CrossSuffix n)

noncomputable def W₁ : WeakMask n := gapMask C.h₁ C.s₁0 C.cut₁₀ C.cut₁₁
noncomputable def W₂ : WeakMask n := gapMask C.h₂ C.s₂0 C.cut₂₀ C.cut₂₁
noncomputable def unit : PowerSeries HField := uS C.h₁
noncomputable def B : Fin (n + 1) → HField := fun l =>
  postRow C.unit C.W₂.inverse C.w C.η l - postRow C.unit C.W₁.inverse C.w C.η l
noncomputable def Z : Matrix (Fin (n + 1)) (Fin (n + 1)) HField :=
  toep n C.unit⁻¹ * (C.W₂.inverse - C.W₁.inverse)

/-- Support is produced by the cross-word core, not assumed on the padding. -/
theorem support : ∀ l : Fin (n + 1), C.δ ≤ l.val →
    postRow C.unit C.W₁.inverse C.w C.η l = postRow C.unit C.W₂.inverse C.w C.η l := by
  exact stopped_rows_agree_cross C.h₁ C.h₂ C.s₁0 C.s₂0 C.cut₁₀ C.cut₁₁ C.cut₂₀ C.cut₂₁
    C.g₁ C.g₂ C.τ0 C.before C.w C.δw C.wτ C.η C.hη C.low C.al₁ C.al₂

/-- The support and visible-triangle rank principle put the difference in the
span of the earlier rows, for these separately realized masks. -/
theorem span : C.B ∈ Submodule.span HField (C.Z '' {i | i.val < C.δ}) := by
  have u0 : coeff 0 C.unit = 1 := by rw [unit, uS, PowerSeries.coeff_mk, uA_zero]
  have D0 : ∀ i j : Fin (n + 1), i < j → toep n C.unit⁻¹ i j = 0 := by
    intro i j h
    rw [toep, of_apply, ite_eq_right (not_le.2 h)]
  have D1 : ∀ i : Fin (n + 1), toep n C.unit⁻¹ i i = 1 := by
    intro i
    rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
  have Z0 : C.Z 0 = (C.W₂.inverse - C.W₁.inverse) 0 := by
    funext j
    rw [Z, mul_apply, sum_eq_single 0]
    · rw [D1, one_mul]
    · exact fun b _ hb => by rw [D0 0 b (Fin.pos_of_ne_zero hb), zero_mul]
    · exact fun c => absurd (mem_univ _) c
  have row : (fun j => C.Z C.w j - C.η * C.Z 0 j) = C.B := by
    funext j
    rw [Z0, Z, Matrix.mul_sub, Matrix.sub_apply]
    simp only [B, postRow, Matrix.sub_apply]
    ring
  rw [← row]
  refine mem_span_rows_of_visible_minimal _ (fun i j => i ≤ j)
    (fun W h => rank_le_of_visible C.W₁.isPaddedInverse C.W₂.isPaddedInverse C.W₁.card_eq D0
      (fun i => by rw [D1]; exact one_ne_zero) W h)
    C.δ (fun i j hi hij => le_trans hi hij) C.w C.η fun j hj => ?_
  change C.Z C.w j - C.η * C.Z 0 j = 0
  rw [congrFun row j]
  change postRow C.unit C.W₂.inverse C.w C.η j -
    postRow C.unit C.W₁.inverse C.w C.η j = 0
  rw [C.support j hj, sub_self]

/-- Scalar and row-multiple assumptions yield equality also at zero amplitude. -/
theorem equal (scalar : ∑ y, C.B y * postForce C.unit C.τ y.val = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < C.δ → ∃ c : HField,
      C.Z i = c • C.Z 0) :
    postRow C.unit C.W₁.inverse C.w C.η = postRow C.unit C.W₂.inverse C.w C.η := by
  have u0 : coeff 0 C.unit = 1 := by rw [unit, uS, PowerSeries.coeff_mk, uA_zero]
  exact continuation_rows_equal_of_support C.unit u0 C.W₁ C.W₂ C.w C.η C.support scalar rows
    (continuation_row_zero_of_psi C.h₁ C.τ0 C.before C.W₁ C.W₂)

/-- At nonzero amplitude both manuscript endings hold, without a padded-row hypothesis. -/
theorem endings (scalar : ∑ y, C.B y * postForce C.unit C.τ y.val = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < C.δ → ∃ c : HField,
      C.Z i = c • C.Z 0)
    (lam : ((C.W₂.inverse - C.W₁.inverse) *ᵥ
      fun l => postForce C.unit C.τ l.val) 0 ≠ 0) :
    (∀ l : Fin (n + 1), C.τ + C.δ ≤ l.val →
      postRow C.unit C.W₁.inverse C.w C.η l = 0) ∧
    (C.η ∈ lettersBefore C.τ → ∀ l : Fin (n + 1), C.τ ≤ l.val →
      postRow C.unit C.W₁.inverse C.w C.η l = 0) := by
  have eq := C.equal scalar rows
  exact ⟨continuation_rows_end_of_equal C.h₁ C.τ0 C.before (by omega)
      C.W₁ C.W₂ C.w C.wτ C.η C.hη lam eq,
    fun hη₀ => continuation_rows_end_of_equal C.h₁ C.τ0 C.before (by omega)
      C.W₁ C.W₂ C.w C.wτ C.η hη₀ lam eq⟩

/-- Both endings also hold on the original short window of a realized
continuation; the comparison window may belong to another actual word. -/
theorem unequal_endings_on_short {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ}
    (mn : m < n) (a0 : IsCut A (C.s₁ - 1)) (a1 : IsCut A (C.s₁ + m))
    (e1 : IsCut C.A₁ (C.s₁ + m))
    (words : ∀ i ≤ C.s₁ + m, wordX C.A₁ i = wordX A i ∧ wordY C.A₁ i = wordY A i)
    (w₀ : Fin (m + 1)) (hw : w₀.val = C.w.val)
    (scalar : ∑ y, C.B y * postForce C.unit C.τ y.val = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < C.δ → ∃ c : HField,
      C.Z i = c • C.Z 0)
    (lam : ((C.W₂.inverse - C.W₁.inverse) *ᵥ
      fun l => postForce C.unit C.τ l.val) 0 ≠ 0) :
    (∀ l : Fin (m + 1), C.τ + C.δ ≤ l.val →
      postRow C.unit (gapMask hA C.s₁0 a0 a1).inverse w₀ C.η l = 0) ∧
    (C.η ∈ lettersBefore C.τ → ∀ l : Fin (m + 1), C.τ ≤ l.val →
      postRow C.unit (gapMask hA C.s₁0 a0 a1).inverse w₀ C.η l = 0) := by
  have we : (⟨w₀.val, by omega⟩ : Fin (n + 1)) = C.w := Fin.ext hw
  obtain ⟨endδ, end₀⟩ := C.endings scalar rows lam
  constructor
  · intro l hl
    have q := endδ ⟨l.val, by omega⟩ hl
    change postRow C.unit (gapMask C.h₁ C.s₁0 C.cut₁₀ C.cut₁₁).inverse C.w C.η
      ⟨l.val, by omega⟩ = 0 at q
    rw [← we, continuation_postRow hA C.h₁ C.s₁0 mn a0 a1 C.cut₁₀ e1 C.cut₁₁ words] at q
    exact q
  · intro hη₀ l hl
    have q := end₀ hη₀ ⟨l.val, by omega⟩ hl
    change postRow C.unit (gapMask C.h₁ C.s₁0 C.cut₁₀ C.cut₁₁).inverse C.w C.η
      ⟨l.val, by omega⟩ = 0 at q
    rw [← we, continuation_postRow hA C.h₁ C.s₁0 mn a0 a1 C.cut₁₀ e1 C.cut₁₁ words] at q
    exact q

end CrossSuffix
end SkewExistenceAyb.Forces
