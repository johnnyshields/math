/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.StoppedSuffixCrossWord

/-!
# Assembly on the original stopped masks

The matrices in this module are the original weak inverses, extended by zero
only after their actual stops. The auxiliary connected continuations are
constructed inside the proofs, not supplied by the caller.
-/
namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.History SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

/-- The paper's zero extension of an actual stopped inverse. -/
noncomputable def stoppedZeroPad {n N : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField := fun x y =>
  if hx : x.val ≤ n then if hy : y.val ≤ n then L ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
  else 0 else 0

/-- Zero padding is realized by a connected word for every common extent.
The new closing lies outside the retained window. -/
theorem exists_stopped_zero_pad {A : Diagram} (hA : IsConnectedSkew A)
    {s n N : ℕ} (s0 : 0 < s) (nN : n ≤ N)
    (a0 : IsCut A (s - 1)) (a1 : IsCut A (s + n)) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E)
      (e0 : IsCut E (s - 1)) (_e1 : IsCut E (s + n)) (eN : IsCut E (s + N)),
      (∀ i ≤ s + n, wordX E i = wordX A i ∧ wordY E i = wordY A i) ∧
      (∀ i ≤ s + n, uA hE i = uA hA i) ∧
      (gapMask hE s0 e0 eN).inverse =
        stoppedZeroPad (gapMask hA s0 a0 a1).inverse := by
  by_cases eq : n = N
  · subst N
    refine ⟨A, hA, a0, a1, a1, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, ?_⟩
    ext x y
    simp [stoppedZeroPad, show x.val ≤ n by have := x.isLt; omega,
      show y.val ≤ n by have := y.isLt; omega]
  · have strict : n < N := by omega
    obtain ⟨E, hE, e0, e1, eN, hs, words, vacant, inputs, -, -, -, inverse, empty, -, -⟩ :=
      exists_unequal_vacant_branch hA (τ := 0) s0 strict (by omega) a0 a1
    refine ⟨E, hE, e0, e1, eN, words, inputs, ?_⟩
    ext x y
    by_cases hx : x.val ≤ n
    · by_cases hy : y.val ≤ n
      · have eqinv := congrFun (congrFun inverse ⟨x.val, by omega⟩) ⟨y.val, by omega⟩
        have same : (gapMask hE s0 e0 eN).inverse x y =
            (gapMask hE s0 e0 e1).inverse ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
          rw [gapMask_inverse hE rfl s0 e0 eN eN.1,
            gapMask_inverse hE rfl s0 e0 e1 e1.1]
        simpa [stoppedZeroPad, hx, hy] using same.trans eqinv
      · have zero : (gapMask hE s0 e0 eN).inverse x y = 0 := by
          by_contra nz
          exact (empty y (by omega)).2 ((gapMask hE s0 e0 eN).isPaddedInverse.support x y nz).2
        simp [stoppedZeroPad, hx, hy, zero]
    · have zero : (gapMask hE s0 e0 eN).inverse x y = 0 := by
        by_contra nz
        exact (empty x (by omega)).1 ((gapMask hE s0 e0 eN).isPaddedInverse.support x y nz).1
      simp [stoppedZeroPad, hx, zero]

/-- Preserve the prefix as well as the padded mask. Only the strictly padded
case needs the prefix to lie within the retained original word. -/
theorem exists_stopped_zero_pad_with_prefix {A : Diagram} (hA : IsConnectedSkew A)
    {s n N τ : ℕ} (s0 : 0 < s) (nN : n ≤ N)
    (a0 : IsCut A (s - 1)) (a1 : IsCut A (s + n))
    (before : IsCut A (τ - 1)) (cap : n < N → τ ≤ s + n + 1) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E)
      (e0 : IsCut E (s - 1)) (_e1 : IsCut E (s + n)) (eN : IsCut E (s + N)),
      IsCut E (τ - 1) ∧
      (∀ i ≤ s + n, wordX E i = wordX A i ∧ wordY E i = wordY A i) ∧
      (∀ i < τ, uA hE i = uA hA i) ∧
      (gapMask hE s0 e0 eN).inverse =
        stoppedZeroPad (gapMask hA s0 a0 a1).inverse := by
  by_cases strict : n < N
  · obtain ⟨E, hE, e0, e1, eN, words, inputs, inv⟩ :=
      exists_stopped_zero_pad hA s0 nN a0 a1
    have bound := cap strict
    have bef : IsCut E (τ - 1) :=
      continuation_cut words (by have := eN.1; omega) (by omega) before
    exact ⟨E, hE, e0, e1, eN, bef, words, fun i hi => inputs i (by omega), inv⟩
  · have eq : n = N := by omega
    subst N
    refine ⟨A, hA, a0, a1, a1, before, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, ?_⟩
    ext x y
    simp [stoppedZeroPad, show x.val ≤ n by have := x.isLt; omega,
      show y.val ≤ n by have := y.isLt; omega]

/-- The capped unit controls the force and precisely the low rows of both
the post operator and the full difference matrix. -/
theorem stopped_unit_low_transport {N τ : ℕ} (u v : PowerSeries HField)
    (u0 : coeff 0 u = 1) (v0 : coeff 0 v = 1)
    (same : ∀ k < τ, coeff k u = coeff k v)
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    (∀ l, postForce u τ l = postForce v τ l) ∧
    (∀ w : Fin (N + 1), w.val < τ → ∀ η, postRow u L w η = postRow v L w η) ∧
    (∀ i : Fin (N + 1), i.val < τ → (toep N u⁻¹ * L) i = (toep N v⁻¹ * L) i) := by
  have inv : ∀ j < τ, coeff j u⁻¹ = coeff j v⁻¹ := by
    intro j hj
    have h1 : toep j u = toep j v := toep_congr fun k hk => same k (by omega)
    have hu : PowerSeries.constantCoeff u ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
      exact one_ne_zero
    have hv : PowerSeries.constantCoeff v ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, v0]
      exact one_ne_zero
    have h2 := toep_inv_congr hu hv h1
    have h3 := congrFun (congrFun h2 (Fin.last j)) 0
    simpa [toep] using h3
  have row : ∀ i : Fin (N + 1), i.val < τ →
      (toep N u⁻¹ * L) i = (toep N v⁻¹ * L) i := by
    intro i hi
    funext y
    rw [mul_apply, mul_apply]
    refine sum_congr rfl fun x _ => ?_
    simp only [toep, of_apply]
    split_ifs
    · rw [inv (i.val - x.val) (by omega)]
    · rfl
  refine ⟨?_, ?_, row⟩
  · intro l
    unfold postForce
    refine sum_congr rfl fun k hk => ?_
    rw [same k (mem_range.1 hk)]
  · intro w hw η
    funext j
    simp only [postRow]
    rw [congrFun (row w hw) j]

/-- Original actual stopped windows and their common prefix cut. -/
structure StoppedAssembly where
  A₁ : Diagram
  A₂ : Diagram
  h₁ : IsConnectedSkew A₁
  h₂ : IsConnectedSkew A₂
  s₁ : ℕ
  s₂ : ℕ
  n₁ : ℕ
  n₂ : ℕ
  N : ℕ
  Nmax : N = max n₁ n₂
  τ : ℕ
  δ : ℕ
  s₁0 : 0 < s₁
  s₂0 : 0 < s₂
  cut₁₀ : IsCut A₁ (s₁ - 1)
  cut₁₁ : IsCut A₁ (s₁ + n₁)
  cut₂₀ : IsCut A₂ (s₂ - 1)
  cut₂₁ : IsCut A₂ (s₂ + n₂)
  τ0 : 0 < τ
  before₁ : IsCut A₁ (τ - 1)
  before₂ : IsCut A₂ (τ - 1)
  common : ∀ k < τ, uA h₁ k = uA h₂ k
  w : ℕ
  wn₁ : w ≤ n₁
  wn₂ : w ≤ n₂
  wτ : w < τ
  δw : δ ≤ w
  η : HField
  hη : η ∈ lettersBefore (τ + δ)
  al₁ : ShortItems A₁ s₁ n₁ τ δ w
  al₂ : ShortItems A₂ s₂ n₂ τ δ w

namespace StoppedAssembly
variable (S : StoppedAssembly)

noncomputable def U : PowerSeries HField := (PowerSeries.trunc S.τ (uS S.h₁) : PowerSeries HField)
noncomputable def L₁ : Matrix (Fin (S.N + 1)) (Fin (S.N + 1)) HField :=
  stoppedZeroPad (gapMask S.h₁ S.s₁0 S.cut₁₀ S.cut₁₁).inverse
noncomputable def L₂ : Matrix (Fin (S.N + 1)) (Fin (S.N + 1)) HField :=
  stoppedZeroPad (gapMask S.h₂ S.s₂0 S.cut₂₀ S.cut₂₁).inverse
def row : Fin (S.N + 1) := ⟨S.w, by have := S.wn₁; have := S.Nmax; omega⟩
noncomputable def H₁ : Fin (S.N + 1) → HField := postRow S.U S.L₁ S.row S.η
noncomputable def H₂ : Fin (S.N + 1) → HField := postRow S.U S.L₂ S.row S.η
noncomputable def B : Fin (S.N + 1) → HField := fun j => S.H₂ j - S.H₁ j
noncomputable def Z : Matrix (Fin (S.N + 1)) (Fin (S.N + 1)) HField :=
  toep S.N S.U⁻¹ * (S.L₂ - S.L₁)
noncomputable def f : Fin (S.N + 1) → HField := fun j => postForce S.U S.τ j.val
noncomputable def lambda : HField := ((S.L₂ - S.L₁) *ᵥ S.f) 0

/-- Swap the two actual windows while keeping the same common extent. -/
abbrev swap : StoppedAssembly where
  A₁ := S.A₂
  A₂ := S.A₁
  h₁ := S.h₂
  h₂ := S.h₁
  s₁ := S.s₂
  s₂ := S.s₁
  n₁ := S.n₂
  n₂ := S.n₁
  N := S.N
  Nmax := by rw [S.Nmax, Nat.max_comm]
  τ := S.τ
  δ := S.δ
  s₁0 := S.s₂0
  s₂0 := S.s₁0
  cut₁₀ := S.cut₂₀
  cut₁₁ := S.cut₂₁
  cut₂₀ := S.cut₁₀
  cut₂₁ := S.cut₁₁
  τ0 := S.τ0
  before₁ := S.before₂
  before₂ := S.before₁
  common := fun k hk => (S.common k hk).symm
  w := S.w
  wn₁ := S.wn₂
  wn₂ := S.wn₁
  wτ := S.wτ
  δw := S.δw
  η := S.η
  hη := S.hη
  al₁ := S.al₂
  al₂ := S.al₁

private theorem swap_U : S.swap.U = S.U := by
  ext k
  simp only [U, swap, Polynomial.coeff_coe, PowerSeries.coeff_trunc, uS, PowerSeries.coeff_mk]
  split_ifs with h
  · exact (S.common k h).symm
  · rfl

private theorem swap_L₁ : S.swap.L₁ = S.L₂ := rfl
private theorem swap_L₂ : S.swap.L₂ = S.L₁ := rfl
private theorem swap_row : S.swap.row = S.row := Fin.ext rfl

private theorem swap_H₁ : S.swap.H₁ = S.H₂ := by
  change postRow S.swap.U S.swap.L₁ S.swap.row S.η = postRow S.U S.L₂ S.row S.η
  rw [swap_U, swap_L₁, swap_row]

private theorem swap_H₂ : S.swap.H₂ = S.H₁ := by
  change postRow S.swap.U S.swap.L₂ S.swap.row S.η = postRow S.U S.L₁ S.row S.η
  rw [swap_U, swap_L₂, swap_row]

private theorem swap_B : S.swap.B = -S.B := by
  change (fun j => S.swap.H₂ j - S.swap.H₁ j) = -(fun j => S.H₂ j - S.H₁ j)
  rw [swap_H₁, swap_H₂]
  funext j
  change S.H₁ j - S.H₂ j = -(S.H₂ j - S.H₁ j)
  ring

private theorem swap_Z : S.swap.Z = -S.Z := by
  change toep S.N S.swap.U⁻¹ * (S.swap.L₂ - S.swap.L₁) =
    -(toep S.N S.U⁻¹ * (S.L₂ - S.L₁))
  rw [swap_U, swap_L₁, swap_L₂]
  have h : S.L₁ - S.L₂ = -(S.L₂ - S.L₁) := by abel
  rw [h, Matrix.mul_neg]

private theorem swap_f : S.swap.f = S.f := by
  funext j
  change postForce S.swap.U S.τ j.val = postForce S.U S.τ j.val
  rw [swap_U]

private theorem swap_lambda : S.swap.lambda = -S.lambda := by
  change ((S.swap.L₂ - S.swap.L₁) *ᵥ S.swap.f) 0 = -((S.L₂ - S.L₁) *ᵥ S.f) 0
  rw [swap_L₁, swap_L₂, swap_f]
  have h : S.L₁ - S.L₂ = -(S.L₂ - S.L₁) := by abel
  rw [h, neg_mulVec, Pi.neg_apply]


/-- Appendix F, `lem:stopped-suffix`, on the original zero-padded stopped
inverses. Both actual continuations are constructed internally. -/
theorem stopped_suffix_ordered
    (cap : S.n₁ < S.N → S.τ ≤ S.s₁ + S.n₁ + 1)
    (low : ∑ y, S.B y * S.f y ∈ lettersBefore (S.τ + S.δ)) :
    (∀ j : Fin (S.N + 1), S.δ ≤ j.val → S.B j = 0) ∧
    (S.B ∈ Submodule.span HField (S.Z '' {i | i.val < S.δ})) ∧
    ((∑ y, S.B y * S.f y = 0) →
      (∀ i : Fin (S.N + 1), i ≠ 0 → i.val < S.δ → ∃ c : HField, S.Z i = c • S.Z 0) →
      S.H₁ = S.H₂) ∧
    ((∑ y, S.B y * S.f y = 0) →
      (∀ i : Fin (S.N + 1), i ≠ 0 → i.val < S.δ → ∃ c : HField, S.Z i = c • S.Z 0) →
      S.lambda ≠ 0 →
      (∀ j : Fin (S.N + 1), S.τ + S.δ ≤ j.val → S.H₁ j = 0) ∧
      (S.η ∈ lettersBefore S.τ → ∀ j : Fin (S.N + 1), S.τ ≤ j.val → S.H₁ j = 0)) := by
  obtain ⟨E₁, hE₁, e₁0, e₁1, e₁N, bef, word₁, input₁, inv₁⟩ :=
    exists_stopped_zero_pad_with_prefix S.h₁ S.s₁0 (show S.n₁ ≤ S.N by rw [S.Nmax]; omega)
      S.cut₁₀ S.cut₁₁ S.before₁ cap
  obtain ⟨E₂, hE₂, e₂0, e₂1, e₂N, word₂, input₂, inv₂⟩ :=
    exists_stopped_zero_pad S.h₂ S.s₂0 (show S.n₂ ≤ S.N by rw [S.Nmax]; omega) S.cut₂₀ S.cut₂₁
  have al₁ : ShortItems E₁ S.s₁ S.N S.τ S.δ S.w :=
    cross_shortItems_of_prefix hE₁ S.s₁0 S.wn₁ e₁1 word₁ S.al₁
  have al₂ : ShortItems E₂ S.s₂ S.N S.τ S.δ S.w :=
    cross_shortItems_of_prefix hE₂ S.s₂0 S.wn₂ e₂1 word₂ S.al₂
  have U0 : coeff 0 S.U = 1 := by
    simp only [U, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    rw [ite_eq_left S.τ0, uS, PowerSeries.coeff_mk, uA_zero]
  have E0 : coeff 0 (uS hE₁) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have units : ∀ k < S.τ, coeff k (uS hE₁) = coeff k S.U := by
    intro k hk
    simp only [U, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hk, uS,
      PowerSeries.coeff_mk]
    exact input₁ k hk
  have t₁ := stopped_unit_low_transport (uS hE₁) S.U E0 U0 units S.L₁
  have t₂ := stopped_unit_low_transport (uS hE₁) S.U E0 U0 units S.L₂
  have tZ := stopped_unit_low_transport (uS hE₁) S.U E0 U0 units (S.L₂ - S.L₁)
  have h₁ : postRow (uS hE₁) (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse S.row S.η = S.H₁ := by
    rw [inv₁]
    exact t₁.2.1 S.row S.wτ S.η
  have h₂ : postRow (uS hE₁) (gapMask hE₂ S.s₂0 e₂0 e₂N).inverse S.row S.η = S.H₂ := by
    rw [inv₂]
    exact t₂.2.1 S.row S.wτ S.η
  have f : ∀ j : Fin (S.N + 1), postForce (uS hE₁) S.τ j.val = S.f j := fun j => t₁.1 _
  have lowE : ∑ y : Fin (S.N + 1),
      (postRow (uS hE₁) (gapMask hE₂ S.s₂0 e₂0 e₂N).inverse S.row S.η y -
       postRow (uS hE₁) (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse S.row S.η y) *
        postForce (uS hE₁) S.τ y.val ∈ lettersBefore (S.τ + S.δ) := by
    simpa only [h₁, h₂, f, B] using low
  let C : CrossSuffix S.N :=
    ⟨E₁, E₂, hE₁, hE₂, S.s₁, S.s₂, S.τ, S.δ, S.s₁0, S.s₂0,
      e₁0, e₁N, e₂0, e₂N, e₁N.1, e₂N.1, S.τ0, bef, S.row, S.δw, S.wτ, S.η, S.hη,
      lowE, al₁, al₂⟩
  have Bsame : C.B = S.B := by
    funext j
    change postRow (uS hE₁) (gapMask hE₂ S.s₂0 e₂0 e₂N).inverse S.row S.η j -
      postRow (uS hE₁) (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse S.row S.η j = S.B j
    rw [h₁, h₂]
    rfl
  have Zsame : ∀ i : Fin (S.N + 1), i.val < S.τ → C.Z i = S.Z i := by
    intro i hi
    change (toep S.N (uS hE₁)⁻¹ * ((gapMask hE₂ S.s₂0 e₂0 e₂N).inverse -
      (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse)) i = S.Z i
    rw [inv₁, inv₂]
    exact tZ.2.2 i hi
  have fC : ∀ j : Fin (S.N + 1), postForce C.unit C.τ j.val = S.f j := f
  have range_eq : C.Z '' {i | i.val < C.δ} = S.Z '' {i | i.val < S.δ} := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      change i.val < S.δ at hi
      exact ⟨i, hi, (Zsame i (by have := S.δw; have := S.wτ; omega)).symm⟩
    · rintro ⟨i, hi, rfl⟩
      change i.val < S.δ at hi
      exact ⟨i, hi, Zsame i (by have := S.δw; have := S.wτ; omega)⟩
  have lamC : ((C.W₂.inverse - C.W₁.inverse) *ᵥ
      fun l => postForce C.unit C.τ l.val) 0 = S.lambda := by
    change (((gapMask hE₂ S.s₂0 e₂0 e₂N).inverse -
      (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse) *ᵥ fun l => postForce (uS hE₁) S.τ l.val) 0 = S.lambda
    rw [inv₁, inv₂]
    change ((S.L₂ - S.L₁) *ᵥ fun l => postForce (uS hE₁) S.τ l.val) 0 = S.lambda
    simp only [f, lambda]
  have scalarC : (∑ y, S.B y * S.f y = 0) →
      (∑ y, C.B y * postForce C.unit C.τ y.val = 0) := by
    intro h
    simpa only [Bsame, fC] using h
  have rowsC : (∀ i : Fin (S.N + 1), i ≠ 0 → i.val < S.δ →
      ∃ c : HField, S.Z i = c • S.Z 0) →
      ∀ i : Fin (S.N + 1), i ≠ 0 → i.val < C.δ → ∃ c : HField, C.Z i = c • C.Z 0 := by
    intro rows i i0 hi
    change i.val < S.δ at hi
    obtain ⟨c, hc⟩ := rows i i0 hi
    refine ⟨c, ?_⟩
    rw [Zsame i (by have := S.δw; have := S.wτ; omega),
      Zsame 0 (by simpa using S.τ0)]
    exact hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    change S.H₂ j - S.H₁ j = 0
    have e := C.support j hj
    change postRow (uS hE₁) (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse S.row S.η j =
      postRow (uS hE₁) (gapMask hE₂ S.s₂0 e₂0 e₂N).inverse S.row S.η j at e
    rw [h₁, h₂] at e
    exact sub_eq_zero.2 e.symm
  · have mem := C.span
    rw [Bsame, range_eq] at mem
    exact mem
  · intro scalar rows
    have e := C.equal (scalarC scalar) (rowsC rows)
    change postRow (uS hE₁) (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse S.row S.η =
      postRow (uS hE₁) (gapMask hE₂ S.s₂0 e₂0 e₂N).inverse S.row S.η at e
    rwa [h₁, h₂] at e
  · intro scalar rows lam
    have ends := C.endings (scalarC scalar) (rowsC rows) (by rwa [lamC])
    constructor
    · intro j hj
      have e := ends.1 j hj
      change postRow (uS hE₁) (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse S.row S.η j = 0 at e
      rwa [h₁] at e
    · intro hη₀ j hj
      have e := ends.2 hη₀ j hj
      change postRow (uS hE₁) (gapMask hE₁ S.s₁0 e₁0 e₁N).inverse S.row S.η j = 0 at e
      rwa [h₁] at e

/-- **`lem:stopped-suffix` on the two original stopped inverses.**
No later cut, padding witness, ordering, or extra scalar hypothesis is required. -/
theorem stopped_suffix
    (low : ∑ y, S.B y * S.f y ∈ lettersBefore (S.τ + S.δ)) :
    (∀ j : Fin (S.N + 1), S.δ ≤ j.val → S.B j = 0) ∧
    (S.B ∈ Submodule.span HField (S.Z '' {i | i.val < S.δ})) ∧
    ((∑ y, S.B y * S.f y = 0) →
      (∀ i : Fin (S.N + 1), i ≠ 0 → i.val < S.δ → ∃ c : HField, S.Z i = c • S.Z 0) →
      S.H₁ = S.H₂) ∧
    ((∑ y, S.B y * S.f y = 0) →
      (∀ i : Fin (S.N + 1), i ≠ 0 → i.val < S.δ → ∃ c : HField, S.Z i = c • S.Z 0) →
      S.lambda ≠ 0 →
      (∀ j : Fin (S.N + 1), S.τ + S.δ ≤ j.val → S.H₁ j = 0) ∧
      (S.η ∈ lettersBefore S.τ → ∀ j : Fin (S.N + 1), S.τ ≤ j.val → S.H₁ j = 0)) := by
  by_cases order : S.n₂ ≤ S.n₁
  · exact S.stopped_suffix_ordered (by
      intro h
      have := S.Nmax
      omega) low
  · have lowSwap : ∑ y, S.swap.B y * S.swap.f y ∈ lettersBefore (S.τ + S.δ) := by
      rw [S.swap_B, S.swap_f]
      simp only [Pi.neg_apply, neg_mul]
      rw [sum_neg_distrib]
      exact neg_mem low
    have cap : S.swap.n₁ < S.swap.N → S.swap.τ ≤ S.swap.s₁ + S.swap.n₁ + 1 := by
      intro h
      change S.n₂ < S.N at h
      have := S.Nmax
      omega
    have result := S.swap.stopped_suffix_ordered cap lowSwap
    have scalarSwap : (∑ y, S.B y * S.f y = 0) →
        ∑ y, S.swap.B y * S.swap.f y = 0 := by
      intro h
      rw [S.swap_B, S.swap_f]
      simp only [Pi.neg_apply, neg_mul]
      rw [sum_neg_distrib, h, neg_zero]
    have rowsSwap : (∀ i : Fin (S.N + 1), i ≠ 0 → i.val < S.δ →
        ∃ c : HField, S.Z i = c • S.Z 0) →
        ∀ i : Fin (S.N + 1), i ≠ 0 → i.val < S.swap.δ →
          ∃ c : HField, S.swap.Z i = c • S.swap.Z 0 := by
      intro rows i i0 hi
      obtain ⟨c, hc⟩ := rows i i0 hi
      refine ⟨c, ?_⟩
      rw [S.swap_Z]
      change -(S.Z i) = c • -(S.Z 0)
      rw [hc, smul_neg]
    have equal : (∑ y, S.B y * S.f y = 0) →
        (∀ i : Fin (S.N + 1), i ≠ 0 → i.val < S.δ →
          ∃ c : HField, S.Z i = c • S.Z 0) → S.H₁ = S.H₂ := by
      intro scalar rows
      have h := result.2.2.1 (scalarSwap scalar) (rowsSwap rows)
      rw [S.swap_H₁, S.swap_H₂] at h
      exact h.symm
    refine ⟨?_, ?_, equal, ?_⟩
    · intro j hj
      have h := result.1 j hj
      rw [S.swap_B] at h
      simpa only [Pi.neg_apply, neg_eq_zero] using h
    · have inclusion : Submodule.span HField (S.swap.Z '' {i | i.val < S.swap.δ}) ≤
          Submodule.span HField (S.Z '' {i | i.val < S.δ}) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, hi, rfl⟩
        have h : S.Z i ∈ Submodule.span HField (S.Z '' {i | i.val < S.δ}) :=
          Submodule.subset_span ⟨i, hi, rfl⟩
        rw [S.swap_Z]
        exact neg_mem h
      have h := inclusion result.2.1
      rw [S.swap_B] at h
      simpa only [neg_neg] using neg_mem h
    · intro scalar rows lam
      have lamSwap : S.swap.lambda ≠ 0 := by
        rw [S.swap_lambda]
        exact neg_ne_zero.mpr lam
      have ends := result.2.2.2 (scalarSwap scalar) (rowsSwap rows) lamSwap
      have eq := equal scalar rows
      constructor
      · intro j hj
        have h := ends.1 j hj
        rw [S.swap_H₁, ← eq] at h
        exact h
      · intro hη₀ j hj
        have h := ends.2 hη₀ j hj
        rw [S.swap_H₁, ← eq] at h
        exact h

end StoppedAssembly
end SkewExistenceAyb.Forces
