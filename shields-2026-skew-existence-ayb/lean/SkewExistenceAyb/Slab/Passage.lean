/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Align
import SkewExistenceAyb.Slab.ShortPieces
import SkewExistenceAyb.Slab.SlabCorner
import SkewGluing.RowInner

/-!
# The passage through a head

`lem:short-slab`: a difference of two words at an interval passing through a head vanishes.  An
*upper mask* on a window is an input and test mask with one more input than tests, carrying the
unit-head line of a root word.  A weak window *lies below* it when it has no further input and no
fewer tests; it is then obtained by deleting one descending bit (`deleted_bit`).  Each such window
has the same individual entries, off the opening row, as the intermediate weak board obtained by
deleting the opening input (`passage`).

`UpperMask.initial` builds the upper mask from the initial segment of a word.
`passage_interior` is the passage through a head at an interior position: the two windows agree
before the head, and the upper mask sits on the suffix starting at the head.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-- Left units depend on the letters of the root below the length. -/
lemma lower_units {n : ℕ} {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D)
    (same : ∀ k < n, uA hC k = uA hD k) : lower n (uS hC)⁻¹ = lower n (uS hD)⁻¹ := by
  have unit : ∀ {E : Diagram} (hE : IsConnectedSkew E),
      PowerSeries.constantCoeff (uS hE) ≠ 0 := fun hE => by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
    exact one_ne_zero
  have d : (PowerSeries.X : PowerSeries HField) ^ n ∣ uS hD - uS hC :=
    PowerSeries.X_pow_dvd_iff.2 fun k hk => by
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, same k hk, sub_self]
  have d' : (PowerSeries.X : PowerSeries HField) ^ n ∣ (uS hC)⁻¹ - (uS hD)⁻¹ := by
    have e : (uS hC)⁻¹ - (uS hD)⁻¹ = (uS hC)⁻¹ * (uS hD)⁻¹ * (uS hD - uS hC) := by
      have h1 := PowerSeries.inv_mul_cancel _ (unit hC)
      have h2 := PowerSeries.inv_mul_cancel _ (unit hD)
      linear_combination (-(uS hC)⁻¹) * h2 + (uS hD)⁻¹ * h1
    rw [e]
    exact dvd_mul_of_dvd_right d _
  ext p q
  unfold lower
  simp only [of_apply]
  split_ifs
  swap
  · rfl
  have := PowerSeries.X_pow_dvd_iff.1 d' (p.val - q.val) (by omega)
  rwa [map_sub, sub_eq_zero] at this

/-- A column supported on the inputs and satisfying the homogeneous equations of a weak square
vanishes. -/
lemma solve_zero {m : ℕ} {T L : Matrix (Fin m) (Fin m) HField} {S P : Finset (Fin m)}
    (h : IsPaddedInverse T S P L) {z : Fin m → HField} (hz : ∀ x, x ∉ S → z x = 0)
    (eq : ∀ p ∈ P, (T *ᵥ z) p = 0) : z = 0 :=
  solve_unique h hz (fun _ _ => rfl) fun p hp => by rw [eq p hp, mulVec_zero, Pi.zero_apply]

section

variable {N M M' n s s' : ℕ} {R A B : Diagram} {hR : IsConnectedSkew R}
  {hA : IsConnectedSkew A} {hN : span A = M} {hB : IsConnectedSkew B} {hM : span B = M'}

lemma lower_mulVec_coeff (f g : PowerSeries HField) (p : Fin n) :
    (lower n f *ᵥ fun x : Fin n => coeff x.val g) p = coeff p.val (f * g) := by
  have hp := p.isLt
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mulVec,
    dotProduct]
  have e : ∀ x : Fin n, lower n f p x * coeff x.val g
      = (fun k => if k ≤ p.val then coeff (p.val - k) f * coeff k g else 0) x.val := by
    intro x
    simp only [lower, of_apply, ite_mul, zero_mul]
  rw [sum_congr rfl fun x _ => e x,
    Fin.sum_univ_eq_sum_range
      (fun k => if k ≤ p.val then coeff (p.val - k) f * coeff k g else 0) n,
    ← sum_subset (range_mono (show p.val + 1 ≤ n by omega))
      (fun k _ hk => ite_eq_right (by rw [mem_range] at hk; omega))]
  rw [← sum_range_reflect (fun k => coeff k f * coeff (p.val - k) g) (p.val + 1)]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [ite_eq_left (by omega), show p.val + 1 - 1 - k = p.val - k by omega,
    show p.val - (p.val - k) = k by omega]

/-- **An upper mask** on a window of `n` positions, for the root word `R`: inputs `S` with the
opening at position `0`, tests `P`, the square left after deleting the opening input invertible,
and the unit-head line of `R` supported on `S` and annihilated at the tests. -/
structure UpperMask (hR : IsConnectedSkew R) (n : ℕ) where
  S : Finset (Fin n)
  P : Finset (Fin n)
  zero : Fin n
  zero_val : zero.val = 0
  zero_mem : zero ∈ S
  L : Matrix (Fin n) (Fin n) HField
  square : IsPaddedInverse (lower n hS) (S.erase zero) P L
  line_support : ∀ i : Fin n, i ∉ S → coeff i.val (uS hR) = 0
  line_test : ∀ p ∈ P, coeff p.val (hS * uS hR) = 0

/-- An upper mask has one more input than tests. -/
theorem UpperMask.card_eq (U : UpperMask hR n) : U.S.card = U.P.card + 1 := by
  rw [← card_eq_of_padded U.square, card_erase_add_one U.zero_mem]

/-- **The deleted bit.**  A weak window below an upper mask arises from it by deleting one input,
or by adding one test. -/
theorem deleted_bit (U : UpperMask hR n) (w : Window hA hN s n) (hS' : wS w ⊆ U.S)
    (hP' : U.P ⊆ wP w) :
    (∃ x ∈ U.S, wS w = U.S.erase x ∧ wP w = U.P) ∨
      (∃ y ∉ U.P, wS w = U.S ∧ wP w = insert y U.P) := by
  have h1 := card_eq_of_padded (isPaddedInverse_window w)
  have h2 := U.card_eq
  have h3 := card_le_card hS'
  have h4 := card_le_card hP'
  rcases eq_or_lt_of_le h3 with h | h
  · have hSS : wS w = U.S := eq_of_subset_of_card_le hS' h.ge
    have : (wP w \ U.P).card = 1 := by rw [card_sdiff_of_subset hP']; omega
    obtain ⟨y, hy⟩ := card_eq_one.1 this
    have hy' : y ∈ wP w \ U.P := hy ▸ mem_singleton_self y
    refine Or.inr ⟨y, (mem_sdiff.1 hy').2, hSS, ?_⟩
    rw [insert_eq, ← hy, sdiff_union_of_subset hP']
  · have hPP : U.P = wP w := eq_of_subset_of_card_le hP' (by omega)
    have : (U.S \ wS w).card = 1 := by rw [card_sdiff_of_subset hS']; omega
    obtain ⟨x, hx⟩ := card_eq_one.1 this
    have hx' : x ∈ U.S \ wS w := hx ▸ mem_singleton_self x
    refine Or.inl ⟨x, (mem_sdiff.1 hx').1, ?_, hPP.symm⟩
    rw [erase_eq, ← hx, Finset.sdiff_sdiff_eq_self hS']

/-- A window below an upper mask agrees, off the opening row, with the intermediate board. -/
theorem eq_intermediate (U : UpperMask hR n) (w : Window hA hN s n)
    (units : CommonUnits hR hA n) (hS' : wS w ⊆ U.S) (hP' : U.P ⊆ wP w) {i j : Fin n}
    (hi : i ≠ U.zero) :
    wK w i j = -(lower n (uS hR)⁻¹ * U.L
      * lower n (uS (isConnectedSkew_rotate hR))⁻¹) i j := by
  have htri : ∀ (f : PowerSeries HField) (i j : Fin n), i < j → lower n f i j = 0 := by
    intro f i j hij
    simp only [lower, of_apply]
    exact ite_eq_right (by rw [Fin.lt_def] at hij; omega)
  have hdiag : ∀ {E : Diagram} (hE : IsConnectedSkew E) (i : Fin n),
      lower n (uS hE)⁻¹ i i ≠ 0 := by
    intro E hE i
    simp only [lower, of_apply, le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    refine inv_ne_zero ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have line : (lower n (uS hR)⁻¹ *ᵥ fun x : Fin n => coeff x.val (uS hR))
      = fun x : Fin n => coeff x.val (1 : PowerSeries HField) := by
    funext x
    rw [lower_mulVec_coeff, PowerSeries.inv_mul_cancel]
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
    exact one_ne_zero
  have data : HeadRankData (lower n hS) (lower n (uS hR)⁻¹)
      (lower n (uS (isConnectedSkew_rotate hR))⁻¹) U.L (wL w) U.S U.P (wS w) (wP w)
      {U.zero} ∅ U.zero :=
    { hT := htri _
      hD := htri _
      hD' := hdiag hR
      hE := htri _
      hE' := hdiag (isConnectedSkew_rotate hR)
      squareA := by rw [sdiff_singleton_eq_erase]; exact U.square
      squareB := by rw [sdiff_empty]; exact isPaddedInverse_window w
      head := fun z hz => by
        rw [mem_singleton] at hz
        exact hz ▸ ⟨U.zero_val, U.zero_mem⟩
      balA := by rw [card_singleton]; exact U.card_eq
      term := fun z hz => absurd hz (notMem_empty z)
      balB := fun h => absurd h.symm (singleton_ne_empty _)
      input := fun _ => by
        refine ⟨fun x => coeff x.val (uS hR), U.line_support, fun p hp => ?_, fun z hz => ?_,
          fun x hx => ?_⟩
        · rw [lower_mulVec_coeff]
          exact U.line_test p hp
        · rw [mem_singleton] at hz
          subst hz
          change coeff U.zero.val (uS hR) ≠ 0
          rw [U.zero_val, uS, PowerSeries.coeff_mk, uA_zero]
          exact one_ne_zero
        · rw [line]
          change coeff x.val (1 : PowerSeries HField) = 0
          rw [PowerSeries.coeff_one, ite_eq_right]
          intro h
          exact hx (mem_singleton.2 (Fin.ext (h.trans U.zero_val.symm)))
      unit := fun h => absurd h.symm (singleton_ne_empty _) }
  have h := weak_copy data hS' hP' (mt mem_singleton.1 hi) (notMem_empty j)
  rw [wK_eq w, ← lower_units hR hA units.left, ← lower_units (isConnectedSkew_rotate hR)
    (isConnectedSkew_rotate hA) units.right, Matrix.neg_apply, h]

/-- **The passage through a head** (`lem:short-slab`): two weak windows below one upper mask, in
words with the units of the root, have equal individual entries off the opening row. -/
theorem passage (U : UpperMask hR n) (w : Window hA hN s n) (w' : Window hB hM s' n)
    (units : CommonUnits hR hA n) (units' : CommonUnits hR hB n) (hS' : wS w ⊆ U.S)
    (hP' : U.P ⊆ wP w) (hS'' : wS w' ⊆ U.S) (hP'' : U.P ⊆ wP w') {i j : Fin n}
    (hi : i.val ≠ 0) : (wK w - wK w') i j = 0 := by
  have h : i ≠ U.zero := fun c => hi (c ▸ U.zero_val)
  rw [Matrix.sub_apply, eq_intermediate U w units hS' hP' h,
    eq_intermediate U w' units' hS'' hP'' h, sub_self]

end

section

variable {n g : ℕ}

/-- A lower triangular Toeplitz matrix applied to a column vanishing before `g` acts, after `g`,
as the matrix of the suffix. -/
lemma lower_mulVec_suffix (f : PowerSeries HField) (v : Fin n → HField) (hg : g ≤ n)
    (hv : ∀ k : Fin n, k.val < g → v k = 0) (p : Fin (n - g)) :
    (lower n f *ᵥ v) ⟨g + p.val, by omega⟩
      = (lower (n - g) f *ᵥ fun k : Fin (n - g) => v ⟨g + k.val, by omega⟩) p := by
  symm
  refine Fintype.sum_of_injective (fun k : Fin (n - g) => (⟨g + k.val, by omega⟩ : Fin n))
    (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) _ _ (fun k hk => ?_) fun k => ?_
  · have : k.val < g := by
      by_contra c
      exact hk ⟨⟨k.val - g, by omega⟩, Fin.ext (by change g + (k.val - g) = k.val; omega)⟩
    rw [hv k this, mul_zero]
  · simp only [lower, of_apply]
    congr 1
    exact if_congr (by omega) (by congr 2; omega) rfl

/-- On the first `g` positions a lower triangular matrix only sees those positions. -/
lemma lower_mulVec_prefix (f : PowerSeries HField) (v : Fin n → HField) (hg : g ≤ n)
    (p : Fin g) :
    (lower g f *ᵥ fun k : Fin g => v (Fin.castLE hg k)) p
      = (lower n f *ᵥ v) (Fin.castLE hg p) := by
  refine Fintype.sum_of_injective (Fin.castLE hg) (Fin.castLE_injective hg) _ _
    (fun k hk => ?_) fun k => rfl
  have : g ≤ k.val := not_lt.1 fun c => hk ⟨⟨k.val, c⟩, Fin.ext rfl⟩
  simp only [lower, of_apply, Fin.val_castLE]
  rw [ite_eq_right (by have := p.isLt; omega), zero_mul]

end

/-! ## A head at an interior position -/

section Interior

variable {M M' n s s' g : ℕ} {R A B : Diagram} {hR : IsConnectedSkew R}
  {hA : IsConnectedSkew A} {hN : span A = M} {hB : IsConnectedSkew B} {hM : span B = M'}

/-- The proper inverse applied to a column solves the equations at its tests. -/
private lemma solves {m : ℕ} {T L : Matrix (Fin m) (Fin m) HField} {S P : Finset (Fin m)}
    (h : IsPaddedInverse T S P L) (f : Fin m → HField) :
    (∀ x, x ∉ S → (L *ᵥ f) x = 0) ∧ ∀ p ∈ P, (T *ᵥ (L *ᵥ f)) p = f p := by
  refine ⟨fun x hx => ?_, fun p hp => ?_⟩
  · change ∑ y, L x y * f y = 0
    refine sum_eq_zero fun y _ => ?_
    rw [show L x y = 0 from by_contra fun c => hx (h.support x y c).1, zero_mul]
  · rw [mulVec_mulVec]
    change ∑ y, (T * L) p y * f y = f p
    rw [sum_eq_single p]
    · rw [h.right p hp p hp, ite_eq_left rfl, one_mul]
    · intro y _ hy
      by_cases hyP : y ∈ P
      · rw [h.right p hp y hyP, ite_eq_right (Ne.symm hy), zero_mul]
      · rw [mul_apply, sum_eq_zero, zero_mul]
        intro x _
        rw [show L x y = 0 from by_contra fun c => hyP (h.support x y c).2, mul_zero]
    · exact fun c => absurd (mem_univ p) c

/-- **The passage through a head at an interior position** (`lem:short-slab`).  Two weak windows
have the same masks before the position `g` of the head, with a cut there, and from `g` on both lie
below an upper mask, in words with the units of the root.  Then their individual entries agree at
every row after the opening of the head. -/
theorem passage_interior (U : UpperMask hR (n - g)) (w : Window hA hN s n)
    (w' : Window hB hM s' n) (pre : Window hA hN s g) (hg : g ≤ n)
    (units : CommonUnits hR hA n) (units' : CommonUnits hR hB n)
    (beforeS : ∀ i : Fin n, i.val < g → (i ∈ wS w ↔ i ∈ wS w'))
    (beforeP : ∀ i : Fin n, i.val < g → (i ∈ wP w ↔ i ∈ wP w'))
    (below : ∀ (k : Fin (n - g)) (i : Fin n), i.val = g + k.val → i ∈ wS w → k ∈ U.S)
    (above : ∀ (k : Fin (n - g)) (i : Fin n), i.val = g + k.val → k ∈ U.P → i ∈ wP w)
    (below' : ∀ (k : Fin (n - g)) (i : Fin n), i.val = g + k.val → i ∈ wS w' → k ∈ U.S)
    (above' : ∀ (k : Fin (n - g)) (i : Fin n), i.val = g + k.val → k ∈ U.P → i ∈ wP w')
    {i j : Fin n} (hi : g < i.val) : (wK w - wK w') i j = 0 := by
  have low : ∀ {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D),
      (∀ k < n, uA hC k = uA hD k) → lower n (uS hC)⁻¹ = lower n (uS hD)⁻¹ :=
    fun hC hD same => lower_units hC hD same
  set Dm := lower n (uS hR)⁻¹ with hDm
  set Em := lower n (uS (isConnectedSkew_rotate hR))⁻¹ with hEm
  have K : wK w = -(Dm * wL w * Em) := by
    rw [wK_eq w, hDm, hEm, low hR hA units.left, low (isConnectedSkew_rotate hR)
      (isConnectedSkew_rotate hA) units.right]
  have K' : wK w' = -(Dm * wL w' * Em) := by
    rw [wK_eq w', hDm, hEm, low hR hB units'.left, low (isConnectedSkew_rotate hR)
      (isConnectedSkew_rotate hB) units'.right]
  set f : Fin n → HField := fun k => Em k j with hf
  set y := wL w *ᵥ f with hy
  set y' := wL w' *ᵥ f with hy'
  have sol := solves (isPaddedInverse_window w) f
  have sol' := solves (isPaddedInverse_window w') f
  rw [← hy] at sol
  rw [← hy'] at sol'
  set d : Fin n → HField := y - y' with hd
  -- the common prefix
  have dpre : ∀ k : Fin n, k.val < g → d k = 0 := by
    have pmem : ∀ k : Fin g, (k ∈ wS pre ↔ Fin.castLE hg k ∈ wS w) ∧
        (k ∈ wP pre ↔ Fin.castLE hg k ∈ wP w) := by
      intro k
      unfold wS wP
      simp only [mem_filter]
      exact ⟨⟨fun c => ⟨mem_univ _, c.2⟩, fun c => ⟨mem_univ _, c.2⟩⟩,
        ⟨fun c => ⟨mem_univ _, c.2⟩, fun c => ⟨mem_univ _, c.2⟩⟩⟩
    have z : (fun k : Fin g => d (Fin.castLE hg k)) = 0 := by
      refine solve_zero (isPaddedInverse_window pre) (fun k hk => ?_) fun p hp => ?_
      · have h1 : Fin.castLE hg k ∉ wS w := fun c => hk ((pmem k).1.2 c)
        have h2 : Fin.castLE hg k ∉ wS w' := fun c =>
          h1 ((beforeS _ (by simp only [Fin.val_castLE]; exact k.isLt)).2 c)
        change y _ - y' _ = 0
        rw [sol.1 _ h1, sol'.1 _ h2, sub_self]
      · have h1 := (pmem p).2.1 hp
        have h2 := (beforeP _ (by simp only [Fin.val_castLE]; exact p.isLt)).1 h1
        rw [lower_mulVec_prefix hS d hg, hd, mulVec_sub, Pi.sub_apply, sol.2 _ h1, sol'.2 _ h2,
          sub_self]
    intro k hk
    exact congrFun z ⟨k.val, hk⟩
  -- the suffix lies on the line of the root
  by_cases hgn : g = n
  · have := i.isLt
    omega
  set v : Fin (n - g) → HField := fun k => d ⟨g + k.val, by omega⟩ with hv
  set u : Fin (n - g) → HField := fun k => coeff k.val (uS hR) with hu
  have u0 : u U.zero = 1 := by
    rw [hu]
    change coeff U.zero.val (uS hR) = 1
    rw [U.zero_val, uS, PowerSeries.coeff_mk, uA_zero]
  have line : v = v U.zero • u := by
    have z : v - v U.zero • u = 0 := by
      refine solve_zero U.square (fun k hk => ?_) fun p hp => ?_
      · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases h0 : k = U.zero
        · rw [h0, u0, mul_one, sub_self]
        have kS : k ∉ U.S := fun c => hk (mem_erase.2 ⟨h0, c⟩)
        have h1 : (⟨g + k.val, by omega⟩ : Fin n) ∉ wS w := fun c => kS (below k _ rfl c)
        have h2 : (⟨g + k.val, by omega⟩ : Fin n) ∉ wS w' := fun c => kS (below' k _ rfl c)
        have z1 : v k = 0 := by
          change y _ - y' _ = 0
          rw [sol.1 _ h1, sol'.1 _ h2, sub_self]
        have z2 : u k = 0 := U.line_support k kS
        rw [z1, z2, mul_zero, sub_self]
      · have h1 := above p ⟨g + p.val, by omega⟩ rfl hp
        have h2 := above' p ⟨g + p.val, by omega⟩ rfl hp
        have e1 : (lower (n - g) hS *ᵥ v) p = 0 := by
          rw [hv, ← lower_mulVec_suffix hS d hg dpre p, hd, mulVec_sub, Pi.sub_apply,
            sol.2 _ h1, sol'.2 _ h2, sub_self]
        have e2 : (lower (n - g) hS *ᵥ u) p = 0 := by
          rw [hu, lower_mulVec_coeff]
          exact U.line_test p hp
        rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, e1, e2, smul_zero, sub_zero]
    exact sub_eq_zero.1 z
  -- the left unit kills the line after the opening
  have Dd : (Dm *ᵥ d) i = 0 := by
    have hi' : i.val - g < n - g := by have := i.isLt; omega
    have e : i = ⟨g + (i.val - g), by omega⟩ := Fin.ext (by change i.val = g + (i.val - g); omega)
    rw [hDm, e, lower_mulVec_suffix _ d hg dpre ⟨i.val - g, hi'⟩, ← hv, line, mulVec_smul,
      Pi.smul_apply, hu, lower_mulVec_coeff, PowerSeries.inv_mul_cancel, PowerSeries.coeff_one,
      ite_eq_right (by change ¬ i.val - g = 0; omega), smul_zero]
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
    exact one_ne_zero
  have col : ∀ L : Matrix (Fin n) (Fin n) HField,
      (Dm * L * Em) i j = (Dm *ᵥ (L *ᵥ f)) i := by
    intro L
    rw [mulVec_mulVec]
    rfl
  rw [Matrix.sub_apply, K, K', Matrix.neg_apply, Matrix.neg_apply, col, col, ← hy, ← hy']
  rw [hd, mulVec_sub, Pi.sub_apply] at Dd
  rw [sub_eq_zero.1 Dd, sub_self]

end Interior

/-! ## The initial segment of a word -/

variable {N n : ℕ} {A : Diagram}

/-- **The upper mask of an initial segment**: the positions `0, …, n - 1` of a word, with a
separation at `n - 1`. -/
noncomputable def UpperMask.initial (hA : IsConnectedSkew A) (hN : span A = N) (hn : 0 < n)
    (hle : n ≤ N + 1) (sep : Sep hA hN (n - 1)) : UpperMask hA n := by
  classical
  have h := isProperInv_lM hA hN
  set ι : Fin n → Fin (N + 1) := Fin.castLE hle with hι
  have ιv : ∀ i, (ι i).val = i.val := fun i => rfl
  have h0 : (0 : ℕ) ∈ boundaryY A := by
    by_contra c
    have := (isInput_uA hA).support 0 c
    rw [uA_zero] at this
    exact one_ne_zero this
  set S : Finset (Fin n) := univ.filter fun i => i.val ∈ boundaryY A with hSdef
  set P : Finset (Fin n) := univ.filter fun i => i.val ∈ boundaryX A ∧ i.val ≠ N with hPdef
  have memS : ∀ i, i ∈ S ↔ i.val ∈ boundaryY A := fun i => by simp [hSdef]
  have memP : ∀ i, i ∈ P ↔ i.val ∈ boundaryX A ∧ i.val ≠ N := fun i => by simp [hPdef]
  have htoep : ∀ a b : Fin n, lower n hS a b = toep N hS (ι a) (ι b) := by
    intro a b
    simp only [lower, toep, of_apply, ιv]
    exact if_congr (by rw [Fin.le_def, ιv, ιv]) rfl rfl
  have one_iff : ∀ a b : Fin n, (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (ι a) (ι b)
      = if a = b then 1 else 0 := by
    intro a b
    rw [one_apply]
    exact if_congr (Fin.castLE_injective hle).eq_iff rfl rfl
  have restrict : ∀ g : Fin (N + 1) → HField, (∀ q : Fin (N + 1), n ≤ q.val → g q = 0) →
      ∑ q, g q = ∑ p, g (ι p) := by
    intro g hg
    symm
    refine Fintype.sum_of_injective ι (Fin.castLE_injective hle) _ g (fun q hq => ?_)
      fun _ => rfl
    refine hg q (not_lt.1 fun c => hq ⟨⟨q.val, c⟩, Fin.ext rfl⟩)
  refine
    { S := S
      P := P
      zero := ⟨0, hn⟩
      zero_val := rfl
      zero_mem := (memS _).2 h0
      L := (lM hA hN).submatrix ι ι
      square := ⟨fun x y hxy => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
      line_support := fun i hi => ?_
      line_test := fun p hp => ?_ }
  · have := h.support _ _ hxy
    refine ⟨mem_erase.2 ⟨fun c => this.1.2 (by rw [c]; rfl), (memS x).2 this.1.1⟩,
      (memP y).2 this.2⟩
  · rw [mem_erase] at hx hx'
    have nz : ∀ a : Fin n, a ≠ ⟨0, hn⟩ → (ι a).val ≠ 0 := fun a ha c => ha (Fin.ext c)
    rw [← one_iff, ← h.left _ _ ((memS x).1 hx.2) (nz x hx.1) ((memS x').1 hx'.2) (nz x' hx'.1),
      mul_apply, mul_apply, restrict]
    · exact sum_congr rfl fun p _ => by rw [htoep]; rfl
    · intro q hq
      have := x.isLt
      rw [sep _ q (by rw [ιv]; omega) (by omega), zero_mul]
  · have hy1 := (memP y).1 hy
    have hy2 := (memP y').1 hy'
    rw [← one_iff, ← h.right _ _ hy1.1 hy1.2 hy2.1 hy2.2, mul_apply, mul_apply, restrict]
    · exact sum_congr rfl fun p _ => by rw [htoep]; rfl
    · intro q hq
      have := y.isLt
      rw [show toep N hS (ι y) q = 0 by
        simp only [toep, of_apply]
        exact ite_eq_right (by rw [Fin.le_def, ιv]; omega), zero_mul]
  · rw [uS, PowerSeries.coeff_mk]
    exact (isInput_uA hA).support _ (mt (memS i).2 hi)
  · have hp' := (memP p).1 hp
    rw [coeff_hS_mul_uS]
    exact vA_test hA hp'.1 (hN ▸ hp'.2)

theorem UpperMask.mem_initial_P (hA : IsConnectedSkew A) (hN : span A = N) (hn : 0 < n)
    (hle : n ≤ N + 1) (sep : Sep hA hN (n - 1)) (p : Fin n) :
    p ∈ (UpperMask.initial hA hN hn hle sep).P ↔ p.val ∈ boundaryX A ∧ p.val ≠ N := by
  simp [UpperMask.initial]

/-- The hypotheses of `passage` hold on two different windows of the row of five cells.  All the
entries are zero there, so this shows consistency only. -/
theorem passage_nonvacuous :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (U : UpperMask hA 4)
      (w : Window hA rfl 0 4) (w' : Window hA rfl 1 4),
      CommonUnits hA hA 4 ∧ wS w ⊆ U.S ∧ U.P ⊆ wP w ∧ wS w' ⊆ U.S ∧ U.P ⊆ wP w' := by
  have hA : IsConnectedSkew (rowCells 0 5) := isConnectedSkew_rowCells (by norm_num)
  have hs : span (rowCells 0 5) = 5 := by unfold rowCells; decide
  have hY : boundaryY (rowCells 0 5) = {0} := by unfold rowCells; decide
  have hX : boundaryX (rowCells 0 5) = {5} := by unfold rowCells; decide
  have c1 : IsCut (rowCells 0 5) 1 := by
    refine ⟨by rw [hs]; omega, ?_⟩
    unfold rowCells heightB wordHeight
    decide
  have c3 : IsCut (rowCells 0 5) 3 := by
    refine ⟨by rw [hs]; omega, ?_⟩
    unfold rowCells heightB wordHeight
    decide
  have c4 : IsCut (rowCells 0 5) 4 := by
    refine ⟨by rw [hs]; omega, ?_⟩
    unfold rowCells heightB wordHeight
    decide
  have w : Window hA rfl 0 4 := ⟨by omega, sep_zero hA rfl, sep_of_isCut hA rfl c4⟩
  have w' : Window hA rfl 1 4 := ⟨by omega, sep_of_isCut hA rfl c1, by
    have : 1 + 4 = span (rowCells 0 5) := by omega
    rw [this]
    exact sep_end hA rfl⟩
  have sep := sep_of_isCut hA rfl c3
  set U := UpperMask.initial hA rfl (n := 4) (by omega) (by omega) sep with hU
  have UP : U.P = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    rw [hU, UpperMask.mem_initial_P, hX, mem_singleton] at hp
    omega
  have sub : ∀ {s : ℕ} (v : Window hA rfl s 4), wS v ⊆ U.S := by
    intro s v i hi
    simp only [wS, mem_filter, mem_univ, true_and, hY, mem_singleton, pos_val] at hi
    omega
  exact ⟨_, hA, U, w, w', ⟨fun _ _ => rfl, fun _ _ => rfl⟩, sub w,
    UP ▸ empty_subset _, sub w', UP ▸ empty_subset _⟩

/-- The hypotheses of `passage_interior` hold on the row of five cells with the head at position
`1` of a window of four.  All entries are zero there, so this shows consistency only. -/
theorem passage_interior_nonvacuous :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (U : UpperMask hA (4 - 1))
      (w : Window hA rfl 0 4) (_ : Window hA rfl 0 1),
      CommonUnits hA hA 4 ∧ (∀ (k : Fin (4 - 1)) (i : Fin 4), i ∈ wS w → i.val = 1 + k.val →
        k ∈ U.S) ∧ U.P = ∅ := by
  have hA : IsConnectedSkew (rowCells 0 5) := isConnectedSkew_rowCells (by norm_num)
  have hs : span (rowCells 0 5) = 5 := by unfold rowCells; decide
  have hY : boundaryY (rowCells 0 5) = {0} := by unfold rowCells; decide
  have hX : boundaryX (rowCells 0 5) = {5} := by unfold rowCells; decide
  have c : ∀ k, k = 1 ∨ k = 2 ∨ k = 4 → IsCut (rowCells 0 5) k := by
    intro k hk
    refine ⟨by rw [hs]; omega, ?_⟩
    rcases hk with rfl | rfl | rfl <;>
    · unfold rowCells heightB wordHeight
      decide
  have w : Window hA rfl 0 4 :=
    ⟨by omega, sep_zero hA rfl, sep_of_isCut hA rfl (c 4 (by omega))⟩
  have pre : Window hA rfl 0 1 :=
    ⟨by omega, sep_zero hA rfl, sep_of_isCut hA rfl (c 1 (by omega))⟩
  have sep : Sep hA rfl (4 - 1 - 1) := sep_of_isCut hA rfl (c 2 (by omega))
  refine ⟨_, hA, UpperMask.initial hA rfl (n := 4 - 1) (by omega) (by omega) sep, w, pre,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun k i hi _ => ?_, ?_⟩
  · simp only [wS, mem_filter, mem_univ, true_and, hY, mem_singleton, pos_val] at hi
    omega
  · refine eq_empty_of_forall_notMem fun p hp => ?_
    rw [UpperMask.mem_initial_P, hX, mem_singleton] at hp
    have := p.isLt
    omega

end SkewExistenceAyb.Slab
