/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.Localization.FractionRing
import SkewExistenceAyb.PhaseCoords.Dilation
import SkewExistenceAyb.PhaseCoords.KillData

/-!
# A static argument off the donors with a nonzero derivative

`subsec:reverse-sort`: "Each nonzero instantaneous `Φ_γ(F,K;0)` in a static contribution has a
nonzero derivative in some static argument not on a donor."  The dilation of the letters
`h_k ↦ (-1)^k h_k` multiplies each signal at the position `k` by `(-1)^k`.  The value at `T = 0` of
an opposed coordinate at a receiver of odd phase is a nonzero input of the first period, so it
changes sign, while the signals at even positions are fixed.  Hence it depends on a native
coordinate at an odd position of the first period.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction
open MvPolynomial (supported)

open private num num_mem input_eq_num from SkewExistenceAyb.Induction.Quotient

/-! ### The dilation -/

/-- `h_k ↦ (-1)^k h_k` on the polynomials in the letters. -/
noncomputable def dilatePoly : Lambda →ₐ[ℚ] Lambda :=
  MvPolynomial.aeval fun k : ℕ+ => (-1) ^ (k : ℕ) * MvPolynomial.X k

theorem dilatePoly_dilatePoly (q : Lambda) : dilatePoly (dilatePoly q) = q := by
  have : dilatePoly.comp dilatePoly = AlgHom.id ℚ Lambda := by
    refine MvPolynomial.algHom_ext fun k => ?_
    have h : dilatePoly (MvPolynomial.X k) = (-1) ^ (k : ℕ) * MvPolynomial.X k :=
      MvPolynomial.aeval_X _ _
    rw [AlgHom.comp_apply, AlgHom.id_apply, h, map_mul, map_pow, map_neg, map_one, h, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact AlgHom.congr_fun this q

/-- The dilation of `ℚ(h_1, h_2, …)`. -/
noncomputable def dilate : HField →+* HField :=
  IsFractionRing.lift (A := Lambda) (g := (algebraMap Lambda HField).comp dilatePoly.toRingHom)
    ((IsFractionRing.injective Lambda HField).comp
      (Function.LeftInverse.injective dilatePoly_dilatePoly))

theorem dilate_hK (k : ℕ) : dilate (hK k) = (-1) ^ k * hK k := by
  have e : dilatePoly (hPos k) = (-1) ^ k * hPos k := by
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [hPos_zero, map_one, pow_zero, one_mul]
    · rw [hPos, dite_eq_left k0]
      exact MvPolynomial.aeval_X _ _
  rw [hK, dilate]
  refine (IsFractionRing.lift_algebraMap _ _).trans ?_
  change algebraMap Lambda HField (dilatePoly (hPos k)) = _
  rw [e, map_mul, map_pow, map_neg, map_one]

/-- The dilation multiplies the signal at position `k` by `(-1)^k`. -/
theorem dilate_signal {A : Diagram} (hA : IsConnectedSkew A) (l : Label) (k : ℕ) :
    dilate (signal hA l k) = (-1) ^ k * signal hA l k := by
  have heats : ∀ (u : ℕ → HField) (n : ℕ),
      heat (fun j => (-1) ^ j * dilate (u j)) n = (-1) ^ n * dilate (heat u n) := by
    intro u n
    rw [heat, heat, map_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [map_mul, dilate_hK, show n = (n - j) + j by omega, Nat.add_sub_cancel, pow_add]
    have : ((-1 : HField) ^ (n - j)) * (-1) ^ (n - j) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-(hK (n - j) * (-1) ^ j * dilate (u j))) * this
  have input : IsInput A (fun j => (-1) ^ j * dilate (uA hA j)) := by
    refine ⟨fun j hj => by simp only [(isInput_uA hA).support j hj, map_zero, mul_zero],
      by simp only [pow_zero, one_mul, uA_zero, map_one], fun j hj hjN => ?_⟩
    rw [heats, (isInput_uA hA).test j hj hjN, map_zero, mul_zero]
  have u : ∀ j, dilate (uA hA j) = (-1) ^ j * uA hA j := by
    intro j
    have h := congrFun (eq_uA hA input) j
    have sq : ((-1 : HField) ^ j) * (-1) ^ j = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination ((-1 : HField) ^ j) * h - dilate (uA hA j) * sq
  cases l
  · change dilate (vA hA k) = (-1) ^ k * vA hA k
    have h := heats (uA hA) k
    have e : (fun j => (-1) ^ j * dilate (uA hA j)) = uA hA := eq_uA hA input
    rw [e] at h
    have sq : ((-1 : HField) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [vA]
    linear_combination (-((-1 : HField) ^ k)) * h - dilate (heat (uA hA) k) * sq
  · exact u k

/-! ### The coordinate at an odd position -/

/-- The position of a native coordinate. -/
def coordPos (A : Diagram) : inPos A ⊕ outPos A → ℕ := Sum.elim Subtype.val Subtype.val

/-- The label of a native coordinate. -/
def coordLabel (A : Diagram) : inPos A ⊕ outPos A → Label :=
  Sum.elim (fun _ => .Y) (fun _ => .X)

theorem coords_eq_signal {A : Diagram} (hA : IsConnectedSkew A) (j : inPos A ⊕ outPos A) :
    coords hA j = signal hA (coordLabel A j) (coordPos A j) := by cases j <;> rfl

theorem isCoord_coord {A : Diagram} (hA : IsConnectedSkew A) (j : inPos A ⊕ outPos A) :
    IsCoord A (coordLabel A j) (coordPos A j) := by
  rcases j with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨k0, hY⟩ := mem_erase.1 hk
    obtain ⟨S⟩ := nonempty_seats hA
    have kN : k < span A := by
      obtain ⟨i, rfl⟩ := S.mem_boundaryY.1 hY
      exact S.y_lt i
    refine ⟨Nat.pos_of_ne_zero k0, kN, ?_⟩
    simpa [coordLabel, coordPos, bit, SkewRestorationClock.Words.support] using (mem_filter.1 hY).2
  · obtain ⟨hk1, hX⟩ := mem_sdiff.1 hk
    rw [mem_Ioo] at hk1
    refine ⟨hk1.1, hk1.2, ?_⟩
    have := (closedWord_wordX_wordY hA).binary_le (k := k) hk1.2.le
    have h0 : wordX A k = 0 := this.1.resolve_right fun h =>
      hX (mem_filter.2 ⟨mem_range.2 (by omega), h⟩)
    simp [coordLabel, coordPos, bit, SkewRestorationClock.Words.support, h0]

theorem coordPos_label_injective (A : Diagram) :
    Function.Injective fun j => (coordLabel A j, coordPos A j) := by
  rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;>
    simp only [coordLabel, coordPos, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
      reduceCtorEq, false_and, true_and] at h
  · subst h
    rfl
  · subst h
    rfl

/-- A derivation which is the partial derivative in one coordinate acts on a polynomial in the
coordinates by the partial derivative of the polynomial. -/
theorem deriv_aeval_coords {σ : Type*} [DecidableEq σ] (d : IntDeriv HField) (c : σ → HField)
    (i : σ) (hd : ∀ j, d (c j) = if j = i then 1 else 0) (p : MvPolynomial σ ℚ) :
    d (MvPolynomial.aeval c p) = MvPolynomial.aeval c (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : MvPolynomial.aeval c (MvPolynomial.C a) = (a : HField) := by
      rw [MvPolynomial.aeval_C]
      exact RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ HField) (Rat.castHom HField)) a
    rw [e, MvPolynomial.pderiv_C, map_zero, deriv_ratCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, PhaseCoords.deriv_mul, hp, hd, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : j = i
    · rw [ite_eq_left h, ite_eq_left h, map_one]
      ring
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
      ring

/-- A derivation killing every signal below `n` kills every letter below `n`. -/
theorem deriv_hK_of_signals {A : Diagram} (hA : IsConnectedSkew A) (d : IntDeriv HField) {n : ℕ}
    (h : ∀ l, ∀ k < n, d (signal hA l k) = 0) : ∀ k < n, d (hK k) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [show hK 0 = 1 by simp [hK, hPos]]
      exact deriv_one d
    have e : vA hA k = hK k + ∑ j ∈ range k, hK (k - (j + 1)) * uA hA (j + 1) := by
      rw [vA, heat, sum_range_succ', Nat.sub_zero, uA_zero, mul_one, add_comm]
    rw [show hK k = vA hA k - ∑ j ∈ range k, hK (k - (j + 1)) * uA hA (j + 1) by rw [e]; ring,
      map_sub, show d (vA hA k) = 0 from h .X k hk, map_sum, sum_eq_zero, sub_zero]
    intro j hj
    rw [mem_range] at hj
    exact deriv_mul_zero d (ih _ (by omega) (by omega)) (h .Y (j + 1) (by omega))

/-- A derivation killing the letters below `f` kills every signal below `f` of a word of span `f`.
-/
theorem deriv_uA_of_hK {P : Diagram} (hP : IsConnectedSkew P) {f : ℕ} (sP : span P = f)
    (d : IntDeriv HField) (h : ∀ k < f, d (hK k) = 0) (j : ℕ) : d (uA hP j) = 0 := by
  have letters : ∀ k ∈ lettersBelow f,
      d (algebraMap Lambda HField (MvPolynomial.X k)) = 0 := by
    intro k hk
    have kf : (k : ℕ) < f := by simpa [lettersBelow] using hk
    have e : (MvPolynomial.X k : Lambda) = hPos k := by
      rw [hPos, dite_eq_left k.pos]
      congr 1
    rw [e]
    exact h k kf
  exact (deriv_outer (M := f) hP sP d (algebraMap Lambda HField)
    (fun p _ p0 => (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).2 p0)
    (fun k hk => h k hk) (mk (uA hP)) (fun i P Q _ _ _ e => by rw [coeff_mk, e])).1 j
    |> fun e => by rwa [coeff_mk] at e

/-- **The dilation argument.**  Let `P` be a word of span `f` (the first period of the opposed
word) and `y` an odd position with `U_P[y] ≠ 0`.  Then `U_P[y]` has a nonzero derivative in a
native coordinate of `A` at an odd position below `f`. -/
theorem exists_odd_coordinate {A P : Diagram} (hA : IsConnectedSkew A) (hP : IsConnectedSkew P)
    {f : ℕ} (sP : span P = f) (fA : f ≤ span A) {y : ℕ} (odd : Odd y) (ne : uA hP y ≠ 0) :
    ∃ l r, r < f ∧ Odd r ∧ IsCoord A l r ∧ nativeDeriv hA l r (uA hP y) ≠ 0 := by
  classical
  set c := coords hA with hc
  set ev : MvPolynomial (inPos A ⊕ outPos A) ℚ →ₐ[ℚ] HField := MvPolynomial.aeval c with hev
  have inj : Function.Injective ev := coords_algebraicIndependent hA
  set R := Algebra.adjoin ℚ (Set.range c) with hR
  -- the letters below the span of `P` are polynomials in the coordinates
  have sig : ∀ l, ∀ k < f, signal hA l k ∈ R := by
    intro l k hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [signal_zero]
      exact one_mem _
    rcases bit_binary hA l (k := k) (by omega) with h | h
    · rw [signal_eq_zero_of_bit hA (by omega) h]
      exact zero_mem _
    refine Algebra.subset_adjoin ?_
    cases l
    · have mem : k ∈ outPos A := by
        refine mem_sdiff.2 ⟨mem_Ioo.2 ⟨k0, by omega⟩, fun m => ?_⟩
        have := (mem_filter.1 m).2
        simp only [bit, SkewRestorationClock.Words.support] at h
        omega
      exact ⟨Sum.inr ⟨k, mem⟩, rfl⟩
    · have mem : k ∈ inPos A := by
        refine mem_erase.2 ⟨k0.ne', mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩⟩
        simpa [bit, SkewRestorationClock.Words.support] using h
      exact ⟨Sum.inl ⟨k, mem⟩, rfl⟩
  have letters := hK_mem_of_signals hA R sig
  obtain ⟨S⟩ := nonempty_seats hP
  have poly : ∀ q ∈ supported ℚ (lettersBelow f), algebraMap Lambda HField q ∈ R := by
    intro q hq
    rw [MvPolynomial.supported_eq_adjoin_X] at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      have kf : (k : ℕ) < f := by simpa [lettersBelow] using hk
      have e : (MvPolynomial.X k : Lambda) = hPos k := by
        rw [hPos, dite_eq_left k.pos]
        congr 1
      rw [e]
      exact letters k kf
    | algebraMap r =>
      rw [show algebraMap Lambda HField (algebraMap ℚ Lambda r) = algebraMap ℚ HField r from
        RingHom.congr_fun (RingHom.ext_rat
          ((algebraMap Lambda HField).comp (algebraMap ℚ Lambda)) (algebraMap ℚ HField)) r]
      exact R.algebraMap_mem r
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  have range : ∀ z ∈ R, ∃ p, ev p = z := fun z hz => by
    rw [hR, Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  have det0 : algebraMap Lambda HField S.properDet ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).2 S.properDet_ne_zero
  obtain ⟨a, ha⟩ := range _ (poly _ (sP ▸ num_mem S y))
  obtain ⟨b, hb⟩ := range _ (poly _ (sP ▸ S.properDet_mem))
  have b0 : b ≠ 0 := fun h => det0 (by rw [← hb, h, map_zero])
  have val : uA hP y = ev a / ev b := by
    rw [ha, hb, uA_eq_input hP S, input_eq_num S y]
  obtain ⟨p, q, m, cop, ea, eb⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' a b b0
  have m0 : m ≠ 0 := fun h => b0 (by rw [← eb, h, zero_mul])
  have q0 : q ≠ 0 := fun h => b0 (by rw [← eb, h, mul_zero])
  have eq0 : ev q ≠ 0 := fun h => q0 (inj (by rw [h, map_zero]))
  have em0 : ev m ≠ 0 := fun h => m0 (inj (by rw [h, map_zero]))
  have frac : uA hP y = ev p / ev q := by
    rw [val, ← ea, ← eb, map_mul, map_mul, mul_div_mul_left _ _ em0]
  have p0 : p ≠ 0 := by
    intro h
    exact ne (by rw [frac, h, map_zero, zero_div])
  -- the dilation changes the sign
  set Sodd : Set (inPos A ⊕ outPos A) := {j | Odd (coordPos A j)} with hS
  have dil : ∀ g : MvPolynomial (inPos A ⊕ outPos A) ℚ, dilate (ev g) = ev (flip Sodd g) := by
    intro g
    have : dilate.comp ev.toRingHom = (ev.comp (flip Sodd)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
      · exact RingHom.congr_fun (RingHom.ext_rat
          ((dilate.comp ev.toRingHom).comp MvPolynomial.C)
          ((ev.comp (flip Sodd)).toRingHom.comp MvPolynomial.C)) r
      change dilate (ev (MvPolynomial.X j)) = ev (flip Sodd (MvPolynomial.X j))
      have h1 : ev (MvPolynomial.X j) = c j := MvPolynomial.aeval_X _ _
      have h2 : flip Sodd (MvPolynomial.X (R := ℚ) j)
          = if j ∈ Sodd then -MvPolynomial.X j else MvPolynomial.X j := MvPolynomial.aeval_X _ _
      rw [h1, h2, hc, coords_eq_signal, dilate_signal, ← coords_eq_signal, ← hc]
      split_ifs with h
      · rw [map_neg, h1, Odd.neg_one_pow (show Odd (coordPos A j) from h), neg_one_mul]
      · rw [h1, Even.neg_one_pow (Nat.not_odd_iff_even.1 h), one_mul]
    exact RingHom.congr_fun this g
  have sign : dilate (uA hP y) = -uA hP y := by
    have := dilate_signal hP .Y y
    rwa [show signal hP .Y y = uA hP y from rfl, odd.neg_one_pow, neg_one_mul] at this
  have oddpq : flip Sodd p * q = -(p * flip Sodd q) := by
    have fq0 : ev (flip Sodd q) ≠ 0 := by
      rw [← dil]
      exact (map_ne_zero dilate).2 eq0
    refine inj ?_
    rw [frac, map_div₀, dil, dil, ← neg_div, div_eq_div_iff fq0 eq0] at sign
    rw [map_neg, map_mul, map_mul, sign, neg_mul]
  obtain ⟨i, hi, hne⟩ := exists_pderiv_of_odd p0 q0 cop oddpq
  set l := coordLabel A i with hl
  set r := coordPos A i with hr
  have coord : IsCoord A l r := isCoord_coord hA i
  have dc : ∀ j, nativeDeriv hA l r (c j) = if j = i then 1 else 0 := by
    intro j
    have rle : coordPos A j ≤ span A := (isCoord_coord hA j).2.1.le
    rw [hc, coords_eq_signal, nativeDeriv_signal hA coord _ rle]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩ rfl rfl
    exact coordPos_label_injective A (Prod.ext h.1 h.2)
  have deriv : nativeDeriv hA l r (uA hP y) ≠ 0 := by
    have key : nativeDeriv hA l r (ev p)
        = uA hP y * nativeDeriv hA l r (ev q) + ev q * nativeDeriv hA l r (uA hP y) := by
      have : ev p = uA hP y * ev q := by rw [frac, div_mul_cancel₀ _ eq0]
      rw [this, deriv_mul]
    intro h
    rw [h, mul_zero, add_zero, hev, deriv_aeval_coords _ c i dc,
      deriv_aeval_coords _ c i dc, ← hev, frac, div_mul_eq_mul_div, eq_div_iff eq0,
      ← map_mul, ← map_mul] at key
    exact hne (sub_eq_zero.2 (inj key))
  refine ⟨l, r, ?_, hi, coord, deriv⟩
  -- a coordinate at a position from `f` on does not occur in `U_P[y]`
  by_contra hrf
  refine deriv (deriv_uA_of_hK hP sP _ (deriv_hK_of_signals hA _ fun l' k hk => ?_) y)
  rw [nativeDeriv_signal hA coord l' (by omega), ite_eq_right fun h => hrf (by rw [← h.2]; exact
      hk)]

/-- **`Φ` has a nonzero instantaneous derivative off the donors.**  In the setting of
`opposed_instantaneous`, let the slots at odd phases be constant (the donors and the selected slots
are at even phases) and let the receiver `y = S.y k.succ` be at an odd phase.  Then there is a
static slot `(l, r)` at an odd phase whose directions give the opposed coordinate at `y` a nonzero
instantaneous derivative at `T = 0`. -/
theorem exists_static_argument {A : Diagram} (hA : IsConnectedSkew A) {f L r₁ : ℕ} {l₁ : Label}
    (hL : L * f ≤ span A) (rf₁ : r₁ < f) (even : Even r₁) (head : signal hA l₁ r₁ ≠ 0) (L0 : 0 < L)
    (fixed : ∀ l r, r < f → Odd r → FixedSlot A f l r)
    {P : Diagram} (hP : IsConnectedSkew P) (sP : span P = f) (S : Seats P)
    {G : Diagram} (hG : IsConnectedSkew G) (hLG : L * f ≤ span G)
    (pre : ∀ k < f, wordX P k = wordX G k ∧ wordY P k = wordY G k)
    (eX : ∀ j < f, wordX G j = 1 → ∀ a, a * f + j < span G → wordX G (a * f + j) = 1)
    (eY : ∀ s < f, wordY G s = 0 → ∀ a, a * f + s ≤ span G → wordY G (a * f + s) = 0)
    (k : Fin S.rows) (odd : Odd (S.y k.succ)) :
    ∃ (l : Label) (r : ℕ), r < f ∧ Odd r ∧
      ∃ (δ : ℕ → IntDeriv HField) (Z Zψ : Fin S.rows → HField⟦X⟧),
        (∀ l' r', r' < f → Retimed L δ (staticSlot hA f L l₁ r₁ l' r')
          (if (l', r') = (l, r) then 1 else 0)) ∧
        (∀ j, Retimed L δ (Z j) (Zψ j)) ∧
        (∀ j, (X : HField⟦X⟧) ^ L ∣ phase f (mk (uA hG)) (S.y j.succ)
          - Z j * phase f (mk (uA hG)) 0) ∧
        constantCoeff (Zψ k) ≠ 0 := by
  have f0 : 0 < f := by omega
  have fA : f ≤ span A := le_trans (Nat.le_mul_of_pos_left f L0) hL
  have yne : uA hP (S.y k.succ) ≠ 0 :=
    (uA_ne_zero_iff hP).2 (S.mem_boundaryY.2 ⟨_, rfl⟩)
  obtain ⟨l, r, rf, rodd, coord, deriv⟩ := exists_odd_coordinate hA hP sP fA odd yne
  have r0 : 0 < r := coord.1
  have ne : (l, r) ≠ (l₁, r₁) := by
    intro h
    obtain ⟨-, e⟩ := Prod.ext_iff.1 h
    simp only at e
    exact Nat.not_even_iff_odd.2 rodd (e ▸ even)
  have lt : ∀ c < L, c * f + r < span A := by
    intro c hc
    have : (c + 1) * f ≤ L * f := Nat.mul_le_mul_right f hc
    rw [add_mul, one_mul] at this
    omega
  have occ : ∀ c < L, bit A l (c * f + r) = 1 := by
    intro c hc
    obtain ⟨v, hv⟩ := fixed l r rf rodd
    have h0 := hv r coord.2.1.le (Nat.mod_eq_of_lt rf)
    rw [coord.2.2] at h0
    rw [hv _ (lt c hc).le (by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rf]), ← h0]
  obtain ⟨δ, Z, Zψ, dF, dZ, Z0, cong⟩ := opposed_instantaneous hA hL r0 rf rf₁ ne occ head L0
    hP sP S hG hLG pre eX eY
  refine ⟨l, r, rf, rodd, δ, Z, Zψ, dF, dZ, cong, fun hz => ?_⟩
  -- at age zero the direction is the native coordinate at `r`, times the selected head
  have zero : δ 0 (uA hP (S.y k.succ)) = 0 := by
    have h1 := congrArg (coeff 0) (dZ k 0 L0)
    rw [coeff_D, coeff_zero_eq_constantCoeff_apply, Z0, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hz] at h1
    exact h1
  -- the derivative of every signal of `A` below `f`
  set g := signal hA l₁ r₁ with hg
  have slot0 : ∀ l' r', coeff 0 (slotSeries hA f L l' r') = signal hA l' r' := fun l' r' => by
    rw [slotSeries, coeff_mk, ite_eq_left L0, zero_mul, zero_add]
  have G0 : constantCoeff (slotSeries hA f L l₁ r₁) = g := by
    rw [← coeff_zero_eq_constantCoeff_apply, slot0]
  have F0 : ∀ l' r', coeff 0 (staticSlot hA f L l₁ r₁ l' r') = signal hA l' r' * g⁻¹ :=
    fun l' r' => by
      rw [staticSlot, coeff_mk, ite_eq_left L0, coeff_zero_eq_constantCoeff_apply, map_mul,
        constantCoeff_inv, G0, ← coeff_zero_eq_constantCoeff_apply, slot0]
  have dF0 : ∀ l' r', r' < f → δ 0 (signal hA l' r' * g⁻¹)
      = if (l', r') = (l, r) then 1 else 0 := by
    intro l' r' hr'
    have h1 := congrArg (coeff 0) (dF l' r' hr' 0 L0)
    rw [coeff_D, F0, pow_zero, one_mul] at h1
    rw [h1]
    split_ifs <;> simp
  have dg : δ 0 g = 0 := by
    have h1 := dF0 l₁ r₁ rf₁
    rw [← hg, mul_inv_cancel₀ head, ite_eq_right ne.symm] at h1
    -- the head is a constant of the directions of another slot
    have sel := dF0 .Y 0 f0
    rw [show signal hA .Y 0 = 1 from signal_zero hA .Y, one_mul,
      ite_eq_right (fun h => by
        obtain ⟨-, e⟩ := Prod.ext_iff.1 h
        simp only at e
        omega)] at sel
    have h2 := congrArg (δ 0) (inv_mul_cancel₀ head)
    rw [deriv_one, deriv_mul, sel, mul_zero, add_zero, mul_eq_zero] at h2
    exact h2.resolve_left (inv_ne_zero head)
  have dsig : ∀ l', ∀ r' < f, δ 0 (signal hA l' r') = g * if (l', r') = (l, r) then 1 else 0 := by
    intro l' r' hr'
    have e : signal hA l' r' = (signal hA l' r' * g⁻¹) * g := by
      rw [mul_assoc, inv_mul_cancel₀ head, mul_one]
    conv_lhs => rw [e]
    rw [deriv_mul, dg, mul_zero, zero_add, dF0 l' r' hr']
  set E : IntDeriv HField := δ 0 - g • nativeDeriv hA l r with hE
  have Ev : ∀ x, E x = δ 0 x - g * nativeDeriv hA l r x := fun x => rfl
  have Esig : ∀ l', ∀ r' < f, E (signal hA l' r') = 0 := by
    intro l' r' hr'
    rw [Ev, dsig l' r' hr', nativeDeriv_signal hA coord l' (by omega)]
    simp only [Prod.mk.injEq, sub_self]
  have := deriv_uA_of_hK hP sP E (deriv_hK_of_signals hA E Esig) (S.y k.succ)
  rw [Ev, zero, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim head deriv

end SkewExistenceAyb.PhaseCoords
