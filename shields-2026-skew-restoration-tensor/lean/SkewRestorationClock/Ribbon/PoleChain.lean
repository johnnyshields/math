/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PoleChain.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.PoleRegular
import SkewRestorationClock.Ribbon.LeadingOrder
import SkewRestorationClock.Ribbon.Threshold

/-!
# The leading pole along a chain of components, and the first degree of `G`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`, `eq:first-order`): "The input at `x_i` has leading
pole of order `i` ... Earlier seats have order at most `i - 1` ... At the minimum in
`eq:first-order` each minimizing split contributes the product of its two leading coefficients.  No
larger combined order is possible there, since dropping a positive count strictly decreases the
degree. ... all these products have sign `(-1)^k`.  Thus ties do not cancel."

Over the Laurent series `LaurentSeries KK` in the pole coordinate `T`:

* `PoleLE f a`: `f` has pole order at most `a` (`T^a f` is a power series).
* `LeadS f a`: `T^a f` is a power series with constant coefficient of sign `(-1)^a`; this gives
  exact pole order `a` and `PoleSign f a` (`LeadS.poleSign`).
* `chain_leadS`: if the seat unknowns `u_i` satisfy the reduced triangular chain
  `s_i u_{i-1} + T u_i = g_i` with `s_i` a power series of positive constant term and `g_i` of pole
  order at most `i - 2`, and `u_0` is `LeadS _ 0`, then `u_i` is `LeadS _ i`.
* `firstDegree_G`: let the coefficients `U_p`, `U'_p` of the two readings have pole order at most
  `poleOrd q x p` (`poleOrd q' x' p`) and be `LeadS` of order `i` at the start `x_i`.  Then for
  `k ≤ q + q'` and `D = min_{i + j = k} (x_i + x'_j) ≤ m` the coefficient of `z^d` of
  `U U'` has pole order at most `k - 1` for `d < D` and is `LeadS _ k` at `d = D`
  (so has exact pole order `k`): the first degree at which the pole order reaches `k` is `D`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries SkewRestorationClock.Operators Finset

/-- The monomial identity `T^a = T^b T^c` for `a = b + c`. -/
theorem single_one_eq_mul (a b c : ℤ) (h : a = b + c) :
    (HahnSeries.single a (1 : KK) : LaurentSeries KK) =
      HahnSeries.single b (1 : KK) * HahnSeries.single c (1 : KK) := by
  subst h
  rw [HahnSeries.single_mul_single, mul_one]

theorem regular_single_one (n : ℕ) :
    Regular (HahnSeries.single (n : ℤ) (1 : KK) : LaurentSeries KK) :=
  ⟨PowerSeries.X ^ n, by rw [HahnSeries.ofPowerSeries_X_pow]⟩

theorem regular_single_one_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    Regular (HahnSeries.single n (1 : KK) : LaurentSeries KK) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact regular_single_one k

/-- `f` has pole order at most `a`: `T^a f` is a power series. -/
def PoleLE (f : LaurentSeries KK) (a : ℤ) : Prop :=
  Regular (HahnSeries.single a (1 : KK) * f)

theorem PoleLE.zero (a : ℤ) : PoleLE (0 : LaurentSeries KK) a := by
  unfold PoleLE; rw [mul_zero]; exact zero_mem _

theorem PoleLE.add {f g : LaurentSeries KK} {a : ℤ} (hf : PoleLE f a) (hg : PoleLE g a) :
    PoleLE (f + g) a := by
  unfold PoleLE at *; rw [mul_add]; exact Regular.add hf hg

theorem PoleLE.sub {f g : LaurentSeries KK} {a : ℤ} (hf : PoleLE f a) (hg : PoleLE g a) :
    PoleLE (f - g) a := by
  unfold PoleLE at *; rw [mul_sub]; exact Regular.sub hf hg

theorem PoleLE.mono {f : LaurentSeries KK} {a b : ℤ} (hf : PoleLE f a) (hab : a ≤ b) :
    PoleLE f b := by
  unfold PoleLE at *
  have : (HahnSeries.single b (1 : KK) : LaurentSeries KK) * f =
      HahnSeries.single (b - a) (1 : KK) * (HahnSeries.single a (1 : KK) * f) := by
    rw [← mul_assoc, ← single_one_eq_mul _ _ _ (by ring)]
  rw [this]
  exact Regular.mul (regular_single_one_of_nonneg (by omega)) hf

theorem PoleLE.mul {f g : LaurentSeries KK} {a b : ℤ} (hf : PoleLE f a) (hg : PoleLE g b) :
    PoleLE (f * g) (a + b) := by
  unfold PoleLE at *
  have : (HahnSeries.single (a + b) (1 : KK) : LaurentSeries KK) * (f * g) =
      (HahnSeries.single a (1 : KK) * f) * (HahnSeries.single b (1 : KK) * g) := by
    rw [single_one_eq_mul (a + b) a b rfl]; ring
  rw [this]
  exact Regular.mul hf hg

theorem Regular.poleLE {f : LaurentSeries KK} (hf : Regular f) : PoleLE f 0 := by
  unfold PoleLE
  rw [HahnSeries.single_zero_one, one_mul]; exact hf

theorem PoleLE.mul_regular {f g : LaurentSeries KK} {a : ℤ} (hg : Regular g) (hf : PoleLE f a) :
    PoleLE (g * f) a := by
  have := (Regular.poleLE hg).mul hf
  rwa [zero_add] at this

theorem PoleLE.sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries KK) {a : ℤ}
    (h : ∀ i ∈ s, PoleLE (f i) a) : PoleLE (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact PoleLE.zero a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Exact pole order `a`, leading coefficient of sign `(-1)^a`: `T^a f` is a power series whose
constant coefficient has sign `(-1)^a`. -/
def LeadS (f : LaurentSeries KK) (a : ℕ) : Prop :=
  ∃ g : PowerSeries KK, HahnSeries.single (a : ℤ) (1 : KK) * f = HahnSeries.ofPowerSeries ℤ KK g ∧
    0 < (-1 : KK) ^ a * PowerSeries.coeff 0 g

theorem LeadS.poleLE {f : LaurentSeries KK} {a : ℕ} (h : LeadS f a) : PoleLE f (a : ℤ) := by
  obtain ⟨g, hg, -⟩ := h
  exact ⟨g, hg.symm⟩

theorem LeadS.mul {f g : LaurentSeries KK} {a b : ℕ} (hf : LeadS f a) (hg : LeadS g b) :
    LeadS (f * g) (a + b) := by
  obtain ⟨g1, h1, p1⟩ := hf
  obtain ⟨g2, h2, p2⟩ := hg
  refine ⟨g1 * g2, ?_, ?_⟩
  · rw [map_mul, ← h1, ← h2, Nat.cast_add, single_one_eq_mul _ _ _ rfl]; ring
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, _root_.pow_add]
    have := mul_pos p1 p2
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    calc (0 : KK) < (-1) ^ a * (PowerSeries.constantCoeff) g1 *
        ((-1) ^ b * (PowerSeries.constantCoeff) g2) := this
      _ = _ := by ring

theorem LeadS.add {f g : LaurentSeries KK} {a : ℕ} (hf : LeadS f a) (hg : LeadS g a) :
    LeadS (f + g) a := by
  obtain ⟨g1, h1, p1⟩ := hf
  obtain ⟨g2, h2, p2⟩ := hg
  refine ⟨g1 + g2, ?_, ?_⟩
  · rw [map_add, ← h1, ← h2, mul_add]
  · rw [map_add, mul_add]; exact add_pos p1 p2

theorem LeadS.sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → LaurentSeries KK) {a : ℕ}
    (h : ∀ i ∈ s, LeadS (f i) a) : LeadS (∑ i ∈ s, f i) a := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    rw [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self _ _)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- A lower-order term does not change the leading coefficient. -/
theorem LeadS.add_poleLE {f h : LaurentSeries KK} {a : ℕ} (hf : LeadS f a)
    (hh : PoleLE h ((a : ℤ) - 1)) : LeadS (f + h) a := by
  obtain ⟨g1, h1, p1⟩ := hf
  obtain ⟨g2, h2⟩ := hh
  refine ⟨g1 + PowerSeries.X * g2, ?_, ?_⟩
  · rw [map_add, map_mul, HahnSeries.ofPowerSeries_X, ← h1, h2, ← mul_assoc,
      ← single_one_eq_mul (a : ℤ) 1 ((a : ℤ) - 1) (by ring), mul_add]
  · rw [map_add, PowerSeries.coeff_zero_X_mul, add_zero]; exact p1

/-- **`PoleSign` from `LeadS`.** -/
theorem LeadS.poleSign {f : LaurentSeries KK} {a : ℕ} (h : LeadS f a) : PoleSign f a := by
  obtain ⟨g, hg, hpos⟩ := h
  have hg0 : PowerSeries.coeff 0 g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  set F : LaurentSeries KK := HahnSeries.ofPowerSeries ℤ KK g with hF
  have hF0 : F.coeff 0 ≠ 0 := by rw [hF, ofPowerSeries_coeff_zero]; exact hg0
  have hFne : F ≠ 0 := fun h0 => hF0 (by rw [h0]; simp)
  have hford : F.order = 0 :=
    order_eq_zero_of_coeff (fun i hi => by rw [hF]; exact ofPowerSeries_coeff_neg g i hi) hF0
  have hsingle : (HahnSeries.single (a : ℤ) (1 : KK) : LaurentSeries KK) ≠ 0 := by
    intro h0
    have := congrArg (fun x : LaurentSeries KK => x.coeff (a : ℤ)) h0
    simp at this
  have hfe : f = HahnSeries.single (-(a : ℤ)) (1 : KK) * F := by
    rw [← hg, ← mul_assoc, HahnSeries.single_mul_single]; simp
  have hf0 : f ≠ 0 := by
    intro h0; apply hFne; rw [← hg, h0, mul_zero]
  have hs' : (HahnSeries.single (-(a : ℤ)) (1 : KK) : LaurentSeries KK) ≠ 0 := by
    intro h0
    have := congrArg (fun x : LaurentSeries KK => x.coeff (-(a : ℤ))) h0
    simp at this
  have hl : (HahnSeries.single (-(a : ℤ)) (1 : KK) : LaurentSeries KK).leadingCoeff * F.leadingCoeff
      ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hs') (leadingCoeff_ne_zero.mpr hFne)
  refine ⟨hf0, ?_, ?_⟩
  · rw [hfe, order_mul_of_ne_zero hl, hford, HahnSeries.order_single one_ne_zero]; ring
  · have hlc : f.leadingCoeff = F.coeff 0 := by
      rw [hfe, leadingCoeff_mul_of_ne_zero hl, HahnSeries.leadingCoeff_of_single, one_mul,
        leadingCoeff_eq, hford]
    rw [hlc, hF, ofPowerSeries_coeff_zero]; exact hpos

/-- **The leading pole along a chain.**  Let the seat unknowns satisfy the reduced triangular chain
`s_i u_{i-1} + T u_i = g_i`, `1 ≤ i ≤ q`, with `s_i` a power series with positive constant term and
`g_i` of pole order at most `i - 2`, and let `u_0` have pole order `0` and positive sign.  Then
`u_i` has exact pole order `i` and sign `(-1)^i`. -/
theorem chain_leadS (q : ℕ) (u s g : ℕ → LaurentSeries KK) (h0 : LeadS (u 0) 0)
    (hs : ∀ i, 1 ≤ i → i ≤ q → ∃ σ : PowerSeries KK,
      s i = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ)
    (hg : ∀ i, 1 ≤ i → i ≤ q → PoleLE (g i) ((i : ℤ) - 2))
    (hrel : ∀ i, 1 ≤ i → i ≤ q →
      s i * u (i - 1) + HahnSeries.single (1 : ℤ) (1 : KK) * u i = g i) :
    ∀ i, i ≤ q → LeadS (u i) i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    obtain ⟨γ, hγ, hγpos⟩ := ih (by omega)
    obtain ⟨σ, hσ, hσpos⟩ := hs (i + 1) (by omega) hi
    obtain ⟨g', hg'⟩ := hg (i + 1) (by omega) hi
    have hr := hrel (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel] at hr
    refine ⟨PowerSeries.X * g' - σ * γ, ?_, ?_⟩
    · have e1 : (HahnSeries.single ((i + 1 : ℕ) : ℤ) (1 : KK) : LaurentSeries KK) * u (i + 1) =
          HahnSeries.single (i : ℤ) (1 : KK) *
            (HahnSeries.single (1 : ℤ) (1 : KK) * u (i + 1)) := by
        rw [← mul_assoc, ← single_one_eq_mul ((i + 1 : ℕ) : ℤ) (i : ℤ) 1 (by push_cast; ring)]
      have e2 : HahnSeries.single (1 : ℤ) (1 : KK) * u (i + 1) = g (i + 1) - s (i + 1) * u i := by
        rw [← hr]; ring
      have e3 : (HahnSeries.single (i : ℤ) (1 : KK) : LaurentSeries KK) * g (i + 1) =
          HahnSeries.ofPowerSeries ℤ KK (PowerSeries.X * g') := by
        rw [map_mul, HahnSeries.ofPowerSeries_X, hg', ← mul_assoc,
          ← single_one_eq_mul (i : ℤ) 1 (((i + 1 : ℕ) : ℤ) - 2) (by push_cast; ring)]
      rw [e1, e2, mul_sub, e3, map_sub, map_mul (HahnSeries.ofPowerSeries ℤ KK) σ γ, ← hγ, ← hσ]
      ring
    · rw [map_sub, PowerSeries.coeff_zero_X_mul, zero_sub]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hσpos hγpos ⊢
      rw [map_mul]
      have := mul_pos hσpos hγpos
      calc (0 : KK) < (-1) ^ (i + 1) * -((PowerSeries.constantCoeff σ) *
          (PowerSeries.constantCoeff γ)) := by
            have e : (-1 : KK) ^ (i + 1) * -(PowerSeries.constantCoeff σ *
                PowerSeries.constantCoeff γ) =
              (PowerSeries.constantCoeff σ) * ((-1) ^ i * PowerSeries.constantCoeff γ) := by
              ring
            rw [e]; exact this
        _ = _ := by ring

theorem PoleLE.toNat_order_le {f : LaurentSeries KK} {a : ℤ} (h : PoleLE f a) :
    (-f.order).toNat ≤ a.toNat := by
  by_cases hf : f = 0
  · subst hf; simp
  obtain ⟨g, hg⟩ := h
  have hgne : (HahnSeries.ofPowerSeries ℤ KK g : LaurentSeries KK) ≠ 0 := by
    rw [hg]
    refine mul_ne_zero ?_ hf
    intro h0
    have := congrArg (fun x : LaurentSeries KK => x.coeff a) h0
    simp at this
  have hs0 : (HahnSeries.single a (1 : KK) : LaurentSeries KK) ≠ 0 := by
    intro h0
    have := congrArg (fun x : LaurentSeries KK => x.coeff a) h0
    simp at this
  have hord : (HahnSeries.ofPowerSeries ℤ KK g : LaurentSeries KK).order = a + f.order := by
    rw [hg, order_mul_laurent hs0 hf, HahnSeries.order_single one_ne_zero]
  have hnn : 0 ≤ (HahnSeries.ofPowerSeries ℤ KK g : LaurentSeries KK).order := by
    by_contra hlt
    push Not at hlt
    have h1 := ofPowerSeries_coeff_neg g _ hlt
    rw [← HahnSeries.leadingCoeff_eq] at h1
    exact leadingCoeff_ne_zero.mpr hgne h1
  omega

section FirstDegree

variable {q q' : ℕ} {x x' : ℕ → ℕ}

/-- The minimum of `x_i + x'_j` over the splits of `k` is attained. -/
theorem exists_min_split {k : ℕ} (hk : k ≤ q + q') :
    ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧
      ∀ i' j', i' + j' = k → i' ≤ q → j' ≤ q' → x i + x' j ≤ x i' + x' j' := by
  classical
  let S : Finset (ℕ × ℕ) := (Finset.range (q + 1) ×ˢ Finset.range (q' + 1)).filter
    fun a => a.1 + a.2 = k
  have hS : S.Nonempty := by
    by_cases h : k ≤ q
    · exact ⟨(k, 0), by simp [S]; omega⟩
    · exact ⟨(q, k - q), by simp [S]; omega⟩
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image (S : Set (ℕ × ℕ)) (fun a => x a.1 + x' a.2)
    S.finite_toSet (by simpa using hS)
  simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_range] at ha
  refine ⟨a.1, a.2, ha.2, by omega, by omega, fun i' j' h1 h2 h3 => ?_⟩
  exact hmin (i', j') (by simp [S]; omega)

/-- The coefficient of `z^d` of the product `U U'` of the two readings. -/
noncomputable def prodCoeff (U U' : ℕ → LaurentSeries KK) (d : ℕ) : LaurentSeries KK :=
  ∑ p ∈ Finset.range (d + 1), U p * U' (d - p)

/-- **The first degree of the pole order of `G = U U'`.**  Let the coefficients of the two readings
have pole order at most `poleOrd` at every degree `≤ m` and exact pole order `i` and sign `(-1)^i`
at the start `x_i` (`x_0 = 0`, `x` strictly increasing).  If `D = x_{i₀} + x'_{j₀}` is the minimum
of `x_i + x'_j` over the splits of `k` and `D ≤ m`, then `G_d` has pole order at most `k - 1` for
`d < D` and `G_D` has exact pole order `k` with sign `(-1)^k`. -/
theorem firstDegree_G
    (hx : ∀ i j, i < j → j ≤ q → x i < x j) (hx0 : x 0 = 0)
    (hx' : ∀ i j, i < j → j ≤ q' → x' i < x' j) (hx0' : x' 0 = 0)
    (U U' : ℕ → LaurentSeries KK) (m : ℕ)
    (hUB : ∀ p ≤ m, PoleLE (U p) (poleOrd q x p : ℕ))
    (hUB' : ∀ p ≤ m, PoleLE (U' p) (poleOrd q' x' p : ℕ))
    (hUE : ∀ i ≤ q, x i ≤ m → LeadS (U (x i)) i)
    (hUE' : ∀ j ≤ q', x' j ≤ m → LeadS (U' (x' j)) j)
    {k : ℕ} (hk : k ≤ q + q') :
    ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
      (∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) ∧
      (x i₀ + x' j₀ ≤ m →
        (∀ d, d < x i₀ + x' j₀ → PoleLE (prodCoeff U U' d) ((k : ℤ) - 1)) ∧
        LeadS (prodCoeff U U' (x i₀ + x' j₀)) k) := by
  classical
  obtain ⟨i₀, j₀, hij, hi0, hj0, hmin⟩ := exists_min_split (x := x) (x' := x') hk
  refine ⟨i₀, j₀, hij, hi0, hj0, hmin, fun hDm => ?_⟩
  set D := x i₀ + x' j₀ with hD
  have hxm : ∀ i j, i ≤ j → j ≤ q → x i ≤ x j := fun i j hij hj => by
    rcases hij.lt_or_eq with h | h
    · exact (hx i j h hj).le
    · rw [h]
  have hxm' : ∀ i j, i ≤ j → j ≤ q' → x' i ≤ x' j := fun i j hij hj => by
    rcases hij.lt_or_eq with h | h
    · exact (hx' i j h hj).le
    · rw [h]
  have hlow : ∀ d p, d < D → p ≤ d →
      poleOrd q x p + poleOrd q' x' (d - p) + 1 ≤ k := by
    intro d p hd hp
    by_contra hcon
    push Not at hcon
    obtain ⟨i, j, hij', hi, hj, hle⟩ :=
      (firstOrder_iff hxm hx0 hxm' hx0' k d).mp ⟨p, d - p, by omega, by omega⟩
    have := hmin i j hij' hi hj
    omega
  have hle : ∀ p, p ≤ D → poleOrd q x p + poleOrd q' x' (D - p) ≤ k := by
    intro p hp
    by_contra hcon
    push Not at hcon
    obtain ⟨i, j, hij', hi, hj, hle⟩ :=
      (firstOrder_iff hxm hx0 hxm' hx0' (k + 1) D).mp ⟨p, D - p, by omega, by omega⟩
    rcases Nat.eq_zero_or_pos i with hi0' | hipos
    · have hj1 : 1 ≤ j := by omega
      have h1 := hmin 0 (j - 1) (by omega) (by omega) (by omega)
      have h2 := hx' (j - 1) j (by omega) hj
      rw [hi0'] at hle
      omega
    · have h1 := hmin (i - 1) j (by omega) (by omega) hj
      have h2 := hx (i - 1) i (by omega) hi
      omega
  have htie : ∀ p, p ≤ D → poleOrd q x p + poleOrd q' x' (D - p) = k →
      p = x (poleOrd q x p) ∧ D - p = x' (poleOrd q' x' (D - p)) := by
    intro p hp hs
    have h1 := le_of_le_poleOrd hxm hx0 (le_refl (poleOrd q x p))
    have h2 := le_of_le_poleOrd hxm' hx0' (le_refl (poleOrd q' x' (D - p)))
    have h3 := hmin (poleOrd q x p) (poleOrd q' x' (D - p)) hs (poleOrd_le q x p)
      (poleOrd_le q' x' _)
    omega
  have hterm : ∀ p, p ≤ D → PoleLE (U p * U' (D - p))
      ((poleOrd q x p : ℕ) + (poleOrd q' x' (D - p) : ℕ) : ℤ) := fun p hp =>
    (hUB p (by omega)).mul (hUB' (D - p) (by omega))
  constructor
  · intro d hd
    unfold prodCoeff
    refine PoleLE.sum _ _ fun p hp => ?_
    have hp' := Finset.mem_range.mp hp
    refine ((hUB p (by omega)).mul (hUB' (d - p) (by omega))).mono ?_
    have := hlow d p hd (by omega)
    omega
  · unfold prodCoeff
    set P : ℕ → Prop := fun p => poleOrd q x p + poleOrd q' x' (D - p) = k with hP
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1)) P]
    have hne : ((Finset.range (D + 1)).filter P).Nonempty := by
      refine ⟨x i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      have a1 := le_poleOrd hxm hi0 (le_refl (x i₀))
      have a2 := le_poleOrd hxm' hj0 (show x' j₀ ≤ D - x i₀ by omega)
      have a3 := hle (x i₀) (by omega)
      change poleOrd q x (x i₀) + poleOrd q' x' (D - x i₀) = k
      omega
    refine LeadS.add_poleLE (LeadS.sum _ hne _ fun p hp => ?_) (PoleLE.sum _ _ fun p hp => ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      have hpD : p ≤ D := by have := Finset.mem_range.mp hp1; omega
      obtain ⟨e1, e2⟩ := htie p hpD hp2
      have hU1 := hUE (poleOrd q x p) (poleOrd_le q x p) (by omega)
      have hU2 := hUE' (poleOrd q' x' (D - p)) (poleOrd_le q' x' _) (by omega)
      have := hU1.mul hU2
      rw [hp2] at this
      rw [← e1, ← e2] at this
      exact this
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      have hpD : p ≤ D := by have := Finset.mem_range.mp hp1; omega
      refine (hterm p hpD).mono ?_
      have := hle p hpD
      have h2 : poleOrd q x p + poleOrd q' x' (D - p) ≠ k := hp2
      omega

/-- **`eq:first-order`, the first degree.**  Under the hypotheses of `firstDegree_G`, the first
degree `d ≤ m` at which the pole order of `G_d` is at least `k` is `D = min_{i + j = k}
(x_i + x'_j)` whenever `D ≤ m`. -/
theorem firstDegree_isLeast
    (hx : ∀ i j, i < j → j ≤ q → x i < x j) (hx0 : x 0 = 0)
    (hx' : ∀ i j, i < j → j ≤ q' → x' i < x' j) (hx0' : x' 0 = 0)
    (U U' : ℕ → LaurentSeries KK) (m : ℕ)
    (hUB : ∀ p ≤ m, PoleLE (U p) (poleOrd q x p : ℕ))
    (hUB' : ∀ p ≤ m, PoleLE (U' p) (poleOrd q' x' p : ℕ))
    (hUE : ∀ i ≤ q, x i ≤ m → LeadS (U (x i)) i)
    (hUE' : ∀ j ≤ q', x' j ≤ m → LeadS (U' (x' j)) j)
    {k : ℕ} (hk : k ≤ q + q') :
    ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
      (∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) ∧
      (x i₀ + x' j₀ ≤ m →
        IsLeast {d | d ≤ m ∧ k ≤ (-(prodCoeff U U' d).order).toNat} (x i₀ + x' j₀)) := by
  obtain ⟨i₀, j₀, hij, hi0, hj0, hmin, h⟩ :=
    firstDegree_G hx hx0 hx' hx0' U U' m hUB hUB' hUE hUE' hk
  refine ⟨i₀, j₀, hij, hi0, hj0, hmin, fun hDm => ?_⟩
  obtain ⟨hlow, hlead⟩ := h hDm
  refine ⟨⟨hDm, ?_⟩, fun d ⟨hdm, hd⟩ => ?_⟩
  · obtain ⟨-, ho, -⟩ := hlead.poleSign
    rw [ho]; simp
  · by_contra hlt
    push Not at hlt
    have := (hlow d hlt).toNat_order_le
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      have h1 : i₀ = 0 := by omega
      have h2 : j₀ = 0 := by omega
      subst h1 h2
      rw [hx0, hx0'] at hlt
      omega
    omega


end FirstDegree

/-! ## Non-vacuity

`u_0 = 1` and `u_1 = -T⁻¹` satisfy `LeadS` of orders `0` and `1`, and with `s_1 = 1`, `g_1 = 0` the
chain relation `s_1 u_0 + T u_1 = g_1` holds. -/

example : LeadS (1 : LaurentSeries KK) 0 :=
  ⟨1, by simp, by simp⟩

example : LeadS (HahnSeries.single (-1 : ℤ) (-1 : KK) : LaurentSeries KK) 1 := by
  refine ⟨-1, ?_, ?_⟩
  · rw [HahnSeries.single_mul_single]; simp
  · simp

example : (1 : LaurentSeries KK) * 1 + HahnSeries.single (1 : ℤ) (1 : KK) *
    HahnSeries.single (-1 : ℤ) (-1 : KK) = 0 := by
  rw [HahnSeries.single_mul_single]; simp

end SkewRestorationClock.Ribbon
