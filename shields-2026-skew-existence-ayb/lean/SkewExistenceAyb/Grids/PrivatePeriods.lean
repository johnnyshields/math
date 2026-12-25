/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.CyclicSeparation
import SkewExistenceAyb.Grids.PrivateTensor
import SkewExistenceAyb.Boundary.Chi
import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# The private periods of the earlier case

The passage from `eq:priv-comm` to the periods of the private lists in the earlier case of
`lem:smaller-grid`, complete: the Fourier transform over the period starts, the private tensor
comparison, the inversion of the first frequency and the separation of distinct powers.

The data are two arrays.  `Λ k j` is the entry of the difference of the two projections at output
row `k` and input `j`; on the inputs `0 ≤ j < f` it is supported on multiples of `p` below a bound.
`P t x` is the entry of a projection at output `x` and input `x + t`; it is `f`-periodic in `x` and
vanishes for `t ≥ f`.  The hypothesis `hcomm` is the private commutator identity `eq:priv-comm`
written in these entries.
-/

namespace SkewExistenceAyb.Grids

open Finset HahnSeries SkewExistenceAyb.CyclicSep SkewGluing

section Transform

variable {L : Type*} [Field L] [CharZero L] {n : ℕ} [NeZero n] {ψ : AddChar (ZMod n) L}

/-- **The private periods.**  Over a field with a primitive character of `ZMod n` and an
endomorphism which inverts it and fixes the data: every nonzero `Λ k j` is a period of every private
list, through every shift `t ≥ k - j - f + 1`. -/
theorem private_periods_of_inversion (hψ : ∀ c, ψ c = 1 → c = 0) (σ : L →+* L)
    (hσ : ∀ c, σ (ψ c) = ψ (-c)) {p f M : ℕ} (p0 : 0 < p) (hf : f = p * n)
    (Λ P : ℤ → ℤ → L) (hΛσ : ∀ k j, σ (Λ k j) = Λ k j) (hPσ : ∀ t x, σ (P t x) = P t x)
    (hgrid : ∀ j : ℤ, 0 ≤ j → j < f → ∀ k : ℤ, Λ k j ≠ 0 → (p : ℤ) ∣ k ∧ 0 ≤ k ∧ k < M)
    (hper : ∀ t x, P t (x + f) = P t x) (htop : ∀ t x, (f : ℤ) ≤ t → P t x = 0)
    (hcomm : ∀ j l C : ℤ, 0 ≤ j → j < f → 0 ≤ l → l < f → C ≤ f - 1 → ¬(p : ℤ) ∣ j + l + C →
      (∑ k ∈ range M, Λ k j * (P (k - j - C) (l - (k - j - C))
          - P (k - j - C) (l - (k - j - C) + k)))
        + ∑ k ∈ range M, Λ k l * (P (k - l - C) (j - (k - l - C))
          - P (k - l - C) (j - (k - l - C) + k)) = 0)
    {j k : ℤ} (j0 : 0 ≤ j) (jf : j < f) (hk : Λ k j ≠ 0) {t x : ℤ} (hx : ¬(p : ℤ) ∣ x)
    (ht : k - j - f + 1 ≤ t) : P t (x + k) = P t x := by
  classical
  have n0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have pz : (0 : ℤ) < p := by exact_mod_cast p0
  have nL : (n : L) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hfz : (f : ℤ) = p * n := by exact_mod_cast hf
  -- translation of `P` by multiples of `f`
  have perz : ∀ (t x m : ℤ), P t (x + m * f) = P t x := by
    intro t x m
    have h : Function.Periodic (P t) (f : ℤ) := fun y => hper t y
    exact h.int_mul m x
  have percong : ∀ (t x y : ℤ), (f : ℤ) ∣ x - y → P t x = P t y := by
    rintro t x y ⟨m, hm⟩
    rw [show x = y + m * f by rw [mul_comm]; omega, perz]
  set s := x % (p : ℤ) with hs
  -- the two arrays in the period starts
  set V : Fin p → ℤ → ZMod n → L := fun b t y =>
    if (p : ℤ) ∣ (b : ℤ) - t - s then P t ((b : ℤ) + p * (y.val : ℤ) - t) else 0 with hV
  set raw : Fin p → ℤ → ZMod n → L := fun c a x =>
    Λ ((c : ℤ) + p * (x.val : ℤ) + a) ((c : ℤ) + p * (x.val : ℤ)) with hraw
  set q : Fin p → ℤ → ZMod n := fun c a => ((((c : ℤ) + a) / p : ℤ) : ZMod n) with hq
  set Lm : Fin p → ℤ → ZMod n → L := fun c a x =>
    if (p : ℤ) ∣ (c : ℤ) + a then raw c a x - (if x = -q c a then ∑ y, raw c a y else 0)
    else 0 with hLm
  have jrange : ∀ (c : Fin p) (x : ZMod n), 0 ≤ (c : ℤ) + p * (x.val : ℤ) ∧
      (c : ℤ) + p * (x.val : ℤ) < f := by
    intro c x
    refine ⟨by positivity, ?_⟩
    have h1 : (c : ℤ) < p := by exact_mod_cast c.isLt
    have h2 : (x.val : ℤ) + 1 ≤ n := by exact_mod_cast x.val_lt
    have h3 := mul_le_mul_of_nonneg_left h2 pz.le
    rw [mul_add, mul_one] at h3
    omega
  have rawzero : ∀ (c : Fin p) (a : ℤ) (x : ZMod n), ¬(p : ℤ) ∣ (c : ℤ) + a → raw c a x = 0 := by
    intro c a x h
    by_contra hne
    obtain ⟨h1, -⟩ := hgrid _ (jrange c x).1 (jrange c x).2 _ hne
    refine h ?_
    have := dvd_sub h1 (dvd_mul_right (p : ℤ) (x.val : ℤ))
    rwa [show (c : ℤ) + p * (x.val : ℤ) + a - p * (x.val : ℤ) = c + a by ring] at this
  -- the sum of the period class of a period start
  have qx : ∀ (c : Fin p) (a : ℤ) (x : ZMod n), (p : ℤ) ∣ (c : ℤ) + a →
      q c a + x = ((((c : ℤ) + p * (x.val : ℤ) + a) / p : ℤ) : ZMod n) := by
    intro c a x h
    have e : ((c : ℤ) + p * (x.val : ℤ) + a) / p = ((c : ℤ) + a) / p + (x.val : ℤ) := by
      rw [show (c : ℤ) + p * (x.val : ℤ) + a = (c + a) + p * (x.val : ℤ) by ring,
        Int.add_mul_ediv_left _ _ pz.ne']
    rw [e, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  -- the shift of the second array by a period start
  have vshift : ∀ (b : Fin p) (t : ℤ) (y : ZMod n) (w : ℤ),
      V b t (y + (w : ZMod n)) = if (p : ℤ) ∣ (b : ℤ) - t - s then
        P t ((b : ℤ) + p * (y.val : ℤ) - t + p * w) else 0 := by
    intro b t y w
    simp only [hV]
    split_ifs
    swap
    · rfl
    refine percong _ _ _ ?_
    have e : (n : ℤ) ∣ ((y + (w : ZMod n)).val : ℤ) - ((y.val : ℤ) + w) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨m, hm⟩ := e
    refine ⟨m, ?_⟩
    rw [hfz]
    linear_combination (p : ℤ) * hm
  set I := Ico (-(f : ℤ)) M with hI
  -- the pointwise identity
  set F : Fin p → Fin p → ℤ → ZMod n → ZMod n → L := fun c b C x y =>
    ∑ a ∈ I, Lm c a x * (V b (a - C) y - V b (a - C) (y + (q c a + x))) with hF
  have Fval : ∀ (c b : Fin p) (C : ℤ) (x y : ZMod n), F c b C x y
      = if (p : ℤ) ∣ (b : ℤ) + c + C - s then
        ∑ k ∈ range M, Λ k ((c : ℤ) + p * (x.val : ℤ)) *
          (P (k - ((c : ℤ) + p * (x.val : ℤ)) - C)
              ((b : ℤ) + p * (y.val : ℤ) - (k - ((c : ℤ) + p * (x.val : ℤ)) - C))
            - P (k - ((c : ℤ) + p * (x.val : ℤ)) - C)
              ((b : ℤ) + p * (y.val : ℤ) - (k - ((c : ℤ) + p * (x.val : ℤ)) - C) + k))
        else 0 := by
    intro c b C x y
    set jj := (c : ℤ) + p * (x.val : ℤ) with hjj
    set l := (b : ℤ) + p * (y.val : ℤ) with hl
    set g : ℤ → L := fun k => if (p : ℤ) ∣ (b : ℤ) + c + C - s then
      Λ k jj * (P (k - jj - C) (l - (k - jj - C)) - P (k - jj - C) (l - (k - jj - C) + k))
      else 0 with hg
    have term : ∀ a ∈ I, Lm c a x * (V b (a - C) y - V b (a - C) (y + (q c a + x)))
        = g (jj + a) := by
      intro a _
      by_cases hca : (p : ℤ) ∣ (c : ℤ) + a
      swap
      · have z : Λ (jj + a) jj = 0 := by
          have := rawzero c a x hca
          simpa only [hraw, ← hjj] using this
        simp only [hLm, ite_eq_right hca, zero_mul, hg, z, ite_self]
      -- the adjusted value does not contribute
      have adj : Lm c a x * (V b (a - C) y - V b (a - C) (y + (q c a + x)))
          = raw c a x * (V b (a - C) y - V b (a - C) (y + (q c a + x))) := by
        simp only [hLm, ite_eq_left hca]
        split_ifs with h
        swap
        · rw [sub_zero]
        have : q c a + x = 0 := by rw [h, add_neg_cancel]
        rw [this, add_zero, sub_self, mul_zero, mul_zero]
      have cond : (p : ℤ) ∣ (b : ℤ) - (a - C) - s ↔ (p : ℤ) ∣ (b : ℤ) + c + C - s := by
        rw [show (b : ℤ) - (a - C) - s = (b + c + C - s) - (c + a) by ring]
        exact dvd_sub_left hca
      have ev : V b (a - C) (y + (q c a + x))
          = if (p : ℤ) ∣ (b : ℤ) - (a - C) - s then
            P (a - C) (l - (a - C) + (jj + a)) else 0 := by
        rw [qx c a x hca, vshift, ← hjj, ← hl, Int.mul_ediv_cancel' ?_]
        rw [show jj + a = (c + a) + p * (x.val : ℤ) by rw [hjj]; ring]
        exact dvd_add hca (dvd_mul_right _ _)
      have ev0 : V b (a - C) y = if (p : ℤ) ∣ (b : ℤ) - (a - C) - s then
          P (a - C) (l - (a - C)) else 0 := by simp only [hV, ← hl]
      rw [adj, ev, ev0]
      simp only [hg, cond, show jj + a - jj - C = a - C by ring, hraw, ← hjj]
      split_ifs
      · rfl
      · rw [sub_self, mul_zero]
    have reindex : ∑ a ∈ I, g (jj + a) = ∑ k ∈ range M, g k := by
      have h1 : ∑ a ∈ I, g (jj + a) = ∑ k ∈ I.image (jj + ·), g k := by
        rw [sum_image]
        intro a _ b _ e
        exact add_left_cancel e
      have h2 : ∑ k ∈ range M, g k = ∑ k ∈ (range M).image (fun k : ℕ => (k : ℤ)), g k := by
        rw [sum_image]
        intro a _ b _ e
        exact Nat.cast_injective e
      rw [h1, h2]
      symm
      refine sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
      · obtain ⟨m, hm, rfl⟩ := mem_image.1 hk
        rw [mem_range] at hm
        refine mem_image.2 ⟨(m : ℤ) - jj, ?_, by ring⟩
        have := (jrange c x).2
        have := (jrange c x).1
        rw [← hjj] at *
        exact mem_Ico.2 ⟨by omega, by omega⟩
      · have z : Λ k jj = 0 := by
          by_contra hne
          obtain ⟨-, h0, hM⟩ := hgrid jj (jrange c x).1 (jrange c x).2 k hne
          refine hk (mem_image.2 ⟨k.toNat, mem_range.2 (by omega), by omega⟩)
        simp only [hg, z, zero_mul, ite_self]
    change ∑ a ∈ I, _ = _
    rw [sum_congr rfl term, reindex]
    simp only [hg]
    split_ifs
    · rfl
    · exact sum_const_zero
  have pointwise : ∀ (c b : Fin p) (C : ℤ), C ≤ (f : ℤ) - 1 → ∀ x y,
      F c b C x y + F b c C y x = 0 := by
    intro c b C hC u v
    rw [Fval, Fval, show (c : ℤ) + b + C - s = b + c + C - s by ring]
    split_ifs with h
    swap
    · rw [add_zero]
    refine hcomm _ _ C (jrange c u).1 (jrange c u).2 (jrange b v).1 (jrange b v).2 hC
      fun hd => hx ?_
    have h1 : (p : ℤ) ∣ s := by
      have h2 := dvd_sub hd h
      have h3 : (c : ℤ) + p * (u.val : ℤ) + ((b : ℤ) + p * (v.val : ℤ)) + C - (b + c + C - s)
          = p * (u.val + v.val) + s := by ring
      rw [h3] at h2
      exact (dvd_add_right (dvd_mul_right _ _)).1 h2
    rw [← Int.mul_ediv_add_emod x p, ← hs]
    exact dvd_add (dvd_mul_right _ _) h1
  -- the series
  set Lh : Fin p → ℤ → ZMod n → L := fun c a μ => dft ψ (Lm c a) μ with hLh
  set Vh : Fin p → ℤ → ZMod n → L := fun b t ν => dft ψ (V b t) ν with hVh
  set Ls : ZMod n → Fin p → LaurentSeries L := fun μ c => ∑ a ∈ I, single a (Lh c a μ) with hLs
  set Ts : ZMod n → ZMod n → Fin p → LaurentSeries L := fun ν κ c =>
    ∑ a ∈ I, single a (ψ (ν * q c a) * Lh c a κ) with hTs
  have Vtop : ∀ b t, (f : ℤ) ≤ t → ∀ ν, Vh b t ν = 0 := by
    intro b t h ν
    refine sum_eq_zero fun y _ => ?_
    simp only [hV, htop t _ h, ite_self, mul_zero]
  have bdd : ∀ (b : Fin p) (ν : ZMod n), BddBelow (Function.support fun d : ℤ => Vh b (-d) ν) := by
    intro b ν
    refine ⟨-(f : ℤ), fun d hd => ?_⟩
    by_contra h
    exact hd (Vtop b (-d) (by omega) ν)
  set Vs : ZMod n → Fin p → LaurentSeries L := fun ν b =>
    ofSuppBddBelow (fun d => Vh b (-d) ν) (bdd b ν) with hVs
  have Vco : ∀ ν b d, (Vs ν b).coeff d = Vh b (-d) ν := fun _ _ _ => rfl
  have sco : ∀ (g : ℤ → L) (d : ℤ), (∑ a ∈ I, single a (g a)).coeff d
      = if d ∈ I then g d else 0 := by
    intro g d
    rw [coeff_sum]
    simp only [coeff_single]
    convert sum_ite_eq I d g
  have mulco : ∀ (g : ℤ → L) (W : LaurentSeries L) (C : ℤ),
      ((∑ a ∈ I, single a (g a)) * W).coeff C = ∑ a ∈ I, g a * W.coeff (C - a) := by
    intro g W C
    rw [sum_mul, coeff_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [show C = (C - a) + a by ring, coeff_single_mul_add, show C - a + a - a = C - a by ring]
  have unit : ∀ c, ψ c ≠ 0 := fun c h => by
    have h1 : ψ c * ψ (-c) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have ordeq : ∀ x y : LaurentSeries L, (∀ d, x.coeff d = 0 ↔ y.coeff d = 0) →
      x.orderTop = y.orderTop := by
    intro x y h
    have e : x.support = y.support := Set.ext fun d => not_congr (h d)
    have e' : x = 0 ↔ y = 0 := by
      rw [← support_eq_empty_iff, ← support_eq_empty_iff, e]
    by_cases hx0 : x = 0
    · rw [hx0, e'.1 hx0]
    · rw [orderTop_of_ne_zero hx0, orderTop_of_ne_zero (mt e'.2 hx0)]
      simp only [e]
  have vecorder : ∀ X Y : Fin p → LaurentSeries L, (∀ c d, (X c).coeff d = 0 ↔ (Y c).coeff d = 0) →
      vecOrder X = vecOrder Y := fun X Y h =>
    inf_congr rfl fun c _ => ordeq _ _ (h c)
  -- conjugation
  have σdft : ∀ (g : ZMod n → L), (∀ x, σ (g x) = g x) → ∀ μ,
      σ (dft ψ g μ) = dft ψ g (-μ) := by
    intro g hg μ
    rw [dft, dft, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, hσ, hg, neg_mul]
  have σV : ∀ b t y, σ (V b t y) = V b t y := by
    intro b t y
    simp only [hV]
    split_ifs
    exacts [hPσ _ _, map_zero σ]
  have σL : ∀ c a x, σ (Lm c a x) = Lm c a x := by
    intro c a x
    have σr : ∀ x, σ (raw c a x) = raw c a x := fun x => hΛσ _ _
    simp only [hLm]
    split_ifs
    · rw [map_sub, map_sum, σr, sum_congr rfl fun y _ => σr y]
    · rw [map_sub, σr, map_zero]
    · exact map_zero σ
  have σzero : ∀ z : L, σ z = 0 ↔ z = 0 := fun z => map_eq_zero σ
  have L0 : Ls 0 = 0 := by
    funext c
    refine sum_eq_zero fun a _ => ?_
    have : Lh c a 0 = 0 := by
      have e : Lh c a 0 = ∑ x, Lm c a x := by
        refine sum_congr rfl fun x _ => ?_
        rw [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul]
      rw [e]
      simp only [hLm]
      split_ifs
      · rw [sum_sub_distrib, sum_ite_eq' univ, ite_eq_left (mem_univ _), sub_self]
      · exact sum_const_zero
    rw [this, map_zero]
  have Lneg : ∀ μ, vecOrder (Ls (-μ)) = vecOrder (Ls μ) := by
    intro μ
    refine vecorder _ _ fun c d => ?_
    simp only [hLs, sco]
    split_ifs
    swap
    · rfl
    rw [hLh]
    dsimp only
    rw [← σdft _ (σL c d), σzero]
  have Vneg : ∀ ν, vecOrder (Vs (-ν)) = vecOrder (Vs ν) := by
    intro ν
    refine vecorder _ _ fun b d => ?_
    rw [Vco, Vco, hVh]
    dsimp only
    rw [← σdft _ (σV b (-d)), σzero]
  have Tord : ∀ ν κ c, (Ts ν κ c).orderTop = (Ls κ c).orderTop := by
    intro ν κ c
    refine ordeq _ _ fun d => ?_
    simp only [hTs, hLs, sco]
    split_ifs
    swap
    · rfl
    rw [mul_eq_zero, or_iff_right (unit _)]
  -- the transformed identity
  have half : ∀ (c b : Fin p) (C : ℤ) (μ ν : ZMod n),
      ∑ a ∈ I, (Lh c a μ - ψ (ν * q c a) * Lh c a (μ - ν)) * Vh b (a - C) ν
        = ∑ x, ∑ y, ψ (-(μ * x)) * ψ (-(ν * y)) * F c b C x y := by
    intro c b C μ ν
    have inner : ∀ a x, ∑ y, ψ (-(ν * y)) * (V b (a - C) y - V b (a - C) (y + (q c a + x)))
        = (1 - ψ (ν * (q c a + x))) * Vh b (a - C) ν := by
      intro a x
      have sh := dft_shift (ψ := ψ) (V b (a - C)) (q c a + x) ν
      simp only [mul_sub, sum_sub_distrib]
      change Vh b (a - C) ν - dft ψ (fun y => V b (a - C) (y + (q c a + x))) ν = _
      rw [sh]
      change _ - _ * Vh b (a - C) ν = _
      ring
    have rhs : ∑ x, ∑ y, ψ (-(μ * x)) * ψ (-(ν * y)) * F c b C x y
        = ∑ a ∈ I, ∑ x, ψ (-(μ * x)) * Lm c a x *
          ∑ y, ψ (-(ν * y)) * (V b (a - C) y - V b (a - C) (y + (q c a + x))) := by
      simp only [hF, mul_sum]
      rw [sum_congr rfl fun x (_ : x ∈ univ) => sum_comm, sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    rw [rhs]
    refine sum_congr rfl fun a _ => ?_
    simp only [inner]
    have e : Lh c a μ - ψ (ν * q c a) * Lh c a (μ - ν)
        = ∑ x, ψ (-(μ * x)) * Lm c a x * (1 - ψ (ν * (q c a + x))) := by
      change dft ψ (Lm c a) μ - ψ (ν * q c a) * dft ψ (Lm c a) (μ - ν) = _
      rw [dft, dft, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      have : ψ (-((μ - ν) * x)) * ψ (ν * q c a) = ψ (-(μ * x)) * ψ (ν * (q c a + x)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      linear_combination -(Lm c a x) * this
    rw [e, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  have hid : ∀ μ ν c b, ∀ N ≤ (f : ℤ) - 1, ((Ls μ c - Ts ν (μ - ν) c) * Vs ν b +
      Vs μ c * (Ls ν b - Ts μ (ν - μ) b)).coeff N = 0 := by
    intro μ ν c b N hN
    have diff : ∀ (c : Fin p) (μ ν : ZMod n), Ls μ c - Ts ν (μ - ν) c
        = ∑ a ∈ I, single a (Lh c a μ - ψ (ν * q c a) * Lh c a (μ - ν)) := by
      intro c μ ν
      simp only [hLs, hTs]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun a _ => (single_sub a _ _).symm
    rw [mul_comm (Vs μ c), coeff_add, diff, diff, mulco, mulco]
    simp only [Vco, show ∀ a, -(N - a) = a - N by intro a; ring]
    rw [half c b N μ ν, half b c N ν μ]
    conv_lhs => arg 2; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun y _ => ?_
    linear_combination (ψ (-(μ * x)) * ψ (-(ν * y))) * pointwise c b N hN x y
  have tensor := private_tensor (B := (f : ℤ) - 1) Ls Vs Ts Tord L0 Lneg Vneg hid
  -- invert the first frequency at the given input
  obtain ⟨hpk, hk0, hkM⟩ := hgrid j j0 jf k hk
  set c : Fin p := ⟨(j % p).toNat, by
    have := Int.emod_lt_of_pos j pz
    have := Int.emod_nonneg j pz.ne'
    omega⟩ with hc
  set xj : ZMod n := ((j / p : ℤ) : ZMod n) with hxj
  have cval : (c : ℤ) = j % p := Int.toNat_of_nonneg (Int.emod_nonneg j pz.ne')
  have xval : (xj.val : ℤ) = j / p := by
    have h0 : 0 ≤ j / (p : ℤ) := Int.ediv_nonneg j0 pz.le
    have h1 : j / (p : ℤ) < n := Int.ediv_lt_of_lt_mul pz (by rw [mul_comm]; omega)
    rw [hxj, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]
  have ej : (c : ℤ) + p * (xj.val : ℤ) = j := by
    rw [cval, xval]
    exact Int.emod_add_mul_ediv j p
  have ca : (p : ℤ) ∣ (c : ℤ) + (k - j) := by
    have e : (c : ℤ) + (k - j) = k - p * (xj.val : ℤ) := by omega
    rw [e]
    exact dvd_sub hpk (dvd_mul_right _ _)
  set κ : ℤ := k / p with hκ
  have pκ : (p : ℤ) * κ = k := Int.mul_ediv_cancel' hpk
  have qxj : q c (k - j) + xj = (κ : ZMod n) := by
    rw [qx c (k - j) xj ca, ej, show j + (k - j) = k by ring]
  have vanish : ∀ (ν : ZMod n), ψ (ν * (κ : ZMod n)) ≠ 1 → ∀ (b : Fin p) (t : ℤ),
      k - j - f + 1 ≤ t → Vh b t ν = 0 := by
    intro ν hν b t ht
    set g : ℤ → L := fun a => Lm c a xj * (1 - ψ (ν * (q c a + xj))) with hg
    have inv : ∀ N ≤ (f : ℤ) - 1, ((∑ a ∈ I, single a (g a)) * Vs ν b).coeff N = 0 := by
      intro N hN
      have h1 : ∑ μ, ψ (μ * xj) * ((Ls μ c - Ts ν (μ - ν) c) * Vs ν b).coeff N = 0 :=
        sum_eq_zero fun μ _ => by rw [tensor μ ν c b N hN, mul_zero]
      have h2 : ∀ a, ∑ μ, ψ (μ * xj) * (Lh c a μ - ψ (ν * q c a) * Lh c a (μ - ν))
          = n * g a := by
        intro a
        have inv1 := dft_inversion hψ (Lm c a) xj
        have inv2 : ∑ μ, ψ (μ * xj) * Lh c a (μ - ν) = ψ (ν * xj) * (n * Lm c a xj) := by
          rw [← inv1, mul_sum]
          refine Fintype.sum_equiv (Equiv.subRight ν) _ _ fun μ => ?_
          change _ = ψ (ν * xj) * (Lh c a (μ - ν) * ψ ((μ - ν) * xj))
          have : ψ (μ * xj) = ψ (ν * xj) * ψ ((μ - ν) * xj) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          rw [this]; ring
        have e1 : ∑ μ, ψ (μ * xj) * Lh c a μ = n * Lm c a xj := by
          rw [← inv1]
          exact sum_congr rfl fun μ _ => mul_comm _ _
        have e2 : ∑ μ, ψ (μ * xj) * (ψ (ν * q c a) * Lh c a (μ - ν))
            = ψ (ν * q c a) * (ψ (ν * xj) * (n * Lm c a xj)) := by
          rw [← inv2, mul_sum]
          exact sum_congr rfl fun μ _ => by ring
        simp only [mul_sub, sum_sub_distrib]
        rw [e1, e2, hg]
        dsimp only
        rw [mul_add, AddChar.map_add_eq_mul]
        ring
      have h3 : ∑ μ, ψ (μ * xj) * ((Ls μ c - Ts ν (μ - ν) c) * Vs ν b).coeff N
          = n * ((∑ a ∈ I, single a (g a)) * Vs ν b).coeff N := by
        have diff : ∀ μ, Ls μ c - Ts ν (μ - ν) c
            = ∑ a ∈ I, single a (Lh c a μ - ψ (ν * q c a) * Lh c a (μ - ν)) := by
          intro μ
          simp only [hLs, hTs]
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun a _ => (single_sub a _ _).symm
        simp only [diff, mulco]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, ← h2 a, sum_mul]
        exact sum_congr rfl fun μ _ => by ring
      rw [h3] at h1
      exact (mul_eq_zero.1 h1).resolve_left nL
    have mem : k - j ∈ I := mem_Ico.2 ⟨by omega, by omega⟩
    have gne : (∑ a ∈ I, single a (g a)).coeff (k - j) ≠ 0 := by
      rw [sco, ite_eq_left mem, hg]
      dsimp only
      rw [qxj]
      refine mul_ne_zero ?_ (sub_ne_zero.2 (Ne.symm hν))
      have nx : xj ≠ -q c (k - j) := fun h => hν (by
        have : (κ : ZMod n) = 0 := by rw [← qxj, h, add_neg_cancel]
        rw [this, mul_zero, AddChar.map_zero_eq_one])
      simp only [hLm, ite_eq_left ca, ite_eq_right nx, sub_zero, hraw, ej]
      rwa [show j + (k - j) = k by ring]
    have := coeff_eq_zero_of_mul_vanishes inv (k := k - j) (d := -t) gne (by omega)
    rwa [Vco, neg_neg] at this
  have periodic : ∀ (b : Fin p) (t : ℤ), k - j - f + 1 ≤ t →
      Function.Periodic (V b t) (κ : ZMod n) := by
    intro b t ht
    rw [periodic_iff hψ]
    intro ν hν
    refine hψ _ (by_contra fun h => hν ?_)
    exact vanish ν h b t ht
  -- read the period on the given row
  set b : Fin p := ⟨((x + t) % p).toNat, by
    have := Int.emod_lt_of_pos (x + t) pz
    have := Int.emod_nonneg (x + t) pz.ne'
    omega⟩ with hb
  set y : ZMod n := (((x + t) / p : ℤ) : ZMod n) with hy
  have bval : (b : ℤ) = (x + t) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ pz.ne')
  have cond : (p : ℤ) ∣ (b : ℤ) - t - s := by
    have h1 : (p : ℤ) ∣ (b : ℤ) - (x + t) := by
      refine ⟨-((x + t) / p), ?_⟩
      have := Int.emod_add_mul_ediv (x + t) p
      rw [bval]
      linear_combination this
    have h2 : (p : ℤ) ∣ x - s := by
      refine ⟨x / p, ?_⟩
      have := Int.emod_add_mul_ediv x p
      rw [hs]
      linear_combination -this
    rw [show (b : ℤ) - t - s = (b - (x + t)) + (x - s) by ring]
    exact dvd_add h1 h2
  have pos : (f : ℤ) ∣ (b : ℤ) + p * (y.val : ℤ) - t - x := by
    have e : (n : ℤ) ∣ (y.val : ℤ) - (x + t) / p := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hy, sub_self]
    obtain ⟨m, hm⟩ := e
    refine ⟨m, ?_⟩
    have := Int.emod_add_mul_ediv (x + t) p
    rw [hfz, bval]
    linear_combination this + (p : ℤ) * hm
  have h1 := periodic b t ht y
  rw [vshift b t y κ, pκ] at h1
  simp only [hV, ite_eq_left cond] at h1
  rw [percong t (x + k) ((b : ℤ) + p * (y.val : ℤ) - t + k) ?_, h1, percong t _ x pos]
  have := dvd_neg.2 pos
  rwa [show -((b : ℤ) + p * (y.val : ℤ) - t - x) = x + k - ((b : ℤ) + p * (y.val : ℤ) - t + k)
    by ring] at this

end Transform

/-- A field containing `HField` with a primitive character of `ZMod n` and an endomorphism which
inverts the character and fixes `HField`: the conjugation of the roots of unity over the rational
function field. -/
theorem exists_inversion_field (n : ℕ) [NeZero n] :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (ι : HField →+* L) (ψ : AddChar (ZMod n) L)
      (σ : L →+* L), (∀ c, ψ c = 1 → c = 0) ∧ (∀ x, σ (ι x) = ι x) ∧ ∀ c, σ (ψ c) = ψ (-c) := by
  classical
  have : NeZero ((n : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 (NeZero.ne n)⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  set F := CyclotomicField n ℚ with hF
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta n ℚ F) n :=
    IsCyclotomicExtension.zeta_spec n ℚ F
  set ζ := IsCyclotomicExtension.zeta n ℚ F with hζdef
  have irr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne n))
  set τ : F ≃ₐ[ℚ] F := IsCyclotomicExtension.fromZetaAut hζ.inv irr with hτ
  have τζ : τ ζ = ζ⁻¹ := IsCyclotomicExtension.fromZetaAut_spec hζ.inv irr
  let R := MvPolynomial ℕ+ F
  let L := FractionRing R
  have inj : ∀ g : F →+* F, Function.Injective (MvPolynomial.map (σ := ℕ+) g) := fun g =>
    MvPolynomial.map_injective g g.injective
  let σ : L →+* L := IsFractionRing.map (K := L) (L := L)
    (j := MvPolynomial.map (σ := ℕ+) (τ : F →+* F)) (inj _)
  let e : Lambda →+* R := MvPolynomial.map (algebraMap ℚ F)
  have einj : Function.Injective e := MvPolynomial.map_injective _ (algebraMap ℚ F).injective
  let ι : HField →+* L := IsFractionRing.map (K := HField) (L := L) (j := e) einj
  let c : F →+* L := (algebraMap R L).comp MvPolynomial.C
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hξ : IsPrimitiveRoot (c ζ) n := hζ.map_of_injective c.injective
  set ψ := AddChar.zmodChar n hξ.pow_eq_one with hψdef
  have σalg : ∀ r : R, σ (algebraMap R L r)
      = algebraMap R L (MvPolynomial.map (τ : F →+* F) r) := fun r =>
    IsLocalization.map_eq _ r
  have σc : ∀ z : F, σ (c z) = c (τ z) := fun z => by
    change σ (algebraMap R L (MvPolynomial.C z)) = _
    rw [σalg, MvPolynomial.map_C]
    rfl
  refine ⟨L, inferInstance, inferInstance, ι, ψ, σ, fun a ha => ?_, fun x => ?_, fun a => ?_⟩
  · rw [hψdef, AddChar.zmodChar_apply, hξ.pow_eq_one_iff_dvd] at ha
    exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt ha (ZMod.val_lt a))
  · have h : σ.comp ι = ι := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors Lambda) (RingHom.ext fun r => ?_)
      have ea : ι (algebraMap Lambda HField r) = algebraMap R L (e r) := IsLocalization.map_eq _ r
      change σ (ι (algebraMap Lambda HField r)) = ι (algebraMap Lambda HField r)
      rw [ea, σalg]
      congr 1
      change MvPolynomial.map (τ : F →+* F) (MvPolynomial.map (algebraMap ℚ F) r) = _
      rw [MvPolynomial.map_map]
      have : (τ : F →+* F).comp (algebraMap ℚ F) = algebraMap ℚ F :=
        RingHom.ext fun z => τ.commutes z
      rw [this]
    exact RingHom.congr_fun h x
  · have h1 : ψ a * ψ (-a) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have h2 : σ (ψ a) * ψ a = 1 := by
      have : ψ a = c ζ ^ a.val := by rw [hψdef, AddChar.zmodChar_apply]
      rw [this, map_pow, σc, τζ, ← mul_pow, ← map_mul,
        inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne n)), map_one, one_pow]
    have h3 : ψ a ≠ 0 := left_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ h3 (by rw [h2, mul_comm, h1])

/-- **The private periods**, for arrays over `HField`: every nonzero `Λ k j` with `0 ≤ j < f` is a
period of every private list, through every shift `t ≥ k - j - f + 1`. -/
theorem private_periods {n : ℕ} [NeZero n] {p f M : ℕ} (p0 : 0 < p) (hf : f = p * n)
    (Λ P : ℤ → ℤ → HField)
    (hgrid : ∀ j : ℤ, 0 ≤ j → j < f → ∀ k : ℤ, Λ k j ≠ 0 → (p : ℤ) ∣ k ∧ 0 ≤ k ∧ k < M)
    (hper : ∀ t x, P t (x + f) = P t x) (htop : ∀ t x, (f : ℤ) ≤ t → P t x = 0)
    (hcomm : ∀ j l C : ℤ, 0 ≤ j → j < f → 0 ≤ l → l < f → C ≤ f - 1 → ¬(p : ℤ) ∣ j + l + C →
      (∑ k ∈ range M, Λ k j * (P (k - j - C) (l - (k - j - C))
          - P (k - j - C) (l - (k - j - C) + k)))
        + ∑ k ∈ range M, Λ k l * (P (k - l - C) (j - (k - l - C))
          - P (k - l - C) (j - (k - l - C) + k)) = 0)
    {j k : ℤ} (j0 : 0 ≤ j) (jf : j < f) (hk : Λ k j ≠ 0) {t x : ℤ} (hx : ¬(p : ℤ) ∣ x)
    (ht : k - j - f + 1 ≤ t) : P t (x + k) = P t x := by
  obtain ⟨L, _, _, ι, ψ, σ, hψ, hι, hσ⟩ := exists_inversion_field n
  have ι0 : ∀ z, ι z = 0 ↔ z = 0 := fun z => map_eq_zero ι
  refine ι.injective (private_periods_of_inversion (ψ := ψ) (M := M) hψ σ hσ p0 hf
    (fun k j => ι (Λ k j)) (fun t x => ι (P t x)) (fun _ _ => hι _) (fun _ _ => hι _)
    (fun j j0 jf k h => hgrid j j0 jf k (mt (ι0 _).2 h)) (fun t x => congrArg ι (hper t x))
    (fun t x h => by rw [htop t x h, map_zero]) (fun j l C a b c d e g => ?_)
    j0 jf (mt (ι0 _).1 hk) hx ht)
  have := congrArg ι (hcomm j l C a b c d e g)
  simpa only [map_add, map_sum, map_mul, map_sub, map_zero] using this

/-- **The joint period.**  Let `d` be the gcd of `f` and the responding rows `0 < k < f`.  Then
`p ∣ d` and every private list has period `d` through every shift `t ≥ 1 - d`. -/
theorem private_joint_period {n : ℕ} [NeZero n] {p f M : ℕ} (p0 : 0 < p) (hf : f = p * n)
    (Λ P : ℤ → ℤ → HField)
    (hgrid : ∀ j : ℤ, 0 ≤ j → j < f → ∀ k : ℤ, Λ k j ≠ 0 → (p : ℤ) ∣ k ∧ 0 ≤ k ∧ k < M)
    (hper : ∀ t x, P t (x + f) = P t x) (htop : ∀ t x, (f : ℤ) ≤ t → P t x = 0)
    (hcomm : ∀ j l C : ℤ, 0 ≤ j → j < f → 0 ≤ l → l < f → C ≤ f - 1 → ¬(p : ℤ) ∣ j + l + C →
      (∑ k ∈ range M, Λ k j * (P (k - j - C) (l - (k - j - C))
          - P (k - j - C) (l - (k - j - C) + k)))
        + ∑ k ∈ range M, Λ k l * (P (k - l - C) (j - (k - l - C))
          - P (k - l - C) (j - (k - l - C) + k)) = 0)
    (S : Finset ℕ) (hS : ∀ k ∈ S, k < f ∧ ∃ j : ℤ, 0 ≤ j ∧ j < f ∧ Λ k j ≠ 0) :
    let d := (insert f S).gcd id
    p ∣ d ∧ d ∣ f ∧
      ∀ t x : ℤ, ¬(p : ℤ) ∣ x → 1 - (d : ℤ) ≤ t → P t (x + d) = P t x := by
  classical
  intro d
  have df : d ∣ f := gcd_dvd (f := id) (mem_insert_self f S)
  have pf : p ∣ f := hf ▸ dvd_mul_right _ _
  have pS : ∀ k ∈ S, p ∣ k := by
    intro k hk
    obtain ⟨-, j, j0, jf, h⟩ := hS k hk
    exact_mod_cast (hgrid j j0 jf k h).1
  have pd : p ∣ d := by
    refine Finset.dvd_gcd fun k hk => ?_
    rcases mem_insert.1 hk with rfl | hk
    exacts [pf, pS k hk]
  refine ⟨pd, df, fun t x hx ht => ?_⟩
  -- the periods of the lists form a group
  let H : AddSubgroup ℤ :=
    { carrier := {h | (p : ℤ) ∣ h ∧ ∀ t x : ℤ, ¬(p : ℤ) ∣ x → 1 - (d : ℤ) ≤ t →
        P t (x + h) = P t x}
      zero_mem' := ⟨dvd_zero _, fun t x _ _ => by rw [add_zero]⟩
      add_mem' := fun {a b} ha hb => ⟨dvd_add ha.1 hb.1, fun t x hx ht => by
        rw [← add_assoc, hb.2 t _ (fun c => hx ((dvd_add_left ha.1).1 c)) ht, ha.2 t x hx ht]⟩
      neg_mem' := fun {a} ha => ⟨dvd_neg.2 ha.1, fun t x hx ht => by
        have := ha.2 t (x + -a) (fun c => hx ((dvd_add_left (dvd_neg.2 ha.1)).1 c)) ht
        rwa [neg_add_cancel_right, eq_comm] at this⟩ }
  have hfH : (f : ℤ) ∈ H := ⟨by exact_mod_cast pf, fun t x _ _ => hper t x⟩
  have hSH : ∀ k ∈ S, (k : ℤ) ∈ H := by
    intro k hk
    obtain ⟨kf, j, j0, jf, h⟩ := hS k hk
    refine ⟨by exact_mod_cast pS k hk, fun t x hx ht => ?_⟩
    refine private_periods p0 hf Λ P hgrid hper htop hcomm j0 jf h hx ?_
    have h1 : d ∣ k := gcd_dvd (f := id) (mem_insert_of_mem hk)
    have h2 : d ≤ f - k := by
      refine Nat.le_of_dvd (by omega) (Nat.dvd_sub df h1)
    omega
  have gcdmem : ∀ T : Finset ℕ, (∀ k ∈ T, (k : ℤ) ∈ H) → ((T.gcd id : ℕ) : ℤ) ∈ H := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro h
      have h1 := h a (mem_insert_self _ _)
      have h2 := ih fun k hk => h k (mem_insert_of_mem hk)
      rw [gcd_insert, id]
      change ((Nat.gcd a (T.gcd id) : ℕ) : ℤ) ∈ H
      rw [Nat.gcd_eq_gcd_ab, mul_comm, mul_comm ((T.gcd id : ℕ) : ℤ), ← smul_eq_mul,
        ← smul_eq_mul]
      exact add_mem (zsmul_mem h1 _) (zsmul_mem h2 _)
  have := gcdmem (insert f S) fun k hk => by
    rcases mem_insert.1 hk with rfl | hk
    exacts [hfH, hSH k hk]
  exact this.2 t x hx ht

/-- **`p ∣ f`.**  A nonzero entry on a grid row whose translate by `(f, f)` is the same entry
forces `p ∣ f`. -/
theorem dvd_of_translate {K : Type*} [Zero K] {p f : ℤ} (Λ : ℤ → ℤ → K)
    (hgrid : ∀ k j, Λ k j ≠ 0 → p ∣ k) {a j : ℤ} (h : Λ a j ≠ 0)
    (htr : Λ (a + f) (j + f) = Λ a j) : p ∣ f :=
  (dvd_add_right (hgrid a j h)).1 (hgrid (a + f) (j + f) (htr ▸ h))

/-- The hypotheses of `private_periods` are satisfiable with a responding row: `p = 2`, `f = 4`,
`Λ 2 0 = 1`, and the zero projection. -/
theorem private_periods_witness :
    ∃ (Λ P : ℤ → ℤ → HField),
      (∀ j : ℤ, 0 ≤ j → j < (4 : ℕ) → ∀ k : ℤ, Λ k j ≠ 0 → ((2 : ℕ) : ℤ) ∣ k ∧ 0 ≤ k ∧
        k < (3 : ℕ)) ∧
      (∀ t x, P t (x + (4 : ℕ)) = P t x) ∧ (∀ t x, ((4 : ℕ) : ℤ) ≤ t → P t x = 0) ∧
      (∀ j l C : ℤ,
        (∑ k ∈ Finset.range 3, Λ k j * (P (k - j - C) (l - (k - j - C))
            - P (k - j - C) (l - (k - j - C) + k)))
          + ∑ k ∈ Finset.range 3, Λ k l * (P (k - l - C) (j - (k - l - C))
            - P (k - l - C) (j - (k - l - C) + k)) = 0) ∧
      Λ 2 0 ≠ 0 := by
  refine ⟨fun k _ => if k = 2 then 1 else 0, fun _ _ => 0, fun j _ _ k h => ?_,
    fun _ _ => rfl, fun _ _ _ => rfl, fun j l C => by simp, by simp⟩
  have : k = 2 := by
    by_contra c
    exact h (ite_eq_right c)
  subst this
  exact ⟨by norm_num, by norm_num, by norm_num⟩

end SkewExistenceAyb.Grids
