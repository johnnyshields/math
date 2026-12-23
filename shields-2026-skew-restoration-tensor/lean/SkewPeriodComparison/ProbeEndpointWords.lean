-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeEndpointWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeEndpointWords.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeEndpointWords.lean (dependency closure of the cell admission)
import SkewPeriodComparison.RibbonWindow
import SkewPeriodComparison.ModularSaturation
import SkewRibbonCoarsenings.RibbonExpansion
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The two minimal endpoint words

For `thm:ordinary-probes`, a congruence between the two actual minimal responses protects
certain quadratic coefficients. Equal component functions fix the reflected cut sums (and the
single midpoint bit); together these facts identify both endpoint words with the reference.

The relative-response pivot comparison is formulated in polynomial coordinates after eliminating
the common pivot.
-/

namespace SkewPeriodComparison

open Finset MvPolynomial
open SkewRibbonCoarsenings (ribbon gaps hgen posParts ribbon_eq_signed signedCoarsening
  coeff_signed mult_two card_eq_of_ribbon_eq posParts_cons_pos)

/-- The actual ribbon Schur function over the rationals, with the sign of its top removed. -/
noncomputable def probeMonicRibbon (n : ℕ) (S : Finset ℕ) : MvPolynomial ℕ+ ℚ :=
  (-1) ^ #S * MvPolynomial.map (Int.castRingHom ℚ) (ribbon n S)

private lemma consecPairs_eq_predecessors {n : ℕ} {T : Finset ℕ} (hn : 0 < n)
    (hT : T ⊆ Ioo 0 n) :
    consecPairs (insert 0 (insert n T)) = (insert n T).image
      (fun y => ((T.filter (· < y)).sup id, y)) := by
  have hypos : ∀ y ∈ insert n T, 0 < y := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hn
    · exact (mem_Ioo.mp (hT hy)).1
  ext ⟨x, y⟩
  simp only [consecPairs, mem_filter, mem_product, mem_insert, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy, hgap⟩
    refine ⟨y, hy.resolve_left (by omega), le_antisymm ?_ ?_, rfl⟩
    · apply Finset.sup_le
      rintro z hz
      obtain ⟨hzt, hzy⟩ := mem_filter.mp hz
      exact le_of_not_gt (fun hxz => hgap z (Or.inr (Or.inr hzt)) ⟨hxz, hzy⟩)
    · rcases hx with rfl | rfl | hxt
      · exact Nat.zero_le _
      · have h := hy.resolve_left (by omega)
        rcases h with rfl | hyt
        · omega
        · have := (mem_Ioo.mp (hT hyt)).2
          omega
      · exact Finset.le_sup (f := id) (mem_filter.mpr ⟨hxt, hxy⟩)
  · rintro ⟨z, hz, hzx, rfl⟩
    subst x
    have hlt : (T.filter (· < z)).sup id < z :=
      (Finset.sup_lt_iff (hypos z (mem_insert.mpr hz))).2 fun _ hw => (mem_filter.mp hw).2
    have hmem : (T.filter (· < z)).sup id = 0 ∨ (T.filter (· < z)).sup id ∈ T := by
      rcases (T.filter (· < z)).eq_empty_or_nonempty with he | he
      · exact Or.inl (by simp [he])
      · obtain ⟨v, hv, hs⟩ := Finset.exists_mem_eq_sup _ he id
        rw [hs]
        exact Or.inr (mem_filter.mp hv).1
    refine ⟨⟨hmem.imp id Or.inr, Or.inr hz⟩, hlt, ?_⟩
    rintro v (rfl | rfl | hv) ⟨hxv, hvz⟩
    · omega
    · rcases hz with rfl | hz
      · omega
      · have := (mem_Ioo.mp (hT hz)).2
        omega
    · exact (not_lt_of_ge (Finset.le_sup (f := id) (mem_filter.mpr ⟨hv, hvz⟩))) hxv

private lemma hh_sub_eq_X {x y : ℕ} (h : x < y) :
    hh (R := ℚ) ((y : ℤ) - x) = X (y - x) := by
  have h' : (0 : ℤ) < (y : ℤ) - x := by omega
  rw [hh, ite_eq_right (not_lt.mpr h'.le), ite_eq_right h'.ne']
  congr 1
  omega

/-- The consecutive-pair expansion of `RibbonWindow` is the normalized ribbon determinant,
after embedding the positive indices into the natural indices. -/
theorem ribbonPoly_eq_rename_probeMonicRibbon {n : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (hS : S ⊆ Ioo 0 n) :
    ribbonPoly (R := ℚ) n S = rename (fun j : ℕ+ => (j : ℕ)) (probeMonicRibbon n S) := by
  classical
  let e : SkewRibbonCoarsenings.Lam →+* MvPolynomial ℕ ℚ :=
    (rename (fun j : ℕ+ => (j : ℕ))).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ))
  have he (j : ℕ) (hj : 0 < j) : e (hgen j) = X j := by
    rw [hgen, dite_eq_left hj]
    change rename (fun i : ℕ+ => (i : ℕ)) (MvPolynomial.map (Int.castRingHom ℚ)
      (X (j.toPNat hj))) = X j
    rw [map_X, rename_X]
    rfl
  have hchain (T : Finset ℕ) (hT : T ⊆ Ioo 0 n) :
      chainProd (R := ℚ) (insert 0 (insert n T)) = e ((gaps n T).map hgen).prod := by
    rw [chainProd, consecPairs_eq_predecessors hn hT, Finset.prod_image]
    · rw [gaps, Multiset.map_map]
      change _ = e (∏ j ∈ insert n T, hgen (j - (T.filter (· < j)).sup id))
      rw [map_prod]
      refine prod_congr rfl fun y hy => ?_
      have hy0 : 0 < y := by
        rcases mem_insert.mp hy with rfl | hy
        · exact hn
        · exact (mem_Ioo.mp (hT hy)).1
      have hp : (T.filter (· < y)).sup id < y :=
        (Finset.sup_lt_iff hy0).2 fun _ hz => (mem_filter.mp hz).2
      rw [hh_sub_eq_X hp, he _ (by omega)]
    · intro x _ y _ h
      exact congrArg Prod.snd h
  calc
    ribbonPoly (R := ℚ) n S = e ((-1) ^ #S * ribbon n S) := by
      rw [ribbonPoly, ribbon_eq_signed hS, signedCoarsening, map_mul, map_pow, map_neg, map_one,
        map_sum, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      rw [hchain T ((mem_powerset.mp hT).trans hS), map_mul, map_pow, map_neg, map_one,
        ← mul_assoc, ← pow_add, show #S + (#S + #T) = 2 * #S + #T by omega, pow_add, pow_mul]
      norm_num
    _ = _ := by simp [e, probeMonicRibbon]

private def cutBit (S : Finset ℕ) (x : ℕ) : ℚ := if x ∈ S then 1 else 0

private noncomputable def quadraticIndex (x y : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single x 1 + Finsupp.single y 1

/-- The protected coefficients use ordinary degree two, including when both indices are equal. -/
private lemma coeff_ribbonPoly_quadratic {n x y : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ioo 0 n) (hx : 0 < x) (hy : 0 < y) (hxy : x + y = n) :
    (ribbonPoly (R := ℚ) n S).coeff (quadraticIndex x y) =
      -(cutBit S x + if x = y then 0 else cutBit S y) := by
  classical
  let D : ℕ+ →₀ ℕ := Multiset.toFinsupp (posParts ({x, y} : Multiset ℕ))
  have hD : D = Finsupp.single (Nat.toPNat x hx) 1 + Finsupp.single (Nat.toPNat y hy) 1 := by
    change Multiset.toFinsupp (posParts (x ::ₘ y ::ₘ 0)) = _
    rw [posParts_cons_pos hx, posParts_cons_pos hy]
    change Multiset.toFinsupp (x.toPNat hx ::ₘ {y.toPNat hy}) = _
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]
  have hmap : Finsupp.mapDomain (fun j : ℕ+ => (j : ℕ)) D = quadraticIndex x y := by
    simp only [hD, quadraticIndex, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rfl
  have hn : 0 < n := by omega
  have hsign : ((-1 : MvPolynomial ℕ+ ℚ) ^ #S) = C ((-1 : ℚ) ^ #S) := by simp
  rw [← hmap, ribbonPoly_eq_rename_probeMonicRibbon hn hS,
    coeff_rename_mapDomain _ PNat.coe_injective, probeMonicRibbon, hsign, coeff_C_mul,
    coeff_map, ribbon_eq_signed hS]
  change _ * ((signedCoarsening n S).coeff (Multiset.toFinsupp (posParts {x, y})) : ℚ) = _
  have hpos : ∀ k ∈ ({x, y} : Multiset ℕ), 0 < k := by
    intro k hk
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  rw [coeff_signed hn hS _ hpos, mult_two hS hx hy hxy]
  have hcard : ({x, y} : Multiset ℕ).card = 2 := by simp
  rw [hcard]
  push_cast
  rw [← mul_assoc, ← pow_add, show #S + (#S + 2 + 1) = 2 * #S + 3 by omega, pow_add, pow_mul]
  norm_num
  by_cases h : x = y <;> by_cases hs : x ∈ S <;> by_cases ht : y ∈ S <;>
    simp_all [cutBit]

private lemma ribbonPoly_weighted {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    IsWeightedHomogeneous (id : ℕ → ℕ) (ribbonPoly (R := ℚ) n S) n := by
  unfold ribbonPoly
  refine IsWeightedHomogeneous.sum _ _ _ fun T hT => ?_
  have hcuts := (mem_powerset.mp hT).trans hS
  let B := insert 0 (insert n T)
  have hB : ∀ x ∈ B, 0 ≤ x ∧ x ≤ n := by
    intro x hx
    simp only [B, mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, Nat.zero_le _⟩
    · exact ⟨Nat.zero_le _, le_rfl⟩
    · exact ⟨Nat.zero_le _, (mem_Ioo.mp (hcuts hx)).2.le⟩
  have hweight : ∑ p ∈ consecPairs B, (p.2 - p.1) = n := by
    have h := sum_consecPairs (1 : ℤ) 0 (K := B) (a := 0) (b := n) (by simp [B])
      (by simp [B]) hB
    simp only [one_mul, add_zero, Nat.sub_zero, zero_mul] at h
    exact_mod_cast h
  have hchain : IsWeightedHomogeneous (id : ℕ → ℕ) (chainProd (R := ℚ) B) n := by
    unfold chainProd
    rw [← hweight]
    refine IsWeightedHomogeneous.prod _ _ _ fun p hp => ?_
    have hp' : p.1 < p.2 := ((mem_filter.mp hp).2).1
    rw [hh_sub_eq_X hp']
    exact isWeightedHomogeneous_X ℚ _ _
  have hs : ((-1 : MvPolynomial ℕ ℚ) ^ #T) = C ((-1 : ℚ) ^ #T) := by simp
  rw [hs]
  exact hchain.C_mul _

private lemma index_le_weight {d : ℕ →₀ ℕ} {k : ℕ} (hk : d k ≠ 0) :
    k ≤ Finsupp.weight (id : ℕ → ℕ) d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc
    k ≤ d k * k := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk)
    _ ≤ _ := Finset.single_le_sum
      (f := fun i => d i • (id i : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hk)

/-- Even an unrestricted polynomial multiple of a weight-`m` component has no `h_x h_y`
coefficient when `x < m < y`: neither possible monomial in the factor left after removing `y`
has weight `m`. -/
private lemma coeff_mul_component_zero {G H : MvPolynomial ℕ ℚ} {m x y : ℕ}
    (hG : IsWeightedHomogeneous (id : ℕ → ℕ) G m) (hx : x < m) (hy : m < y) :
    (G * H).coeff (quadraticIndex x y) = 0 := by
  classical
  rw [coeff_mul]
  refine sum_eq_zero fun ⟨d, e⟩ hp => ?_
  have hde := mem_antidiagonal.mp hp
  suffices hd : G.coeff d = 0 by simp [hd]
  by_contra hd
  have hw := hG hd
  have hdy : d y = 0 := by
    by_contra h
    have := index_le_weight h
    omega
  have hdle (k : ℕ) : d k ≤ Finsupp.single x 1 k := by
    have hk := congrArg (fun z : ℕ →₀ ℕ => z k) hde
    change d k + e k = Finsupp.single x 1 k + Finsupp.single y 1 k at hk
    by_cases h : k = y
    · simp [h, hdy]
    · simp only [Finsupp.single_eq_of_ne h, add_zero] at hk
      omega
  have hdform : d = 0 ∨ d = Finsupp.single x 1 := by
    have hdx := hdle x
    simp only [Finsupp.single_eq_same] at hdx
    rcases (show d x = 0 ∨ d x = 1 by omega) with h | h
    · left
      ext k
      by_cases hk : k = x
      · simp [hk, h]
      · simpa [Finsupp.single_eq_of_ne hk] using hdle k
    · right
      ext k
      by_cases hk : k = x
      · simp [hk, h]
      · simpa [Finsupp.single_eq_of_ne hk] using hdle k
  rcases hdform with rfl | rfl
  · simp at hw
    omega
  · simp [Finsupp.weight_single] at hw
    omega

private lemma bit_eq_of_mem_iff {A C : Finset ℕ} {x y : ℕ} (h : x ∈ A ↔ y ∈ C) :
    cutBit A x = cutBit C y := by simp [cutBit, h]

private lemma mem_iff_of_bit_eq {A C : Finset ℕ} {x y : ℕ} (h : cutBit A x = cutBit C y) :
    x ∈ A ↔ y ∈ C := by
  by_cases ha : x ∈ A <;> by_cases hc : y ∈ C <;> simp_all [cutBit]

private lemma shifted_bit {a m x : ℕ} {A S : Finset ℕ} (hx : 0 < x) (hxm : x < m)
    (hA : A ∩ Ioo a (a + m) = S.image (a + ·)) :
    cutBit A (a + x) = cutBit S x := by
  apply bit_eq_of_mem_iff
  have hx' : a + x ∈ Ioo a (a + m) := mem_Ioo.mpr ⟨by omega, by omega⟩
  have hi : a + x ∈ A ∩ Ioo a (a + m) ↔ a + x ∈ A := by simp [mem_inter, hx']
  rw [hA, mem_image] at hi
  exact hi.symm.trans ⟨fun ⟨z, hz, he⟩ => (Nat.add_left_cancel he) ▸ hz, fun h => ⟨x, h, rfl⟩⟩

private lemma first_bit {m x : ℕ} {A S : Finset ℕ} (hx : 0 < x) (hxm : x < m)
    (hA : A ∩ Ioo 0 m = S) : cutBit A x = cutBit S x := by
  apply bit_eq_of_mem_iff
  have hi : x ∈ A ∩ Ioo 0 m ↔ x ∈ A := by simp [mem_inter, mem_Ioo, hx, hxm]
  rw [hA] at hi
  exact hi.symm

/-- `thm:ordinary-probes`: in the two-minimal-end case the endpoint component cut sets are
literally the reference cut set, once the two minimal ribbon responses are congruent modulo the
common component polynomial. `VL` is the last word of `A`, and `VR` the first word of `C`. -/
theorem two_minimal_endpoint_words {a m : ℕ} (hma : m < a)
    {A C R VL VR : Finset ℕ} (hA : A ⊆ Ioo 0 (a + m)) (hC : C ⊆ Ioo 0 (a + m))
    (hR : R ⊆ Ioo 0 m) (hVL : VL ⊆ Ioo 0 m) (hVR : VR ⊆ Ioo 0 m)
    (hAL : A ∩ Ioo 0 m = R) (hAR : A ∩ Ioo a (a + m) = VL.image (a + ·))
    (hCL : C ∩ Ioo 0 m = VR) (hCR : C ∩ Ioo a (a + m) = R.image (a + ·))
    (hgL : ribbonPoly (R := ℚ) m VL = ribbonPoly m R)
    (hgR : ribbonPoly (R := ℚ) m VR = ribbonPoly m R)
    (hrel : ribbonPoly (R := ℚ) m R ∣ ribbonPoly (a + m) A - ribbonPoly (a + m) C) :
    VL = R ∧ VR = R := by
  have hbits (x : ℕ) (hx : 0 < x) (hxm : x < m) :
      cutBit VL x = cutBit R x ∧ cutBit VR x = cutBit R x := by
    let y := m - x
    have hy : 0 < y := by dsimp [y]; omega
    have hym : y < m := by dsimp [y]; omega
    have hxy : x + y = m := by dsimp [y]; omega
    have hL := congrArg (fun F : MvPolynomial ℕ ℚ => F.coeff (quadraticIndex x y)) hgL
    have hR' := congrArg (fun F : MvPolynomial ℕ ℚ => F.coeff (quadraticIndex x y)) hgR
    rw [coeff_ribbonPoly_quadratic hVL hx hy hxy, coeff_ribbonPoly_quadratic hR hx hy hxy] at hL
    rw [coeff_ribbonPoly_quadratic hVR hx hy hxy, coeff_ribbonPoly_quadratic hR hx hy hxy] at hR'
    by_cases hmid : x = y
    · simpa [hmid] using And.intro hL hR'
    · simp only [ite_eq_right hmid] at hL hR'
      obtain ⟨H, hH⟩ := hrel
      have hq := congrArg (fun F : MvPolynomial ℕ ℚ => F.coeff (quadraticIndex x (a + y))) hH
      have hxy' : x + (a + y) = a + m := by omega
      rw [coeff_sub, coeff_ribbonPoly_quadratic hA hx (by omega) hxy',
        coeff_ribbonPoly_quadratic hC hx (by omega) hxy',
        coeff_mul_component_zero (ribbonPoly_weighted hR) hxm (by omega)] at hq
      simp only [ite_eq_right (show x ≠ a + y by omega)] at hq
      rw [first_bit hx hxm hAL, shifted_bit hy hym hAR, first_bit hx hxm hCL,
        shifted_bit hy hym hCR] at hq
      have hsum : cutBit VL x + cutBit VR x = 2 * cutBit R x := by linarith
      have hbounds (S : Finset ℕ) : 0 ≤ cutBit S x ∧ cutBit S x ≤ 1 := by
        by_cases h : x ∈ S <;> simp [cutBit, h]
      obtain ⟨hLlo, hLhi⟩ := hbounds VL
      obtain ⟨hRlo, hRhi⟩ := hbounds VR
      by_cases hr : x ∈ R
      · have hr' : cutBit R x = 1 := by simp [cutBit, hr]
        rw [hr'] at hsum ⊢
        exact ⟨by linarith, by linarith⟩
      · have hr' : cutBit R x = 0 := by simp [cutBit, hr]
        rw [hr'] at hsum ⊢
        exact ⟨by linarith, by linarith⟩
  constructor
  · ext x
    by_cases hx : x ∈ Ioo 0 m
    · exact mem_iff_of_bit_eq (hbits x (mem_Ioo.mp hx).1 (mem_Ioo.mp hx).2).1
    · exact iff_of_false (fun h => hx (hVL h)) (fun h => hx (hR h))
  · ext x
    by_cases hx : x ∈ Ioo 0 m
    · exact mem_iff_of_bit_eq (hbits x (mem_Ioo.mp hx).1 (mem_Ioo.mp hx).2).2
    · exact iff_of_false (fun h => hx (hVR h)) (fun h => hx (hR h))

/-- The actual-function form of `two_minimal_endpoint_words`, before the positive-index
polynomials are renamed into the indexing of the two-window sum. -/
theorem two_minimal_endpoint_words_of_ribbon {a m : ℕ} (hm : 0 < m) (hma : m < a)
    {A C R VL VR : Finset ℕ} (hA : A ⊆ Ioo 0 (a + m)) (hC : C ⊆ Ioo 0 (a + m))
    (hR : R ⊆ Ioo 0 m) (hVL : VL ⊆ Ioo 0 m) (hVR : VR ⊆ Ioo 0 m)
    (hAL : A ∩ Ioo 0 m = R) (hAR : A ∩ Ioo a (a + m) = VL.image (a + ·))
    (hCL : C ∩ Ioo 0 m = VR) (hCR : C ∩ Ioo a (a + m) = R.image (a + ·))
    (hgL : ribbon m VL = ribbon m R) (hgR : ribbon m VR = ribbon m R)
    (hrel : probeMonicRibbon m R ∣ probeMonicRibbon (a + m) A - probeMonicRibbon (a + m) C) :
    VL = R ∧ VR = R := by
  have heq {S : Finset ℕ} (hS : S ⊆ Ioo 0 m) (hg : ribbon m S = ribbon m R) :
      ribbonPoly (R := ℚ) m S = ribbonPoly m R := by
    rw [ribbonPoly_eq_rename_probeMonicRibbon hm hS, ribbonPoly_eq_rename_probeMonicRibbon hm hR]
    simp only [probeMonicRibbon, card_eq_of_ribbon_eq hm hS hR hg, hg]
  apply two_minimal_endpoint_words hma hA hC hR hVL hVR hAL hAR hCL hCR (heq hVL hgL) (heq hVR hgR)
  rw [ribbonPoly_eq_rename_probeMonicRibbon hm hR,
    ribbonPoly_eq_rename_probeMonicRibbon (by omega) hA,
    ribbonPoly_eq_rename_probeMonicRibbon (by omega) hC, ← map_sub]
  exact map_dvd _ hrel

section Pivot

open SkewRibbonPeriod (pv pv_coe)

open SkewGluing (degWeight)

/-- The weight-`b+1` difference of two monic source sections has no generator above `b-1`
after reduction modulo `h₁`. In particular, there is no surviving variable at `b = 2`. -/
theorem probe_source_remainder_range {K : Type*} [Field K] {b : ℕ}
    {top : ℕ+} (htop : (top : ℕ) = b + 1) {S : MvPolynomial ℕ+ K}
    (hw : IsWeightedHomogeneous degWeight S (b + 1))
    (hcoef : S.coeff (Finsupp.single top 1) = 0) (h1 : degreeOf 1 S = 0) :
    S.coeff 0 = 0 ∧ ∀ j ∈ S.vars, 2 ≤ (j : ℕ) ∧ (j : ℕ) < b := by
  refine ⟨hw.coeff_eq_zero 0 (by simp), ?_⟩
  intro j hj
  have hj2 : 2 ≤ (j : ℕ) := by
    have hj1 : j ≠ 1 := by
      rintro rfl
      exact (mem_vars_iff_degreeOf_ne_zero.mp hj) h1
    have hj1' : (j : ℕ) ≠ 1 := fun h => hj1 (PNat.eq h)
    have := j.pos
    omega
  refine ⟨hj2, ?_⟩
  obtain ⟨D, hD, hjD⟩ := (mem_vars_iff_mem_support j).mp hj
  have hweight := hw (mem_support_iff.mp hD)
  have hjD' := Finsupp.mem_support_iff.mp hjD
  have hjpow : (j : ℕ) ≤ D j * (j : ℕ) :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hjD')
  have hDj := le_weight_degWeight D j
  have hjtop : j ≠ top := by
    intro he
    subst j
    have hwt : IsWeightedHomogeneous degWeight S (top : ℕ) := by simpa [htop] using hw
    have ht := degreeOf_top_eq_zero hwt hcoef
    exact (mem_vars_iff_degreeOf_ne_zero.mp hj) ht
  have hjtop' : (j : ℕ) ≠ (top : ℕ) := fun h => hjtop (PNat.eq h)
  by_contra hnot
  have hjb : (j : ℕ) = b := by omega
  have hD1 : D 1 = 0 := by
    have h := monomial_le_degreeOf 1 hD
    omega
  have hsum : Finsupp.weight degWeight D =
      D j * (j : ℕ) + Finsupp.weight degWeight (D.erase j) := by
    conv_lhs => rw [← Finsupp.single_add_erase j D]
    rw [map_add, Finsupp.weight_single, degWeight, smul_eq_mul]
  have hrest : Finsupp.weight degWeight (D.erase j) ≤ 1 := by omega
  have hz : D.erase j = 0 := by
    ext k
    change D.erase j k = 0
    by_cases hk : k = 1
    · subst k
      simp [Finsupp.erase_apply, hD1]
    · by_contra he
      have hk' : (k : ℕ) ≠ 1 := fun h => hk (PNat.eq h)
      have hkpos := k.pos
      have hkw : (k : ℕ) ≤ (D.erase j) k * (k : ℕ) :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
      have := le_weight_degWeight (D.erase j) k
      omega
  have hjone : D j = 1 := by
    by_contra hne
    have hge : 2 ≤ D j := by omega
    have hmul := Nat.mul_le_mul_right (j : ℕ) hge
    omega
  rw [hz, map_zero, hjone, one_mul, add_zero] at hsum
  omega

/-- The relative-response comparison in `thm:ordinary-probes`, after the common original
pivot is eliminated. The maps here are the triangular substitutions on the surviving generators;
the unused positions of the eliminated pivots can be filled with their corresponding `X`'s.
The source representative has no constant part and its generators have indices in `[2,b]`.
No homogeneity of the reduced candidate representative is needed. -/
theorem probe_residues_eq_zero_of_pivot_mismatch {K : Type*} [Field K]
    {p q m : ℕ+} {w u b : ℕ} {a d : ℤ} (hcop : IsCoprime a (b : ℤ)) (hd : 0 < d)
    (hp : (p : ℤ) = a * d) (hq : (q : ℤ) = (b : ℤ) * d) (hL : pv p w 1 = pv q u m)
    {yω yη : ℕ+ → MvPolynomial ℕ+ K}
    (hdω : ∀ j, degreeOf (pv p w j) (yω j) = 1)
    (hoω : ∀ j k, pv p w j < k → degreeOf k (yω j) = 0)
    (hdη : ∀ j, degreeOf (pv q u j) (yη j) = 1)
    (hoη : ∀ j k, pv q u j < k → degreeOf k (yη j) = 0)
    {A B S T : MvPolynomial ℕ+ K}
    (hA : A ∈ supported K {k : ℕ+ | (k : ℕ) < (p : ℕ) + w + 1})
    (hB : B ∈ supported K {k : ℕ+ | (k : ℕ) < (p : ℕ) + w + 1})
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hS0 : S.coeff 0 = 0)
    (hS : ∀ j ∈ S.vars, 2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ b)
    (h : A * aeval yη T = B * aeval yω S) : S = 0 ∧ T = 0 := by
  have hs : S = 0 := by
    by_contra hs
    have hvar : S.vars.Nonempty := by
      by_contra he
      have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp he)
      exact hs (by simpa only [hS0, map_zero] using hc)
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image S.vars id hvar
    have hjpos := Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hj)
    have hjab : ∀ i, j < i → degreeOf i S = 0 := by
      intro i hi
      by_contra hne
      exact (not_le.mpr hi) (hjmax _ (mem_vars_iff_degreeOf_ne_zero.mpr hne))
    have hj1 : (1 : ℕ+) < j := by
      change (1 : ℕ) < (j : ℕ)
      have := (hS j hj).1
      omega
    have hjL : (p : ℕ) + w + 1 ≤ (pv p w j : ℕ) := by
      have hi : (pv p w 1 : ℕ) < (pv p w j : ℕ) := pv_lt_pv hj1
      simpa [pv_coe, Nat.add_assoc] using Nat.succ_le_of_lt hi
    have himg : aeval yω S ≠ 0 := by
      intro he
      exact hs (aeval_injective_K hdω hoω (by simpa using he))
    by_cases htv : T.vars.Nonempty
    · obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image T.vars id htv
      have hkpos := Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hk)
      have hkab : ∀ i, k < i → degreeOf i T = 0 := by
        intro i hi
        by_contra hne
        exact (not_le.mpr hi) (hkmax _ (mem_vars_iff_degreeOf_ne_zero.mpr hne))
      have ht : T ≠ 0 := by
        intro he
        simp [he] at hkpos
      have hmatch := pivot_top_match hdω hoω hdη hoη hA hB hA0 hB0 hs ht
        hjpos hjab hkpos hkab hjL hjL h
      have hL' : a * d + (w : ℤ) = (m : ℤ) * (b * d) + u := by
        have he : (p : ℤ) + w = (m : ℤ) * (q : ℤ) + u := by
          exact_mod_cast (show (p : ℕ) + w = (m : ℕ) * (q : ℕ) + u by
            simpa using congrArg PNat.val hL)
        simpa [hp, hq] using he
      have hmatch' : (j : ℤ) * (a * d) + w = (k : ℤ) * (b * d) + u := by
        have he : (j : ℤ) * (p : ℤ) + w = (k : ℤ) * (q : ℤ) + u := by
          exact_mod_cast (show (j : ℕ) * (p : ℕ) + w = (k : ℕ) * (q : ℕ) + u by
            simpa using congrArg PNat.val hmatch)
        simpa [hp, hq] using he
      exact pivot_mismatch hcop hd hL' (by exact_mod_cast (hS j hj).1)
        (by exact_mod_cast (hS j hj).2) hmatch'
    · have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp htv)
      have h0 : degreeOf (pv p w j) (A * aeval yη T) = 0 := by
        apply degreeOf_low_mul_zero hA hjL
        rw [hc, aeval_C, MvPolynomial.algebraMap_eq, degreeOf_C]
      rw [h, degreeOf_low_mul hB hB0 himg hjL, degreeOf_aeval_topK hdω hoω hs hjpos hjab] at h0
      omega
  have ht : T = 0 := by
    rw [hs, map_zero, mul_zero] at h
    have ht0 := (mul_eq_zero.mp h).resolve_left hA0
    exact aeval_injective_K hdη hoη (by simpa using ht0)
  exact ⟨hs, ht⟩

private lemma probe_aeval_mem_supported {K : Type*} [Field K]
    {y : ℕ+ → MvPolynomial ℕ+ K} {s t : Set ℕ+} {P : MvPolynomial ℕ+ K}
    (hy : ∀ i ∈ s, y i ∈ supported K t) (hP : P ∈ supported K s) :
    aeval y P ∈ supported K t := by
  have hle : supported K s ≤ (supported K t).comap (aeval y) := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    change aeval y (X i) ∈ supported K t
    rw [aeval_X]
    exact hy i hi
  exact hle hP

private lemma probe_aeval_congr_supported {K : Type*} [Field K]
    {y y' : ℕ+ → MvPolynomial ℕ+ K} {s : Set ℕ+} {P : MvPolynomial ℕ+ K}
    (hy : ∀ i ∈ s, y i = y' i) (hP : P ∈ supported K s) :
    aeval y P = aeval y' P := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hP
  obtain ⟨P', rfl⟩ := hP
  have he : y ∘ ((↑) : s → ℕ+) = y' ∘ ((↑) : s → ℕ+) := by
    funext i
    exact hy i i.property
  simp only [aeval_rename, he]

private noncomputable def eliminateProbePivot {K : Type*} [Field K] (L : ℕ+)
    (V : MvPolynomial ℕ+ K) : MvPolynomial ℕ+ K →ₐ[K] MvPolynomial ℕ+ K :=
  aeval fun i => if i = L then V else X i

private lemma eliminateProbePivot_fix {K : Type*} [Field K] {L : ℕ+} {V P : MvPolynomial ℕ+ K}
    (hP : P ∈ supported K {i | i < L}) : eliminateProbePivot L V P = P :=
  aeval_eq_self_of_mem_supportedK (fun i (hi : i < L) => ite_eq_right hi.ne) hP

private lemma eliminateProbePivot_supported {K : Type*} [Field K] {L k : ℕ+}
    {V P : MvPolynomial ℕ+ K} (hV : V ∈ supported K {i | i < L})
    (hP : P ∈ supported K {i | i < k}) :
    eliminateProbePivot L V P ∈ supported K {i | i < k} := by
  unfold eliminateProbePivot
  apply probe_aeval_mem_supported _ hP
  intro i hi
  change i < k at hi
  by_cases he : i = L
  · subst i
    rw [ite_eq_left rfl]
    exact supported_mono (fun _ h => lt_trans h hi) hV
  · exact (by simpa only [ite_eq_right he, X_mem_supported, Set.mem_setOf_eq] using hi)

/-- The affine elimination leaves each other pivot triangular. The new value at the unused
position is `X L`, so the completed family is injective on all polynomials. -/
private lemma probe_triangle_after_elimination {K : Type*} [Field K]
    {p : ℕ+} {w : ℕ} (j₀ : ℕ+) {c r : ℕ+ → MvPolynomial ℕ+ K}
    (hc0 : ∀ j, c j ≠ 0) (hc : ∀ j, c j ∈ supported K {i : ℕ+ | (i : ℕ) < p})
    (hr : ∀ j, r j ∈ supported K {i | i < pv p w j})
    {V : MvPolynomial ℕ+ K} (hV : V ∈ supported K {i | i < pv p w j₀}) :
    ∃ y : ℕ+ → MvPolynomial ℕ+ K,
      (∀ j, degreeOf (pv p w j) (y j) = 1) ∧
      (∀ j i, pv p w j < i → degreeOf i (y j) = 0) ∧
      ∀ P ∈ supported K {i | i ≠ j₀},
        eliminateProbePivot (pv p w j₀) V (aeval (fun j => c j * X (pv p w j) + r j) P) =
          aeval y P := by
  let c' (j : ℕ+) := if j = j₀ then (1 : MvPolynomial ℕ+ K) else c j
  let r' (j : ℕ+) := if j = j₀ then 0 else eliminateProbePivot (pv p w j₀) V (r j)
  obtain ⟨hdiag, hoff⟩ := tri_diag_off (p := p) (w := w) (c := c') (d := r')
    (fun j => by
      by_cases hj : j = j₀ <;> simp [c', hj, hc0 j])
    (fun j => by
      by_cases hj : j = j₀
      · simp [c', hj]
      · simpa [c', hj] using hc j)
    (fun j => by
      by_cases hj : j = j₀
      · simp [r', hj]
      · simpa [r', hj] using eliminateProbePivot_supported hV (hr j))
  refine ⟨_, hdiag, hoff, fun P hP => ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval]
  apply probe_aeval_congr_supported _ hP
  intro j (hj : j ≠ j₀)
  have hcp : c j ∈ supported K {i | i < pv p w j₀} := by
    apply supported_mono _ (hc j)
    intro i (hi : (i : ℕ) < p)
    change (i : ℕ) < (pv p w j₀ : ℕ)
    have := SkewRibbonPeriod.le_pv p w j₀
    omega
  have hne : pv p w j ≠ pv p w j₀ := fun h => hj (SkewRibbonPeriod.pv_injective p w h)
  have hX : eliminateProbePivot (pv p w j₀) V (X (pv p w j)) = X (pv p w j) := by
    rw [eliminateProbePivot, aeval_X, ite_eq_right hne]
  simp only [map_add, map_mul, eliminateProbePivot_fix hcp, hX, c', r', hj, ite_false]

/-- Relative congruence for the minimal responses over the low coefficient field. The source
representative has already been reduced modulo `h₁`; `T` is the fine remainder, which omits `h_m`,
of the original difference `Y`. The common original polynomial `F` is affine at the common
pivot with a nonzero scalar leading coefficient in this field. -/
theorem probe_relative_dvd_of_affine_pivot {K : Type*} [Field K]
    {p q m : ℕ+} {w u b : ℕ} {a d : ℤ} (hcop : IsCoprime a (b : ℤ)) (hd : 0 < d)
    (hp : (p : ℤ) = a * d) (hq : (q : ℤ) = (b : ℤ) * d) (hL : pv p w 1 = pv q u m)
    {cω rω cη rη : ℕ+ → MvPolynomial ℕ+ K}
    (hcω0 : ∀ j, cω j ≠ 0) (hcω : ∀ j, cω j ∈ supported K {i : ℕ+ | (i : ℕ) < p})
    (hrω : ∀ j, rω j ∈ supported K {i | i < pv p w j})
    (hcη0 : ∀ j, cη j ≠ 0) (hcη : ∀ j, cη j ∈ supported K {i : ℕ+ | (i : ℕ) < q})
    (hrη : ∀ j, rη j ∈ supported K {i | i < pv q u j})
    {A B S T G Y F r : MvPolynomial ℕ+ K} {z : K} (hz : z ≠ 0)
    (hr : r ∈ supported K {i | i < pv p w 1}) (hF : F = C z * X (pv p w 1) + r)
    (hA : A ∈ supported K {i | i < pv p w 1}) (hB : B ∈ supported K {i | i < pv p w 1})
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hS0 : S.coeff 0 = 0)
    (hS : ∀ j ∈ S.vars, 2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ b) (hT : degreeOf m T = 0)
    (hrem : G ∣ Y - T)
    (hfG : F ∣ aeval (fun j => cη j * X (pv q u j) + rη j) G)
    (h : F ∣ A * aeval (fun j => cη j * X (pv q u j) + rη j) Y -
      B * aeval (fun j => cω j * X (pv p w j) + rω j) S) :
    S = 0 ∧ T = 0 ∧ G ∣ Y := by
  let V : MvPolynomial ℕ+ K := C (-z⁻¹) * r
  let φ := eliminateProbePivot (pv p w 1) V
  have hV : V ∈ supported K {i | i < pv p w 1} := by
    apply Subalgebra.mul_mem _ _ hr
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  have hφX : φ (X (pv p w 1)) = V := by simp [φ, eliminateProbePivot]
  have hφC : φ (C z) = C z := by simp [φ, eliminateProbePivot, MvPolynomial.algebraMap_eq]
  have hφr : φ r = r := eliminateProbePivot_fix hr
  have hφF : φ F = 0 := by
    rw [hF, map_add, map_mul, hφC, hφX, hφr]
    rw [show V = C (-z⁻¹) * r from rfl, ← mul_assoc, ← C_mul]
    simp [hz]
  have hkill {P : MvPolynomial ℕ+ K} (hP : F ∣ P) : φ P = 0 := by
    obtain ⟨U, rfl⟩ := hP
    simp [hφF]
  obtain ⟨yω, hωd, hωo, hω⟩ := probe_triangle_after_elimination 1 hcω0 hcω hrω hV
  have hV' : V ∈ supported K {i | i < pv q u m} := hL ▸ hV
  obtain ⟨yη, hηd, hηo, hη⟩ := probe_triangle_after_elimination m hcη0 hcη hrη hV'
  have hS' : S ∈ supported K {i | i ≠ (1 : ℕ+)} := by
    rw [mem_supported]
    intro i hi he
    change i = 1 at he
    subst i
    have := (hS 1 (Finset.mem_coe.mp hi)).1
    norm_num at this
  have hT' : T ∈ supported K {i | i ≠ m} := by
    rw [mem_supported]
    intro i hi he
    change i = m at he
    subst i
    exact (mem_vars_iff_degreeOf_ne_zero.mp (Finset.mem_coe.mp hi)) hT
  have hYT : φ (aeval (fun j => cη j * X (pv q u j) + rη j) Y) =
      φ (aeval (fun j => cη j * X (pv q u j) + rη j) T) := by
    obtain ⟨H, hH⟩ := hrem
    have he := congrArg (fun P => φ (aeval (fun j => cη j * X (pv q u j) + rη j) P)) hH
    simpa only [map_sub, sub_eq_zero, map_mul, hkill hfG, zero_mul] using he
  have hηT' : φ (aeval (fun j => cη j * X (pv q u j) + rη j) T) = aeval yη T := by
    change eliminateProbePivot (pv p w 1) V
      (aeval (fun j => cη j * X (pv q u j) + rη j) T) = aeval yη T
    rw [hL]
    exact hη T hT'
  have hωS : φ (aeval (fun j => cω j * X (pv p w j) + rω j) S) = aeval yω S := hω S hS'
  have he : A * aeval yη T = B * aeval yω S := by
    have hφA : φ A = A := eliminateProbePivot_fix hA
    have hφB : φ B = B := eliminateProbePivot_fix hB
    simpa only [map_sub, map_mul, sub_eq_zero, hφA, hφB, hYT, hηT', hωS] using hkill h
  have hlow : {i : ℕ+ | i < pv p w 1} ⊆ {i : ℕ+ | (i : ℕ) < (p : ℕ) + w + 1} := by
    intro i (hi : i < pv p w 1)
    have hi' : (i : ℕ) < (pv p w 1 : ℕ) := hi
    simp only [pv_coe, PNat.val_ofNat, one_mul] at hi'
    exact Nat.lt_succ_of_lt hi'
  obtain ⟨hs, ht⟩ := probe_residues_eq_zero_of_pivot_mismatch hcop hd hp hq hL hωd hωo hηd hηo
    (supported_mono hlow hA) (supported_mono hlow hB) hA0 hB0 hS0 hS he
  exact ⟨hs, ht, by simpa [ht] using hrem⟩

end Pivot

end SkewPeriodComparison
