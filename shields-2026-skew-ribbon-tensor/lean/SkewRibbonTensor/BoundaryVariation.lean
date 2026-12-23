/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.DualNumber
import SkewRibbonTensor.PinnedEntry

/-!
# First-order boundary variation at the grid

A single off-grid derivative is represented by the square-zero coefficient of a dual-number
evaluation. Its support is confined to the marked residue, so convolution with the specialized
boundary series reduces to convolution on the grid.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings Finset MvPolynomial

private def dualPair (a b : GridRing) : DualNumber GridRing := (a, b)

@[simp] private theorem dualPair_fst (a b : GridRing) : (dualPair a b).fst = a := rfl
@[simp] private theorem dualPair_snd (a b : GridRing) : (dualPair a b).snd = b := rfl

private noncomputable def evalDual1 (d m : ℕ) (x : ℕ+) : Lam →+* DualNumber GridRing :=
  MvPolynomial.eval₂Hom (Int.castRingHom (DualNumber GridRing))
    (fun k : ℕ+ => dualPair
      (if d ∣ (k : ℕ) ∧ (k : ℕ) / d < m then MvPolynomial.X ((k : ℕ) / d) else 0)
      (if k = x then -1 else 0))

private theorem evalDual1_eq (d m : ℕ) (x : ℕ+) (p : Lam) :
    evalDual1 d m x p = dualPair (evalGrid d m p) (-evalGrid d m (MvPolynomial.pderiv x p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [evalDual1, eval₂Hom_C]
    apply TrivSqZeroExt.ext
    · simp [evalGrid]
    · simp
  | add p q hp hq =>
    rw [map_add, hp, hq]
    apply TrivSqZeroExt.ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, dualPair_snd, map_add]
      abel
  | mul_X p k hp =>
    have hkx : MvPolynomial.pderiv x (X k : Lam) = if k = x then 1 else 0 := by
      by_cases h : k = x
      · subst k
        simp
      · rw [ite_eq_right h]
        exact pderiv_X_of_ne h
    rw [map_mul, hp, evalDual1, eval₂Hom_X']
    apply TrivSqZeroExt.ext
    · simp [evalGrid]
    · rw [DualNumber.snd_mul, dualPair_snd, pderiv_mul, hkx]
      by_cases h : k = x <;> simp [h, evalGrid] <;> split_ifs <;> simp

private noncomputable def hDual1 (d m i j : ℕ) (l : ℕ) : DualNumber GridRing :=
  dualPair
    (if l = 0 then 1 else if d ∣ l ∧ l / d < m then MvPolynomial.X (l / d) else 0)
    (if l = i + d * j then -1 else 0)

private theorem uSeries_map_hom1 {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C)
    (h : ℕ → B) (S : Finset ℕ) (k : ℕ) : φ (uSeries h S k) = uSeries (φ ∘ h) S k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [uSeries_zero]
    · by_cases hkS : k ∈ S
      · rw [uSeries_of_mem h hk0 hkS, uSeries_of_mem (φ ∘ h) hk0 hkS, map_neg, map_sum]; congr 1
        exact Finset.sum_congr rfl fun l hl => by
          rw [map_mul, Function.comp_apply, ih (k - l) (by have := Finset.mem_Ioc.mp hl; omega)]
      · rw [uSeries_of_notMem h hk0 hkS, uSeries_of_notMem (φ ∘ h) hk0 hkS, map_zero]

private theorem uSeries_congr_pos1 {B : Type*} [CommRing B] {h₁ h₂ : ℕ → B}
    (hh : ∀ l, 0 < l → h₁ l = h₂ l) (S : Finset ℕ) (k : ℕ) : uSeries h₁ S k = uSeries h₂ S k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [uSeries_zero]
    · by_cases hkS : k ∈ S
      · rw [uSeries_of_mem h₁ hk0 hkS, uSeries_of_mem h₂ hk0 hkS]; congr 1
        exact Finset.sum_congr rfl fun l hl => by
          have := Finset.mem_Ioc.mp hl; rw [hh l this.1, ih (k - l) (by omega)]
      · rw [uSeries_of_notMem h₁ hk0 hkS, uSeries_of_notMem h₂ hk0 hkS]

private theorem evalDual1_uSeries {d m i j : ℕ} (hi0 : 0 < i) (S : Finset ℕ) (k : ℕ) :
    evalDual1 d m (Nat.toPNat (i + d * j) (by omega)) (uSeries hgen S k) =
      uSeries (hDual1 d m i j) S k := by
  let x := Nat.toPNat (i + d * j) (by omega)
  change evalDual1 d m x (uSeries hgen S k) = _
  rw [uSeries_map_hom1]
  refine uSeries_congr_pos1 (fun l hl => ?_) S k
  let y := Nat.toPNat l hl
  have hgen_l : hgen l = (X y : Lam) := by
    rw [hgen, dite_eq_left hl]
    rfl
  change evalDual1 d m x (hgen l) = _
  rw [hgen_l, evalDual1, eval₂Hom_X', hDual1, ite_eq_right hl.ne']
  have heq : y = x ↔ l = i + d * j := by
    constructor
    · exact congrArg (fun q : ℕ+ => (q : ℕ))
    · intro h
      apply PNat.coe_injective
      exact h
  exact congrArg₂ dualPair rfl (if_congr heq rfl rfl)

private theorem uSeries_hDual1_mod {d m i j : ℕ} (hd : 0 < d) (hid : i < d)
    (S : Finset ℕ) :
    ∀ k, k < d * m → (¬ d ∣ k → (uSeries (hDual1 d m i j) S k).fst = 0) ∧
      (k % d ≠ i → (uSeries (hDual1 d m i j) S k).snd = 0) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk; constructor
    · intro hnd
      have hc0 : (uSeries (hDual1 d m i j) S k).fst =
          uSeries (fun l => (hDual1 d m i j l).fst) S k :=
        uSeries_map_hom1 (TrivSqZeroExt.fstHom GridRing GridRing GridRing).toRingHom _ _ _
      rw [hc0]; refine uSeries_grid_eq_zero hd rfl _ (fun l _ hndl => ?_) S hk hnd
      have hl0 : l ≠ 0 := fun h => hndl (h ▸ dvd_zero d)
      simp [hDual1, hl0, hndl]
    · intro hmod; rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [uSeries_zero, TrivSqZeroExt.snd_one]
      · by_cases hkS : k ∈ S
        · rw [uSeries_of_mem _ hk0 hkS, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_sum, neg_eq_zero]
          refine Finset.sum_eq_zero fun l hl => ?_
          have hlIoc := Finset.mem_Ioc.mp hl
          rw [DualNumber.snd_mul]
          have h1 : (hDual1 d m i j l).fst * (uSeries (hDual1 d m i j) S (k - l)).snd = 0 := by
            by_cases hdl : d ∣ l
            · rw [(ih (k - l) (by omega) (by omega)).2 (fun heq => hmod (by
                rw [(Nat.sub_add_cancel hlIoc.2).symm, Nat.add_mod,
                  Nat.mod_eq_zero_of_dvd hdl, add_zero, Nat.mod_mod, heq])), mul_zero]
            · simp [hDual1, hlIoc.1.ne', hdl]
          have h2 : (hDual1 d m i j l).snd * (uSeries (hDual1 d m i j) S (k - l)).fst = 0 := by
            by_cases hlj : l = i + d * j
            · subst hlj; rw [(ih (k - (i + d * j)) (by omega) (by omega)).1 (fun hdvd => hmod (by
                rw [(Nat.sub_add_cancel hlIoc.2).symm, Nat.add_mod,
                  Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.add_mul_mod_self_left,
                  Nat.mod_mod, Nat.mod_eq_of_lt hid])), mul_zero]
            · simp [hDual1, hlj]
          rw [h1, h2, add_zero]
        · rw [uSeries_of_notMem _ hk0 hkS, TrivSqZeroExt.snd_zero]

private theorem uSeries_hDual1_c0 {d m i j : ℕ} (hd : 0 < d) (S : Finset ℕ) (ℓ : Fin m) :
    (uSeries (hDual1 d m i j) S (d * ℓ.val)).fst = sampleU m (sampleCuts d m S) ℓ := by
  have hc0 : (uSeries (hDual1 d m i j) S (d * ℓ.val)).fst =
      uSeries (fun l => (hDual1 d m i j l).fst) S (d * ℓ.val) :=
    uSeries_map_hom1 (TrivSqZeroExt.fstHom GridRing GridRing GridRing).toRingHom _ _ _
  rw [hc0]; refine uSeries_grid_eq_sampleU hd rfl _ ?_ ?_ S ℓ.isLt
  · intro k hk0 hkm; have hdk0 : d * k ≠ 0 := (Nat.mul_pos hd hk0).ne'
    simp [hDual1, hdk0, dvd_mul_right, hkm, Nat.mul_div_cancel_left _ hd]
  · intro l _ hndl; have hl0 : l ≠ 0 := fun h => hndl (h ▸ dvd_zero d)
    simp [hDual1, hl0, hndl]

private theorem sum_mod_mul_add1 {d m r₁ r₂ r : ℕ} (hd : 0 < d) (hr₁ : r₁ < d)
    (hadd : r₁ + r₂ = r) (hr : r < d) (f g : ℕ → GridRing)
    (hf : ∀ k, k < d * m → k % d ≠ r₁ → f k = 0) (F G : Trunc m GridRing)
    (hF : ∀ a : Fin m, F a = f (r₁ + d * a.val))
    (hG : ∀ a : Fin m, G a = g (r₂ + d * a.val)) (ℓ : Fin m) :
    ∑ a ∈ Finset.range (r + d * ℓ.val + 1), f a * g (r + d * ℓ.val - a) = tMul F G ℓ := by
  let L := r + d * ℓ.val
  let A := (Finset.range (L + 1)).filter (· % d = r₁)
  let B := Finset.univ.filter (fun j : Fin m => j.val ≤ ℓ.val)
  have hL : L < d * m := by
    have := Nat.mul_le_mul_left d ℓ.isLt
    rw [Nat.mul_succ] at this
    dsimp [L]
    omega
  have hFsum : ∑ a ∈ Finset.range (L + 1), f a * g (L - a) =
      ∑ a ∈ A, f a * g (L - a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.mp ha
    by_cases hmod : a % d = r₁ <;> simp [hmod, hf a (by omega)]
  have hGsum : tMul F G ℓ =
      ∑ j ∈ B, F ⟨ℓ.val - j.val, (Nat.sub_le ..).trans_lt ℓ.isLt⟩ * G j := by
    rw [tMul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
  change ∑ a ∈ Finset.range (L + 1), f a * g (L - a) = tMul F G ℓ
  rw [hFsum, hGsum]
  symm
  refine Finset.sum_bij (fun j _ => r₁ + d * (ℓ.val - j.val)) ?_ ?_ ?_ ?_
  · intro j _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have := Nat.mul_le_mul_left d (Nat.sub_le ℓ.val j.val)
      dsimp [L]
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₁]
  · intro j hj j' hj' heq
    have hj₁ : j.val ≤ ℓ.val := (Finset.mem_filter.mp hj).2
    have hj₂ : j'.val ≤ ℓ.val := (Finset.mem_filter.mp hj').2
    have h := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heq)
    exact Fin.ext (by omega)
  · intro a ha
    obtain ⟨haL, hamod⟩ := Finset.mem_filter.mp ha
    have hal := Finset.mem_range.mp haL
    have hae : a = r₁ + d * (a / d) := by
      have h := Nat.div_add_mod a d
      omega
    have hquot : a / d ≤ ℓ.val := by
      by_contra h
      have hle := Nat.mul_le_mul_left d (show ℓ.val + 1 ≤ a / d by omega)
      rw [Nat.mul_succ] at hle
      dsimp [L] at hal
      omega
    let j : Fin m := ⟨ℓ.val - a / d, (Nat.sub_le ..).trans_lt ℓ.isLt⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le ..⟩, ?_⟩
    change r₁ + d * (ℓ.val - (ℓ.val - a / d)) = a
    rw [Nat.sub_sub_self hquot, ← hae]
  · intro j hj
    have hj₁ : j.val ≤ ℓ.val := (Finset.mem_filter.mp hj).2
    have hsum : d * (ℓ.val - j.val) + d * j.val = d * ℓ.val := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hj₁]
    have hrest : L - (r₁ + d * (ℓ.val - j.val)) = r₂ + d * j.val := by
      dsimp [L]
      omega
    rw [hF, hG, hrest]

/-- First-order prefix coefficients when the marked off-grid generator varies by `-ε`. -/
noncomputable def boundaryUVariation {d m : ℕ} (i j : ℕ) (S : Finset ℕ) : Trunc m GridRing :=
  fun ℓ => (uSeries (hDual1 d m i j) S (i + d * ℓ.val)).snd

/-- First-order coefficients of the complementary boundary series `H U`. -/
noncomputable def boundaryVVariation {d m : ℕ} (i j : ℕ) (S : Finset ℕ) : Trunc m GridRing :=
  fun ℓ => (vSeries (hDual1 d m i j) S (i + d * ℓ.val)).snd

/-- Differentiate `V = H U` in one off-grid generator. -/
theorem boundaryVVariation_eq {d m i j : ℕ} (hd : 0 < d) (hi0 : 0 < i) (hid : i < d)
    (S : Finset ℕ) :
    boundaryVVariation (d := d) i j S = tMul (sampleH m) (boundaryUVariation (d := d) i j S) -
      (fun ℓ : Fin m =>
        if h : j ≤ ℓ.val then sampleU m (sampleCuts d m S) ⟨ℓ.val - j, by omega⟩ else 0) := by
  funext ℓ
  simp only [boundaryVVariation, Pi.sub_apply, vSeries, TrivSqZeroExt.snd_sum]
  have hterm : ∀ l ∈ Finset.range (i + d * ℓ.val + 1),
      ((if l = 0 then (1 : DualNumber GridRing) else hDual1 d m i j l) *
          uSeries (hDual1 d m i j) S (i + d * ℓ.val - l)).snd =
        (if l = 0 then (1 : GridRing) else (hDual1 d m i j l).fst) *
            (uSeries (hDual1 d m i j) S (i + d * ℓ.val - l)).snd +
          (if l = 0 then (0 : GridRing) else (hDual1 d m i j l).snd) *
            (uSeries (hDual1 d m i j) S (i + d * ℓ.val - l)).fst := fun l _ => by
    by_cases hl0 : l = 0 <;> simp [hl0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [sum_mod_mul_add1 hd hd (zero_add i) hid
      (fun l => if l = 0 then 1 else (hDual1 d m i j l).fst)
      (fun l => (uSeries (hDual1 d m i j) S l).snd)
      (fun l _ hl => by
        have hnd : ¬ d ∣ l := fun hdvd => hl (Nat.mod_eq_zero_of_dvd hdvd)
        simp [show l ≠ 0 from fun h => hnd (h ▸ dvd_zero d), hDual1, hnd])
      (sampleH m) (boundaryUVariation (d := d) i j S)
      (fun a => by
        rw [zero_add]; by_cases ha0 : a.val = 0
        · simp [ha0, sampleH]
        · have hda0 : d * a.val ≠ 0 := (Nat.mul_pos hd (Nat.pos_of_ne_zero ha0)).ne'
          simp [sampleH, ha0, hDual1, hda0, dvd_mul_right, a.isLt, Nat.mul_div_cancel_left _ hd])
      (fun _ => rfl) ℓ,
    show ∑ l ∈ Finset.range (i + d * ℓ.val + 1),
        (if l = 0 then (0 : GridRing) else (hDual1 d m i j l).snd) *
          (uSeries (hDual1 d m i j) S (i + d * ℓ.val - l)).fst =
      -(if h : j ≤ ℓ.val then sampleU m (sampleCuts d m S) ⟨ℓ.val - j, by omega⟩ else 0) from by
      have hij0 : i + d * j ≠ 0 := by omega
      by_cases hjl : j ≤ ℓ.val
      · rw [Finset.sum_eq_single (i + d * j)]
        · have hsub : i + d * ℓ.val - (i + d * j) = d * (ℓ.val - j) := by
            rw [Nat.mul_sub_left_distrib]; omega
          simp only [hij0, ite_false, hDual1, dualPair_snd, ite_true, neg_one_mul, hsub,
            dite_eq_left hjl]
          rw [uSeries_hDual1_c0 hd S ⟨ℓ.val - j, by omega⟩]
        · intro l _ hl; by_cases hl0 : l = 0 <;> simp [hl0, hDual1, hl]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]
          have := Nat.mul_le_mul_left d hjl; omega
      · rw [Finset.sum_eq_zero, dite_eq_right hjl, neg_zero]
        intro l hl; have := Finset.mem_range.mp hl
        by_cases hl0 : l = 0
        · simp [hl0]
        · simp [hl0, hDual1, show l ≠ i + d * j from fun h =>
            hjl (Nat.le_of_mul_le_mul_left (by omega) hd)],
    sub_eq_add_neg]

/-- The derivative of a convolution at an off-grid residue, with the sign of the chosen tilt. -/
theorem neg_evalGrid_pderiv_uSeries_convolution {d m i : ℕ} (hd : 0 < d)
    (hi0 : 0 < i) (hid : i < d) (S T : Finset ℕ) (ℓ j : Fin m) :
    -evalGrid d m (pderiv (Nat.toPNat (i + d * j.val) (by omega))
      (∑ a ∈ Finset.range (i + d * ℓ.val + 1),
        uSeries hgen S a * uSeries hgen T (i + d * ℓ.val - a))) =
      (tMul (sampleU m (sampleCuts d m S)) (boundaryUVariation (d := d) i j.val T) +
        tMul (boundaryUVariation (d := d) i j.val S) (sampleU m (sampleCuts d m T))) ℓ := by
  let mark := Nat.toPNat (i + d * j.val) (by omega)
  change -evalGrid d m (pderiv mark _) = _
  have htilt (p : Lam) :
      (evalDual1 d m mark p).snd = -evalGrid d m (pderiv mark p) := by
    rw [evalDual1_eq, dualPair_snd]
  have heval (U : Finset ℕ) (k : ℕ) :
      evalDual1 d m mark (uSeries hgen U k) = uSeries (hDual1 d m i j.val) U k :=
    evalDual1_uSeries hi0 U k
  rw [← htilt, map_sum, TrivSqZeroExt.snd_sum,
    Finset.sum_congr rfl (fun a _ => by rw [map_mul, heval, heval, DualNumber.snd_mul]),
    Finset.sum_add_distrib]
  have hmS := fun k hk => uSeries_hDual1_mod (m := m) (j := j.val) hd hid S k hk
  rw [sum_mod_mul_add1 hd hd (zero_add i) hid
      (fun l => (uSeries (hDual1 d m i j.val) S l).fst)
      (fun l => (uSeries (hDual1 d m i j.val) T l).snd)
      (fun k hk hmod => (hmS k hk).1 (fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)))
      (sampleU m (sampleCuts d m S)) (boundaryUVariation (d := d) i j.val T)
      (fun a => by rw [zero_add]; exact (uSeries_hDual1_c0 hd S a).symm) (fun _ => rfl) ℓ,
    sum_mod_mul_add1 hd hid (add_zero i) hid
      (fun l => (uSeries (hDual1 d m i j.val) S l).snd)
      (fun l => (uSeries (hDual1 d m i j.val) T l).fst)
      (fun k hk hmod => (hmS k hk).2 hmod)
      (boundaryUVariation (d := d) i j.val S) (sampleU m (sampleCuts d m T))
      (fun _ => rfl) (fun a => by rw [zero_add]; exact (uSeries_hDual1_c0 hd T a).symm) ℓ]
  rfl

end SkewRibbonTensor
