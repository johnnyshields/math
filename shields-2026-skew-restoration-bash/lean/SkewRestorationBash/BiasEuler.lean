/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import CornerGluing.IntegralCofactor
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import SkewRestorationBash.BinaryStrides

/-!
# Cap parity from the first-row bias

The unit in `rs:cap-log-gradients` is a variable until differentiation is complete.
The ordinary obstruction uses reduction of cleared integral equations, not a map
from the full characteristic-zero rational field to characteristic two. Its physical
inputs are the paired first-row observation, its log-gradient formula on the source,
balanced source ranks, and an integral representation of the two mate rows with
common denominator nonzero after reduction.
-/

open scoped BigOperators
open MvPolynomial

namespace SkewRestorationBash

noncomputable section

/-- Set the homogeneous unit to one and keep every positive letter independent. -/
def biasFixUnit (w : ℕ) : MvPolynomial (Fin (w + 1)) ℤ →+* MvPolynomial ℕ+ ℤ :=
  eval₂Hom C fun i => if hi : 0 < (i : ℕ) then X ⟨i, hi⟩ else 1

/-- A square weak cap or head board in its actual closed marked coordinates. -/
structure BiasBoard (w n : ℕ) where
  rows : Fin n → Fin (w + 1)
  cols : Fin n → Fin (w + 1)
  rows_strict : StrictMono rows
  cols_strict : StrictMono cols
  feasible : ∀ i, cols i ≤ rows i

/-- The Jacobi–Trudi minor retaining the homogeneous unit as the very same variable
at every zero lag. -/
def BiasBoard.coherentDet {w n : ℕ} (B : BiasBoard w n) : MvPolynomial (Fin (w + 1)) ℤ :=
  (Matrix.of fun i j : Fin n =>
    if B.cols j ≤ B.rows i then
      X ⟨(B.rows i : ℕ) - (B.cols j : ℕ),
        (Nat.sub_le _ _).trans_lt (B.rows i).isLt⟩
    else 0).det

/-- Every actual square minor has ordinary homogeneous degree its rank. -/
theorem BiasBoard.coherentDet_homogeneous {w n : ℕ} (B : BiasBoard w n) :
    B.coherentDet.IsHomogeneous n := by
  classical
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (w + 1)) ℤ) := Matrix.of fun i j =>
    if B.cols j ≤ B.rows i then
      X ⟨(B.rows i : ℕ) - (B.cols j : ℕ),
        (Nat.sub_le _ _).trans_lt (B.rows i).isLt⟩
    else 0
  change A.det.IsHomogeneous n
  have ha (i j : Fin n) : (A i j).IsHomogeneous 1 := by
    dsimp only [A, Matrix.of_apply]
    split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero (Fin (w + 1)) ℤ 1
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hp := IsHomogeneous.prod Finset.univ (fun i => A (σ i) i) (fun _ => 1)
    (fun i _ => ha _ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hp
  · simpa [hs] using hp.neg

/-- The fixed-unit specialization is the integral weak minor of the same flags. -/
theorem BiasBoard.fixUnit_coherentDet {w n : ℕ} (B : BiasBoard w n) :
    biasFixUnit w B.coherentDet = CornerGluing.integralBetaDet
      (fun i => ((B.rows i : ℕ) : ℤ)) (fun i => ((B.cols i : ℕ) : ℤ)) := by
  rw [BiasBoard.coherentDet, RingHom.map_det, CornerGluing.integralBetaDet]
  congr 1
  apply Matrix.ext
  intro i j
  let r : ℕ := B.rows i
  let c : ℕ := B.cols j
  change biasFixUnit w (if B.cols j ≤ B.rows i then X ⟨r - c, _⟩ else 0) =
    CornerGluing.integralHH ((r : ℤ) - c)
  by_cases h : c ≤ r
  · rw [ite_eq_left (Fin.le_def.mpr h : B.cols j ≤ B.rows i)]
    simp only [biasFixUnit, eval₂Hom_X']
    have he : (r : ℤ) - c = ((r - c : ℕ) : ℤ) := by omega
    rw [he]
    by_cases hp : 0 < r - c
    · rw [dite_eq_left hp]
      exact (CornerGluing.integralHH_pnat ⟨r - c, hp⟩).symm
    · rw [dite_eq_right hp, show r - c = 0 by omega]
      simp [CornerGluing.integralHH, CornerGluing.hExp]
  · have h' : ¬ B.cols j ≤ B.rows i := fun he => h (Fin.le_def.mp he)
    rw [ite_eq_right h', map_zero]
    simp [CornerGluing.integralHH, show (r : ℤ) - c < 0 by omega]

/-- The fixed-unit determinant of a feasible actual board does not vanish modulo any
characteristic; the sorted diagonal coefficient is one. The argument also covers rank zero. -/
theorem BiasBoard.map_fixUnit_ne_zero {w n : ℕ} (B : BiasBoard w n)
    (R : Type*) [CommRing R] [Nontrivial R] :
    MvPolynomial.map (Int.castRingHom R) (biasFixUnit w B.coherentDet) ≠ 0 := by
  rw [B.fixUnit_coherentDet]
  have hr : CornerGluing.integralBetaDet
      (fun i => ((B.rows i.rev : ℕ) : ℤ)) (fun i => ((B.cols i.rev : ℕ) : ℤ)) =
      CornerGluing.integralBetaDet
        (fun i => ((B.rows i : ℕ) : ℤ)) (fun i => ((B.cols i : ℕ) : ℤ)) := by
    unfold CornerGluing.integralBetaDet
    exact Matrix.det_submatrix_equiv_self Fin.revPerm
      (Matrix.of fun i j : Fin n => CornerGluing.integralHH
        (((B.rows i : ℕ) : ℤ) - ((B.cols j : ℕ) : ℤ)))
  rw [← hr]
  -- Reversal puts the two strictly increasing flag lists in the decreasing convention.
  apply CornerGluing.map_integralBetaDet_ne_zero
  · intro i j hij
    change ((B.rows j.rev : ℕ) : ℤ) < ((B.rows i.rev : ℕ) : ℤ)
    exact_mod_cast (Fin.lt_def.mp (B.rows_strict (Fin.rev_lt_rev.mpr hij)))
  · intro i j hij
    change ((B.cols j.rev : ℕ) : ℤ) < ((B.cols i.rev : ℕ) : ℤ)
    exact_mod_cast (Fin.lt_def.mp (B.cols_strict (Fin.rev_lt_rev.mpr hij)))
  · intro i
    exact_mod_cast (Fin.le_def.mp (B.feasible i.rev))

/-- Specialized log gradient of a quotient of coherent polynomials. Both derivatives
are taken before applying the specialization. -/
def biasLogGradient {w : ℕ} {K : Type*} [Field K]
    (ev : MvPolynomial (Fin (w + 1)) ℤ →+* K)
    (P Q : MvPolynomial (Fin (w + 1)) ℤ) (i : Fin (w + 1)) : K :=
  ev (pderiv i P) / ev P - ev (pderiv i Q) / ev Q

/-- Evaluated Euler identity for the rational log gradient, with arbitrary nonnegative
weights. The cap application uses weight one also for the unit. -/
theorem bias_logGradient_euler {w : ℕ} {K : Type*} [Field K]
    (ev : MvPolynomial (Fin (w + 1)) ℤ →+* K) (wt : Fin (w + 1) → ℕ)
    {P Q : MvPolynomial (Fin (w + 1)) ℤ} {m n : ℕ}
    (hP : P.IsWeightedHomogeneous wt m) (hQ : Q.IsWeightedHomogeneous wt n)
    (p0 : ev P ≠ 0) (q0 : ev Q ≠ 0) :
    (∑ i, (wt i : K) * ev (X i) * biasLogGradient ev P Q i) = (m : K) - n := by
  have euler {S : MvPolynomial (Fin (w + 1)) ℤ} {d : ℕ}
      (hS : S.IsWeightedHomogeneous wt d) (hs : ev S ≠ 0) :
      (∑ i, (wt i : K) * ev (X i) * (ev (pderiv i S) / ev S)) = d := by
    have h : (∑ i, (wt i : K) * ev (X i) * ev (pderiv i S)) = (d : K) * ev S := by
      simpa only [map_sum, map_nsmul, map_mul, map_natCast, nsmul_eq_mul, mul_assoc] using
        congrArg ev hS.sum_weight_X_mul_pderiv
    rw [← mul_div_cancel_right₀ (d : K) hs, ← h, Finset.sum_div]
    simp only [mul_div_assoc]
  unfold biasLogGradient
  simp only [mul_sub, Finset.sum_sub_distrib, euler hP p0, euler hQ q0]

/-- Ordinary Euler: if the positive first-row coordinates vanish and the unit
coordinate is one, the degree difference cannot be even. -/
theorem bias_euler_parity {w : ℕ} {K : Type*} [Field K]
    (ev : MvPolynomial (Fin (w + 1)) ℤ →+* K) {P Q : MvPolynomial (Fin (w + 1)) ℤ} {m n : ℕ}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous n)
    (p0 : ev P ≠ 0) (q0 : ev Q ≠ 0)
    (hdegree : (m : K) = (n : K)) (hunit : ev (X 0) = 1)
    (hrow : ∀ i, biasLogGradient ev P Q i = if i = 0 then 1 else 0) : False := by
  have h := bias_logGradient_euler ev 1 hP hQ p0 q0
  rw [hdegree, sub_self] at h
  simp only [Pi.one_apply, Nat.cast_one, one_mul, hrow, mul_ite, mul_one, mul_zero] at h
  have hh : (∑ i : Fin (w + 1), if i = 0 then ev (X i) else 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [hunit]
    · intro i _ hi
      simp [hi]
    · simp
  exact one_ne_zero (hh.symm.trans h)

/-- Reduction of the intact paired first-row comparison. The two mate rows have a
genuine common integral denominator `D`. No reduction of an arbitrary rational
function in characteristic zero is used. -/
theorem bias_reduce_paired_row {S K L ι : Type*} [CommRing S] [Field K] [Field L] [CharP L 2]
    (f : S →+* K) (hf : Function.Injective f) (g : S →+* L)
    (A B C : ι → S) (D E : S)
    (hd : g D ≠ 0) (he : g E ≠ 0) (z : ι) [DecidableEq ι] (c : K)
    (hc : c = -1 ∨ c = 1)
    (hpair : ∀ i, f (A i) / f D + f (B i) / f D = f (C i) / f E)
    (hbias : ∀ i, f (A i) / f D - f (B i) / f D = if i = z then c else 0) :
    ∀ i, g (C i) / g E = if i = z then 1 else 0 := by
  have hd' : f D ≠ 0 := fun h => hd (by rw [hf (h.trans f.map_zero.symm), map_zero])
  have he' : f E ≠ 0 := fun h => he (by rw [hf (h.trans f.map_zero.symm), map_zero])
  obtain ⟨ε, hε, hε₂⟩ : ∃ ε : S, f ε = c ∧ g ε = 1 := by
    rcases hc with hc | hc
    · exact ⟨-1, by simp [hc], by simp [CharTwo.neg_eq]⟩
    · exact ⟨1, by simp [hc], g.map_one⟩
  intro i
  let s : S := if i = z then ε else 0
  have hs : f s = if i = z then c else 0 := by
    by_cases hi : i = z <;> simp [s, hi, hε]
  have hs₂ : g s = if i = z then 1 else 0 := by
    by_cases hi : i = z <;> simp [s, hi, hε₂]
  have hp : (A i + B i) * E = C i * D := by
    apply hf
    have hh := hpair i
    rw [← add_div] at hh
    simpa only [map_mul, map_add] using (div_eq_div_iff hd' he').mp hh
  have hb : A i - B i = s * D := by
    apply hf
    simp only [map_sub, map_mul, hs]
    have hh := hbias i
    rw [← sub_div] at hh
    exact (div_eq_iff hd').mp hh
  have hgp := congrArg g hp
  have hgb := congrArg g hb
  simp only [map_mul, map_add] at hgp
  simp only [sub_eq_add_neg, map_mul, map_add, map_neg, CharTwo.neg_eq] at hgb
  apply (div_eq_iff he).2
  rw [← hs₂]
  apply mul_right_cancel₀ hd
  rw [← hgp, hgb]
  ring

private theorem biasLogGradient_cleared {w : ℕ} {K : Type*} [Field K]
    (f : MvPolynomial ℕ+ ℤ →+* K) (P Q : MvPolynomial (Fin (w + 1)) ℤ)
    (p0 : f (biasFixUnit w P) ≠ 0) (q0 : f (biasFixUnit w Q) ≠ 0)
    (i : Fin (w + 1)) :
    biasLogGradient (f.comp (biasFixUnit w)) P Q i =
      f (biasFixUnit w (pderiv i P * Q - pderiv i Q * P)) /
        f (biasFixUnit w (P * Q)) := by
  simp only [biasLogGradient, RingHom.comp_apply, map_sub, map_mul]
  rw [div_sub_div _ _ p0 q0]
  ring

/-- The four actual source minors of a balanced ordinary pair obstruct a signed
scalar first-row bias. Missing physical suppliers are precisely the actual two
mate first rows with the stated integral denominator, the original paired row
equalities, the source cap log-gradient, and balanced ranks. -/
theorem ordinary_hh_bias_obstruction {w m n : ℕ} {K L : Type*}
    [Field K] [Field L] [CharP L 2]
    (f : MvPolynomial ℕ+ ℤ →+* K) (hf : Function.Injective f)
    (g₀ : MvPolynomial ℕ+ (ZMod 2) →+* L) (hg₀ : Function.Injective g₀)
    (capM capP : BiasBoard w m) (headM headP : BiasBoard w n)
    (A B : Fin (w + 1) → MvPolynomial ℕ+ ℤ) (D : MvPolynomial ℕ+ ℤ)
    (hd : MvPolynomial.map (Int.castRingHom (ZMod 2)) D ≠ 0)
    (c : K) (hc : c = -1 ∨ c = 1)
    (hpair : ∀ i, f (A i) / f D + f (B i) / f D =
      biasLogGradient (f.comp (biasFixUnit w))
        (capM.coherentDet * capP.coherentDet) (headM.coherentDet * headP.coherentDet) i)
    (hbias : ∀ i, f (A i) / f D - f (B i) / f D = if i = 0 then c else 0) :
    False := by
  let g := g₀.comp (MvPolynomial.map (Int.castRingHom (ZMod 2)))
  let P := capM.coherentDet * capP.coherentDet
  let Q := headM.coherentDet * headP.coherentDet
  have live {k : ℕ} (C : BiasBoard w k) : g (biasFixUnit w C.coherentDet) ≠ 0 := by
    intro h
    exact C.map_fixUnit_ne_zero (ZMod 2) (hg₀ (h.trans g₀.map_zero.symm))
  have gp : g (biasFixUnit w P) ≠ 0 := by
    simp only [P, map_mul]
    exact mul_ne_zero (live capM) (live capP)
  have gq : g (biasFixUnit w Q) ≠ 0 := by
    simp only [Q, map_mul]
    exact mul_ne_zero (live headM) (live headP)
  have fp : f (biasFixUnit w P) ≠ 0 := fun h =>
    gp (by rw [hf (h.trans f.map_zero.symm), map_zero])
  have fq : f (biasFixUnit w Q) ≠ 0 := fun h =>
    gq (by rw [hf (h.trans f.map_zero.symm), map_zero])
  have hd' : g D ≠ 0 := fun h => hd (hg₀ (h.trans g₀.map_zero.symm))
  let E := biasFixUnit w (P * Q)
  let C := fun i : Fin (w + 1) => biasFixUnit w (pderiv i P * Q - pderiv i Q * P)
  have he : g E ≠ 0 := by
    simp only [E, map_mul]
    exact mul_ne_zero gp gq
  have hcompare (i : Fin (w + 1)) : f (A i) / f D + f (B i) / f D = f (C i) / f E :=
    (hpair i).trans (biasLogGradient_cleared f P Q fp fq i)
  have hred := bias_reduce_paired_row f hf g A B C D E hd' he 0 c hc hcompare hbias
  have hrow (i : Fin (w + 1)) : biasLogGradient (g.comp (biasFixUnit w)) P Q i =
      if i = 0 then 1 else 0 :=
    (biasLogGradient_cleared g P Q gp gq i).trans (hred i)
  have hp : P.IsHomogeneous (m + m) :=
    capM.coherentDet_homogeneous.mul capP.coherentDet_homogeneous
  have hq : Q.IsHomogeneous (n + n) :=
    headM.coherentDet_homogeneous.mul headP.coherentDet_homogeneous
  apply bias_euler_parity (g.comp (biasFixUnit w)) hp hq gp gq _ _ hrow
  · simp only [Nat.cast_add, CharTwo.add_self_eq_zero]
  · simp [biasFixUnit]

/-- At any one genuine stride, the signed coefficient needed by the ordinary obstruction
is exactly the one supplied by the binary seat. The positive-coordinate zero observation
remains independent. -/
theorem signed_bias_at_stride_of_binary_seat {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (u : Fin M → K) (c : ℕ → K)
    (hbit : ∀ i, u i = 0 ∨ u i = 1) (hvar : ∃ a b, u a ≠ u b)
    (hstrain : ∀ a b, a < b → (u b - u a) ^ 2 = -c ((b : ℕ) - (a : ℕ)) * (u b - u a))
    {t : ℕ} (ht : 0 < t) (htM : t < M) : c t = -1 ∨ c t = 1 := by
  obtain ⟨hs, hlag, _⟩ := binary_stride_bias_of_variation u c hbit hvar hstrain
  rw [(hlag t ht htM).1]
  exact hs.imp And.left And.left

/-- One genuine stride with the complete signed row observation suffices for the
ordinary parity obstruction. The binary strain fixes only its unit coefficient;
the equality of the positive coordinates is a separate physical input. -/
theorem ordinary_hh_no_binary_variation {w m n M : ℕ} {K L : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field L] [CharP L 2]
    (f : MvPolynomial ℕ+ ℤ →+* K) (hf : Function.Injective f)
    (g : MvPolynomial ℕ+ (ZMod 2) →+* L) (hg : Function.Injective g)
    (capM capP : BiasBoard w m) (headM headP : BiasBoard w n)
    (A B : Fin (w + 1) → MvPolynomial ℕ+ ℤ) (D : MvPolynomial ℕ+ ℤ)
    (hd : MvPolynomial.map (Int.castRingHom (ZMod 2)) D ≠ 0)
    (u : Fin M → K) (c : ℕ → K) (hbit : ∀ i, u i = 0 ∨ u i = 1)
    (hstrain : ∀ a b, a < b → (u b - u a) ^ 2 = -c ((b : ℕ) - (a : ℕ)) * (u b - u a))
    {t : ℕ} (ht : 0 < t) (htM : t < M)
    (hpair : ∀ i, f (A i) / f D + f (B i) / f D =
      biasLogGradient (f.comp (biasFixUnit w))
        (capM.coherentDet * capP.coherentDet) (headM.coherentDet * headP.coherentDet) i)
    (hbias : ∀ i, f (A i) / f D - f (B i) / f D = if i = 0 then c t else 0) :
    ∀ a b, u a = u b := by
  intro a b
  by_contra hne
  have hsign := signed_bias_at_stride_of_binary_seat u c hbit ⟨a, b, hne⟩ hstrain ht htM
  exact ordinary_hh_bias_obstruction f hf g hg capM capP headM headP A B D hd
    (c t) hsign hpair hbias

/-- Mixed has source degree difference minus one. The paired row log-gradient and
the signed scalar row difference therefore fix both actual contractions. This does not
identify individual cap cofactors or exclude drift. -/
theorem mixed_bias_contractions {w m : ℕ} {K : Type*} [Field K] [CharZero K]
    (ev : MvPolynomial (Fin (w + 1)) ℤ →+* K)
    {P Q : MvPolynomial (Fin (w + 1)) ℤ} (hp : P.IsHomogeneous m)
    (hq : Q.IsHomogeneous (m + 1)) (p0 : ev P ≠ 0) (q0 : ev Q ≠ 0)
    (hunit : ev (X 0) = 1) (Lm Lp : Fin (w + 1) → K) (c : K)
    (hpair : ∀ i, Lm i + Lp i = biasLogGradient ev P Q i)
    (hbias : ∀ i, Lm i - Lp i = if i = 0 then c else 0) :
    (∑ i, ev (X i) * Lm i) = (-1 + c) / 2 ∧
      (∑ i, ev (X i) * Lp i) = (-1 - c) / 2 := by
  have hsum := bias_logGradient_euler ev 1 hp hq p0 q0
  simp only [Pi.one_apply, Nat.cast_one, one_mul, Nat.cast_add] at hsum
  have hs : (∑ i, ev (X i) * Lm i) + (∑ i, ev (X i) * Lp i) = -1 := by
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, hpair, hsum]
    ring
  have hd : (∑ i, ev (X i) * Lm i) - (∑ i, ev (X i) * Lp i) = c := by
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, hbias, mul_ite, mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp [hunit]
    · intro i _ hi
      simp [hi]
    · simp
  constructor <;> apply (eq_div_iff (two_ne_zero : (2 : K) ≠ 0)).2
  · linear_combination hs + hd
  · linear_combination hs - hd

/-- On the fixed-unit locus, the actual mixed rank pattern has one more total
head row than cap row. Apply the exact paired log-gradient observation to the
four coherent minors; the individual mate rows need not be native. -/
theorem mixed_bias_contractions_of_minors {w m n : ℕ} {K : Type*} [Field K] [CharZero K]
    (f : MvPolynomial ℕ+ ℤ →+* K) (hf : Function.Injective f)
    (capM headM : BiasBoard w m) (capP : BiasBoard w n) (headP : BiasBoard w (n + 1))
    (Lm Lp : Fin (w + 1) → K) (c : K)
    (hpair : ∀ i, Lm i + Lp i = biasLogGradient (f.comp (biasFixUnit w))
      (capM.coherentDet * capP.coherentDet) (headM.coherentDet * headP.coherentDet) i)
    (hbias : ∀ i, Lm i - Lp i = if i = 0 then c else 0) :
    (∑ i, f (biasFixUnit w (X i)) * Lm i) = (-1 + c) / 2 ∧
      (∑ i, f (biasFixUnit w (X i)) * Lp i) = (-1 - c) / 2 := by
  let ev := f.comp (biasFixUnit w)
  have live {k : ℕ} (B : BiasBoard w k) : ev B.coherentDet ≠ 0 := by
    intro h
    have hz : biasFixUnit w B.coherentDet = 0 := hf (h.trans f.map_zero.symm)
    exact B.map_fixUnit_ne_zero ℤ (by rw [hz, map_zero])
  have hp := capM.coherentDet_homogeneous.mul capP.coherentDet_homogeneous
  have hq := headM.coherentDet_homogeneous.mul headP.coherentDet_homogeneous
  exact mixed_bias_contractions ev hp hq
    (by rw [map_mul]; exact mul_ne_zero (live capM) (live capP))
    (by rw [map_mul]; exact mul_ne_zero (live headM) (live headP))
    (by simp [ev, biasFixUnit]) Lm Lp c hpair hbias

end

end SkewRestorationBash
