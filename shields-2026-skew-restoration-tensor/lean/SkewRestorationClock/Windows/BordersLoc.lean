/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersLoc.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Windows.BordersDeriv
import SkewRestorationClock.Windows.BordersChain
import SkewRestorationClock.Operators.Selection
import SkewRestorationClock.Ribbon.PairedScalar

/-!
# The division chain over the localization of `Λ` at a prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the chain of divisions of the end-input products modulo the prime `f`.

`FLoc f x` says that `x ∈ Frac Λ` has a denominator prime to `f`; the elements form the subring
`Sloc` (the localization of `Λ` at `(f)`) and the elements with a numerator in `(f)` form the
ideal `smallIdeal`.  `chain_small` applies `chain_forward` and `chain_turned` to series over
`Frac Λ` whose coefficients lie in `Sloc`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- `x ∈ Frac Λ` has a denominator prime to `f`. -/
def FLoc (f : Lambda) (x : LambdaField) : Prop :=
  ∃ a b : Lambda, b ∉ Ideal.span {f} ∧
    x * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a

namespace FLoc

variable {f : Lambda} (hf : Prime f)
include hf

theorem prime_ideal : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf

theorem zero : FLoc f 0 :=
  ⟨0, 1, fun h => (prime_ideal hf).ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem one : FLoc f 1 :=
  ⟨1, 1, fun h => (prime_ideal hf).ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem add {x y : LambdaField} (hx : FLoc f x) (hy : FLoc f y) : FLoc f (x + y) := by
  obtain ⟨a, b, hb, hxb⟩ := hx
  obtain ⟨a', b', hb', hyb⟩ := hy
  refine ⟨a * b' + a' * b, b * b', fun h => ?_, ?_⟩
  · rcases (prime_ideal hf).mem_or_mem h with h | h
    · exact hb h
    · exact hb' h
  · simp only [map_add, map_mul]
    linear_combination (algebraMap Lambda LambdaField b') * hxb +
      (algebraMap Lambda LambdaField b) * hyb

omit hf in
theorem neg {x : LambdaField} (hx : FLoc f x) : FLoc f (-x) := by
  obtain ⟨a, b, hb, hxb⟩ := hx
  refine ⟨-a, b, hb, ?_⟩
  simp only [map_neg]
  linear_combination -hxb

theorem mul {x y : LambdaField} (hx : FLoc f x) (hy : FLoc f y) : FLoc f (x * y) := by
  obtain ⟨a, b, hb, hxb⟩ := hx
  obtain ⟨a', b', hb', hyb⟩ := hy
  refine ⟨a * a', b * b', fun h => ?_, ?_⟩
  · rcases (prime_ideal hf).mem_or_mem h with h | h
    · exact hb h
    · exact hb' h
  · simp only [map_mul]
    linear_combination (y * algebraMap Lambda LambdaField b') * hxb +
      (algebraMap Lambda LambdaField a) * hyb

theorem algebraMap' (a : Lambda) : FLoc f (algebraMap Lambda LambdaField a) :=
  ⟨a, 1, fun h => (prime_ideal hf).ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

end FLoc

/-- The localization of `Λ` at `(f)` inside `Frac Λ`. -/
def Sloc {f : Lambda} (hf : Prime f) : Subring LambdaField where
  carrier := {x | FLoc f x}
  zero_mem' := FLoc.zero hf
  one_mem' := FLoc.one hf
  add_mem' := fun hx hy => FLoc.add hf hx hy
  neg_mem' := fun hx => FLoc.neg hx
  mul_mem' := fun hx hy => FLoc.mul hf hx hy

theorem FSmall.of_loc_mul {f : Lambda} (hf : Prime f) {x y : LambdaField} (hx : FLoc f x)
    (hy : FSmall f y) : FSmall f (x * y) := by
  obtain ⟨a, b, hb, hxb⟩ := hx
  obtain ⟨a', b', ha', hb', hyb⟩ := hy
  refine ⟨a * a', b * b', Ideal.mul_mem_left _ _ ha', fun h => ?_, ?_⟩
  · rcases (FLoc.prime_ideal hf).mem_or_mem h with h | h
    · exact hb h
    · exact hb' h
  · simp only [map_mul]
    linear_combination (y * algebraMap Lambda LambdaField b') * hxb +
      (algebraMap Lambda LambdaField a) * hyb

/-- The ideal of the elements of `Sloc` divisible by `f`. -/
def smallIdeal {f : Lambda} (hf : Prime f) : Ideal (Sloc hf) where
  carrier := {x | FSmall f x.1}
  zero_mem' := FSmall.zero hf
  add_mem' := fun {x y} hx hy => by
    have := FSmall.sub hf hx (FSmall.sub hf (FSmall.zero hf) hy)
    simpa using this
  smul_mem' := fun c x hx => FSmall.of_loc_mul hf c.2 hx

section Lift

variable {f : Lambda} (hf : Prime f)

/-- A series over `Frac Λ` with coefficients in `Sloc`, as a series over `Sloc`. -/
noncomputable def liftS (A : PowerSeries LambdaField) (h : ∀ n, FLoc f (coeff n A)) :
    PowerSeries (Sloc hf) :=
  PowerSeries.mk fun n => ⟨coeff n A, h n⟩

theorem map_liftS (A : PowerSeries LambdaField) (h : ∀ n, FLoc f (coeff n A)) :
    PowerSeries.map (Sloc hf).subtype (liftS hf A h) = A := by
  ext n
  simp [liftS]

theorem cong_iff {d : ℕ} (X Y : PowerSeries (Sloc hf)) :
    Cong (smallIdeal hf) d X Y ↔ ∀ n ≤ d,
      FSmall f (coeff n (PowerSeries.map (Sloc hf).subtype X -
        PowerSeries.map (Sloc hf).subtype Y)) := by
  unfold Cong
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  rw [← map_sub, coeff_map]
  rfl

include hf in
/-- **The division chain modulo `f`** for series over `Frac Λ` with coefficients in the
localization at `(f)` and constant coefficient `1`. -/
theorem chain_small {d r : ℕ} (F T : ℕ → PowerSeries LambdaField) (P : PowerSeries LambdaField)
    (hFl : ∀ i n, FLoc f (coeff n (F i))) (hTl : ∀ i n, FLoc f (coeff n (T i)))
    (hPl : ∀ n, FLoc f (coeff n P)) (hF0 : ∀ i, constantCoeff (F i) = 1)
    (hT0 : ∀ i, constantCoeff (T i) = 1)
    (h₁ : ∀ i, 1 ≤ i → i ≤ r + 1 → ∀ n ≤ d, FSmall f (coeff n (F (i - 1) * T i - P)))
    (h₂ : ∀ i, 1 ≤ i → i ≤ r → ∀ n ≤ d, FSmall f (coeff n (F i * T i - P))) :
    (∀ i ≤ r, ∀ n ≤ d, FSmall f (coeff n (F i - F 0))) ∧
      ∀ i, 1 ≤ i → i ≤ r + 1 → ∀ n ≤ d, FSmall f (coeff n (T i - T 1)) := by
  set s := (Sloc hf).subtype with hs
  let F' : ℕ → PowerSeries (Sloc hf) := fun i => liftS hf (F i) (hFl i)
  let T' : ℕ → PowerSeries (Sloc hf) := fun i => liftS hf (T i) (hTl i)
  let P' : PowerSeries (Sloc hf) := liftS hf P hPl
  have mF : ∀ i, PowerSeries.map s (F' i) = F i := fun i => map_liftS hf _ _
  have mT : ∀ i, PowerSeries.map s (T' i) = T i := fun i => map_liftS hf _ _
  have mP : PowerSeries.map s P' = P := map_liftS hf _ _
  have cF : ∀ i, constantCoeff (F' i) = 1 := fun i => by
    apply Subtype.ext
    have := hF0 i
    simpa [F', liftS] using this
  have cT : ∀ i, constantCoeff (T' i) = 1 := fun i => by
    apply Subtype.ext
    have := hT0 i
    simpa [T', liftS] using this
  have c1 : ∀ i, 1 ≤ i → i ≤ r + 1 → Cong (smallIdeal hf) d (F' (i - 1) * T' i) P' := by
    intro i hi hir
    rw [cong_iff, map_mul, mF, mT, mP]
    exact h₁ i hi hir
  have c2 : ∀ i, 1 ≤ i → i ≤ r → Cong (smallIdeal hf) d (F' i * T' i) P' := by
    intro i hi hir
    rw [cong_iff, map_mul, mF, mT, mP]
    exact h₂ i hi hir
  have hfw := chain_forward (m := smallIdeal hf) (d := d) F' T' P' (r := r) cT c1 c2
  have htw := chain_turned (m := smallIdeal hf) (d := d) F' T' P' (r := r) cF c1 c2
  refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
  · have := (cong_iff hf _ _).1 (hfw i hi)
    rwa [mF, mF] at this
  · have := (cong_iff hf _ _).1 (htw i hi1 hi2)
    rwa [mT, mT] at this

end Lift

section Integral

variable {f : Lambda} (hf : Prime f)

/-- The inverse of a matrix over `Λ` whose determinant is prime to `f` has entries in `Sloc`. -/
theorem fLoc_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι Lambda)
    (hA : A.det ∉ Ideal.span {f}) (i j : ι) :
    FLoc f ((A.map (algebraMap Lambda LambdaField))⁻¹ i j) := by
  have hdet : (A.map (algebraMap Lambda LambdaField)).det =
      algebraMap Lambda LambdaField A.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hne : algebraMap Lambda LambdaField A.det ≠ 0 := fun h =>
    hA (by
      have : A.det = 0 := (IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm)
      rw [this]; exact Ideal.zero_mem _)
  refine ⟨A.adjugate i j, A.det, hA, ?_⟩
  rw [Matrix.inv_def, Ring.inverse_eq_inv', hdet, Matrix.smul_apply, smul_eq_mul]
  have : (A.map (algebraMap Lambda LambdaField)).adjugate =
      A.adjugate.map (algebraMap Lambda LambdaField) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  rw [this, Matrix.map_apply]
  field_simp

end Integral

end SkewRestorationClock.Windows
