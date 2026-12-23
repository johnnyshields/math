-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartSpecialization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartSpecialization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartSpecialization.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartLetters
import SkewRibbonRecognition.Cofaces.LetterTransfer

/-!
# The landing chart at an arbitrary assignment of its coordinates

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`): the actual chart of a landing, with its
coordinates replaced by values in any commutative ring, and its coefficients below `2r` at a mixed
case-(d) finer.

* `chartP`, `chartG`: the numerator and denominator of the landing chart at an assignment `c`; at
  the coordinates themselves they are `landingP`, `landingG` (`landingP_eq`, `landingG_eq`), and
  they commute with ring maps (`map_chartP`, `map_chartG`).
* `specC`: an assignment by exponent (`Pt` on the numerator coordinates, `Gt` on the denominator
  coordinates, `Rt` on the returned ones).
* `coeff_chartP_specC`, `coeff_chartG_specC`: below `2r`, each coefficient of the mixed chart is
  read off one low, outside or depth-one wave coordinate; the denominator is `1` at the returned
  column `t` and also carries `-R_1` at `r + s`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable (L : LandingData)

/-- The landing numerator at an assignment `c` of the coordinates. -/
noncomputable def chartP {A : Type*} [CommRing A] (c : LandingCoords L → A) (s : ℕ) : A[X] :=
  ∑ k ∈ lowPPositions L, C (c (.inr (.inr (.inl (.inl k))))) * X ^ k +
    ∑ p : OutsideP L.μ.E L.μ.width, C (c (landingPC L p)) * X ^ p.val.toNat +
    (if L.μ.case.IsMixed then 0 else returnedShift L.M L.μ.period.toNat s
      (fun m => c (.inr (.inr (.inr m))))) +
    ∑ a : Fin L.M, ∑ o : OutsideP L.μ.E L.μ.width, if 1 ≤ a.val then
      C (c (.inr (.inl (a, Sum.inl o)))) *
        X ^ ((L.M - a.val) * L.μ.period.toNat + (outsidePosP L.μ.E L.μ.width o).toNat)
    else 0

/-- The landing denominator at an assignment `c` of the coordinates. -/
noncomputable def chartG {A : Type*} [CommRing A] (c : LandingCoords L → A) (s t : ℕ) : A[X] :=
  X ^ t + ∑ k ∈ lowGPositions L t, C (c (.inr (.inr (.inl (.inr k))))) * X ^ k +
    ∑ g : OutsideG L.μ.E L.μ.width, C (c (landingGC L g)) * X ^ g.val.toNat -
    (if L.μ.case.IsMixed then returnedShift L.M L.μ.period.toNat s
      (fun m => c (.inr (.inr (.inr m)))) else 0) +
    ∑ a : Fin L.M, ∑ o : OutsideG L.μ.E L.μ.width, if 1 ≤ a.val then
      C (c (.inr (.inl (a, Sum.inr o)))) *
        X ^ ((L.M - a.val) * L.μ.period.toNat + (outsidePosG L.μ.E L.μ.width o).toNat)
    else 0

theorem landingP_eq (s : ℕ) : landingP L s = chartP L (landingX L) s := rfl

theorem landingG_eq (s t : ℕ) : landingG L s t = chartG L (landingX L) s t := rfl

theorem map_chartP {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (c : LandingCoords L → A) (s : ℕ) : (chartP L c s).map g = chartP L (g ∘ c) s := by
  unfold chartP returnedShift
  split_ifs <;> simp [Polynomial.map_sum, Polynomial.map_add, apply_ite]

theorem map_chartG {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (c : LandingCoords L → A) (s t : ℕ) : (chartG L c s t).map g = chartG L (g ∘ c) s t := by
  unfold chartG returnedShift
  split_ifs <;> simp [Polynomial.map_sum, Polynomial.map_add, Polynomial.map_sub, apply_ite]

theorem availableRows_pos (L : LandingData) :
    ∀ x ∈ availableRows L.μ.E L.μ.width, 0 < x := fun x hx => by
  unfold availableRows at hx
  have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1).1
  have : (0 : ℤ) ≤ L.μ.width := by positivity
  omega

theorem availableCols_pos (L : LandingData) :
    ∀ x ∈ availableCols L.μ.E L.μ.width, 0 < x := fun x hx => by
  unfold availableCols at hx
  have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1).1
  have : (0 : ℤ) ≤ L.μ.width := by positivity
  omega

/-! ### The coefficients below `2r` at a structured assignment -/

/-- The assignment putting `Pt e` at a numerator coordinate of exponent `e`, `Gt e` at a
denominator coordinate of exponent `e`, and `Rt m` at the returned coordinate `R_m`. -/
def specC {A : Type*} (Pt Gt : ℕ → A) (Rt : ℕ → A) : LandingCoords L → A
  | .inl (.inl p) => Pt p.val.toNat
  | .inl (.inr g) => Gt g.val.toNat
  | .inr (.inl (a, .inl p)) => Pt ((L.M - a.val) * L.μ.period.toNat + p.val.toNat)
  | .inr (.inl (a, .inr g)) => Gt ((L.M - a.val) * L.μ.period.toNat + g.val.toNat)
  | .inr (.inr (.inl (.inl k))) => Pt k
  | .inr (.inr (.inl (.inr k))) => Gt k
  | .inr (.inr (.inr m)) => Rt m

theorem chartG_specC {A : Type*} [CommRing A] (Pt Pt' Gt Rt : ℕ → A) (s t : ℕ) :
    chartG L (specC L Pt Gt Rt) s t = chartG L (specC L Pt' Gt Rt) s t := rfl

/-- The numerator exponents below `2r`: missing rows of `J` below `N`, and `r +` a missing private
row. -/
def SP (L : LandingData) (e : ℕ) : Prop :=
  ((e : ℤ) < span L.μ.E ∧ (e : ℤ) ∉ betaX L.μ.E) ∨
    ((span L.μ.E : ℤ) < e ∧ (e : ℤ) < 2 * L.μ.period ∧ (e : ℤ) - L.μ.period ∉ betaX L.μ.E)

/-- The denominator exponents below `2r`, other than `0`: proper columns of `J`, `r + s`, and
`r +` a private column. -/
def SG (L : LandingData) (s : ℕ) (e : ℕ) : Prop :=
  (0 < e ∧ (e : ℤ) < span L.μ.E ∧ (e : ℤ) ∈ betaY L.μ.E) ∨ e = L.μ.period.toNat + s ∨
    ((span L.μ.E : ℤ) < e ∧ (e : ℤ) < 2 * L.μ.period ∧ (e : ℤ) - L.μ.period ∈ betaY L.μ.E)

section Coeff

variable {L} {A : Type*} [CommRing A] (Pt Gt Rt : ℕ → A)

theorem sum_outside_eq {S : Finset ℤ} (hS : ∀ x ∈ S, 0 < x) (f : ℕ → A) (e : ℕ) :
    (∑ p : ↥S, if e = p.val.toNat then f e else 0) = if (e : ℤ) ∈ S then f e else 0 := by
  classical
  rw [Finset.sum_coe_sort S (fun x => if e = x.toNat then f e else 0)]
  split_ifs with he
  · rw [Finset.sum_eq_single (e : ℤ)]
    · simp
    · intro x hx hne
      rw [ite_eq_right]
      intro h; exact hne (by have := hS x hx; omega)
    · intro h; exact absurd he h
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [ite_eq_right]
    intro h; exact he (by have := hS x hx; rw [show (e : ℤ) = x by omega]; exact hx)

theorem coeff_lowSum (S : Finset ℕ) (a : ℕ → A) (e : ℕ) :
    (∑ k ∈ S, C (a k) * X ^ k).coeff e = if e ∈ S then a e else 0 := by
  classical
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  exact Finset.sum_ite_eq S e a

theorem coeff_outsideSum {S : Finset ℤ} (hS : ∀ x ∈ S, 0 < x) (f : ℕ → A) (e : ℕ) :
    (∑ p : ↥S, C (f p.val.toNat) * X ^ p.val.toNat).coeff e = if (e : ℤ) ∈ S then f e else 0 := by
  classical
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [← sum_outside_eq hS f e]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rw [h]
  · rfl

theorem coeff_wavesSum {S : Finset ℤ} (hS : ∀ x ∈ S, 0 < x) (f : ℕ → A) {M r e : ℕ}
    (hM : 2 ≤ M) (he : e < 2 * r) :
    (∑ a : Fin M, ∑ o : ↥S, if 1 ≤ a.val then
      C (f ((M - a.val) * r + o.val.toNat)) * X ^ ((M - a.val) * r + o.val.toNat) else 0).coeff e =
      if r ≤ e ∧ ((e - r : ℕ) : ℤ) ∈ S then f e else 0 := by
  classical
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨M - 1, by omega⟩ : Fin M)]
  · rw [finsetSum_coeff]
    simp only [show 1 ≤ M - 1 by omega, ite_true, coeff_C_mul_X_pow,
      show M - (M - 1) = 1 by omega, one_mul]
    by_cases hre : r ≤ e
    · have hc : ∀ (p : ↥S), (if e = r + p.val.toNat then f (r + p.val.toNat) else 0) =
          (if e - r = p.val.toNat then f e else 0) := fun p => by
        by_cases h : e = r + p.val.toNat
        · rw [ite_eq_left h, ite_eq_left (by omega), ← h]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl fun p _ => hc p, sum_outside_eq hS (fun _ => f e) (e - r)]
      by_cases h : ((e - r : ℕ) : ℤ) ∈ S
      · rw [ite_eq_left h, ite_eq_left (show r ≤ e ∧ ((e - r : ℕ) : ℤ) ∈ S from ⟨hre, h⟩)]
      · rw [ite_eq_right h, ite_eq_right (show ¬ (r ≤ e ∧ ((e - r : ℕ) : ℤ) ∈ S) from
          fun h' => h h'.2)]
    · rw [ite_eq_right fun h => hre h.1]
      exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h => by omega
  · intro a _ ha
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun o _ => ?_
    split_ifs with h1
    · rw [coeff_C_mul_X_pow, ite_eq_right]
      intro h
      have hne : a.val ≠ M - 1 := fun h' => ha (Fin.ext h')
      have : 2 * r ≤ (M - a.val) * r := Nat.mul_le_mul_right r (by have := a.isLt; omega)
      omega
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem coeff_returnedShift_low (M r s : ℕ) (R : ℕ → A) {e : ℕ} (hM : 1 ≤ M)
    (he : e < 2 * r) : (returnedShift M r s R).coeff e = if e = s + r then R 1 else 0 := by
  rw [coeff_returnedShift, Finset.sum_eq_single 1]
  · rw [one_mul]
  · intro j hj hj1
    rw [Finset.mem_Icc] at hj
    rw [ite_eq_right]
    intro h
    have : 2 * r ≤ j * r := Nat.mul_le_mul_right r (by omega)
    omega
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) h

end Coeff

section Mixed

variable {L} (hc : L.μ.case = .d)
include hc

theorem isMixed_of_d : L.μ.case.IsMixed := by rw [hc]; exact Or.inr rfl

variable {A : Type*} [CommRing A]

/-- **The numerator coefficients below `2r`** at a structured assignment. -/
theorem coeff_chartP_specC (Pt Gt Rt : ℕ → A) (s : ℕ) {e : ℕ}
    (he : e < 2 * L.μ.period.toNat) :
    (chartP L (specC L Pt Gt Rt) s).coeff e =
      (if e ∈ lowPPositions L then Pt e else 0) +
        (if (e : ℤ) ∈ availableRows L.μ.E L.μ.width then Pt e else 0) +
        (if L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
          availableRows L.μ.E L.μ.width then Pt e else 0) := by
  have hM : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  unfold chartP
  rw [ite_eq_left (isMixed_of_d hc), add_zero, coeff_add, coeff_add]
  congr 1
  · congr 1
    · exact coeff_lowSum _ _ e
    · exact coeff_outsideSum (availableRows_pos L) Pt e
  · exact coeff_wavesSum (availableRows_pos L) Pt hM he

/-- **The denominator coefficients below `2r`** at a structured assignment. -/
theorem coeff_chartG_specC (Pt Gt Rt : ℕ → A) (s t : ℕ) {e : ℕ}
    (he : e < 2 * L.μ.period.toNat) :
    (chartG L (specC L Pt Gt Rt) s t).coeff e =
      (if e = t then 1 else 0) + (if e ∈ lowGPositions L t then Gt e else 0) +
        (if (e : ℤ) ∈ availableCols L.μ.E L.μ.width then Gt e else 0) -
        (if e = s + L.μ.period.toNat then Rt 1 else 0) +
        (if L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
          availableCols L.μ.E L.μ.width then Gt e else 0) := by
  have hM : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  unfold chartG
  rw [ite_eq_left (isMixed_of_d hc), coeff_add, coeff_sub, coeff_add, coeff_add, coeff_X_pow]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        exact coeff_lowSum _ _ e
      · exact coeff_outsideSum (availableCols_pos L) Gt e
    · exact coeff_returnedShift_low _ _ _ _ (by omega) he
  · exact coeff_wavesSum (availableCols_pos L) Gt hM he

end Mixed

end SkewRibbonRecognition
