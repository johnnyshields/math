/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewMarkedFactor/DiscreteEulerSign.lean (discrete recovery)
import SkewMarkedFactor.DiscreteNegative
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Euler-weighted interval positivity

«Discrete interiors at a common period» (`sec:discrete`, `lem:negative-specialization`).
-/

namespace SkewMarkedFactor
open SkewGluing MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The Euler weight `r (r - 1)` of a row of length `r`, in any ordered field. -/
def eWeight (K : Type*) [Field K] (r : ℕ) : K := (r : K) * ((r : K) - 1)

private theorem eWeight_nonneg (r : ℕ) : 0 ≤ eWeight K r := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · norm_num [eWeight]
  · have h' : (1 : K) ≤ r := by exact_mod_cast h
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h')

private theorem eWeight_lt {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) (t : ℕ) :
    eWeight K r ≤ eWeight K s ∧
      eWeight K s - eWeight K r ≤ eWeight K (s + t) - eWeight K (r + t) := by
  have h1 : (1 : K) ≤ r := by exact_mod_cast hr
  have he : (r : K) ≤ s := by exact_mod_cast hrs
  have ht : (0 : K) ≤ t := Nat.cast_nonneg _
  unfold eWeight
  push_cast
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ (s : K) + r - 1 by linarith)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr he) ht]⟩

/-- The sign-adjusted Euler evaluation. A zero gap contributes no weight, and a join across
one contributes no weight from the gap generator itself.  Defined over any ordered field. -/
def signedIntervalEuler (x : K) (r : ℕ) : List (ℕ × ℕ) → K
  | [] => x * fractionalMoment x (r - 1) * eWeight K r
  | (g, u) :: l =>
    let term := fractionalMoment x (r - 1) * (signedIntervalEuler x u l +
      eWeight K r * signedIntervalSpecialization x u l)
    if g = 0 then x * term + signedIntervalEuler x (r + u) l
    else x * (signedIntervalEuler x (r + u - 1) l - term)

private theorem binary_mono {r s : ℕ} {l : List (ℕ × ℕ)} (h : BinaryProfile r l) (hrs : r ≤ s) :
    BinaryProfile s l := by
  cases l with
  | nil => trivial
  | cons gu l =>
    obtain ⟨g, u⟩ := gu
    exact ⟨h.1, h.2.1.trans_le hrs, h.2.2⟩

/-- The Euler value is nonnegative, and positive except possibly for the single cell.
The comparison also controls the change in the Euler weight of the first row. -/
theorem signed_interval_euler_pos {x : K} (hx₀ : 0 < x) (hx₁ : x < 1)
    (l : List (ℕ × ℕ)) :
    (∀ r, 0 < r → BinaryProfile r l → 0 ≤ signedIntervalEuler x r l ∧
      (2 ≤ r ∨ l ≠ [] → 0 < signedIntervalEuler x r l)) ∧
    (∀ r s, 0 < r → r ≤ s → BinaryProfile r l →
      fractionalMoment x (s - 1) / fractionalMoment x (r - 1) *
        (signedIntervalEuler x r l +
          (eWeight K s - eWeight K r) * signedIntervalSpecialization x r l) ≤
        signedIntervalEuler x s l) := by
  let m := fractionalMoment x
  have hm (n : ℕ) : 0 < m n := fractionalMoment_pos hx₁ n
  have epos (r : ℕ) (hr : 2 ≤ r) : 0 < eWeight K r := by
    have hr' : (2 : K) ≤ r := by exact_mod_cast hr
    exact mul_pos (by linarith) (by linarith)
  have ratio {a b t : ℕ} (ha : 0 < a) (hab : a ≤ b) :
      m (b - 1) / m (a - 1) ≤ m (b + t - 1) / m (a + t - 1) := by
    rcases eq_or_lt_of_le hab with rfl | hab
    · simp [(hm _).ne']
    · let d := b - a - 1
      rw [show b - 1 = a - 1 + d + 1 by dsimp [d]; omega,
        show b + t - 1 = (a + t - 1) + d + 1 by dsimp [d]; omega]
      exact (fractionalMoment_ratio hx₀ hx₁ d).monotone (by omega)
  induction l with
  | nil =>
    constructor
    · intro r _ _
      have h := mul_pos hx₀ (hm (r - 1))
      exact ⟨mul_nonneg h.le (eWeight_nonneg (K := K) _), fun h' =>
        mul_pos h (epos r (h'.resolve_right (fun hn => hn rfl)))⟩
    · intro r s _ _ _
      change m (s - 1) / m (r - 1) *
        (x * m (r - 1) * eWeight K r + (eWeight K s - eWeight K r) * (x * m (r - 1))) ≤
          x * m (s - 1) * eWeight K s
      have he := div_mul_cancel₀ (m (s - 1)) (hm (r - 1)).ne'
      calc
        _ = (m (s - 1) / m (r - 1) * m (r - 1)) * x * eWeight K s := by ring
        _ = _ := by rw [he]; ring
        _ ≤ _ := le_rfl
  | cons gu l ih =>
    obtain ⟨g, u⟩ := gu
    obtain ⟨ih₁, ih₂⟩ := ih
    have hF := (signed_interval_specialization_pos hx₀ hx₁ l).1
    constructor
    · intro r hr hprof
      obtain ⟨hg, hgr, hgu, hu⟩ := hprof
      have hup : 0 < u := by omega
      have hFu := hF u hup hu
      have hGu := ih₁ u hup hu
      have hpos : 0 < signedIntervalEuler x r ((g, u) :: l) := by
        by_cases hz : g = 0
        · simp only [signedIntervalEuler, hz, ite_true]
          exact add_pos_of_nonneg_of_pos
            (mul_nonneg hx₀.le (mul_nonneg (hm _).le (add_nonneg hGu.1
              (mul_nonneg (eWeight_nonneg (K := K) r) hFu.le))))
            ((ih₁ (r + u) (by omega) (binary_mono hu (by omega))).2 (Or.inl (by omega)))
        · simp only [signedIntervalEuler, hz, ite_false]
          apply mul_pos hx₀
          have h2u : 2 ≤ u := by omega
          have hGpos := hGu.2 (Or.inl h2u)
          have hratio : m (r - 1) < m (r + u - 1 - 1) / m (u - 1) := by
            have e := (fractionalMoment_ratio hx₀ hx₁ (r - 2)) (show 0 < u - 1 by omega)
            change m (0 + (r - 2) + 1) / m 0 < m ((u - 1) + (r - 2) + 1) / m (u - 1) at e
            rw [show m 0 = 1 from rfl, div_one, show 0 + (r - 2) + 1 = r - 1 by omega,
              show (u - 1) + (r - 2) + 1 = r + u - 1 - 1 by omega] at e
            exact e
          have hw : eWeight K r ≤ eWeight K (r + u - 1) - eWeight K u := by
            unfold eWeight
            push_cast [Nat.cast_sub (show 1 ≤ r + u by omega)]
            have hr' : (1 : K) ≤ r := by exact_mod_cast hr
            have hu' : (1 : K) ≤ u := by exact_mod_cast hup
            nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hu')]
          have hpart := mul_lt_mul_of_pos_right hratio
            (add_pos_of_pos_of_nonneg hGpos (mul_nonneg (eWeight_nonneg (K := K) r) hFu.le))
          have hb := mul_le_mul_of_nonneg_left
            (add_le_add (le_refl (signedIntervalEuler x u l))
              (mul_le_mul_of_nonneg_right hw hFu.le))
            (div_nonneg (hm (r + u - 1 - 1)).le (hm (u - 1)).le)
          exact sub_pos.mpr ((hpart.trans_le hb).trans_le (ih₂ u _ hup (by omega) hu))
      exact ⟨hpos.le, fun _ => hpos⟩
    · intro r s hr hrs hprof
      obtain ⟨hg, hgr, hgu, hu⟩ := hprof
      have hup : 0 < u := by omega
      let R := m (s - 1) / m (r - 1)
      let W := eWeight K s - eWeight K r
      let F := signedIntervalSpecialization x u l
      let G := signedIntervalEuler x u l
      have he : R * m (r - 1) = m (s - 1) := div_mul_cancel₀ _ (hm _).ne'
      have haux (t : ℕ) (ht : u ≤ r + t) :
          R * (signedIntervalEuler x (r + t) l + W * signedIntervalSpecialization x (r + t) l) ≤
            signedIntervalEuler x (s + t) l := by
        have hb := binary_mono hu ht
        have hc := ih₂ (r + t) (s + t) (by omega) (by omega) hb
        have hfp := (hF (r + t) (by omega) hb).le
        have hgp := (ih₁ (r + t) (by omega) hb).1
        have hwp : 0 ≤ W := sub_nonneg.mpr (eWeight_lt (K := K) hr hrs t).1
        have hle := mul_le_mul (ratio hr hrs (t := t))
          (add_le_add (le_refl (signedIntervalEuler x (r + t) l))
            (mul_le_mul_of_nonneg_right (eWeight_lt (K := K) hr hrs t).2 hfp))
          (add_nonneg hgp (mul_nonneg hwp hfp))
          (div_nonneg (hm (s + t - 1)).le (hm (r + t - 1)).le)
        exact hle.trans hc
      have he' : R * (m (r - 1) * (G + eWeight K r * F) + W * (m (r - 1) * F)) =
          m (s - 1) * (G + eWeight K s * F) := by
        calc
          _ = (R * m (r - 1)) * (G + (eWeight K r + W) * F) := by ring
          _ = _ := by rw [he]; dsimp [W]; ring
      by_cases hz : g = 0
      · have hb := haux u (by omega)
        simp only [signedIntervalEuler, signedIntervalSpecialization, hz, ite_true]
        change R * (x * (m (r - 1) * (G + eWeight K r * F)) + signedIntervalEuler x (r + u) l +
          W * (x * m (r - 1) * F + signedIntervalSpecialization x (r + u) l)) ≤ _
        calc
          _ = x * (R * (m (r - 1) * (G + eWeight K r * F) + W * (m (r - 1) * F))) +
              R * (signedIntervalEuler x (r + u) l +
                W * signedIntervalSpecialization x (r + u) l) := by ring
          _ ≤ _ := by rw [he']; exact add_le_add le_rfl hb
      · have hb := haux (u - 1) (by omega)
        rw [show r + (u - 1) = r + u - 1 by omega, show s + (u - 1) = s + u - 1 by omega] at hb
        simp only [signedIntervalEuler, signedIntervalSpecialization, hz, ite_false]
        change R * (x * (signedIntervalEuler x (r + u - 1) l - m (r - 1) * (G + eWeight K r * F)) +
          W * (x * (signedIntervalSpecialization x (r + u - 1) l - m (r - 1) * F))) ≤ _
        calc
          _ = x * (R * (signedIntervalEuler x (r + u - 1) l +
                W * signedIntervalSpecialization x (r + u - 1) l) -
              R * (m (r - 1) * (G + eWeight K r * F) + W * (m (r - 1) * F))) := by ring
          _ ≤ _ := by rw [he']; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hb _) hx₀.le

/-- First-order jets over `K`: the second coordinate carries the Euler derivation. -/
private abbrev EulerJet (K : Type*) [Field K] := TrivSqZeroExt K K

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem jet_snd_mul (a b : EulerJet K) :
    (a * b).snd = a.fst * b.snd + a.snd * b.fst := rfl

/-- The alphabet `1^{-x}` together with the Euler derivation `E`, as a ring map into the jets
over `K`; its second coordinate is `f ↦ (f ↦ ev (-x) (E f))`, a derivation over the first. -/
private def specWithEuler [Algebra ℚ K] (x : K) : Lambda →+* EulerJet K where
  toFun f := (specAlgOver (-x) f, specAlgOver (-x) (Edd f))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [Derivation.map_one_eq_zero]
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · exact map_add (specAlgOver (-x)) f g
    · change specAlgOver (-x) (Edd (f + g)) =
        specAlgOver (-x) (Edd f) + specAlgOver (-x) (Edd g)
      rw [map_add, map_add]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · exact map_mul (specAlgOver (-x)) f g
    · change specAlgOver (-x) (Edd (f * g)) =
        specAlgOver (-x) f * specAlgOver (-x) (Edd g) +
          specAlgOver (-x) (Edd f) * specAlgOver (-x) g
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      ring

private def eulerComplete (x : K) (r : ℕ) : EulerJet K :=
  (negComplete x r, eWeight K r * negComplete x r)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eulerComplete_fst (x : K) (r : ℕ) :
    (eulerComplete x r).fst = negComplete x r := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eulerComplete_snd (x : K) (r : ℕ) :
    (eulerComplete x r).snd = eWeight K r * negComplete x r := rfl

private theorem specWithEuler_hPos [Algebra ℚ K] (x : K) (r : ℕ) :
    specWithEuler x (hPos r) = eulerComplete x r := by
  have he : specAlgOver (-x) (hPos r) = negComplete x r :=
    specAlgOver_hPos_negComplete x r
  apply TrivSqZeroExt.ext
  · exact he
  · change specAlgOver (-x) (Edd (hPos r)) = eWeight K r * negComplete x r
    rw [← hh_natCast, Edd_hh, sub_zero, hh_natCast, map_mul, he]
    congr 1
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp [aE, eWeight, map_mul, map_sub, map_natCast]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem intervalFold_euler_fst (x : K) (l : List (ℕ × ℕ)) (r : ℕ) :
    (intervalFold (eulerComplete x) r l).fst = intervalFold (negComplete x) r l := by
  induction l generalizing r with
  | nil => rfl
  | cons gu l ih =>
    obtain ⟨g, u⟩ := gu
    simp only [intervalFold, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, eulerComplete_fst, ih]

omit [IsStrictOrderedRing K] in
private theorem intervalFold_euler_sign (x : K) (l : List (ℕ × ℕ)) :
    ∀ r, 0 < r → BinaryProfile r l →
      signedIntervalEuler x r l =
        (-1) ^ (l.length + 1 + unitGaps l) * (intervalFold (eulerComplete x) r l).snd := by
  induction l with
  | nil =>
    intro r hr _
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp [intervalFold, eulerComplete, signedIntervalEuler, negComplete, unitGaps, mul_comm]
  | cons gu l ih =>
    obtain ⟨g, u⟩ := gu
    intro r hr h
    obtain ⟨hg, hgr, hgu, hu⟩ := h
    have hup : 0 < u := by omega
    have hs := intervalFold_sign x l u hup hu
    rw [← intervalFold_euler_fst] at hs
    have hsu := ih u hup hu
    have hm := ih (r + u - g) (by omega) (binary_mono hu (by omega))
    have hg' : g = 0 ∨ g = 1 := by omega
    have hr' : negComplete x r = -x * fractionalMoment x (r - 1) := by
      cases r with
      | zero => omega
      | succ i => simp [negComplete]
    rcases hg' with rfl | rfl
    · simp only [Nat.sub_zero] at hm
      have he : ((0, u) :: l).length + 1 + unitGaps ((0, u) :: l) =
          (l.length + 1 + unitGaps l) + 1 := by simp [unitGaps]; omega
      rw [signedIntervalEuler, ite_eq_left rfl, hsu, hm, hs, he, pow_succ, intervalFold]
      simp only [TrivSqZeroExt.snd_sub, jet_snd_mul, eulerComplete_fst, eulerComplete_snd,
        hr', Nat.sub_zero]
      norm_num only [negComplete, eWeight, Nat.cast_zero, zero_mul, mul_zero, zero_add, one_mul,
        add_zero]
      ring
    · have he : ((1, u) :: l).length + 1 + unitGaps ((1, u) :: l) =
          (l.length + 1 + unitGaps l) + 2 := by simp [unitGaps]; omega
      rw [signedIntervalEuler, ite_eq_right one_ne_zero, hsu, hm, hs, he, pow_add, intervalFold]
      simp only [TrivSqZeroExt.snd_sub, jet_snd_mul, eulerComplete_fst, eulerComplete_snd, hr']
      norm_num only [negComplete, fractionalMoment, eWeight, Nat.cast_one, sub_self, mul_zero,
        zero_add, add_zero, neg_sq, one_pow, mul_one]
      ring

/-- The quadratic Euler evaluation has the same strict sign as the Schur function, over any
ordered `ℚ`-field. -/
theorem discrete_negative_euler_posOver [Algebra ℚ K] {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty) {x : K}
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < (-1 : K) ^ (numRows D + (southeastInterior D).card) *
      specAlgOver (-x) (Edd (cellSchur D)) := by
  obtain ⟨r, l, hr, hb, hl, he, hvalue⟩ :=
    exists_cellSchur_intervalFold hD hI (specWithEuler x) (eulerComplete x)
      (specWithEuler_hPos x)
  have hpos := ((signed_interval_euler_pos hx₀ hx₁ l).1 r hr hb).2 (Or.inr (hl hN))
  have hs := congrArg TrivSqZeroExt.snd hvalue
  change specAlgOver (-x) (Edd (cellSchur D)) = _ at hs
  rwa [intervalFold_euler_sign x l r hr hb, he, ← hs] at hpos

/-- The quadratic Euler evaluation is strictly signed for every discrete
connected diagram of area at least two, including empty interiors. -/
theorem discrete_negative_euler_area_two_posOver [Algebra ℚ K] {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (harea : 2 ≤ D.card)
    {x : K} (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < (-1 : K) ^ (numRows D + (southeastInterior D).card) *
      specAlgOver (-x) (Edd (cellSchur D)) := by
  obtain ⟨r, l, hr, hb, hbig, he, hvalue⟩ :=
    exists_cellSchur_intervalFold_area_two hD hI harea (specWithEuler x) (eulerComplete x)
      (specWithEuler_hPos x)
  have hpos := ((signed_interval_euler_pos hx₀ hx₁ l).1 r hr hb).2 hbig
  have hs := congrArg TrivSqZeroExt.snd hvalue
  change specAlgOver (-x) (Edd (cellSchur D)) = _ at hs
  rwa [intervalFold_euler_sign x l r hr hb, he, ← hs] at hpos

/-- The quadratic Euler value is nonzero for every discrete connected
diagram of area at least two. -/
theorem discrete_negative_euler_area_two_ne_zeroOver [Algebra ℚ K] {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (harea : 2 ≤ D.card)
    {x : K} (hx₀ : 0 < x) (hx₁ : x < 1) :
    specAlgOver (-x) (Edd (cellSchur D)) ≠ 0 := by
  have hpos := discrete_negative_euler_area_two_posOver hD hI harea hx₀ hx₁
  intro hz
  rw [hz, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- The Euler value at the negative alphabet is nonzero for a nonempty discrete interior,
over any ordered `ℚ`-field. -/
theorem discrete_negative_euler_ne_zeroOver [Algebra ℚ K] {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty)
    {x : K} (hx₀ : 0 < x) (hx₁ : x < 1) : specAlgOver (-x) (Edd (cellSchur D)) ≠ 0 := by
  have hpos := discrete_negative_euler_posOver hD hI hN hx₀ hx₁
  intro hz
  rw [hz, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- **Real alphabet.** For `0 < x < 1` real and a nonempty interior,
`(-1)^(rows+interior) (E s_D)(1^{-x}) > 0`. -/
theorem discrete_negative_euler_pos_real {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty) {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < (-1 : ℝ) ^ (numRows D + (southeastInterior D).card) *
      specAlgReal (-x) (Edd (cellSchur D)) :=
  discrete_negative_euler_posOver hD hI hN hx₀ hx₁

/-- The real Euler value at the negative alphabet is nonzero for a nonempty interior. -/
theorem discrete_negative_euler_ne_zero_real {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty) {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) : specAlgReal (-x) (Edd (cellSchur D)) ≠ 0 :=
  discrete_negative_euler_ne_zeroOver hD hI hN hx₀ hx₁

/-- The quadratic Euler evaluation has the same strict sign as the Schur function. -/
theorem discrete_negative_euler_pos {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty) {x : ℚ}
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < (-1 : ℚ) ^ (numRows D + (southeastInterior D).card) *
      specAlg (-x) (Edd (cellSchur D)) :=
  discrete_negative_euler_posOver hD hI hN hx₀ hx₁

/-- The Euler value at the negative alphabet is nonzero for a nonempty discrete interior. -/
theorem discrete_negative_euler_ne_zero {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty) {x : ℚ}
    (hx₀ : 0 < x) (hx₁ : x < 1) : specAlg (-x) (Edd (cellSchur D)) ≠ 0 :=
  discrete_negative_euler_ne_zeroOver hD hI hN hx₀ hx₁

/-- The two signatures of mixed activity are supplied by actual discrete geometry. -/
theorem discrete_weighted_activity {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty) {p ρ : ℚ}
    (hp : p ≠ 0) (hx₀ : 0 < ρ / p) (hx₁ : ρ / p < 1) :
    powerSumSpecialize (ρ / p) (cellSchur D) ≠ 0 ∧
      ∃ α β : ℚ, α ≠ 0 ∧
        (mixedOp p ρ 1)^[D.card - 2] (cellSchur D) = C α * hPos 2 + C β * hPos 1 ^ 2 := by
  have ht : (southeastInterior (transpose D)).Nonempty := by
    rw [southeastInterior_transpose]
    exact hN.image _
  have hDt := isConnectedSkew_transpose hD
  have hIt := (discreteInterior_transpose D).mpr hI
  have h1 := discrete_negative_specialization_ne_zero hDt hIt hx₀ hx₁
  have h2 := discrete_negative_euler_ne_zero hDt hIt ht hx₀ hx₁
  rw [specAlg_apply, ← neg_div] at h1 h2
  exact cellSchur_activity_of_negative hD ((by decide : 2 ≤ 4).trans
    (four_le_card_of_interior hD.1 hN)) p ρ hp h1 h2

/-- The last mixed mode-one iterate is nonzero on every discrete-interior outer. -/
theorem discrete_weighted_terminal_ne_zero {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) {p ρ : ℚ}
    (hp : p ≠ 0) (hx₀ : 0 < ρ / p) (hx₁ : ρ / p < 1) :
    (mixedOp p ρ 1)^[D.card] (cellSchur D) ≠ 0 := by
  rw [mixedOp_iterate_terminal hp (isWeightedHomogeneous_cellSchur hD.1)]
  have hf : (D.card.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero D.card
  exact C_ne_zero.mpr (mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hp))
    (discrete_mixed_terminal_specialization hD hI hp hx₀ hx₁))

end

end SkewMarkedFactor
