/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewMarkedFactor/DiscreteNegative.lean (discrete recovery)
import SkewMarkedFactor.IntervalExpansion
import SkewMarkedFactor.DiscreteSpecialization
import SkewMarkedFactor.DiscreteWeighted

/-!
# Signs of specialized interval polynomials

«Discrete interiors at a common period» (`sec:discrete`, `lem:negative-specialization`).
-/

namespace SkewMarkedFactor

open SkewGluing MvPolynomial

noncomputable section

/-- The remaining rows, with their left gaps, have positive lengths and binary gaps; a
unit gap meets rows of size at least two. -/
def BinaryProfile : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | r, (g, u) :: l => g ≤ 1 ∧ g < r ∧ g < u ∧ BinaryProfile u l

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Differs from the paper's route.** The sign-adjusted interval expansion recurses on
its first gap, rather than grouping all zero-gap contractions before summing.  Defined over
any ordered field, so the rational and real alphabets share it. -/
def signedIntervalSpecialization (x : K) (r : ℕ) : List (ℕ × ℕ) → K
  | [] => x * fractionalMoment x (r - 1)
  | (g, u) :: l =>
    if g = 0 then
      x * fractionalMoment x (r - 1) * signedIntervalSpecialization x u l +
        signedIntervalSpecialization x (r + u) l
    else x * (signedIntervalSpecialization x (r + u - 1) l -
      fractionalMoment x (r - 1) * signedIntervalSpecialization x u l)

private theorem binaryProfile_mono {r s : ℕ} {l : List (ℕ × ℕ)} (h : BinaryProfile r l)
    (hrs : r ≤ s) : BinaryProfile s l := by
  cases l with
  | nil => trivial
  | cons gu l =>
    obtain ⟨g, u⟩ := gu
    exact ⟨h.1, h.2.1.trans_le hrs, h.2.2⟩

/-- Positivity follows by the normalized ratio comparison for initial row lengths. -/
theorem signed_interval_specialization_pos {x : K} (hx₀ : 0 < x) (hx₁ : x < 1)
    (l : List (ℕ × ℕ)) :
    (∀ r, 0 < r → BinaryProfile r l → 0 < signedIntervalSpecialization x r l) ∧
    (∀ r s, 0 < r → r ≤ s → BinaryProfile r l →
      fractionalMoment x (s - 1) / fractionalMoment x (r - 1) *
        signedIntervalSpecialization x r l ≤ signedIntervalSpecialization x s l) := by
  let m := fractionalMoment x
  have hm (n : ℕ) : 0 < m n := fractionalMoment_pos hx₁ n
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
    refine ⟨fun r _ _ => mul_pos hx₀ (hm _), ?_⟩
    intro r s _ _ _
    change m (s - 1) / m (r - 1) * (x * m (r - 1)) ≤ x * m (s - 1)
    rw [mul_left_comm, div_mul_cancel₀ _ (hm _).ne']
  | cons gu l ih =>
    obtain ⟨g, u⟩ := gu
    obtain ⟨ih₁, ih₂⟩ := ih
    constructor
    · intro r hr hprof
      obtain ⟨hg, hgr, hgu, hu⟩ := hprof
      have hup : 0 < u := by omega
      have hp := ih₁ u hup hu
      by_cases hz : g = 0
      · simp only [signedIntervalSpecialization, hz, ite_true]
        exact add_pos (mul_pos (mul_pos hx₀ (hm _)) hp)
          (ih₁ (r + u) (by omega) (binaryProfile_mono hu (by omega)))
      · simp only [signedIntervalSpecialization, hz, ite_false]
        apply mul_pos hx₀
        have hrat : m (r - 1) < m (r + u - 1 - 1) / m (u - 1) := by
          have e := (fractionalMoment_ratio hx₀ hx₁ (r - 2)) (show 0 < u - 1 by omega)
          change m (0 + (r - 2) + 1) / m 0 < m ((u - 1) + (r - 2) + 1) / m (u - 1) at e
          rw [show m 0 = 1 from rfl, div_one,
            show 0 + (r - 2) + 1 = r - 1 by omega,
            show (u - 1) + (r - 2) + 1 = r + u - 1 - 1 by omega] at e
          exact e
        exact sub_pos.mpr ((mul_lt_mul_of_pos_right hrat hp).trans_le
          (ih₂ u (r + u - 1) hup (by omega) hu))
    · intro r s hr hrs hprof
      obtain ⟨hg, hgr, hgu, hu⟩ := hprof
      have hup : 0 < u := by omega
      let R := m (s - 1) / m (r - 1)
      have he : R * m (r - 1) = m (s - 1) := div_mul_cancel₀ _ (hm _).ne'
      have haux (t : ℕ) (ht : u ≤ r + t) :
          R * signedIntervalSpecialization x (r + t) l ≤
            signedIntervalSpecialization x (s + t) l := by
        have hc := ih₂ (r + t) (s + t) (by omega) (by omega) (binaryProfile_mono hu ht)
        have hp := ih₁ (r + t) (by omega) (binaryProfile_mono hu ht)
        exact (mul_le_mul_of_nonneg_right (ratio hr hrs (t := t)) hp.le).trans hc
      by_cases hz : g = 0
      · have hh := haux u (by omega)
        simp only [signedIntervalSpecialization, hz, ite_true]
        change R * _ ≤ _
        linarith only [hh, congrArg (fun c => x * c * signedIntervalSpecialization x u l) he,
          show R * (x * m (r - 1) * signedIntervalSpecialization x u l +
            signedIntervalSpecialization x (r + u) l) =
            x * (R * m (r - 1)) * signedIntervalSpecialization x u l +
              R * signedIntervalSpecialization x (r + u) l by ring]
      · have hh := haux (u - 1) (by omega)
        rw [show r + (u - 1) = r + u - 1 by omega,
          show s + (u - 1) = s + u - 1 by omega] at hh
        have hh := mul_le_mul_of_nonneg_left hh hx₀.le
        simp only [signedIntervalSpecialization, hz, ite_false]
        change R * _ ≤ _
        linarith only [hh, congrArg (fun c => x * c * signedIntervalSpecialization x u l) he,
          show R * (x * (signedIntervalSpecialization x (r + u - 1) l -
            m (r - 1) * signedIntervalSpecialization x u l)) =
            x * (R * signedIntervalSpecialization x (r + u - 1) l) -
              x * (R * m (r - 1)) * signedIntervalSpecialization x u l by ring]

/-- Complete generators after the negative fractional specialization. -/
def negComplete (x : K) : ℕ → K
  | 0 => 1
  | n + 1 => -x * fractionalMoment x n

theorem specAlgOver_hPos_negComplete [Algebra ℚ K] (x : K) (r : ℕ) :
    specAlgOver (-x) (hPos r) = negComplete x r := by
  cases r with
  | zero => simp [negComplete, hPos_zero]
  | succ n => exact specAlgOver_hPos_negative x n

/-- Cut or join the first seam, recording its factor when joined. -/
def intervalFold {R : Type*} [CommRing R] (H : ℕ → R) (r : ℕ) : List (ℕ × ℕ) → R
  | [] => H r
  | (g, u) :: l => H r * intervalFold H u l - H g * intervalFold H (r + u - g) l

/-- The sum of the gaps, counting the unit gaps when the profile is binary. -/
def unitGaps (l : List (ℕ × ℕ)) : ℕ := (l.map Prod.fst).sum

omit [IsStrictOrderedRing K] in
/-- The sign-adjusted recurrence evaluates the signed interval fold. -/
theorem intervalFold_sign (x : K) (l : List (ℕ × ℕ)) :
    ∀ r, 0 < r → BinaryProfile r l →
      signedIntervalSpecialization x r l =
        (-1) ^ (l.length + 1 + unitGaps l) * intervalFold (negComplete x) r l := by
  induction l with
  | nil =>
    intro r hr _
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp [signedIntervalSpecialization, intervalFold, negComplete, unitGaps]
  | cons gu l ih =>
    obtain ⟨g, u⟩ := gu
    intro r hr h
    obtain ⟨hg, hgr, hgu, hu⟩ := h
    have hup : 0 < u := by omega
    have hn : 0 < r + u - g := by omega
    have hnu := ih u hup hu
    have hm := ih (r + u - g) hn (binaryProfile_mono hu (by omega))
    have hg' : g = 0 ∨ g = 1 := by omega
    have hr' : negComplete x r = -x * fractionalMoment x (r - 1) := by
      cases r with
      | zero => omega
      | succ i => simp [negComplete]
    rcases hg' with rfl | rfl
    · simp only [Nat.sub_zero] at hm
      rw [signedIntervalSpecialization, ite_eq_left rfl, intervalFold, hr', negComplete, hnu, hm]
      have he : ((0, u) :: l).length + 1 + unitGaps ((0, u) :: l) =
          (l.length + 1 + unitGaps l) + 1 := by simp [unitGaps]; omega
      rw [he, pow_succ, Nat.sub_zero]
      ring
    · rw [signedIntervalSpecialization, ite_eq_right one_ne_zero, intervalFold, hr', negComplete,
        fractionalMoment, mul_one, hnu, hm]
      have he : ((1, u) :: l).length + 1 + unitGaps ((1, u) :: l) =
          (l.length + 1 + unitGaps l) + 2 := by simp [unitGaps]; omega
      rw [he, pow_add]
      ring

private def profileGap {n : ℕ} (P : Profile n) (j : ℕ) :=
  if h : j < n then P.g ⟨j, h⟩ else 0

private def profileRow {n : ℕ} (P : Profile n) (j : ℕ) :=
  if h : j ≤ n then P.r ⟨j, by omega⟩ else 0

private def profileTail {n : ℕ} (P : Profile n) (j : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => (profileGap P j, profileRow P (j + 1)) :: profileTail P (j + 1) k

private theorem profileTail_length {n : ℕ} (P : Profile n) (j k : ℕ) :
    (profileTail P j k).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [profileTail, ih]

private theorem profileTail_unitGaps {n : ℕ} (P : Profile n) (j k : ℕ) :
    unitGaps (profileTail P j k) = ∑ i ∈ Finset.range k, profileGap P (j + i) := by
  induction k generalizing j with
  | zero => simp [unitGaps, profileTail]
  | succ k ih =>
    change profileGap P j + unitGaps (profileTail P (j + 1) k) = _
    rw [ih, Finset.sum_range_succ']
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem card_interior_eq_gaps {n : ℕ} (P : Profile n) :
    (southeastInterior P.cells).card = ∑ j ∈ Finset.range n, profileGap P j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℤ × ℤ => x.1.toNat)
    (t := Finset.range n) ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have he : ((southeastInterior P.cells).filter fun x => x.1.toNat = j) =
        (southeastInterior P.cells).filter (fun x => x.1 = (j : ℤ)) := by
      ext x
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hx, hjx⟩ <;>
        exact ⟨hx, by have := (row_lt_of_mem_southeastInterior P hx).1; omega⟩
    rw [he]
    simpa [profileGap, hj'] using card_southeastInterior_row P ⟨j, hj'⟩
  · intro x hx
    change x ∈ southeastInterior P.cells at hx
    apply Finset.mem_range.mpr
    change x.1.toNat < n
    have := row_lt_of_mem_southeastInterior P hx
    omega

private theorem profileTail_binary {n : ℕ} (P : Profile n)
    (hP : ∀ i : Fin n, P.g i ≤ 1) (j k : ℕ) (hjk : j + k ≤ n) :
    BinaryProfile (profileRow P j) (profileTail P j k) := by
  induction k generalizing j with
  | zero => trivial
  | succ k ih =>
    have hj : j < n := by omega
    have h₁ : j ≤ n := hj.le
    have h₂ : j + 1 ≤ n := by omega
    refine ⟨?_, ?_, ?_, ih (j+1) (by omega)⟩
    · simpa [profileGap, hj] using hP ⟨j, hj⟩
    · simpa [profileGap, profileRow, hj, h₁] using P.g_lt_castSucc ⟨j, hj⟩
    · simpa [profileGap, profileRow, hj, h₂] using P.g_lt_succ ⟨j, hj⟩

private theorem map_intervalTerm {R : Type*} [CommRing R] (φ : Lambda →+* R)
    (A : ℕ → ℕ → Lambda) (i j : ℕ) {k : ℕ} (S : Fin k → Bool) :
    φ (intervalTerm A i j S) = intervalTerm (fun a b => φ (A a b)) i j S := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    simp only [intervalTerm]
    split_ifs <;> simp only [map_mul, map_neg, ih]

private theorem intervalFold_profile {n : ℕ} {R : Type*} [CommRing R]
    (P : Profile n) (φ : Lambda →+* R) (H : ℕ → R) (hH : ∀ r, φ (hPos r) = H r)
    (i j k : ℕ) (hij : i ≤ j) (hjk : j + k ≤ n) :
    (∑ S : Fin k → Bool,
      intervalTerm (fun a b => φ (indexedEntry (jtMatrix P.xi P.zeta) a b)) i j S) =
      intervalFold H
        (P.xi ⟨i, by omega⟩ - P.zeta ⟨j, by omega⟩).toNat (profileTail P j k) := by
  have hent (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
      φ (indexedEntry (jtMatrix P.xi P.zeta) a b) =
        φ (hh (P.xi ⟨a, by omega⟩ - P.zeta ⟨b, by omega⟩)) := by
    simp [indexedEntry, jtMatrix, Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb]
  have hnon (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
      φ (indexedEntry (jtMatrix P.xi P.zeta) a b) =
        H (P.xi ⟨a, by omega⟩ - P.zeta ⟨b, by omega⟩).toNat := by
    rw [hent _ _ (by omega) hb]
    conv_lhs => rw [← Int.toNat_of_nonneg
      (jtMatrix_interval_index_pos P ⟨a, by omega⟩ ⟨b, by omega⟩ hab).le]
    rw [hh_natCast, hH]
  induction k generalizing i j with
  | zero =>
    simp [intervalTerm, intervalFold, profileTail, hnon i j hij (by omega)]
  | succ k ih =>
    have hj : j < n := by omega
    let z : Fin n := ⟨j, hj⟩
    rw [interval_sum_succ, ih (j + 1) (j + 1) (by omega) (by omega) hent hnon,
      ih i (j + 1) (by omega) (by omega) hent hnon, hnon i j hij (by omega),
      hent (j + 1) j (by omega) (by omega)]
    have hg := P.xi_succ_sub_zeta_castSucc z
    have hz := P.zeta_castSucc z
    have hcol := P.xi_sub_zeta z.succ
    change P.xi ⟨j + 1, _⟩ - P.zeta ⟨j, _⟩ = _ at hg
    change P.zeta ⟨j, _⟩ = P.zeta ⟨j + 1, _⟩ + (P.r ⟨j + 1, _⟩ : ℤ) - P.g z at hz
    change P.xi ⟨j + 1, _⟩ - P.zeta ⟨j + 1, _⟩ = _ at hcol
    rw [hg, hh_natCast, hH, hcol, Int.toNat_natCast]
    simp only [profileTail, profileGap, profileRow, dite_eq_left hj,
      dite_eq_left (show j + 1 ≤ n by omega), intervalFold]
    have he : (P.xi ⟨i, by omega⟩ - P.zeta ⟨j + 1, by omega⟩).toNat =
        (P.xi ⟨i, by omega⟩ - P.zeta ⟨j, by omega⟩).toNat +
          P.r ⟨j + 1, by omega⟩ - P.g z := by
      have hp := jtMatrix_interval_index_pos P ⟨i, by omega⟩ ⟨j, by omega⟩ hij
      omega
    rw [he]
    rfl

private theorem map_cellSchur_intervalFold_profile {R : Type*} [CommRing R]
    {D : Diagram} (hD : IsConnectedSkew D) (hI : DiscreteInterior D)
    (φ : Lambda →+* R) (H : ℕ → R) (hH : ∀ r, φ (hPos r) = H r) :
    φ (cellSchur D) = intervalFold H (profileRow (cellProfile D).2 0)
      (profileTail (cellProfile D).2 0 (cellProfile D).1) := by
  let P := (cellProfile D).2
  let n := (cellProfile D).1
  have hr : profileRow P 0 = P.r 0 := by simp [profileRow]
  have he := intervalFold_profile P φ H hH 0 0 n (by omega) (by omega)
  change _ = intervalFold H (P.xi 0 - P.zeta 0).toNat (profileTail P 0 n) at he
  rw [P.xi_sub_zeta, Int.toNat_natCast, ← hr] at he
  rw [discrete_interval_expansion hD hI, map_sum]
  simpa only [map_intervalTerm] using he

private theorem profileTail_getElem {n : ℕ} (P : Profile n) (j k : ℕ) (i : Fin k) :
    (profileTail P j k)[i.val]'(by rw [profileTail_length]; exact i.isLt) =
      (profileGap P (j + i.val), profileRow P (j + i.val + 1)) := by
  induction k generalizing j with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun a => ?_) i
    · simp [profileTail]
    · simp only [profileTail, Fin.val_succ, List.getElem_cons_succ]
      rw [ih (j+1) a]
      simp [Nat.add_left_comm, Nat.add_comm]

/-- A middle row flanked by two unit gaps has at least three cells. -/
def UnitGapMiddle (l : List (ℕ × ℕ)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < l.length),
    (l[i]'(by omega)).1 = 1 → (l[i + 1]).1 = 1 → 3 ≤ (l[i]'(by omega)).2

/-- The interval fold of the actual diagram, with the restrictions for Hall activity and with
the sum of the gaps equal to the interior area. -/
theorem exists_cellSchur_hallFold {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) :
    ∃ r l, 0 < r ∧ BinaryProfile r l ∧ UnitGapMiddle l ∧
      unitGaps l = (southeastInterior D).card ∧ cellSchur D = intervalFold hPos r l := by
  let P := (cellProfile D).2
  let n := (cellProfile D).1
  let l := profileTail P 0 n
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have hIP : DiscreteInterior P.cells := by
    rw [hv, discreteInterior_translate] at hI
    exact hI
  obtain ⟨hg, hm⟩ := (discreteInterior_cells_iff P).mp hIP
  have hr : profileRow P 0 = P.r 0 := by simp [profileRow]
  refine ⟨profileRow P 0, l, hr.symm ▸ P.r_pos 0,
    profileTail_binary P hg 0 n (by omega), ?_, ?_,
    map_cellSchur_intervalFold_profile hD hI (RingHom.id Lambda) hPos (by intro; rfl)⟩
  · intro i hi h₁ h₂
    have hlen : l.length = n := profileTail_length P 0 n
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, by omega⟩
    have ha := profileTail_getElem P 0 n a
    have hb := profileTail_getElem P 0 n b
    change l[i]'(by omega) = _ at ha
    change l[i+1]'(by omega) = _ at hb
    rw [ha] at h₁ ⊢
    rw [hb] at h₂
    have gap (j : Fin n) : profileGap P j.val = P.g j := by
      unfold profileGap
      rw [dite_eq_left (show j.val < (cellProfile D).1 from j.isLt)]
    have hga : P.g a = 1 := by simpa only [zero_add, gap a] using h₁
    have hgb : P.g b = 1 := by simpa only [zero_add, gap b] using h₂
    change 3 ≤ profileRow P (0 + i + 1)
    rw [zero_add, profileRow, dite_eq_left (show i + 1 ≤ n by omega)]
    exact hm a b rfl hga hgb
  · have hgap : (southeastInterior D).card = (southeastInterior P.cells).card := by
      conv_lhs => rw [hv, southeastInterior_translate]
      exact Finset.card_image_of_injective _ (add_left_injective _)
    change unitGaps (profileTail P 0 n) = _
    rw [profileTail_unitGaps, hgap, card_interior_eq_gaps]
    simp only [zero_add, n]

/-- Read the interval fold on the actual connected diagram in any coefficient ring. -/
theorem exists_cellSchur_intervalFold {R : Type*} [CommRing R]
    {D : Diagram} (hD : IsConnectedSkew D) (hI : DiscreteInterior D)
    (φ : Lambda →+* R) (H : ℕ → R) (hH : ∀ r, φ (hPos r) = H r) :
    ∃ r l, 0 < r ∧ BinaryProfile r l ∧
      ((southeastInterior D).Nonempty → l ≠ []) ∧
      l.length + 1 + unitGaps l = numRows D + (southeastInterior D).card ∧
      φ (cellSchur D) = intervalFold H r l := by
  let P := (cellProfile D).2
  let n := (cellProfile D).1
  let l := profileTail P 0 n
  have hb := profileTail_binary P ((discreteInterior_iff_profile hD).mp hI).1 0 n (by omega)
  have hr : profileRow P 0 = P.r 0 := by simp [profileRow]
  refine ⟨profileRow P 0, l, hr.symm ▸ P.r_pos 0, hb, ?_, ?_, ?_⟩
  · intro hne hl
    have hn : n = 0 := (profileTail_length P 0 n).symm.trans (congrArg List.length hl)
    obtain ⟨v, hv⟩ := hD.exists_translate_cells
    rw [hv, southeastInterior_translate] at hne
    obtain ⟨y, hy, -⟩ := Finset.mem_image.mp hne.choose_spec
    have hlt := (row_lt_of_mem_southeastInterior P hy).2
    have hpos := (row_lt_of_mem_southeastInterior P hy).1
    exact (by change n = 0 at hn; omega : False)
  · obtain ⟨v, hv⟩ := hD.exists_translate_cells
    have hrows : n + 1 = numRows D := (cellProfile_spec hD).1
    have hgap : (southeastInterior D).card = (southeastInterior P.cells).card := by
      conv_lhs => rw [hv, southeastInterior_translate]
      exact Finset.card_image_of_injective _ (add_left_injective _)
    change (profileTail P 0 n).length + 1 + unitGaps (profileTail P 0 n) = _
    rw [profileTail_length, hrows, profileTail_unitGaps, hgap, card_interior_eq_gaps]
    simp only [zero_add, n]
  · exact map_cellSchur_intervalFold_profile hD hI φ H hH

/-- An actual discrete connected diagram of area at least two gives a fold
whose first row has length at least two or whose tail is nonempty. -/
theorem exists_cellSchur_intervalFold_area_two {R : Type*} [CommRing R]
    {D : Diagram} (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (harea : 2 ≤ D.card)
    (φ : Lambda →+* R) (H : ℕ → R) (hH : ∀ r, φ (hPos r) = H r) :
    ∃ r l, 0 < r ∧ BinaryProfile r l ∧ (2 ≤ r ∨ l ≠ []) ∧
      l.length + 1 + unitGaps l = numRows D + (southeastInterior D).card ∧
      φ (cellSchur D) = intervalFold H r l := by
  let P := (cellProfile D).2
  let n := (cellProfile D).1
  let l := profileTail P 0 n
  have hb := profileTail_binary P ((discreteInterior_iff_profile hD).mp hI).1 0 n (by omega)
  have hr : profileRow P 0 = P.r 0 := by simp [profileRow]
  refine ⟨profileRow P 0, l, hr.symm ▸ P.r_pos 0, hb, ?_, ?_, ?_⟩
  · by_cases hl : l = []
    · left
      have hn : n = 0 := (profileTail_length P 0 n).symm.trans (congrArg List.length hl)
      obtain ⟨v, hv⟩ := hD.exists_translate_cells
      have hcard : D.card = P.cells.card := by
        conv_lhs => rw [hv]
        exact Finset.card_image_of_injective _ (add_left_injective _)
      have hfilter : P.cells.filter (fun x => x.1 = 0) = P.cells := by
        apply Finset.filter_eq_self.mpr
        intro x hx
        have hrow := Profile.row_of_mem_cells hx
        change 0 ≤ x.1 ∧ x.1 ≤ n at hrow
        omega
      have hrowcard := P.card_cells_row 0
      simp only [Fin.val_zero, Nat.cast_zero] at hrowcard
      rw [hfilter] at hrowcard
      rw [hr, ← hrowcard, ← hcard]
      exact harea
    · exact Or.inr hl
  · obtain ⟨v, hv⟩ := hD.exists_translate_cells
    have hrows : n + 1 = numRows D := (cellProfile_spec hD).1
    have hgap : (southeastInterior D).card = (southeastInterior P.cells).card := by
      conv_lhs => rw [hv, southeastInterior_translate]
      exact Finset.card_image_of_injective _ (add_left_injective _)
    change (profileTail P 0 n).length + 1 + unitGaps (profileTail P 0 n) = _
    rw [profileTail_length, hrows, profileTail_unitGaps, hgap, card_interior_eq_gaps]
    simp only [zero_add, n]
  · exact map_cellSchur_intervalFold_profile hD hI φ H hH

/-- The sign of the Schur function at the negative fractional alphabet is
`(-1)^(rows+interior)`, over any ordered `ℚ`-field. -/
theorem discrete_negative_specialization_posOver [Algebra ℚ K] {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) {x : K} (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < (-1 : K) ^ (numRows D + (southeastInterior D).card) *
      specAlgOver (-x) (cellSchur D) := by
  obtain ⟨r, l, hr, hb, -, he, hspec⟩ :=
    exists_cellSchur_intervalFold hD hI (specHomOver (-x)) (negComplete x)
      (specAlgOver_hPos_negComplete x)
  have hs := (signed_interval_specialization_pos hx₀ hx₁ l).1 r hr hb
  rw [intervalFold_sign x l r hr hb, he, ← hspec] at hs
  exact hs

/-- The negative-alphabet specialization does not vanish, over any ordered `ℚ`-field. -/
theorem discrete_negative_specialization_ne_zeroOver [Algebra ℚ K] {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) {x : K} (hx₀ : 0 < x) (hx₁ : x < 1) :
    specAlgOver (-x) (cellSchur D) ≠ 0 := by
  have hs := discrete_negative_specialization_posOver hD hI hx₀ hx₁
  intro hz
  rw [hz, mul_zero] at hs
  exact lt_irrefl _ hs

/-- **Real alphabet.** For `0 < x < 1` real, `(-1)^(rows+interior) s_D(1^{-x}) > 0`. -/
theorem discrete_negative_specialization_pos_real {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < (-1 : ℝ) ^ (numRows D + (southeastInterior D).card) * specAlgReal (-x) (cellSchur D) :=
  discrete_negative_specialization_posOver hD hI hx₀ hx₁

/-- The real negative-alphabet specialization of `s_D` does not vanish. -/
theorem discrete_negative_specialization_ne_zero_real {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    specAlgReal (-x) (cellSchur D) ≠ 0 :=
  discrete_negative_specialization_ne_zeroOver hD hI hx₀ hx₁

/-- The sign of the Schur function at the negative fractional alphabet is `(-1)^(rows+interior)`. -/
theorem discrete_negative_specialization_pos {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) {x : ℚ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < (-1 : ℚ) ^ (numRows D + (southeastInterior D).card) * specAlg (-x) (cellSchur D) :=
  discrete_negative_specialization_posOver hD hI hx₀ hx₁

/-- In particular, the actual negative-alphabet specialization does not vanish. -/
theorem discrete_negative_specialization_ne_zero {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) {x : ℚ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    specAlg (-x) (cellSchur D) ≠ 0 :=
  discrete_negative_specialization_ne_zeroOver hD hI hx₀ hx₁

/-- A discrete-interior outer has a nonzero mixed terminal specialization. The transpose and
the physical involution convert negative-alphabet nonvanishing to the needed positive value. -/
theorem discrete_mixed_terminal_specialization {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) {p ρ : ℚ} (hp : p ≠ 0)
    (hx₀ : 0 < ρ / p) (hx₁ : ρ / p < 1) :
    powerSumSpecialize (ρ / p) (cellSchur D) ≠ 0 := by
  have hcard : (transpose D).card = D.card := Finset.card_image_of_injective _
    (fun _ _ eq => by simpa only [Prod.swap_swap] using congrArg Prod.swap eq)
  have hs : schurInvolution (cellSchur (transpose D)) = cellSchur D := by
    rw [cellSchur_transpose, schurInvolution_involutive]
  have hf := isWeightedHomogeneous_cellSchur (isConnectedSkew_transpose hD).1
  rw [hcard] at hf
  have hneg := discrete_negative_specialization_ne_zero (isConnectedSkew_transpose hD)
    ((discreteInterior_transpose D).mpr hI) hx₀ hx₁
  change powerSumSpecialize (-(ρ / p)) (cellSchur (transpose D)) ≠ 0 at hneg
  rw [← neg_div] at hneg
  have he := iter_mixedOp_omega p ρ D.card (cellSchur (transpose D))
  rw [hs, mixedOp_iterate_terminal hp hf, omega_C, ← map_mul] at he
  intro hz
  rw [mixedOp_iterate_terminal hp (isWeightedHomogeneous_cellSchur hD.1), hz,
    mul_zero, map_zero] at he
  refine (C_ne_zero.mpr ?_) he.symm
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero
    (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero D.card) (pow_ne_zero _ hp)) hneg)

end

end SkewMarkedFactor
