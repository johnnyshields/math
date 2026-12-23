/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Defs

/-!
# Repetition of the cuts

Cyclic column periods and join periodicity (`sec:repetition`, `prop:cutoff`, `lem:joins`).
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings Finset MvPolynomial

/-! ### Switch set, support, and first supported change -/

section SwitchDefs

open Classical in
/-- The sampled switch set `S = {a ∈ (0, m) : c_{da} ≠ f_{da}}`. -/
noncomputable def switchSet (m : ℕ) (P Q : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 m).filter (fun a => (a ∈ P) ≠ (a ∈ Q))

open Classical in
/-- The gcd `g = gcd(m, S)` of the weight `m` and the sampled switch set. -/
noncomputable def switchGcd (m : ℕ) (P Q : Finset ℕ) : ℕ :=
  Nat.gcd m ((switchSet m P Q).gcd id)

/-- Displacement `0 < a < m` is supported by `sampleR m P Q`. -/
def IsSupported (m : ℕ) (P Q : Finset ℕ) (a : ℕ) : Prop :=
  ∃ ha : a < m, 0 < a ∧ sampleR m P Q ⟨a, ha⟩ ≠ 0

/-- Column `i` is preserved under shift `a` on its overlap `j + a < m`. -/
def PreservesCol (d m : ℕ) (F : Finset ℕ) (i a : ℕ) : Prop :=
  ∀ j, j + a < m → colDelta d F i j a = 0

/-- Every off-grid column `1 ≤ i < d` is preserved under shift `a`. -/
def PreservesAllCols (d m : ℕ) (F : Finset ℕ) (a : ℕ) : Prop :=
  ∀ i, 0 < i → i < d → PreservesCol d m F i a

/-- `k` is the least supported displacement that fails to preserve all off-grid columns. -/
def IsFirstSupportedChange (d m : ℕ) (F G' : Finset ℕ) (k : ℕ) : Prop :=
  IsSupported m (sampleCuts d m F) (sampleCuts d m G') k ∧
    ¬ PreservesAllCols d m F k ∧
    ∀ a, a < k → IsSupported m (sampleCuts d m F) (sampleCuts d m G') a →
      PreservesAllCols d m F a

theorem mem_switchSet {m : ℕ} {P Q : Finset ℕ} {a : ℕ} :
    a ∈ switchSet m P Q ↔ 0 < a ∧ a < m ∧ ((a ∈ P) ≠ (a ∈ Q)) := by
  simp only [switchSet, Finset.mem_filter, Finset.mem_Ioo]; tauto

theorem isSupported_mono_zero {m : ℕ} {P Q : Finset ℕ} {a : ℕ}
    (h : IsSupported m P Q a) : 0 < a ∧ a < m := ⟨h.2.1, h.1⟩

end SwitchDefs

/-! ### Linear coefficients of `sampleU` and `sampleR` -/

section LinearCoeffs

private theorem constantCoeff_eq_coeff_zero (p : GridRing) :
    MvPolynomial.constantCoeff p = p.coeff 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n _ =>
    rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, mul_comm, MvPolynomial.coeff_X_mul']
    simp

private noncomputable def linCoef (i : ℕ) (p : GridRing) : ℚ :=
  MvPolynomial.constantCoeff (MvPolynomial.pderiv i p)

private theorem linCoef_eq_coeff (i : ℕ) (p : GridRing) :
    linCoef i p = p.coeff (Finsupp.single i 1) := by
  unfold linCoef
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero,
      MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, ite_eq_right (fun h => by
        have := congrArg (fun f : ℕ →₀ ℕ => f i) h; simp at this)]
  | add p q hp hq =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | mul_X p n _ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, MvPolynomial.constantCoeff_X]
    simp only [zero_mul, add_zero]
    rw [mul_comm p (MvPolynomial.X n), MvPolynomial.coeff_X_mul']
    by_cases hni : n = i
    · subst hni; simp [constantCoeff_eq_coeff_zero]
    · simp [hni]

private theorem linCoef_one (i : ℕ) : linCoef i 1 = 0 := by
  unfold linCoef
  rw [← MvPolynomial.C_1, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero]

private theorem linCoef_mul (i : ℕ) (p q : GridRing) :
    linCoef i (p * q) =
      MvPolynomial.constantCoeff p * linCoef i q + MvPolynomial.constantCoeff q * linCoef i p := by
  unfold linCoef
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

private theorem linCoef_X (i l : ℕ) :
    linCoef i (MvPolynomial.X l : GridRing) = if l = i then 1 else 0 := by
  unfold linCoef
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : l = i
  · subst h; simp
  · simp [h]

private theorem constantCoeff_uSeries (P : Finset ℕ) (j : ℕ) :
    MvPolynomial.constantCoeff (uSeries (fun l => (MvPolynomial.X l : GridRing)) P j) =
      if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [uSeries_zero, map_one]; simp
  · simp only [hj.ne', ite_false]
    by_cases hjP : j ∈ P
    · rw [uSeries_of_mem _ hj hjP, map_neg, map_sum, Finset.sum_eq_zero, neg_zero]
      intro l _
      rw [map_mul, MvPolynomial.constantCoeff_X, zero_mul]
    · rw [uSeries_of_notMem _ hj hjP, map_zero]

private theorem linCoef_uSeries (P : Finset ℕ) (i j : ℕ) (hj : 0 < j) :
    linCoef i (uSeries (fun l => (MvPolynomial.X l : GridRing)) P j) =
      if j = i ∧ i ∈ P then -1 else 0 := by
  by_cases hjP : j ∈ P
  · rw [uSeries_of_mem _ hj hjP]; unfold linCoef; rw [map_neg, map_neg, map_sum, map_sum]
    have hterm : ∀ l ∈ Finset.Ioc 0 j,
        MvPolynomial.constantCoeff (MvPolynomial.pderiv i ((MvPolynomial.X l : GridRing) *
          uSeries (fun k => (MvPolynomial.X k : GridRing)) P (j - l))) =
          if l = i ∧ j = l then 1 else 0 := by
      intro l hl; have hl' := Finset.mem_Ioc.mp hl
      change linCoef i ((MvPolynomial.X l : GridRing) *
        uSeries (fun k => (MvPolynomial.X k : GridRing)) P (j - l)) = _
      rw [linCoef_mul, MvPolynomial.constantCoeff_X, zero_mul, zero_add,
        constantCoeff_uSeries, linCoef_X]
      by_cases h1 : l = i <;> by_cases h2 : j = l
      · subst h1; subst h2; simp
      · subst h1
        have hne : j - l ≠ 0 := by omega
        simp [h2, hne]
      · simp [h1]
      · simp [h1]
    rw [Finset.sum_congr rfl hterm]
    by_cases hji : j = i
    · subst hji
      rw [Finset.sum_eq_single j (fun l _ hne => by simp [hne, Ne.symm hne])
        (fun hnot => absurd (Finset.mem_Ioc.mpr ⟨hj, le_rfl⟩) hnot)]
      simp [hjP]
    · rw [Finset.sum_eq_zero (fun l _ => by
        by_cases h : l = i ∧ j = l
        · exact absurd (h.2.trans h.1) hji
        · simp [h])]
      simp [hji]
  · rw [uSeries_of_notMem _ hj hjP]; unfold linCoef; rw [map_zero, map_zero]
    by_cases hji : j = i
    · subst hji; simp [hjP]
    · simp [hji]

/-- For `0 < i < m`, the coefficient `[X i]` of `(sampleU m P) ⟨i, hi⟩` is `-cutBit P i`. -/
theorem coeff_X_sampleU {m : ℕ} (P : Finset ℕ) {i : ℕ} (hi0 : 0 < i) (him : i < m) :
    (sampleU m P ⟨i, him⟩).coeff (Finsupp.single i 1) = -(cutBit P i : ℚ) := by
  rw [← linCoef_eq_coeff]
  change linCoef i (uSeries (fun l => (MvPolynomial.X l : GridRing)) P i) = -(cutBit P i : ℚ)
  rw [linCoef_uSeries P i i hi0]
  unfold cutBit
  by_cases hiP : i ∈ P <;> simp [hiP]

private theorem constantCoeff_sampleR {m : ℕ} (P Q : Finset ℕ) {k : ℕ} (hk : k < m) :
    MvPolynomial.constantCoeff (sampleR m P Q ⟨k, hk⟩) = if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [sampleR_zero P Q hk, map_one]; simp
  · simp only [hk0.ne', ite_false]
    have heq := congrArg (fun f : Trunc m GridRing => MvPolynomial.constantCoeff (f ⟨k, hk⟩))
      (sampleR_mul_sampleU P Q)
    have hRHS : MvPolynomial.constantCoeff (sampleU m Q ⟨k, hk⟩) = 0 := by
      change MvPolynomial.constantCoeff (uSeries (fun l => (MvPolynomial.X l : GridRing)) Q k) = 0
      rw [constantCoeff_uSeries]; simp [hk0.ne']
    rw [hRHS] at heq
    simp only [tMul, map_sum] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))] at heq
    have hrest : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
        MvPolynomial.constantCoeff (if h : j.val ≤ k then
          sampleR m P Q ⟨k - j.val, by omega⟩ * sampleU m P j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj0 : 0 < j.val :=
        Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      split_ifs
      · rw [map_mul]
        have hU0 : MvPolynomial.constantCoeff (sampleU m P j) = 0 := by
          change MvPolynomial.constantCoeff
            (uSeries (fun l => (MvPolynomial.X l : GridRing)) P j.val) = 0
          rw [constantCoeff_uSeries]; simp [hj0.ne']
        rw [hU0, mul_zero]
      · exact map_zero _
    rw [hrest, add_zero, dite_eq_left (Nat.zero_le k), map_mul,
      sampleU_zero P (by omega), map_one, mul_one] at heq
    exact heq

/-- For `0 < i < m`, the coefficient `[X i]` of `(sampleR m P Q) ⟨i, hi⟩` is
`cutBit P i - cutBit Q i`. -/
theorem coeff_X_sampleR {m : ℕ} (P Q : Finset ℕ) {i : ℕ} (hi0 : 0 < i) (him : i < m) :
    (sampleR m P Q ⟨i, him⟩).coeff (Finsupp.single i 1) =
      (cutBit P i : ℚ) - (cutBit Q i : ℚ) := by
  have heq := congrArg (fun f : Trunc m GridRing => linCoef i (f ⟨i, him⟩))
    (sampleR_mul_sampleU P Q)
  have hRHS : linCoef i (sampleU m Q ⟨i, him⟩) = -(cutBit Q i : ℚ) := by
    rw [linCoef_eq_coeff, coeff_X_sampleU Q hi0 him]
  have hU_i : linCoef i (sampleU m P ⟨i, him⟩) = -(cutBit P i : ℚ) := by
    rw [linCoef_eq_coeff, coeff_X_sampleU P hi0 him]
  rw [hRHS] at heq
  simp only [tMul] at heq
  have hsum : linCoef i (∑ j : Fin m, if h : j.val ≤ i then
      sampleR m P Q ⟨i - j.val, by omega⟩ * sampleU m P j else 0) =
      ∑ j : Fin m, linCoef i (if h : j.val ≤ i then
        sampleR m P Q ⟨i - j.val, by omega⟩ * sampleU m P j else 0) := by
    unfold linCoef; rw [map_sum, map_sum]
  rw [hsum] at heq
  have himem : (⟨i, him⟩ : Fin m) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
    rw [Finset.mem_erase]
    exact ⟨fun h => hi0.ne' (congrArg Fin.val h), Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m)),
    ← Finset.add_sum_erase _ _ himem] at heq
  have hrest : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨i, him⟩,
      linCoef i (if h : j.val ≤ i then
        sampleR m P Q ⟨i - j.val, by omega⟩ * sampleU m P j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 := Finset.mem_erase.mp hj
    have hj2 := Finset.mem_erase.mp hj1.2
    have hjne0 : j.val ≠ 0 := fun h => hj2.1 (Fin.ext h)
    have hjnei : j.val ≠ i := fun h => hj1.1 (Fin.ext h)
    split_ifs with hle
    · have hsub0 : i - j.val ≠ 0 := by omega
      rw [linCoef_mul, constantCoeff_sampleR P Q (by omega)]
      simp only [hsub0, ite_false, zero_mul, zero_add]
      have hU0 : MvPolynomial.constantCoeff (sampleU m P j) = 0 := by
        change MvPolynomial.constantCoeff
          (uSeries (fun l => (MvPolynomial.X l : GridRing)) P j.val) = 0
        rw [constantCoeff_uSeries]; simp [hjne0]
      rw [hU0, zero_mul]
    · exact linCoef_one i |> fun _ => by unfold linCoef; simp
  rw [hrest, add_zero, dite_eq_left (Nat.zero_le i), dite_eq_left le_rfl] at heq
  simp only [Nat.sub_zero, Nat.sub_self] at heq
  rw [sampleU_zero P (by omega), sampleR_zero P Q (by omega), linCoef_mul, linCoef_mul,
    linCoef_one, map_one] at heq
  simp only [mul_zero, one_mul, zero_add, add_zero] at heq
  rw [← linCoef_eq_coeff]
  linarith

/-- Every sampled switch `a ∈ switchSet m P Q` is supported in `sampleR m P Q`. -/
theorem isSupported_of_mem_switchSet {m : ℕ} {P Q : Finset ℕ} {a : ℕ}
    (ha : a ∈ switchSet m P Q) : IsSupported m P Q a := by
  obtain ⟨ha0, ham, hne⟩ := mem_switchSet.mp ha
  refine ⟨ham, ha0, ?_⟩
  intro h0
  have hcoef := coeff_X_sampleR P Q ha0 ham
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoef
  unfold cutBit at hcoef
  by_cases hP : a ∈ P <;> by_cases hQ : a ∈ Q <;> simp_all

end LinearCoeffs

/-! ### Identification of `switchGcd` with `p / d` (`prop:cutoff`) -/

section SwitchGcd

private theorem finset_gcd_image_mul (d : ℕ) (S : Finset ℕ) :
    (S.image (d * ·)).gcd id = d * S.gcd id := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.image_insert, Finset.gcd_insert, Finset.gcd_insert, ih]
    simp only [id_eq]
    change Nat.gcd (d * a) (d * S.gcd id) = d * Nat.gcd a (S.gcd id)
    exact Nat.gcd_mul_left d a (S.gcd id)

/-- `prop:cutoff`, first part: `switchGcd m P Q = p / d`, `switchSet m P Q` is nonempty and
closed under reflection `a ↦ m - a` with no midpoint, and `switchGcd m P Q ≤ m / 3`. -/
theorem switchGcd_eq_p_div_d {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ) :
    let P := sampleCuts d m F
    let Q := sampleCuts d m G'
    switchGcd m P Q = p / d ∧
      (switchSet m P Q).Nonempty ∧
      (∀ a ∈ switchSet m P Q, m - a ∈ switchSet m P Q) ∧
      (∀ a ∈ switchSet m P Q, 2 * a ≠ m) ∧
      switchGcd m P Q ≤ m / 3 := by
  intro P Q
  have hd : 0 < d := by have := h.three_d; omega
  have hm : 0 < m := by have := h.three_m; omega
  have hp0 : 0 < p := by
    by_contra hpz
    have h0 : p = 0 := by omega
    have hNp := h.three_Np
    rw [h0, Nat.div_zero] at hNp
    omega
  set SN := (Finset.Ioo 0 N).filter (fun i => cutBit F i ≠ cutBit G' i) with hSN
  have hS_eq : SN = (switchSet m P Q).image (d * ·) := by
    ext i; simp only [hSN, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, mem_switchSet]
    constructor
    · rintro ⟨⟨hi0, hiN⟩, hdiff⟩
      have hdi : d ∣ i := dvd_trans h.d_dvd_p (by by_contra hnp; exact hdiff (h.off_p_eq i hiN hnp))
      have h0' : 0 < i / d := Nat.div_pos (Nat.le_of_dvd hi0 hdi) hd
      have hmul : d * (i / d) = i := Nat.mul_div_cancel' hdi
      have hm' : i / d < m := (Nat.mul_lt_mul_left hd).mp (by rw [hmul, ← h.N_eq]; exact hiN)
      refine ⟨i / d, ⟨h0', hm', ?_⟩, hmul⟩
      simp only [P, Q, mem_sampleCuts, hmul]; intro heq; apply hdiff; unfold cutBit
      by_cases hiF : i ∈ F <;> by_cases hiG : i ∈ G'
      · simp [hiF, hiG]
      · exact absurd ((heq.mp ⟨h0', hm', hiF⟩).2.2) hiG
      · exact absurd ((heq.mpr ⟨h0', hm', hiG⟩).2.2) hiF
      · simp [hiF, hiG]
    · rintro ⟨a, ⟨ha0, ham, hne⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd ha0, by rw [h.N_eq]; exact Nat.mul_lt_mul_of_pos_left ham hd⟩, ?_⟩
      intro hcb; apply hne; simp only [P, Q, mem_sampleCuts, ha0, ham, true_and]
      unfold cutBit at hcb; by_cases haF : d * a ∈ F <;> by_cases haG : d * a ∈ G' <;> simp_all
  have hpg : p = d * switchGcd m P Q := by
    rw [h.p_eq, ← hSN, hS_eq, finset_gcd_image_mul, h.N_eq, Nat.gcd_mul_left]
    rfl
  have hgcd_eq : switchGcd m P Q = p / d := by
    rw [hpg, Nat.mul_div_cancel_left _ hd]
  have hpair : ∀ a, 0 < a → a < m →
      (if a ∈ P then (1 : ℤ) else 0) + (if m - a ∈ P then 1 else 0) =
      (if a ∈ Q then 1 else 0) + (if m - a ∈ Q then 1 else 0) := by
    intro a ha0 ham
    have hda_lt : d * a < N := by rw [h.N_eq]; exact Nat.mul_lt_mul_of_pos_left ham hd
    have heq := h.eq_pair ((d * a : ℕ) : ZMod N)
    rw [cutInd_natCast hda_lt, cutInd_natCast hda_lt, cutInd_neg_natCast h.hF hda_lt,
      cutInd_neg_natCast h.hG' hda_lt, show N - d * a = d * (m - a) by
        rw [h.N_eq, Nat.mul_sub_left_distrib]] at heq
    have hP1 : a ∈ P ↔ d * a ∈ F := by simp [P, mem_sampleCuts, ha0, ham]
    have hP2 : m - a ∈ P ↔ d * (m - a) ∈ F := by
      simp [P, mem_sampleCuts, show 0 < m - a by omega, show m - a < m by omega]
    have hQ1 : a ∈ Q ↔ d * a ∈ G' := by simp [Q, mem_sampleCuts, ha0, ham]
    have hQ2 : m - a ∈ Q ↔ d * (m - a) ∈ G' := by
      simp [Q, mem_sampleCuts, show 0 < m - a by omega, show m - a < m by omega]
    simp only [hP1, hP2, hQ1, hQ2] at heq ⊢; exact heq
  have hne : (switchSet m P Q).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hpN : p = N := by rw [hpg, show switchGcd m P Q = m by simp [switchGcd, hemp], h.N_eq]
    have hNp := h.three_Np
    rw [hpN, Nat.div_self (by rw [h.N_eq]; exact Nat.mul_pos hd hm)] at hNp; omega
  have hrefl : ∀ a ∈ switchSet m P Q, m - a ∈ switchSet m P Q := fun a ha => by
    obtain ⟨ha0, ham, hdiff⟩ := mem_switchSet.mp ha
    refine mem_switchSet.mpr ⟨by omega, by omega, fun heq => hdiff ?_⟩
    have hp := hpair a ha0 ham; rw [eq_iff_iff] at heq ⊢
    by_cases h1 : a ∈ P <;> by_cases h2 : a ∈ Q <;>
      by_cases h3 : m - a ∈ P <;> by_cases h4 : m - a ∈ Q <;>
      simp only [h1, h2, h3, h4, ite_true, ite_false] at hp <;> tauto
  have hnomid : ∀ a ∈ switchSet m P Q, 2 * a ≠ m := fun a ha h2a => by
    obtain ⟨ha0, ham, hdiff⟩ := mem_switchSet.mp ha
    have hp := hpair a ha0 ham; rw [show m - a = a by omega] at hp
    apply hdiff; rw [eq_iff_iff]
    by_cases h1 : a ∈ P <;> by_cases h2 : a ∈ Q <;>
      simp only [h1, h2, ite_true, ite_false] at hp <;> tauto
  have hle : switchGcd m P Q ≤ m / 3 := by
    have hNp : N / p = m / switchGcd m P Q := by
      rw [h.N_eq, hpg]; exact Nat.mul_div_mul_left m (switchGcd m P Q) hd
    have h3mg : 3 ≤ m / switchGcd m P Q := by rw [← hNp]; exact h.three_Np
    have hmul : 3 * switchGcd m P Q ≤ m :=
      le_trans (Nat.mul_le_mul_right _ h3mg) (Nat.div_mul_le_self m _)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mpr (by omega)
  exact ⟨hgcd_eq, hne, hrefl, hnomid, hle⟩

end SwitchGcd

/-! ### Least simultaneous cyclic period `leastColPeriod` -/

section ColPeriod

private def CycRel (n : ℕ) (R : ℕ → ℕ → Prop) (u : ℕ) : Prop :=
  ∀ x < n, R x ((x + u) % n)

private theorem cycRel_zero {n : ℕ} {R : ℕ → ℕ → Prop} (_hn : 0 < n) (hrefl : ∀ x < n, R x x) :
    CycRel n R 0 := fun x hx => by rw [Nat.add_zero, Nat.mod_eq_of_lt hx]; exact hrefl x hx

private theorem cycRel_self {n : ℕ} {R : ℕ → ℕ → Prop} (hrefl : ∀ x < n, R x x) :
    CycRel n R n := fun x hx => by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]; exact hrefl x hx

private theorem cycRel_add {n : ℕ} {R : ℕ → ℕ → Prop} (hn : 0 < n)
    (htrans : ∀ x y z, R x y → R y z → R x z) {a b : ℕ}
    (ha : CycRel n R a) (hb : CycRel n R b) : CycRel n R (a + b) := by
  intro x hx
  have h2 := hb ((x + a) % n) (Nat.mod_lt _ hn)
  rw [show ((x + a) % n + b) % n = (x + (a + b)) % n by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]] at h2
  exact htrans _ _ _ (ha x hx) h2

private theorem cycRel_mul {n : ℕ} {R : ℕ → ℕ → Prop} (hn : 0 < n) (hrefl : ∀ x < n, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) {a : ℕ} (ha : CycRel n R a) :
    ∀ k : ℕ, CycRel n R (k * a)
  | 0 => by simpa using cycRel_zero hn hrefl
  | k + 1 => by rw [Nat.succ_mul]; exact cycRel_add hn htrans (cycRel_mul hn hrefl htrans ha k) ha

private theorem cycRel_sub {n : ℕ} {R : ℕ → ℕ → Prop} (hn : 0 < n) (hrefl : ∀ x < n, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) {a b : ℕ} (ha : CycRel n R a)
    (hb : CycRel n R b) (hle : b ≤ a) : CycRel n R (a - b) := by
  have h := cycRel_add hn htrans ha (cycRel_mul hn hrefl htrans hb (n - 1))
  intro x hx
  have hx' := h x hx
  have hmod : (x + (a + (n - 1) * b)) % n = (x + (a - b)) % n := by
    have h1 : (n - 1) * b + b = n * b := by
      calc (n - 1) * b + b = (n - 1) * b + 1 * b := by rw [one_mul]
        _ = ((n - 1) + 1) * b := by rw [← add_mul]
        _ = n * b := by congr 1; omega
    rw [show x + (a + (n - 1) * b) = x + (a - b) + b * n by rw [mul_comm b n]; omega,
      Nat.add_mul_mod_self_right]
  rwa [hmod] at hx'

private theorem cycRel_gcd {n : ℕ} {R : ℕ → ℕ → Prop} (hn : 0 < n) (hrefl : ∀ x < n, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) (a b : ℕ) :
    CycRel n R a → CycRel n R b → CycRel n R (Nat.gcd a b) := by
  refine Nat.gcd.induction (P := fun a b => CycRel n R a → CycRel n R b →
    CycRel n R (Nat.gcd a b)) a b (fun _ _ hm => by rwa [Nat.gcd_zero_left]) ?_
  intro m k _ ih hmg hkg
  rw [Nat.gcd_rec]
  refine ih ?_ hmg
  have h := cycRel_sub hn hrefl htrans hkg (cycRel_mul hn hrefl htrans hmg (k / m))
    (Nat.div_mul_le_self k m)
  rwa [show k - k / m * m = k % m by
    have := Nat.mod_add_div k m; have := Nat.mul_comm (k / m) m; omega] at h

private theorem cycRel_finset_gcd {n : ℕ} {R : ℕ → ℕ → Prop} (hn : 0 < n)
    (hrefl : ∀ x < n, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (S : Finset ℕ) (hS : ∀ s ∈ S, CycRel n R s) : CycRel n R (S.gcd id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using cycRel_zero hn hrefl
  | insert a S _ ih =>
    rw [Finset.gcd_insert]
    exact cycRel_gcd hn hrefl htrans _ _ (hS a (Finset.mem_insert_self _ _))
      (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))

private def IsColShift (d m : ℕ) (F : Finset ℕ) (L : ℕ) : Prop :=
  CycRel m (fun x y => ∀ i, 0 < i → i < d → colBit d F i x = colBit d F i y) L

private theorem isColShift_iff_isColPeriod {d m : ℕ} {F : Finset ℕ} {L : ℕ} :
    IsColPeriod d m F L ↔ 0 < L ∧ IsColShift d m F L :=
  ⟨fun ⟨hL, h⟩ => ⟨hL, fun x hx i hi0 hid => (h i hi0 hid x hx).symm⟩,
   fun ⟨hL, h⟩ => ⟨hL, fun i hi0 hid x hx => (h x hx i hi0 hid).symm⟩⟩

private theorem isColShift_gcd {d m : ℕ} {F : Finset ℕ} (hm : 0 < m) {a b : ℕ}
    (ha : IsColShift d m F a) (hb : IsColShift d m F b) : IsColShift d m F (Nat.gcd a b) :=
  cycRel_gcd hm (fun _ _ _ _ _ => rfl)
    (fun _ _ _ h1 h2 i hi0 hid => (h1 i hi0 hid).trans (h2 i hi0 hid)) a b ha hb

private theorem isColShift_finset_gcd {d m : ℕ} {F : Finset ℕ} (hm : 0 < m) (S : Finset ℕ)
    (hS : ∀ s ∈ S, IsColShift d m F s) : IsColShift d m F (S.gcd id) :=
  cycRel_finset_gcd hm (fun _ _ _ _ _ => rfl)
    (fun _ _ _ h1 h2 i hi0 hid => (h1 i hi0 hid).trans (h2 i hi0 hid)) S hS

theorem isColPeriod_self {d m : ℕ} (F : Finset ℕ) (hm : 0 < m) : IsColPeriod d m F m :=
  ⟨hm, fun _ _ _ j hj => by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]⟩

open Classical in
/-- The least simultaneous positive cyclic period `L` of all off-grid columns `1 ≤ i < d`
(0 when `m = 0`). -/
noncomputable def leastColPeriod (d m : ℕ) (F : Finset ℕ) : ℕ :=
  if hm : 0 < m then Nat.find (p := fun L => IsColPeriod d m F L) ⟨m, isColPeriod_self F hm⟩
  else 0

theorem leastColPeriod_isColPeriod {d m : ℕ} (F : Finset ℕ) (hm : 0 < m) :
    IsColPeriod d m F (leastColPeriod d m F) := by
  classical
  rw [leastColPeriod, dite_eq_left hm]; exact Nat.find_spec ⟨m, isColPeriod_self F hm⟩

theorem leastColPeriod_pos {d m : ℕ} (F : Finset ℕ) (hm : 0 < m) :
    0 < leastColPeriod d m F := (leastColPeriod_isColPeriod F hm).1

theorem leastColPeriod_le {d m : ℕ} {F : Finset ℕ} (hm : 0 < m) {q : ℕ}
    (hq : IsColPeriod d m F q) : leastColPeriod d m F ≤ q := by
  classical
  rw [leastColPeriod, dite_eq_left hm]; exact Nat.find_min' ⟨m, isColPeriod_self F hm⟩ hq

theorem leastColPeriod_dvd_of_isColPeriod {d m : ℕ} {F : Finset ℕ} (hm : 0 < m) {q : ℕ}
    (hq : IsColPeriod d m F q) : leastColPeriod d m F ∣ q := by
  set L := leastColPeriod d m F
  have hL := leastColPeriod_isColPeriod (d := d) F hm
  have hLgcd : IsColPeriod d m F (Nat.gcd L q) := by
    rw [isColShift_iff_isColPeriod]
    exact ⟨Nat.gcd_pos_of_pos_left _ hL.1,
      isColShift_gcd hm (isColShift_iff_isColPeriod.mp hL).2 (isColShift_iff_isColPeriod.mp hq).2⟩
  have heq : Nat.gcd L q = L :=
    Nat.le_antisymm (Nat.le_of_dvd hL.1 (Nat.gcd_dvd_left L q)) (leastColPeriod_le hm hLgcd)
  rw [← heq]; exact Nat.gcd_dvd_right L q

theorem leastColPeriod_dvd_m {d m : ℕ} (F : Finset ℕ) (hm : 0 < m) :
    leastColPeriod d m F ∣ m := leastColPeriod_dvd_of_isColPeriod hm (isColPeriod_self F hm)

end ColPeriod

/-! ### Cutoff lemma (`prop:cutoff`, `eq:cutoff`) -/

section Cutoff

private theorem sum_shift_period {g : ℕ → ℤ} {m p : ℕ}
    (hper : ∀ x, x + p < m → g (x + p) = g x) :
    ∀ t, t + p ≤ m → ∑ b ∈ Finset.range p, g (t + b) = ∑ b ∈ Finset.range p, g b
  | 0, _ => by simp
  | t + 1, ht => by
    have h1 := sum_shift_period hper t (by omega)
    have e1 := Finset.sum_range_succ (fun b => g (t + b)) p
    have e2 := Finset.sum_range_succ' (fun b => g (t + b)) p
    simp only [add_zero] at e2
    have e3 : g (t + p) = g t := hper t (by omega)
    have e4 : ∑ b ∈ Finset.range p, g (t + 1 + b) = ∑ b ∈ Finset.range p, g (t + (b + 1)) :=
      Finset.sum_congr rfl fun b _ => by congr 1; omega
    rw [e4]; omega

private theorem isColPeriod_of_preserves_pair {d m : ℕ} {F : Finset ℕ} {a : ℕ}
    (ha0 : 0 < a) (ham : a < m) (h1 : PreservesAllCols d m F a)
    (h2 : PreservesAllCols d m F (m - a)) : IsColPeriod d m F a := by
  refine ⟨ha0, fun i hi0 hid j hj => ?_⟩
  by_cases hja : j + a < m
  · rw [Nat.mod_eq_of_lt hja]; have hd := h1 i hi0 hid j hja; unfold colDelta at hd; omega
  · rw [show (j + a) % m = j + a - m by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
    have hd := h2 i hi0 hid (j + a - m) (by omega)
    unfold colDelta at hd; rw [show j + a - m + (m - a) = j by omega] at hd; omega

private theorem colBit_eq_mod_of_isColPeriod {d m L : ℕ} {F : Finset ℕ}
    (hL0 : 0 < L) (hL : IsColPeriod d m F L) {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    ∀ x < m, colBit d F i x = colBit d F i (x % L) := by
  intro x; induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx; by_cases hxL : x < L
    · rw [Nat.mod_eq_of_lt hxL]
    · have hper := hL.2 i hi0 hid (x - L) (by omega)
      rw [show x - L + L = x by omega, Nat.mod_eq_of_lt hx] at hper
      have hmod : x % L = (x - L) % L := by
        conv_lhs => rw [show x = (x - L) + L by omega]
        rw [Nat.add_mod_right]
      rw [hper, ih (x - L) (by omega) (by omega), hmod]

private theorem dvd_of_preservesAllCols {d m L a : ℕ} {F : Finset ℕ}
    (hm : 0 < m) (hL0 : 0 < L) (hLm : L ∣ m) (hL : IsColPeriod d m F L)
    (hmin : ∀ q, IsColPeriod d m F q → L ≤ q)
    (ha : PreservesAllCols d m F a) (hal : a + L ≤ m) : L ∣ a := by
  by_contra hnd; set r := a % L with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hrL : r < L := Nat.mod_lt a hL0
  have hper : IsColPeriod d m F r := ⟨hr0, fun i hi0 hid j hjm => by
    have hmod := colBit_eq_mod_of_isColPeriod hL0 hL hi0 hid
    set x0 := j % L; have hx0L : x0 < L := Nat.mod_lt j hL0; have hx0a : x0 + a < m := by omega
    have hpres := ha i hi0 hid x0 hx0a; unfold colDelta at hpres
    have h1 : colBit d F i (x0 + a) = colBit d F i x0 := by omega
    have h2 : colBit d F i (x0 + a) = colBit d F i ((x0 + a) % L) := hmod (x0 + a) hx0a
    have h3 : ((j + r) % m) % L = (x0 + a) % L := by
      rw [Nat.mod_mod_of_dvd _ hLm, Nat.add_mod, hr, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod ((j + r) % m) (Nat.mod_lt _ hm), h3, ← h2, h1, ← hmod j hjm]⟩
  have := hmin r hper; omega

/-- `prop:cutoff` and `eq:cutoff`: if either there is no supported change, or at the first
supported change `k` the differences `colDelta d F i j k` are constant in `j < m - k` for each
`0 < i < d`, then `L ∣ g` and every supported shift `0 < a ≤ m - L` is divisible by `L`. -/
private theorem window_gt_of_const_colDelta {d m k i p : ℕ} {F : Finset ℕ} {c : ℤ}
    (hp0 : 0 < p) (hpm : p ≤ m) (hc0 : c ≠ 0) (hconst : ∀ j, j + k < m → colDelta d F i j k = c)
    (hper : ∀ x, x + p < m → colBit d F i (x + p) = colBit d F i x) : m - p < k := by
  by_contra hle
  have hg := sum_shift_period (m := m) (g := fun x => colBit d F i x) hper k (by omega)
  have hterm : ∀ b ∈ Finset.range p, colBit d F i (k + b) - colBit d F i b = c := fun b hb => by
    have hb' := Finset.mem_range.mp hb
    rw [← hconst b (by omega), colDelta, Nat.add_comm b k]
  have hsum : ∑ b ∈ Finset.range p, (colBit d F i (k + b) - colBit d F i b) = (p : ℤ) * c := by
    rw [Finset.sum_congr rfl hterm]; simp
  rw [Finset.sum_sub_distrib, hg, sub_self] at hsum
  rcases mul_eq_zero.mp hsum.symm with h0 | h0
  · omega
  · exact hc0 h0

/-- `prop:cutoff` and `eq:cutoff`: if either there is no supported change, or at the first
supported change `k` the differences `colDelta d F i j k` are constant in `j < m - k` for each
`0 < i < d`, then `L ∣ g` and every supported shift `0 < a ≤ m - L` is divisible by `L`. -/
theorem prop_cutoff {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ)
    (hcase : (¬ ∃ k, IsFirstSupportedChange d m F G' k) ∨
      ∃ k, IsFirstSupportedChange d m F G' k ∧
        ∀ i, 0 < i → i < d → ∀ j₁, j₁ + k < m → ∀ j₂, j₂ + k < m →
          colDelta d F i j₁ k = colDelta d F i j₂ k) :
    let P := sampleCuts d m F
    let Q := sampleCuts d m G'
    let g := switchGcd m P Q
    let L := leastColPeriod d m F
    L ∣ g ∧ ∀ a, 0 < a → a ≤ m - L → IsSupported m P Q a → L ∣ a := by
  intro P Q g L
  have hm : 0 < m := by have := h.three_m; omega
  obtain ⟨_, hSne, hrefl, hnomid, _⟩ := switchGcd_eq_p_div_d h
  set i0 := (switchSet m P Q).min' hSne
  have hi0S : i0 ∈ switchSet m P Q := Finset.min'_mem _ hSne
  have hi0min : ∀ a ∈ switchSet m P Q, i0 ≤ a := fun a ha => Finset.min'_le _ a ha
  obtain ⟨hi0_pos, _, _⟩ := mem_switchSet.mp hi0S
  have hi0_2 : 2 * i0 < m := by
    have hle := hi0min (m - i0) (hrefl i0 hi0S)
    have hne := hnomid i0 hi0S; omega
  have hi0_supp : IsSupported m P Q i0 := isSupported_of_mem_switchSet hi0S
  have hL0 : 0 < L := leastColPeriod_pos F hm
  have hLper : IsColPeriod d m F L := leastColPeriod_isColPeriod F hm
  have hLm : L ∣ m := leastColPeriod_dvd_m F hm
  have hLmin : ∀ q, IsColPeriod d m F q → L ≤ q := fun _ hq => leastColPeriod_le hm hq
  have hpres_of : ∀ a, IsSupported m P Q a →
      (∀ k, IsFirstSupportedChange d m F G' k → a < k) ∨
        (¬ ∃ k, IsFirstSupportedChange d m F G' k) → PreservesAllCols d m F a := by
    intro a hasupp hcond
    rcases hcond with hlt | hnone
    · by_contra hnp
      classical
      have hex : ∃ x, IsSupported m P Q x ∧ ¬ PreservesAllCols d m F x := ⟨a, hasupp, hnp⟩
      set x := Nat.find hex
      have hxspec := Nat.find_spec hex
      have hfirst : IsFirstSupportedChange d m F G' x := ⟨hxspec.1, hxspec.2, fun y hy hys => by
        by_contra hynp; exact Nat.find_min hex hy ⟨hys, hynp⟩⟩
      have := hlt x hfirst
      have hle : x ≤ a := Nat.find_min' hex ⟨hasupp, hnp⟩
      omega
    · by_contra hnp
      classical
      have hex : ∃ x, IsSupported m P Q x ∧ ¬ PreservesAllCols d m F x := ⟨a, hasupp, hnp⟩
      set x := Nat.find hex
      have hxspec := Nat.find_spec hex
      exact hnone ⟨x, hxspec.1, hxspec.2, fun y hy hys => by
        by_contra hynp; exact Nat.find_min hex hy ⟨hys, hynp⟩⟩
  have hcol_of : ∀ k, IsFirstSupportedChange d m F G' k →
      (∀ i, 0 < i → i < d → ∀ j₁, j₁ + k < m → ∀ j₂, j₂ + k < m →
        colDelta d F i j₁ k = colDelta d F i j₂ k) →
      ∃ i, 0 < i ∧ i < d ∧ ∃ c : ℤ, c ≠ 0 ∧ ∀ j, j + k < m → colDelta d F i j k = c := by
    intro k hk hconst
    by_contra hno; apply hk.2.1
    intro i hi0 hid j hj; by_contra hne
    exact hno ⟨i, hi0, hid, colDelta d F i j k, hne, fun j' hj' => hconst i hi0 hid j' hj' j hj⟩
  have hpres_all : ∀ a ∈ switchSet m P Q, PreservesAllCols d m F a := by
    rcases hcase with hnone | ⟨k, hk, hconst⟩
    · exact fun a ha => hpres_of a (isSupported_of_mem_switchSet ha) (Or.inr hnone)
    · obtain ⟨i, hi0, hid, c, hc0, hcol_const⟩ := hcol_of k hk hconst
      have h2k : m ≤ 2 * k := by
        by_contra hlt
        have hd1 := hcol_const 0 (by omega)
        have hd2 := hcol_const k (by omega)
        unfold colDelta colBit at hd1 hd2; rw [Nat.zero_add] at hd1
        have := cutBit_eq_zero_or_one F (i + d * 0)
        have := cutBit_eq_zero_or_one F (i + d * k)
        have := cutBit_eq_zero_or_one F (i + d * (k + k))
        omega
      have hi0_pres : PreservesAllCols d m F i0 := hk.2.2 i0 (by omega) hi0_supp
      have hk_gt : m - i0 < k :=
        window_gt_of_const_colDelta hi0_pos (by omega) hc0 hcol_const fun x hx => by
        have := hi0_pres i hi0 hid x hx; unfold colDelta at this; omega
      intro a ha
      have ha_le : a ≤ m - i0 := by
        have := hi0min (m - a) (hrefl a ha); have := (mem_switchSet.mp ha).2.1; omega
      exact hk.2.2 a (by omega) (isSupported_of_mem_switchSet ha)
  have hcyc : ∀ a ∈ switchSet m P Q, IsColPeriod d m F a := fun a ha =>
    let ha' := mem_switchSet.mp ha
    isColPeriod_of_preserves_pair ha'.1 ha'.2.1 (hpres_all a ha) (hpres_all (m - a) (hrefl a ha))
  have hLg : L ∣ g := by
    have hSshift :=
      isColShift_finset_gcd hm _ fun a ha => (isColShift_iff_isColPeriod.mp (hcyc a ha)).2
    have hmshift := (isColShift_iff_isColPeriod.mp (isColPeriod_self (d := d) F hm)).2
    have hgper : IsColPeriod d m F g := by
      rw [isColShift_iff_isColPeriod]
      exact ⟨Nat.gcd_pos_of_pos_left _ hm, isColShift_gcd hm hmshift hSshift⟩
    exact leastColPeriod_dvd_of_isColPeriod hm hgper
  refine ⟨hLg, fun a ha0 ham hasupp => ?_⟩
  have hpres_a : PreservesAllCols d m F a := by
    rcases hcase with hnone | ⟨k, hk, hconst⟩
    · exact hpres_of a hasupp (Or.inr hnone)
    · obtain ⟨i, hi0, hid, c, hc0, hcol_const⟩ := hcol_of k hk hconst
      have hk_gt_L : m - L < k :=
        window_gt_of_const_colDelta hL0 (Nat.le_of_dvd hm hLm) hc0 hcol_const fun x hx => by
        have := hLper.2 i hi0 hid x (by omega); rwa [Nat.mod_eq_of_lt hx] at this
      exact hk.2.2 a (by omega) hasupp
  have hLle : L ≤ m := Nat.le_of_dvd hm hLm
  exact dvd_of_preservesAllCols hm hL0 hLm hLper hLmin hpres_a (by omega)

end Cutoff

/-! ### Independent boundary coordinates -/

section BoundaryCoords

/-- Prescribed first boundary series `coordU v P = 1 + ∑_{j ∈ P} v_j t^j`. -/
def coordU (m : ℕ) {A : Type*} [CommRing A] (v : ℕ → A) (P : Finset ℕ) : Trunc m A :=
  fun i => if i.val = 0 then 1 else if i.val ∈ P then v i.val else 0

/-- Prescribed second boundary series `coordV v P = 1 + ∑_{j ∉ P} v_j t^j`. -/
def coordV (m : ℕ) {A : Type*} [CommRing A] (v : ℕ → A) (P : Finset ℕ) : Trunc m A :=
  fun i => if i.val = 0 then 1 else if i.val ∈ P then 0 else v i.val

/-- Prescribed generator series `coordH v P = coordV v P * (coordU v P)⁻¹`. -/
def coordH (m : ℕ) {A : Type*} [CommRing A] (v : ℕ → A) (P : Finset ℕ) : Trunc m A :=
  tMul (coordV m v P) (tInv (coordU m v P) 1)

theorem coordU_zero (m : ℕ) {A : Type*} [CommRing A] (v : ℕ → A) (P : Finset ℕ) (hm : 0 < m) :
    coordU m v P ⟨0, hm⟩ = 1 := by simp [coordU]

theorem coordV_zero (m : ℕ) {A : Type*} [CommRing A] (v : ℕ → A) (P : Finset ℕ) (hm : 0 < m) :
    coordV m v P ⟨0, hm⟩ = 1 := by simp [coordV]

theorem coordH_zero (m : ℕ) {A : Type*} [CommRing A] (v : ℕ → A) (P : Finset ℕ) (hm : 0 < m) :
    coordH m v P ⟨0, hm⟩ = 1 := by
  rw [coordH, tMul_zero_apply hm, coordV_zero m v P hm, tInv_zero hm, mul_one]

theorem tMul_coordH_coordU (m : ℕ) {A : Type*} [CommRing A] (v : ℕ → A) (P : Finset ℕ) :
    tMul (coordH m v P) (coordU m v P) = coordV m v P := by
  rw [coordH, tMul_assoc, tInv_tMul _ 1 (fun hm => by rw [coordU_zero m v P hm, mul_one]),
    tMul_one]

/-- The ring endomorphism of `GridRing` sending `X j` (`j < m`) to `coordH m v P ⟨j, _⟩`. -/
noncomputable def coordEval (m : ℕ) (v : ℕ → GridRing) (P : Finset ℕ) : GridRing →+* GridRing :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* GridRing)
    (fun j => if hj : j < m then coordH m v P ⟨j, hj⟩ else 0)

private theorem map_tMul {m : ℕ} (φ : GridRing →+* GridRing)
    (f g : Trunc m GridRing) (i : Fin m) :
    φ (tMul f g i) = tMul (fun k => φ (f k)) (fun k => φ (g k)) i := by
  simp only [tMul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [map_mul]

private theorem tMul_congr {m : ℕ} {f₁ f₂ g₁ g₂ : Trunc m GridRing}
    (hf : ∀ k, f₁ k = f₂ k) (hg : ∀ k, g₁ k = g₂ k) (i : Fin m) :
    tMul f₁ g₁ i = tMul f₂ g₂ i := by
  simp only [tMul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [hf, hg]

private theorem sampleV_eq_vSeries {m : ℕ} (P : Finset ℕ) (i : Fin m) :
    sampleV m P i = vSeries (fun l => MvPolynomial.X l) P i.val := by
  unfold sampleV tMul vSeries
  have hflt : ∑ j : Fin m,
        (if h : j.val ≤ i.val then sampleH m ⟨i.val - j.val, by omega⟩ * sampleU m P j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ i.val),
        sampleH m ⟨i.val - j.val, by omega⟩ * sampleU m P j := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val ≤ i.val <;> simp [h]
  rw [hflt]
  refine Finset.sum_bij (fun j _ => i.val - j.val) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
  · intro j₁ h₁ j₂ h₂ heq
    have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
    exact Fin.ext (by omega)
  · intro l hl
    have := Finset.mem_range.mp hl
    refine ⟨⟨i.val - l, by omega⟩, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j hj
    have := (Finset.mem_filter.mp hj).2
    simp only [sampleH, sampleU, show i.val - (i.val - j.val) = j.val by omega]

theorem coordEval_sampleH (m : ℕ) (v : ℕ → GridRing) (P : Finset ℕ) (i : Fin m) :
    coordEval m v P (sampleH m i) = coordH m v P i := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  unfold sampleH
  by_cases hi0 : i.val = 0
  · have hieq : i = ⟨0, hm⟩ := Fin.ext hi0; subst hieq; simp [coordH_zero m v P hm]
  · simp [hi0, coordEval, i.isLt]

theorem coordEval_sampleU (m : ℕ) (v : ℕ → GridRing) (P : Finset ℕ) (i : Fin m) :
    coordEval m v P (sampleU m P i) = coordU m v P i := by
  have key : ∀ k (hk : k < m), coordEval m v P (sampleU m P ⟨k, hk⟩) = coordU m v P ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk; rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [sampleU_zero P hk, map_one, coordU_zero m v P hk]
      · by_cases hkP : k ∈ P
        · have hv0 : sampleV m P ⟨k, hk⟩ = 0 := by
            rw [sampleV_eq_vSeries]; exact vSeries_of_mem _ hk0 hkP
          have hLHS :
              tMul (coordH m v P) (fun j => coordEval m v P (sampleU m P j)) ⟨k, hk⟩ = 0 := by
            have := congrArg (coordEval m v P) hv0
            rw [sampleV, map_tMul (coordEval m v P)] at this
            simpa [coordEval_sampleH] using this
          have hRHS : tMul (coordH m v P) (coordU m v P) ⟨k, hk⟩ = 0 := by
            rw [tMul_coordH_coordU]; unfold coordV
            simp only [hk0.ne', hkP, ite_false, ite_true]
          have heq := hLHS.trans hRHS.symm; simp only [tMul] at heq
          have hkmem : (⟨k, hk⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hkmem, ← Finset.add_sum_erase _ _ hkmem] at heq
          have hrest : ∑ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin m), (if h : j.val ≤ k then
                coordH m v P ⟨k - j.val, by omega⟩ * coordEval m v P (sampleU m P j) else 0) =
              ∑ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin m), (if h : j.val ≤ k then
                coordH m v P ⟨k - j.val, by omega⟩ * coordU m v P j else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            split_ifs with hle
            · congr 1; exact ih j.val (by omega) j.isLt
            · rfl
          rw [hrest, dite_eq_left le_rfl, dite_eq_left le_rfl] at heq
          simp only [Nat.sub_self] at heq
          rw [coordH_zero m v P (by omega), one_mul, one_mul] at heq
          exact add_right_cancel heq
        · change coordEval m v P (uSeries (fun l => (MvPolynomial.X l : GridRing)) P k) =
            coordU m v P ⟨k, hk⟩
          rw [uSeries_of_notMem _ hk0 hkP, map_zero]
          unfold coordU; simp only [hk0.ne', hkP, ite_false]
  exact key i.val i.isLt

theorem coordEval_sampleV (m : ℕ) (v : ℕ → GridRing) (P : Finset ℕ) (i : Fin m) :
    coordEval m v P (sampleV m P i) = coordV m v P i := by
  rw [sampleV, map_tMul (coordEval m v P),
    tMul_congr (coordEval_sampleH m v P) (coordEval_sampleU m v P)]
  exact congrFun (tMul_coordH_coordU m v P) i

private noncomputable def coordInvEval (m : ℕ) (P : Finset ℕ) : GridRing →+* GridRing :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* GridRing)
    (fun j => if hj : j < m then
      (if j = 0 then 1 else if j ∈ P then sampleU m P ⟨j, hj⟩ else sampleV m P ⟨j, hj⟩)
    else 0)

private theorem coordInvEval_coordU (m : ℕ) (P : Finset ℕ) (i : Fin m) :
    coordInvEval m P (coordU m MvPolynomial.X P i) = sampleU m P i := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  unfold coordU
  by_cases hi0 : i.val = 0
  · have hieq : i = ⟨0, hm⟩ := Fin.ext hi0; subst hieq; simp [sampleU_zero P hm]
  · by_cases hiP : i.val ∈ P
    · simp only [hi0, hiP, ite_false, ite_true]
      rw [coordInvEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, dite_eq_left i.isLt,
        ite_eq_right hi0, ite_eq_left hiP]
    · simp only [hi0, hiP, ite_false, map_zero]
      exact (uSeries_of_notMem _ (Nat.pos_of_ne_zero hi0) hiP).symm

private theorem coordInvEval_coordV (m : ℕ) (P : Finset ℕ) (i : Fin m) :
    coordInvEval m P (coordV m MvPolynomial.X P i) = sampleV m P i := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  unfold coordV
  by_cases hi0 : i.val = 0
  · have hieq : i = ⟨0, hm⟩ := Fin.ext hi0; subst hieq; simp [sampleV_zero P hm]
  · by_cases hiP : i.val ∈ P
    · simp only [hi0, hiP, ite_false, ite_true, map_zero]
      rw [sampleV_eq_vSeries]
      exact (vSeries_of_mem _ (Nat.pos_of_ne_zero hi0) hiP).symm
    · simp only [hi0, hiP, ite_false]
      rw [coordInvEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, dite_eq_left i.isLt,
        ite_eq_right hi0, ite_eq_right hiP]

private theorem coordInvEval_coordH (m : ℕ) (P : Finset ℕ) (i : Fin m) :
    coordInvEval m P (coordH m MvPolynomial.X P i) = sampleH m i := by
  have heq : tMul (fun k => coordInvEval m P (coordH m MvPolynomial.X P k)) (sampleU m P) =
      sampleV m P := by
    funext k
    have h0 := congrArg (coordInvEval m P) (congrFun (tMul_coordH_coordU m MvPolynomial.X P) k)
    rw [map_tMul (coordInvEval m P),
      tMul_congr (fun _ => rfl) (coordInvEval_coordU m P), coordInvEval_coordV] at h0
    exact h0
  have hinv := congrArg (fun t => tMul t (tInv (sampleU m P) 1)) heq
  rw [tMul_assoc, tMul_tInv _ 1 (fun hm => by rw [sampleU_zero (m := m) P hm, mul_one]),
    tMul_one] at hinv
  have hV : tMul (sampleV m P) (tInv (sampleU m P) 1) = sampleH m := by
    rw [sampleV, tMul_assoc, tMul_tInv _ 1 (fun hm => by rw [sampleU_zero (m := m) P hm, mul_one]),
      tMul_one]
  rw [hV] at hinv
  exact congrFun hinv i

private theorem ringHom_eval₂Hom (ψ : GridRing →+* GridRing)
    (hC : ∀ q, ψ (MvPolynomial.C q) = MvPolynomial.C q) (f : ℕ → GridRing) (p : GridRing) :
    ψ (MvPolynomial.eval₂Hom MvPolynomial.C f p) =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j => ψ (f j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hC a]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

private theorem eval₂Hom_congr_supported {s : Set ℕ} {p : GridRing}
    (hp : p ∈ MvPolynomial.supported ℚ s) (f : ℕ → GridRing)
    (hf : ∀ j ∈ s, f j = MvPolynomial.X j) :
    MvPolynomial.eval₂Hom MvPolynomial.C f p = p := by
  rw [MvPolynomial.mem_supported] at hp
  have h1 := MvPolynomial.eval₂Hom_congr' (f₁ := (MvPolynomial.C : ℚ →+* GridRing))
    (f₂ := MvPolynomial.C) (g₁ := f) (g₂ := MvPolynomial.X) (p₁ := p) (p₂ := p) rfl
    (fun i hi _ => hf i (hp hi)) rfl
  have h2 : MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* GridRing) MvPolynomial.X =
      RingHom.id GridRing := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp
    · intro j; simp
  simpa [h2] using h1

private theorem X_mem_supported {s : Set ℕ} {j : ℕ} (hj : j ∈ s) :
    (MvPolynomial.X j : GridRing) ∈ MvPolynomial.supported ℚ s := by
  rw [MvPolynomial.supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨j, hj, rfl⟩

private theorem uSeries_mem_supported {m : ℕ} (S : Finset ℕ) {k : ℕ} (hk : k < m) :
    uSeries (fun l => MvPolynomial.X l) S k ∈
      MvPolynomial.supported ℚ {j | 0 < j ∧ j < m} := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [uSeries_zero]; exact Subalgebra.one_mem _
    · by_cases hkS : k ∈ S
      · rw [uSeries_of_mem _ hk0 hkS]
        refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
        have hl' := Finset.mem_Ioc.mp hl
        exact Subalgebra.mul_mem _ (X_mem_supported ⟨hl'.1, by omega⟩)
          (ih (k - l) (by omega) (by omega))
      · rw [uSeries_of_notMem _ hk0 hkS]; exact Subalgebra.zero_mem _

private theorem tInvAux_mem_supported {m : ℕ} {s : Set ℕ} (f : Trunc m GridRing)
    (hf : ∀ i : Fin m, f i ∈ MvPolynomial.supported ℚ s) (k : ℕ) (hk : k < m) :
    tInvAux f 1 k hk ∈ MvPolynomial.supported ℚ s := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [tInvAux]; exact Subalgebra.one_mem (MvPolynomial.supported ℚ s)
    | succ k =>
      rw [tInvAux]
      refine Subalgebra.mul_mem (MvPolynomial.supported ℚ s)
        (Subalgebra.neg_mem _ (Subalgebra.one_mem _))
        (Subalgebra.sum_mem _ fun j _ =>
          Subalgebra.mul_mem _ (hf _) (ih j.1 (Finset.mem_range.mp j.2) _))

private theorem tMul_mem_supported {m : ℕ} {s : Set ℕ} (f g : Trunc m GridRing)
    (hf : ∀ i : Fin m, f i ∈ MvPolynomial.supported ℚ s)
    (hg : ∀ i : Fin m, g i ∈ MvPolynomial.supported ℚ s) (i : Fin m) :
    tMul f g i ∈ MvPolynomial.supported ℚ s :=
  Subalgebra.sum_mem _ fun j _ => by
    split_ifs
    · exact Subalgebra.mul_mem _ (hf _) (hg _)
    · exact Subalgebra.zero_mem _

private theorem sampleR_mem_supported {m : ℕ} (P Q : Finset ℕ) (i : Fin m) :
    sampleR m P Q i ∈ MvPolynomial.supported ℚ {j | 0 < j ∧ j < m} := by
  refine tMul_mem_supported _ _ (fun k => uSeries_mem_supported Q k.isLt)
    (fun k => tInvAux_mem_supported _ (fun j => uSeries_mem_supported P j.isLt) k.val k.isLt) i

/-- The triangular boundary coordinate substitution preserves the support of the quotient. -/
theorem coordEval_sampleR_eq_zero_iff {m : ℕ} (P Q : Finset ℕ) (i : Fin m) :
    coordEval m MvPolynomial.X P (sampleR m P Q i) = 0 ↔ sampleR m P Q i = 0 := by
  refine ⟨fun hzero => ?_, fun hzero => by rw [hzero, map_zero]⟩
  suffices h : coordInvEval m P (coordEval m MvPolynomial.X P (sampleR m P Q i)) =
      sampleR m P Q i by
    rw [hzero, map_zero] at h
    exact h.symm
  rw [coordEval, ringHom_eval₂Hom (coordInvEval m P) (fun q => by simp [coordInvEval])]
  refine eval₂Hom_congr_supported (sampleR_mem_supported P Q i) _ fun j hj => ?_
  change 0 < j ∧ j < m at hj
  rw [dite_eq_left hj.2, coordInvEval_coordH]
  simp [sampleH, hj.1.ne']

end BoundaryCoords

/-! ### Join periodicity (`lem:joins`) -/

section Joins

private def AdjE (m : ℕ) (P Q : Finset ℕ) (e x y : ℕ) : Prop :=
  x < m ∧ y < m ∧ ∃ i, 0 < i ∧ i < m - e ∧ IsSupported m P Q i ∧ (y = x + i ∨ x = y + i)

private def ReachE (m : ℕ) (P Q : Finset ℕ) (e x y : ℕ) : Prop :=
  Relation.ReflTransGen (AdjE m P Q e) x y

private theorem adjE_symm {m : ℕ} {P Q : Finset ℕ} {e x y : ℕ}
    (h : AdjE m P Q e x y) : AdjE m P Q e y x :=
  let ⟨hx, hy, i, hi0, hie, his, hxy⟩ := h; ⟨hy, hx, i, hi0, hie, his, hxy.symm⟩

private theorem reachE_symm {m : ℕ} {P Q : Finset ℕ} {e x y : ℕ}
    (h : ReachE m P Q e x y) : ReachE m P Q e y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcb ih => exact Relation.ReflTransGen.head (adjE_symm hcb) ih

private theorem reachE_mono {m : ℕ} {P Q : Finset ℕ} {e₁ e₂ x y : ℕ} (h : e₁ ≤ e₂)
    (hr : ReachE m P Q e₂ x y) : ReachE m P Q e₁ x y :=
  Relation.ReflTransGen.mono
    (fun _ _ ⟨ha, hb, i, hi0, hie, his, hab⟩ => ⟨ha, hb, i, hi0, by omega, his, hab⟩) _ _ hr

private def GoodDiv (m L g : ℕ) (P Q : Finset ℕ) (e : ℕ) : Prop :=
  L ∣ e ∧ e ∣ g ∧ ∀ x < m, ∀ y < m, x % e = y % e → ReachE m P Q e x y

private theorem goodDiv_g {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ)
    (hLg : leastColPeriod d m F ∣ switchGcd m (sampleCuts d m F) (sampleCuts d m G')) :
    GoodDiv m (leastColPeriod d m F) (switchGcd m (sampleCuts d m F) (sampleCuts d m G'))
      (sampleCuts d m F) (sampleCuts d m G')
      (switchGcd m (sampleCuts d m F) (sampleCuts d m G')) := by
  set P := sampleCuts d m F
  set Q := sampleCuts d m G'
  set g := switchGcd m P Q
  have hm : 0 < m := by have := h.three_m; omega
  obtain ⟨_, _, hrefl, _, hgle⟩ := switchGcd_eq_p_div_d h
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have h3gm : 3 * g ≤ m := by have : g ≤ m / 3 := hgle; omega
  have hshift : ∀ j, j + g < m → ReachE m P Q g j (j + g) := by
    by_cases hgin : g ∈ switchSet m P Q
    · intro j hj
      exact Relation.ReflTransGen.single
        ⟨by omega, hj, g, hgpos, by omega, isSupported_of_mem_switchSet hgin, Or.inl rfl⟩
    · have hSlt : ∀ a ∈ switchSet m P Q, a < m - g := by
        intro a ha
        have ha' := mem_switchSet.mp ha
        have hga : g ∣ a := (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd ha)
        have hgma : g ∣ m - a := (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (hrefl a ha))
        have hma0 : 0 < m - a := by omega
        have hg_le : g ≤ m - a := Nat.le_of_dvd hma0 hgma
        have hne : a ≠ m - g := by
          intro heq
          apply hgin
          have := hrefl a ha
          rw [heq, show m - (m - g) = g by omega] at this
          exact this
        omega
      have hcyc : ∀ a ∈ switchSet m P Q, CycRel m (ReachE m P Q g) a := by
        intro a ha x hx
        have ha' := mem_switchSet.mp ha
        by_cases hxa : x + a < m
        · rw [Nat.mod_eq_of_lt hxa]
          exact Relation.ReflTransGen.single
            ⟨hx, hxa, a, ha'.1, hSlt a ha, isSupported_of_mem_switchSet ha, Or.inl rfl⟩
        · rw [show (x + a) % m = x + a - m by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
          exact Relation.ReflTransGen.single ⟨hx, by omega, m - a, by omega,
            hSlt (m - a) (hrefl a ha), isSupported_of_mem_switchSet (hrefl a ha), Or.inr (by omega)⟩
      have hg_cyc := cycRel_gcd hm (fun _ _ => Relation.ReflTransGen.refl)
        (fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2) m _
        (cycRel_self fun _ _ => Relation.ReflTransGen.refl)
        (cycRel_finset_gcd hm (fun _ _ => Relation.ReflTransGen.refl)
          (fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2) _ hcyc)
      change CycRel m (ReachE m P Q g) g at hg_cyc
      intro j hj; have := hg_cyc j (by omega); rwa [Nat.mod_eq_of_lt hj] at this
  have hto_mod : ∀ x < m, ReachE m P Q g (x % g) x := by
    intro x hx
    have hmul : ∀ k, x % g + k * g < m → ReachE m P Q g (x % g) (x % g + k * g) := by
      intro k; induction k with
      | zero => intro _; simp only [zero_mul, add_zero]; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        have hk_eq : x % g + (k + 1) * g = x % g + k * g + g := by ring
        rw [hk_eq] at hk ⊢
        have hk1 : x % g + k * g < m := by omega
        exact Relation.ReflTransGen.trans (ih hk1) (hshift (x % g + k * g) hk)
    have hdiv : x = x % g + (x / g) * g := by
      have := (Nat.mod_add_div x g).symm; rw [mul_comm g] at this; exact this
    conv_rhs => rw [hdiv]
    exact hmul (x / g) (by rw [← hdiv]; exact hx)
  refine ⟨hLg, dvd_refl g, fun x hx y hy hxy => ?_⟩
  have h1 := reachE_symm (hto_mod x hx)
  rw [hxy] at h1
  exact Relation.ReflTransGen.trans h1 (hto_mod y hy)

private theorem supported_mono' {s t : Set ℕ} (hst : s ⊆ t) {p : GridRing}
    (hp : p ∈ MvPolynomial.supported ℚ s) : p ∈ MvPolynomial.supported ℚ t := by
  rw [MvPolynomial.mem_supported] at hp ⊢
  exact hp.trans hst

private theorem pderiv_eq_zero_of_supported {s : Set ℕ} {p : GridRing} {j : ℕ}
    (hp : p ∈ MvPolynomial.supported ℚ s) (hj : j ∉ s) : MvPolynomial.pderiv j p = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hv
  exact hj ((MvPolynomial.mem_supported.mp hp) hv)

/-- `lem:joins`: under `ProfileData`, `L ∣ g`, and `eq:cutoff`, there exists `e` with `L ∣ e ∣ g`
such that on every nonzero residue modulo `e` all sampled bits `c_{dj}, f_{dj}` (`1 ≤ j < m`)
agree and depend only on `j % e`, and every supported displacement is divisible by `e`. -/
theorem lem_joins {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ) (_hall : AllGridEq N d F G')
    (hLg : leastColPeriod d m F ∣ switchGcd m (sampleCuts d m F) (sampleCuts d m G'))
    (hcut : ∀ a, 0 < a → a ≤ m - leastColPeriod d m F →
      IsSupported m (sampleCuts d m F) (sampleCuts d m G') a → leastColPeriod d m F ∣ a) :
    let P := sampleCuts d m F
    let Q := sampleCuts d m G'
    let g := switchGcd m P Q
    let L := leastColPeriod d m F
    ∃ e : ℕ, L ∣ e ∧ e ∣ g ∧
      (∀ j₁ j₂, 0 < j₁ → j₁ < m → 0 < j₂ → j₂ < m → ¬ e ∣ j₁ → j₁ % e = j₂ % e →
        cutBit F (d * j₁) = cutBit F (d * j₂)) ∧
      (∀ j, 0 < j → j < m → ¬ e ∣ j → cutBit F (d * j) = cutBit G' (d * j)) ∧
      (∀ a, IsSupported m P Q a → e ∣ a) := by
  classical
  intro P Q g L
  have hd : 0 < d := by have := h.three_d; omega
  have hm : 0 < m := by have := h.three_m; omega
  have hL0 : 0 < L := leastColPeriod_pos F hm
  obtain ⟨hg_eq, _, _, _, hgle⟩ := switchGcd_eq_p_div_d h
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgood_g : GoodDiv m L g P Q g := goodDiv_g h hLg
  set e := Nat.find ⟨g, hgood_g⟩ with he_def
  obtain ⟨hLe, heg, hreach_e⟩ := Nat.find_spec ⟨g, hgood_g⟩
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos heg hgpos
  have hem : e ∣ m := dvd_trans heg hgm
  have he_le_m : e ≤ m := Nat.le_of_dvd hm hem
  have hL_le_e : L ≤ e := Nat.le_of_dvd hepos hLe
  have hedge_dvd : ∀ i, 0 < i → i < m - e → IsSupported m P Q i → e ∣ i := by
    intro i hi0 hie hisupp
    by_contra hnd
    set e' := Nat.gcd e i
    have he'pos : 0 < e' := Nat.gcd_pos_of_pos_left _ hepos
    have he'lt : e' < e := lt_of_le_of_ne (Nat.le_of_dvd hepos (Nat.gcd_dvd_left _ _)) (fun heq =>
      hnd (heq ▸ Nat.gcd_dvd_right e i))
    have hLe' : L ∣ e' := Nat.dvd_gcd hLe (hcut i hi0 (by omega) hisupp)
    have he'g : e' ∣ g := dvd_trans (Nat.gcd_dvd_left _ _) heg
    have hreach_e' : ∀ x < m, ∀ y < m, x % e' = y % e' → ReachE m P Q e' x y := by
      have hsub : ∀ x y, ReachE m P Q e x y → ReachE m P Q e' x y :=
        fun _ _ hr => reachE_mono he'lt.le hr
      have hcyc_i : CycRel e (ReachE m P Q e') i := fun r hr => by
        have hri : r + i < m := by omega
        have hmod_lt : (r + i) % e < m := lt_of_lt_of_le (Nat.mod_lt _ hepos) he_le_m
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨by omega, hri, i, hi0, by omega, hisupp, Or.inl rfl⟩)
          (hsub _ _ (hreach_e (r + i) hri ((r + i) % e) hmod_lt (by rw [Nat.mod_mod])))
      have hcyc_e' := cycRel_gcd hepos (fun _ _ => Relation.ReflTransGen.refl)
        (fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2) e i
        (cycRel_self fun _ _ => Relation.ReflTransGen.refl) hcyc_i
      have hto_e' : ∀ x < m, ReachE m P Q e' (x % e') x := by
        intro x hx
        have hmod_lt : x % e < m := lt_of_lt_of_le (Nat.mod_lt _ hepos) he_le_m
        have hx_e := hsub _ _ (hreach_e (x % e) hmod_lt x hx (by rw [Nat.mod_mod]))
        have hxe_eq : (x % e) % e' = x % e' := Nat.mod_mod_of_dvd x (Nat.gcd_dvd_left _ _)
        have hdiv : x % e = x % e' + ((x % e) / e') * e' := by
          have := (Nat.mod_add_div (x % e) e').symm
          rw [mul_comm e', hxe_eq] at this; exact this
        change CycRel e (ReachE m P Q e') e' at hcyc_e'
        have hmul : ∀ q, x % e' + q * e' < e → ReachE m P Q e' (x % e') (x % e' + q * e') := by
          intro q; induction q with
          | zero => intro _; simp only [zero_mul, add_zero]; exact Relation.ReflTransGen.refl
          | succ q ih =>
            intro hq
            have hq_eq : x % e' + (q + 1) * e' = x % e' + q * e' + e' := by ring
            rw [hq_eq] at hq ⊢
            have hq1 : x % e' + q * e' < e := by omega
            have hstep := hcyc_e' (x % e' + q * e') hq1
            rw [Nat.mod_eq_of_lt hq] at hstep
            exact Relation.ReflTransGen.trans (ih hq1) hstep
        refine Relation.ReflTransGen.trans ?_ hx_e
        conv_rhs => rw [hdiv]
        exact hmul ((x % e) / e') (by rw [← hdiv]; exact Nat.mod_lt x hepos)
      intro x hx y hy hxy
      have h1 := hto_e' x hx; rw [hxy] at h1
      exact Relation.ReflTransGen.trans (reachE_symm h1) (hto_e' y hy)
    exact absurd (Nat.find_min ⟨g, hgood_g⟩ he'lt) (fun hnot => hnot ⟨hLe', he'g, hreach_e'⟩)
  -- Step 2: `R` vanishes off `eℤ` through `m - e` (including `m - e` since `e ∣ m`).
  have hsupp_me : ∀ i, 0 < i → i ≤ m - e → IsSupported m P Q i → e ∣ i := by
    intro i hi0 hime hisupp
    by_cases hlt : i < m - e
    · exact hedge_dvd i hi0 hlt hisupp
    · have : i = m - e := by omega
      rw [this]
      exact Nat.dvd_sub hem (dvd_refl e)
  -- Step 3: off `eℤ`, `F` and `G'` agree and are symmetric under `j ↦ m - j`.
  have hp_eq : p = d * g := by have : g = p / d := hg_eq; rw [this, Nat.mul_div_cancel' h.d_dvd_p]
  have hndvd_p : ∀ j, ¬ e ∣ j → ¬ p ∣ d * j := fun j hej hp' =>
    hej (dvd_trans heg ((Nat.mul_dvd_mul_iff_left hd).mp (by rwa [← hp_eq])))
  have hFG_off : ∀ j, 0 < j → j < m → ¬ e ∣ j → cutBit F (d * j) = cutBit G' (d * j) :=
    fun j _ hjm hej =>
      h.off_p_eq (d * j) (by rw [h.N_eq]; exact Nat.mul_lt_mul_of_pos_left hjm hd) (hndvd_p j hej)
  have hF_rev_off : ∀ j, 0 < j → j < m → ¬ e ∣ j → cutBit F (d * j) = cutBit F (d * (m - j)) := by
    intro j _ hjm hej
    have hdiff := h.off_p_diff (d * j)
      (by rw [h.N_eq]; exact Nat.mul_lt_mul_of_pos_left hjm hd) (hndvd_p j hej)
    rw [show ((d * j : ℕ) : ZMod d) = 0 by simp, h.γ_zero,
      show N - d * j = d * (m - j) by rw [h.N_eq, Nat.mul_sub_left_distrib]] at hdiff
    omega
  set ψ := coordEval m (MvPolynomial.X : ℕ → GridRing) P
  set U' := coordU m (MvPolynomial.X : ℕ → GridRing) P
  set V' := coordV m (MvPolynomial.X : ℕ → GridRing) P
  set R' : Trunc m GridRing := fun i => ψ (sampleR m P Q i)
  have hR'_zero_iff (i : Fin m) : R' i = 0 ↔ sampleR m P Q i = 0 :=
    coordEval_sampleR_eq_zero_iff P Q i
  have hR'_0 : R' ⟨0, hm⟩ = 1 := by simp only [R', sampleR_zero P Q hm, map_one]
  let Z : ℕ → Trunc m GridRing := fun k => if k ∈ Q then V' else U'
  have hZ_0 : ∀ k, Z k ⟨0, hm⟩ = 1 := fun k => by
    dsimp only [Z]; split_ifs <;> [exact coordV_zero m _ P hm; exact coordU_zero m _ P hm]
  have hZ_pos : ∀ k {s : ℕ} (_ : 0 < s) (hsm : s < m),
      Z k ⟨s, hsm⟩ = if (s ∈ P ↔ k ∉ Q) then MvPolynomial.X s else 0 := fun k s hs0 hsm => by
    dsimp only [Z, U', V']
    by_cases hkQ : k ∈ Q
    · rw [ite_eq_left hkQ]; unfold coordV
      by_cases hsP : s ∈ P <;> simp [hs0.ne', hsP, hkQ]
    · rw [ite_eq_right hkQ]; unfold coordU
      by_cases hsP : s ∈ P <;> simp [hs0.ne', hsP, hkQ]
  have hZ_mem : ∀ k {s : ℕ} (hsm : s < m) {S : Set ℕ}, (s = 0 ∨ s ∈ S) →
      Z k ⟨s, hsm⟩ ∈ MvPolynomial.supported ℚ S := by
    intro k s hsm S hs
    rcases hs with rfl | hsS
    · rw [hZ_0]; exact Subalgebra.one_mem _
    · by_cases hs0 : s = 0
      · subst hs0; rw [hZ_0]; exact Subalgebra.one_mem _
      · rw [hZ_pos k (Nat.pos_of_ne_zero hs0) hsm]
        split_ifs <;> [exact X_mem_supported hsS; exact Subalgebra.zero_mem _]
  have hRZ_eq : ∀ {k : ℕ} (hk0 : 0 < k) (hkm : k < m), tMul R' (Z k) ⟨k, hkm⟩ = 0 := by
    intro k hk0 hkm
    dsimp only [Z]
    by_cases hkQ : k ∈ Q
    · rw [ite_eq_left hkQ]
      have hV0 : sampleV m Q ⟨k, hkm⟩ = 0 := by
        rw [sampleV_eq_vSeries]; exact vSeries_of_mem _ hk0 hkQ
      have h1 : ψ (tMul (sampleR m P Q) (sampleV m P) ⟨k, hkm⟩) = 0 := by
        rw [sampleR_mul_sampleV P Q, hV0, map_zero]
      rw [map_tMul ψ, tMul_congr (fun _ => rfl) (coordEval_sampleV m _ P)] at h1
      exact h1
    · rw [ite_eq_right hkQ]
      have hU0 : sampleU m Q ⟨k, hkm⟩ = 0 := uSeries_of_notMem _ hk0 hkQ
      have h1 : ψ (tMul (sampleR m P Q) (sampleU m P) ⟨k, hkm⟩) = 0 := by
        rw [sampleR_mul_sampleU P Q, hU0, map_zero]
      rw [map_tMul ψ, tMul_congr (fun _ => rfl) (coordEval_sampleU m _ P)] at h1
      exact h1
  -- Induction: through `m - e`, `R'` depends only on `{s | e ∣ s}`.
  have hR'_mem : ∀ t (ht : t < m), t ≤ m - e →
      R' ⟨t, ht⟩ ∈ MvPolynomial.supported ℚ {s | e ∣ s} := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht hte
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [hR'_0]; exact Subalgebra.one_mem _
      · by_cases het : e ∣ t
        · have h0 := hRZ_eq ht0 ht
          simp only [tMul] at h0
          have h0mem : (⟨0, hm⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ h0mem] at h0
          simp only [Nat.zero_le, dite_true, Nat.sub_zero, hZ_0, mul_one] at h0
          have hsum_eq : R' ⟨t, ht⟩ = -∑ j ∈ Finset.univ.erase ⟨0, hm⟩,
              (if h : j.val ≤ t then R' ⟨t - j.val, by omega⟩ * Z t j else 0) := by
            linear_combination h0
          rw [hsum_eq]
          refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun j hj => ?_)
          have hjne : j.val ≠ 0 := fun h0' => (Finset.mem_erase.mp hj).1 (Fin.ext h0')
          split_ifs with hle
          · have hsub_lt : t - j.val < t := by omega
            by_cases he_sub : e ∣ t - j.val
            · have hej : e ∣ j.val := by
                have := Nat.dvd_sub het he_sub
                rwa [Nat.sub_sub_self hle] at this
              exact Subalgebra.mul_mem _ (ih (t - j.val) hsub_lt (by omega) (by omega))
                (hZ_mem t j.isLt (Or.inr hej))
            · have hsub_pos : 0 < t - j.val := by
                by_contra h0'; apply he_sub; rw [show t - j.val = 0 by omega]; exact dvd_zero e
              have hnsupp : ¬ IsSupported m P Q (t - j.val) := fun hs =>
                he_sub (hsupp_me (t - j.val) hsub_pos (by omega) hs)
              have hrz : R' ⟨t - j.val, by omega⟩ = 0 := (hR'_zero_iff _).mpr
                (by by_contra hne; exact hnsupp ⟨by omega, hsub_pos, hne⟩)
              rw [hrz, zero_mul]; exact Subalgebra.zero_mem _
          · exact Subalgebra.zero_mem _
        · have hnsupp : ¬ IsSupported m P Q t := fun hs => het (hsupp_me t ht0 hte hs)
          have hrz : R' ⟨t, ht⟩ = 0 := (hR'_zero_iff _).mpr
            (by by_contra hne; exact hnsupp ⟨ht, ht0, hne⟩)
          rw [hrz]; exact Subalgebra.zero_mem _
  -- Step 5: along any edge `x → x + i` off `eℤ` with `x + i ≤ m - e`, `x ∈ P ↔ x + i ∈ P`.
  have hedge_le : ∀ x i, 0 < i → i < m - e → IsSupported m P Q i → ¬ e ∣ x →
      x + i ≤ m - e → (x ∈ P ↔ x + i ∈ P) := by
    intro x i hi0 hie hisupp hex hxi
    have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h0 => hex (h0 ▸ dvd_zero e))
    have hei : e ∣ i := hedge_dvd i hi0 hie hisupp
    have hexi : ¬ e ∣ x + i := fun h1 => hex ((Nat.dvd_add_left hei).mp h1)
    have hxi_lt : x + i < m := by omega
    have hPQ_xi : x + i ∈ P ↔ x + i ∈ Q := by
      have hcb := hFG_off (x + i) (by omega) hxi_lt hexi
      unfold cutBit at hcb
      simp only [P, Q, mem_sampleCuts, show 0 < x + i by omega, hxi_lt, true_and]
      by_cases h1 : d * (x + i) ∈ F <;> by_cases h2 : d * (x + i) ∈ G' <;> simp_all
    by_contra hne
    have hcond : x ∈ P ↔ x + i ∉ Q := by tauto
    have h0 := hRZ_eq (by omega : 0 < x + i) hxi_lt
    simp only [tMul] at h0
    have hxmem : (⟨x, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hxmem] at h0
    have hZX : Z (x + i) ⟨x, by omega⟩ = MvPolynomial.X x := by
      rw [hZ_pos (x + i) hx0 (by omega), ite_eq_left hcond]
    have hsub_x : x + i - x = i := by omega
    simp only [show x ≤ x + i by omega, dite_true, hsub_x, hZX] at h0
    have hsub_compl : ({s | e ∣ s} : Set ℕ) ⊆ {x}ᶜ := fun s hs hsex => by
      rw [Set.mem_singleton_iff] at hsex; subst hsex; exact hex hs
    have hR_i_mem : R' ⟨i, by omega⟩ ∈ MvPolynomial.supported ℚ {x}ᶜ :=
      supported_mono' hsub_compl (hR'_mem i (by omega) (by omega))
    have hS_mem : (∑ j ∈ Finset.univ.erase (⟨x, by omega⟩ : Fin m),
        (if h : j.val ≤ x + i then R' ⟨x + i - j.val, by omega⟩ * Z (x + i) j else 0)) ∈
        MvPolynomial.supported ℚ {x}ᶜ := by
      refine Subalgebra.sum_mem _ fun j hj => ?_
      have hjne : j.val ≠ x := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      split_ifs with hle
      · exact Subalgebra.mul_mem _ (supported_mono' hsub_compl
          (hR'_mem (x + i - j.val) (by omega) (by omega)))
          (hZ_mem (x + i) j.isLt (by by_cases hj0 : j.val = 0 <;> simp [hj0, hjne]))
      · exact Subalgebra.zero_mem _
    have hderiv := congrArg (MvPolynomial.pderiv x) h0
    have hnotx : x ∉ ({x}ᶜ : Set ℕ) := by simp
    have hdR : MvPolynomial.pderiv x (R' ⟨i, by omega⟩) = 0 :=
      pderiv_eq_zero_of_supported hR_i_mem hnotx
    have hdS : MvPolynomial.pderiv x (∑ j ∈ Finset.univ.erase (⟨x, by omega⟩ : Fin m),
        (if h : j.val ≤ x + i then R' ⟨x + i - j.val, by omega⟩ * Z (x + i) j else 0)) = 0 :=
      pderiv_eq_zero_of_supported hS_mem hnotx
    rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, hdR, hdS, map_zero] at hderiv
    simp only [mul_one, zero_mul, zero_add, add_zero] at hderiv
    have hR0 : sampleR m P Q ⟨i, by omega⟩ = 0 := (hR'_zero_iff _).mp hderiv
    exact hisupp.2.2 hR0
  have hrev_P : ∀ j, 0 < j → j < m → ¬ e ∣ j → (j ∈ P ↔ m - j ∈ P) := by
    intro j hj0 hjm hej
    have hcb := hF_rev_off j hj0 hjm hej
    unfold cutBit at hcb
    simp only [P, mem_sampleCuts, hj0, hjm, show 0 < m - j by omega,
      show m - j < m by omega, true_and]
    by_cases h1 : d * j ∈ F <;> by_cases h2 : d * (m - j) ∈ F
    · exact iff_of_true h1 h2
    · exfalso; rw [ite_eq_left h1, ite_eq_right h2] at hcb; omega
    · exfalso; rw [ite_eq_right h1, ite_eq_left h2] at hcb; omega
    · exact iff_of_false h1 h2
  have hdir : ∀ x i, 0 < i → i < m - e → IsSupported m P Q i → ¬ e ∣ x → x + i < m →
      ¬ e ∣ (x + i) → (x ∈ P ↔ x + i ∈ P) := by
    intro x i hi0 hie hisupp hex hxi hexi
    have hx0 : 0 < x := Nat.pos_of_ne_zero fun h0 => hex (h0 ▸ dvd_zero e)
    by_cases hcase : x + i ≤ m - e
    · exact hedge_le x i hi0 hie hisupp hex hcase
    · have hei : e ∣ i := hedge_dvd i hi0 hie hisupp
      have him2e : i ≤ m - 2 * e := by
        have hpos_sub : 0 < m - e - i := by omega
        have := Nat.le_of_dvd hpos_sub (Nat.dvd_sub (Nat.dvd_sub hem (dvd_refl e)) hei)
        omega
      have he_mx : ¬ e ∣ m - (x + i) := fun h1 => hexi (by
        have := Nat.dvd_sub hem h1; rwa [show m - (m - (x + i)) = x + i by omega] at this)
      have hstep := hedge_le (m - (x + i)) i hi0 hie hisupp he_mx (by omega)
      rw [show m - (x + i) + i = m - x by omega] at hstep
      have hr1 := hrev_P x hx0 (by omega) hex
      have hr2 := hrev_P (x + i) (by omega) hxi hexi
      tauto
  have hadj_P : ∀ x y, ¬ e ∣ x → AdjE m P Q e x y → (x ∈ P ↔ y ∈ P) ∧ ¬ e ∣ y := by
    intro x y hex ⟨hx, hy, i, hi0, hie, hisupp, hxy⟩
    have hei : e ∣ i := hedge_dvd i hi0 hie hisupp
    have hey : ¬ e ∣ y := by
      rcases hxy with rfl | rfl
      · intro h1; exact hex ((Nat.dvd_add_left hei).mp h1)
      · intro h1; exact hex (Nat.dvd_add h1 hei)
    refine ⟨?_, hey⟩
    rcases hxy with rfl | rfl
    · exact hdir x i hi0 hie hisupp hex hy hey
    · exact (hdir y i hi0 hie hisupp hey hx hex).symm
  have hreach_P : ∀ j₁ j₂, 0 < j₁ → j₁ < m → 0 < j₂ → j₂ < m → ¬ e ∣ j₁ →
      j₁ % e = j₂ % e → (j₁ ∈ P ↔ j₂ ∈ P) := by
    intro j₁ j₂ hj₁0 hj₁m hj₂0 hj₂m hej₁ hmod
    have hr := hreach_e j₁ hj₁m j₂ hj₂m hmod
    clear hj₂0 hj₂m hmod
    suffices hsuff : (j₁ ∈ P ↔ j₂ ∈ P) ∧ ¬ e ∣ j₂ from hsuff.1
    induction hr with
    | refl => exact ⟨Iff.rfl, hej₁⟩
    | tail _ hstep ih =>
      obtain ⟨hP, hend⟩ := ih
      obtain ⟨hP', hend'⟩ := hadj_P _ _ hend hstep
      exact ⟨hP.trans hP', hend'⟩
  have hsupp_all : ∀ j, j < m → IsSupported m P Q j → e ∣ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hjm hjsupp
      by_contra hej
      have hj0 : 0 < j := hjsupp.2.1
      have h0 := hRZ_eq hj0 hjm
      simp only [tMul] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))] at h0
      simp only [Nat.zero_le, dite_true, Nat.sub_zero, hZ_0, mul_one] at h0
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          (if h : i.val ≤ j then R' ⟨j - i.val, by omega⟩ * Z j i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun h1 =>
          (Finset.mem_erase.mp hi).1 (Fin.ext h1)
        split_ifs with hle
        · by_cases he_sub : e ∣ j - i.val
          · have hei : ¬ e ∣ i.val := fun h1 => hej (by
              have := Nat.dvd_add he_sub h1; rwa [Nat.sub_add_cancel hle] at this)
            have hmod : i.val % e = j % e := by
              obtain ⟨q, hq⟩ := he_sub
              rw [show j = i.val + e * q by omega, Nat.add_mul_mod_self_left]
            have hP_eq := hreach_P i.val j hi0 i.isLt hj0 hjm hei hmod
            have hPQ_j : j ∈ P ↔ j ∈ Q := by
              have hcb := hFG_off j hj0 hjm hej; unfold cutBit at hcb
              simp only [P, Q, mem_sampleCuts, hj0, hjm, true_and]
              by_cases h1 : d * j ∈ F <;> by_cases h2 : d * j ∈ G'
              · exact iff_of_true h1 h2
              · exfalso; rw [ite_eq_left h1, ite_eq_right h2] at hcb; omega
              · exfalso; rw [ite_eq_right h1, ite_eq_left h2] at hcb; omega
              · exact iff_of_false h1 h2
            rw [hZ_pos j hi0 i.isLt, ite_eq_right (by tauto), mul_zero]
          · have hsub_pos : 0 < j - i.val := by
              by_contra h0'; apply he_sub; rw [show j - i.val = 0 by omega]; exact dvd_zero e
            have hnsupp : ¬ IsSupported m P Q (j - i.val) := fun hs =>
              he_sub (ih (j - i.val) (by omega) (by omega) hs)
            have hrz : R' ⟨j - i.val, by omega⟩ = 0 := (hR'_zero_iff _).mpr
              (by by_contra hne; exact hnsupp ⟨by omega, hsub_pos, hne⟩)
            rw [hrz, zero_mul]
        · rfl
      rw [hrest, add_zero] at h0
      have hrz : sampleR m P Q ⟨j, hjm⟩ = 0 := (hR'_zero_iff _).mp h0
      exact hjsupp.2.2 hrz
  refine ⟨e, hLe, heg, ?_, hFG_off, fun a hasupp => hsupp_all a hasupp.1 hasupp⟩
  intro j₁ j₂ hj₁0 hj₁m hj₂0 hj₂m hej₁ hmod
  have hP_eq := hreach_P j₁ j₂ hj₁0 hj₁m hj₂0 hj₂m hej₁ hmod
  unfold cutBit
  simp only [P, mem_sampleCuts, hj₁0, hj₁m, hj₂0, hj₂m, true_and] at hP_eq
  by_cases h1 : d * j₁ ∈ F <;>
    [rw [ite_eq_left h1, ite_eq_left (hP_eq.mp h1)];
     rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hP_eq.mpr h2))]]

end Joins

/-! ### First supported change (`cor:first-change`) -/

section FirstChange

private theorem preservesCol_of_dvd {d m L k : ℕ} {F : Finset ℕ}
    (hL : IsColPeriod d m F L) (hLk : L ∣ k) {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    PreservesCol d m F i k := by
  obtain ⟨q, rfl⟩ := hLk; intro j hjk
  have hstep : ∀ n, j + L * n < m → colBit d F i (j + L * n) = colBit d F i j := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hprev : j + L * n < m := by rw [Nat.mul_succ] at hn; omega
      have hper := hL.2 i hi0 hid (j + L * n) hprev
      rw [Nat.mod_eq_of_lt (by rw [Nat.mul_succ, ← add_assoc] at hn; exact hn)] at hper
      rw [Nat.mul_succ, ← add_assoc, hper, ih hprev]
  have heq := hstep q hjk; unfold colDelta; omega

/-- `cor:first-change`: if a first supported change `k` exists, then `k ≤ m - 2`, there exists
a neutral residue `0 < r < d` (with nonconstant column) such that `colDelta d F r j k` is not
constant over `j < m - k` (and similarly for `d - r`), and for any triple `(u, v, r)` or
`(u, v, d - r)` satisfying `IsTripleChoice`, some `j < m - k` has `selector ≠ 0`. -/
theorem cor_first_change {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ) (_hall : AllGridEq N d F G') {k : ℕ}
    (hk : IsFirstSupportedChange d m F G' k) :
    k ≤ m - 2 ∧
      ∃ r, 0 < r ∧ r < d ∧ γ (r : ZMod d) = 0 ∧ γ ((d - r : ℕ) : ZMod d) = 0 ∧
        ¬ IsColConst d m F r ∧ ¬ IsColConst d m F (d - r) ∧
        (∃ j₁ < m - k, ∃ j₂ < m - k, colDelta d F r j₁ k ≠ colDelta d F r j₂ k) ∧
        (∃ j₁ < m - k, ∃ j₂ < m - k,
          colDelta d F (d - r) j₁ k ≠ colDelta d F (d - r) j₂ k) ∧
        (∀ u v, IsTripleChoice d γ u v r → ∃ j < m - k, selector d γ F u r k j ≠ 0) ∧
        (∀ u v, IsTripleChoice d γ u v (d - r) →
          ∃ j < m - k, selector d γ F u (d - r) k j ≠ 0) := by
  have hm : 0 < m := by have := h.three_m; omega
  have hvary : ¬ ∀ i, 0 < i → i < d → ∀ j₁, j₁ + k < m → ∀ j₂, j₂ + k < m →
      colDelta d F i j₁ k = colDelta d F i j₂ k := by
    intro hconst
    obtain ⟨hLg, hcut⟩ := prop_cutoff h (Or.inr ⟨k, hk, hconst⟩)
    obtain ⟨e, hLe, _, _, _, hsupp⟩ := lem_joins h _hall hLg hcut
    exact hk.2.1 fun i hi0 hid =>
      preservesCol_of_dvd (leastColPeriod_isColPeriod F hm) (hLe.trans (hsupp k hk.1)) hi0 hid
  have hk_le : k ≤ m - 2 := by
    by_contra hgt; apply hvary
    intro i _ _ j₁ hj₁ j₂ hj₂
    rw [show j₁ = 0 by omega, show j₂ = 0 by omega]
  refine ⟨hk_le, ?_⟩
  have hex : ∃ r, 0 < r ∧ r < d ∧
      ∃ j₁ < m - k, ∃ j₂ < m - k, colDelta d F r j₁ k ≠ colDelta d F r j₂ k := by
    by_contra hno; apply hvary
    intro i hi0 hid j₁ hj₁ j₂ hj₂; by_contra hne
    exact hno ⟨i, hi0, hid, j₁, by omega, j₂, by omega, hne⟩
  obtain ⟨r, hr0, hrd, j₁, hj₁, j₂, hj₂, hdiff⟩ := hex
  have hnotconst_of : ∀ t, (∃ a₁ < m - k, ∃ a₂ < m - k, colDelta d F t a₁ k ≠ colDelta d F t a₂ k) →
      ¬ IsColConst d m F t := by
    intro t ⟨a₁, ha₁, a₂, ha₂, hne⟩ hc; apply hne
    have := hc (a₁ + k) (by omega) a₁ (by omega)
    have := hc (a₂ + k) (by omega) a₂ (by omega)
    unfold colDelta; omega
  have hnotconst_r := hnotconst_of r ⟨j₁, hj₁, j₂, hj₂, hdiff⟩
  have hγr : γ (r : ZMod d) = 0 := by
    rcases h.γ_vals (r : ZMod d) with hneg | hzero | hpos
    · exfalso; apply hnotconst_r; intro a ha b hb
      rw [(h.active_colBit hr0 hrd ha).2 hneg, (h.active_colBit hr0 hrd hb).2 hneg]
    · exact hzero
    · exfalso; apply hnotconst_r; intro a ha b hb
      rw [(h.active_colBit hr0 hrd ha).1 hpos, (h.active_colBit hr0 hrd hb).1 hpos]
  have hγdr : γ ((d - r : ℕ) : ZMod d) = 0 := by
    rw [← neg_natCast_eq hrd.le, h.γ_odd, hγr, neg_zero]
  have hrev_delta : ∀ j, j < m - k →
      colDelta d F (d - r) (m - 1 - (j + k)) k = -colDelta d F r j k := fun j hj => by
    have h2 := h.colBit_rev hr0 hrd (show j < m by omega)
    have h3 := h.colBit_rev hr0 hrd (show j + k < m by omega)
    rw [hγr, sub_eq_zero] at h2 h3
    unfold colDelta; rw [show m - 1 - (j + k) + k = m - 1 - j by omega, ← h2, ← h3]; ring
  have hdiff_dr : ∃ a₁ < m - k, ∃ a₂ < m - k,
      colDelta d F (d - r) a₁ k ≠ colDelta d F (d - r) a₂ k := by
    refine ⟨m - 1 - (j₁ + k), by omega, m - 1 - (j₂ + k), by omega, ?_⟩
    rw [hrev_delta j₁ hj₁, hrev_delta j₂ hj₂]
    exact fun heq => hdiff (neg_inj.mp heq)
  have hsel : ∀ t, (∃ a₁ < m - k, ∃ a₂ < m - k, colDelta d F t a₁ k ≠ colDelta d F t a₂ k) →
      ∀ u, ∃ j < m - k, selector d γ F u t k j ≠ 0 := by
    intro t ⟨a₁, ha₁, a₂, ha₂, hne⟩ u; by_contra hno; apply hne
    have h1 : selector d γ F u t k a₁ = 0 := by by_contra hne1; exact hno ⟨a₁, ha₁, hne1⟩
    have h2 : selector d γ F u t k a₂ = 0 := by by_contra hne2; exact hno ⟨a₂, ha₂, hne2⟩
    unfold selector at h1 h2
    have hpos : (1 : ℤ) + |γ (u : ZMod d)| ≠ 0 := by have := abs_nonneg (γ (u : ZMod d)); omega
    exact mul_left_cancel₀ hpos (by linarith)
  refine ⟨r, hr0, hrd, hγr, hγdr, hnotconst_r, hnotconst_of (d - r) hdiff_dr,
    ⟨j₁, hj₁, j₂, hj₂, hdiff⟩, hdiff_dr, fun u _ _ => hsel r ⟨j₁, hj₁, j₂, hj₂, hdiff⟩ u,
    fun u _ _ => hsel (d - r) hdiff_dr u⟩

end FirstChange

end SkewRibbonTensor
