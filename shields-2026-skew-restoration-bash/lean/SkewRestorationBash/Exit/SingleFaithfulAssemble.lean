/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleTopDerivative
import SkewRestorationBash.Exit.SingleFaithfulBeta
import SkewRestorationBash.Exit.SingleFaithfulInj

/-!
# Non-divisibility of a spliced whole by a prime free of its top raw

The whole of a splice `A ⋆ B` contains its top raw `h_{N + d_B}` to degree one, because the
derivative at that raw is the splice's corner.  A prime `g` whose own raws lie below that index
does not divide it.
-/

namespace SkewRestorationBash

namespace Faithful

open MvPolynomial CornerGluing PeriodBand

/-- The top raw occurs in a nonvanishing-corner determinant, for any `M = N + 1`. -/
theorem one_le_degreeOf_top' {M N : ℕ} (hN : M = N + 1) (r c : Fin M → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hc0 : c ⟨0, by omega⟩ = 0) (hk : 0 < r ⟨N, by omega⟩)
    (hcorner : cornerDet hN r c ≠ 0) :
    1 ≤ (rawMatrix hh r c).det.degreeOf ((r ⟨N, by omega⟩).toNat.toPNat') := by
  subst hN
  refine one_le_degreeOf_top r c hr hc hc0 hk ?_
  have e : (Matrix.of fun i j : Fin N => hh (r ⟨i.val, by omega⟩ - c ⟨j.val + 1, by omega⟩)) =
      (rawMatrix hh r c).submatrix Fin.castSucc Fin.succ := by
    refine Matrix.ext fun i j => ?_
    simp only [rawMatrix, Matrix.of_apply, Matrix.submatrix_apply]
    rfl
  unfold cornerDet at hcorner
  rwa [e] at hcorner

theorem splice_top_row {m k : ℕ} (N : ℤ) (rA : Fin (m + 1) → ℤ) (rB : Fin (k + 1) → ℤ)
    (hM : m + 1 + k = (m + k) + 1) :
    ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ⟨m + k, by show m + k < m + 1 + k; omega⟩ = N + rB (Fin.last k) := by
  have : (Fin.castAdd (k + 1) (Fin.last m)).succAbove (⟨m + k, by show m + k < m + 1 + k; omega⟩ : Fin (m + 1 + k)) =
      Fin.natAdd (m + 1) (Fin.last k) := by
    apply Fin.ext
    rw [succAbove_val]
    simp
    omega
  simp only [Function.comp_apply]
  rw [this, Fin.append_right]

theorem splice_first_col {m k : ℕ} (N : ℤ) (cA : Fin (m + 1) → ℤ) (cB : Fin (k + 1) → ℤ)
    (hcA0 : cA 0 = 0) :
    ((Fin.append cA fun j => N + cB j) ∘
      (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove) ⟨0, by show 0 < m + 1 + k; omega⟩ = 0 := by
  have : (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove (⟨0, by show 0 < m + 1 + k; omega⟩ : Fin (m + 1 + k)) =
      Fin.castAdd (k + 1) (0 : Fin (m + 1)) := by
    apply Fin.ext
    rw [succAbove_val]
    simp
  simp only [Function.comp_apply]
  rw [this, Fin.append_left, hcA0]

/-- A spliced whole is not divisible by a prime `g` that does not involve the splice's top raw. -/
theorem splice_whole_not_dvd {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ)
    (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) (hcA0 : cA 0 = 0) (hA : IncConnected rA cA) (hB : IncConnected rB cB)
    {g : MvPolynomial ℕ+ ℚ} (hg : Prime g) (htop : 0 < N + rB (Fin.last k))
    (hgζ : g.degreeOf ((N + rB (Fin.last k)).toNat.toPNat') = 0) :
    ¬ g ∣ (PeriodBand.rawMatrix hh
      ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ((Fin.append cA fun j => N + cB j) ∘
        (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove)).det := by
  obtain ⟨h1, h2⟩ := join_strictMono_comp N rA cA rB cB hrA hcA hrB hcB hArc hBrc hrN hc0
  have hM : m + 1 + k = (m + k) + 1 := by omega
  have htop' := splice_top_row N rA rB hM
  refine splice_not_dvd N rA cA rB cB hrA hcA hrB hcB hArc hBrc hrN hc0 hA hB hg
    ((N + rB (Fin.last k)).toNat.toPNat') hgζ ?_
  have := one_le_degreeOf_top' hM _ _ h1 h2 (splice_first_col N cA cB hcA0)
    (by rw [htop']; exact htop) (splice_corner_ne_zero N rA cA rB cB hrA hcA hrB hcB hArc hBrc
      hrN hc0 hA hB)
  rwa [htop'] at this

/-- The corner of a splice is the product of the corners of the two factors. -/
theorem splice_corner_eq {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hrA : ∀ i : Fin m, rA i.castSucc < N) (hcB : ∀ j : Fin k, 0 < cB j.succ) :
    cornerDet (M := m + 1 + k) (N := m + k) (by omega)
      ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ((Fin.append cA fun j => N + cB j) ∘
        (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove) =
    ((rawMatrix hh rA cA).submatrix Fin.castSucc Fin.succ).det *
      ((rawMatrix hh rB cB).submatrix Fin.castSucc Fin.succ).det := by
  have hneg : ∀ d < 0, hh d = 0 := fun d hd => by simp [hh, hd]
  have key := PeriodBand.corner_splice hh hneg N (fun i : Fin m => rA i.castSucc)
    (fun j : Fin m => cA j.succ) (fun i : Fin k => rB i.castSucc) (fun j : Fin k => cB j.succ)
    hrA hcB
  have hR : ∀ i : Fin (m + k), ((Fin.append rA fun i => N + rB i) ∘
      (Fin.castAdd (k + 1) (Fin.last m)).succAbove) ⟨i.val, by show i.val < m + 1 + k; omega⟩ =
      Fin.append (fun i : Fin m => rA i.castSucc) (fun i : Fin k => N + rB i.castSucc) i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have : (Fin.castAdd (k + 1) (Fin.last m)).succAbove
          (⟨(Fin.castAdd k i).val, by show _ < m + 1 + k; omega⟩ : Fin (m + 1 + k)) =
          Fin.castAdd (k + 1) i.castSucc := by
        apply Fin.ext
        rw [succAbove_val]
        simp
      simp only [Function.comp_apply]
      rw [this, Fin.append_left, Fin.append_left]
    · have : (Fin.castAdd (k + 1) (Fin.last m)).succAbove
          (⟨(Fin.natAdd m i).val, by show _ < m + 1 + k; omega⟩ : Fin (m + 1 + k)) =
          Fin.natAdd (m + 1) i.castSucc := by
        apply Fin.ext
        rw [succAbove_val]
        simp
        omega
      simp only [Function.comp_apply]
      rw [this, Fin.append_right, Fin.append_right]
  have hC : ∀ j : Fin (m + k), ((Fin.append cA fun j => N + cB j) ∘
      (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove)
        ⟨j.val + 1, by show j.val + 1 < m + 1 + k; omega⟩ =
      Fin.append (fun j : Fin m => cA j.succ) (fun j : Fin k => N + cB j.succ) j := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have : (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove
          (⟨(Fin.castAdd k j).val + 1, by show _ < m + 1 + k; omega⟩ : Fin (m + 1 + k)) =
          Fin.castAdd (k + 1) j.succ := by
        apply Fin.ext
        rw [succAbove_val]
        simp
      simp only [Function.comp_apply]
      rw [this, Fin.append_left, Fin.append_left]
    · have : (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove
          (⟨(Fin.natAdd m j).val + 1, by show _ < m + 1 + k; omega⟩ : Fin (m + 1 + k)) =
          Fin.natAdd (m + 1) j.succ := by
        apply Fin.ext
        rw [succAbove_val]
        simp
        omega
      simp only [Function.comp_apply]
      rw [this, Fin.append_right, Fin.append_right]
  show _ = (rawMatrix hh (fun i : Fin m => rA i.castSucc) (fun j : Fin m => cA j.succ)).det *
    (rawMatrix hh (fun i : Fin k => rB i.castSucc) (fun j : Fin k => cB j.succ)).det
  rw [← key]
  unfold cornerDet
  congr 1
  ext i j
  simp only [Matrix.of_apply, rawMatrix]
  rw [hR i, hC j]

theorem degreeOf_eq_zero_of_notMem_vars {σ : Type*} {p : MvPolynomial σ ℚ} {n : σ}
    (h : n ∉ p.vars) : p.degreeOf n = 0 := by
  classical
  rw [MvPolynomial.degreeOf_def]
  refine Multiset.count_eq_zero.mpr fun hm => h ?_
  obtain ⟨d, hd, hn⟩ := (MvPolynomial.mem_degrees).mp hm
  have hd : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
  exact (MvPolynomial.mem_vars n).mpr ⟨d, hd, hn⟩

/-- A determinant of raws all below `T` does not involve a variable of index at least `T`. -/
theorem notMem_vars_det {n : ℕ} (r c : Fin n → ℤ) (T : ℕ) (hT : ∀ i j, r i - c j < T)
    (ζ : ℕ+) (hζ : T ≤ ζ) : ζ ∉ (rawMatrix hh r c).det.vars := by
  classical
  let S : Finset ℕ+ := (Finset.Icc 1 (T - 1)).image Nat.toPNat'
  have hζS : ζ ∉ S := by
    intro hmem
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.mp hmem
    have h1 := Finset.mem_Icc.mp ha
    have h2 := congrArg PNat.val haz
    have h4 : (a.toPNat' : ℕ) = a := by simp [Nat.toPNat'_coe]; omega
    rw [h4] at h2
    omega
  intro hm
  refine hζS (Gamma.vars_det_subset _ S (fun i j => ?_) hm)
  simp only [rawMatrix, Matrix.of_apply]
  have hd := hT i j
  by_cases h1 : r i - c j < 0
  · have : hh (r i - c j) = 0 := by simp [hh, h1]
    rw [this]; simp
  · by_cases h2 : r i - c j = 0
    · rw [h2]; simp
    · have h3 : 0 < r i - c j := by omega
      rw [hh_pos h3, MvPolynomial.vars_X]
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_image.mpr ⟨(r i - c j).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

/-- The top-raw derivative of a determinant, for any `M = N + 1`. -/
theorem pderiv_top_det' {M N : ℕ} (hN : M = N + 1) (r c : Fin M → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hc0 : c ⟨0, by omega⟩ = 0) (hk : 0 < r ⟨N, by omega⟩) :
    pderiv ((r ⟨N, by omega⟩).toNat.toPNat') (rawMatrix hh r c).det =
      ((-1 : Lambda) ^ N) * cornerDet hN r c := by
  subst hN
  refine (pderiv_top_det r c hr hc hc0 hk).trans ?_
  unfold cornerDet
  rfl

/-- A positive head and a genuine unit have distinct cleared residues in a spliced context: the
top raw `ζ` of the splice `A ⋆ B` is absent from `g`, `s_B` and `s_A`, and the derivative of
`s_{A⋆B}` at `ζ` is `± κ_A κ_B`, with `κ_B` free of the raw `d` in which `g` has positive degree. -/
theorem splice_ne_unit {F : Type*} [Field F] {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ)
    (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) (hcA0 : cA 0 = 0) (hA : IncConnected rA cA) (hB : IncConnected rB cB)
    {g : MvPolynomial ℕ+ ℚ} (hg : Prime g) (res : Residue (F := F) g)
    (hN : 0 < N) (hv : 0 < rB (Fin.last k))
    (hgv : ((N + rB (Fin.last k)).toNat.toPNat') ∉ g.vars)
    (hsB : ¬ g ∣ (rawMatrix hh rB cB).det)
    (hκA : ¬ g ∣ ((rawMatrix hh rA cA).submatrix Fin.castSucc Fin.succ).det)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hd : (rB (Fin.last k)).toNat ≤ d) :
    ¬ (res.bar (rawMatrix hh
        ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
        ((Fin.append cA fun j => N + cB j) ∘
          (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove)).det / res.bar (rawMatrix hh rB cB).det
      = res.bar (rawMatrix hh rA cA).det / res.bar 1) := by
  obtain ⟨h1, h2⟩ := join_strictMono_comp N rA cA rB cB hrA hcA hrB hcB hArc hBrc hrN hc0
  have hM : m + 1 + k = (m + k) + 1 := by omega
  have htop' := splice_top_row N rA rB hM
  have htop : 0 < N + rB (Fin.last k) := by omega
  set ζ : ℕ+ := (N + rB (Fin.last k)).toNat.toPNat' with hζ
  have hζv : (ζ : ℕ) = (N + rB (Fin.last k)).toNat := toPNat_val htop
  have hrAi : ∀ i : Fin m, rA i.castSucc < N := fun i => hrN ▸ hrA (Fin.castSucc_lt_last i)
  have hcBj : ∀ j : Fin k, 0 < cB j.succ := fun j => hc0 ▸ hcB (Fin.succ_pos j)
  have hcB0 : ∀ j, 0 ≤ cB j := fun j => hc0 ▸ hcB.monotone (Fin.zero_le j)
  have hcA0' : ∀ j, 0 ≤ cA j := fun j => hcA0 ▸ hcA.monotone (Fin.zero_le j)
  have hrBle : ∀ i, rB i ≤ rB (Fin.last k) := fun i => hrB.monotone (Fin.le_last i)
  have hrAle : ∀ i, rA i ≤ N := fun i => hrN ▸ hrA.monotone (Fin.le_last i)
  have hgζ : g.degreeOf ζ = 0 := degreeOf_eq_zero_of_notMem_vars hgv
  have hκB : ((rawMatrix hh rB cB).submatrix Fin.castSucc Fin.succ).det ≠ 0 :=
    corner_ne_zero_of_incConnected rB cB hrB hcB hB
  refine positive_ne_unit hg res hsB hg.not_dvd_one ζ (pderiv_eq_zero_of_notMem_vars hgv)
    (a₀ := ((-1 : Lambda) ^ (m + k)) *
      ((rawMatrix hh rB cB).submatrix Fin.castSucc Fin.succ).det)
    (k := ((rawMatrix hh rA cA).submatrix Fin.castSucc Fin.succ).det) ?_ ?_ ?_ hκA ?_ d hgd ?_
  · exact pderiv_eq_zero_of_notMem_vars (notMem_vars_det rB cB (N + rB (Fin.last k)).toNat (fun i j => by
      have := hrBle i; have := hcB0 j; omega) ζ (by omega))
  · have := pderiv_top_det' hM _ _ h1 h2 (splice_first_col N cA cB hcA0)
      (by rw [htop']; exact htop)
    rw [htop'] at this
    rw [show ((N + rB (Fin.last k)).toNat.toPNat') = ζ from rfl] at this
    rw [this, splice_corner_eq N rA cA rB cB hrAi hcBj]
    ring
  · exact pderiv_eq_zero_of_notMem_vars (notMem_vars_det rA cA (N + rB (Fin.last k)).toNat (fun i j => by
      have := hrAle i; have := hcA0' j; omega) ζ (by omega))
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hκB
  · refine degreeOf_eq_zero_of_notMem_vars fun hm => ?_
    have hm2 := MvPolynomial.vars_mul _ _ hm
    rw [Finset.mem_union] at hm2
    rcases hm2 with hm3 | hm3
    · rw [show ((-1 : Lambda) ^ (m + k)) = MvPolynomial.C ((-1 : ℚ) ^ (m + k)) by simp,
        MvPolynomial.vars_C] at hm3
      simp at hm3
    · have hkc : ((rawMatrix hh rB cB).submatrix Fin.castSucc Fin.succ) =
          rawMatrix hh (fun i : Fin k => rB i.castSucc) (fun j : Fin k => cB j.succ) := rfl
      rw [hkc] at hm3
      exact notMem_vars_det (fun i : Fin k => rB i.castSucc) (fun j : Fin k => cB j.succ)
        (d : ℕ) (fun i j => by
          have := hrB (Fin.castSucc_lt_last i); have := hcBj j; omega) d le_rfl hm3

end Faithful

end SkewRestorationBash
