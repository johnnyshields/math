/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadNative
import SkewRestorationBash.Exit.StraightHeadAggregate
import SkewCoframeRigidity.RowDegreeCoherent

/-!
# The column determinant is irreducible

`A_w = det (h_{i+1-j})_{i,j<w}` is the physical image of the Schur polynomial of a connected
column, so it is irreducible; with its least-weight monomial `h_1^w` it controls the column case of
`a27geometry:straight-head-consumer`.
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram complete CompleteRing)
open SkewCoframeRigidity.Coframe (CohRing physInclude letterOf)

theorem physInclude_complete (k : ℤ) : physInclude (complete k) = letterOf hGen k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [← SkewCoframeRigidity.Coframe.physSpec_letterOf]
    simp [letterOf, hk]
  · rw [← SkewCoframeRigidity.Coframe.physSpec_letterOf]
    simp [letterOf, SkewCoframeRigidity.Coframe.physSpec, hGen]
  · rw [← SkewCoframeRigidity.Coframe.physSpec_letterOf]
    have hk0 : k.toNat ≠ 0 := by omega
    simp [letterOf, hk.not_gt, SkewCoframeRigidity.Coframe.physSpec, hGen, hk0]

/-- The column board: rows `1, …, w` against columns `0, …, w - 1`. -/
noncomputable def colDet (w : ℕ) : CohRing :=
  (polyBoard (fun i : Fin w => i.val + 1) (fun j : Fin w => j.val)).det

/-- The connected column as a beta diagram: rows `w, …, 1`, columns `w - 1, …, 0`. -/
def colBeta (m : ℕ) : BetaDiagram (m + 1) where
  row i := ((m + 1 - i.val : ℕ) : ℤ)
  col i := ((m - i.val : ℕ) : ℤ)
  row_strictAnti := fun a b hab => by
    have h1 : a.val < b.val := hab
    have hb := b.isLt
    show ((m + 1 - b.val : ℕ) : ℤ) < ((m + 1 - a.val : ℕ) : ℤ)
    omega
  col_strictAnti := fun a b hab => by
    have h1 : a.val < b.val := hab
    have hb := b.isLt
    show ((m - b.val : ℕ) : ℤ) < ((m - a.val : ℕ) : ℤ)
    omega
  row_nonempty := fun i => by
    have hi := i.isLt
    show ((m - i.val : ℕ) : ℤ) < ((m + 1 - i.val : ℕ) : ℤ)
    omega

theorem colBeta_connected (m : ℕ) : (colBeta m).Connected := by
  refine ⟨by omega, fun i hi => ?_⟩
  have := i.isLt
  simp only [colBeta]
  omega

theorem colDet_eq_physInclude (m : ℕ) :
    colDet (m + 1) = physInclude (colBeta m).schur := by
  unfold colDet BetaDiagram.schur BetaDiagram.matrix
  rw [AlgHom.map_det physInclude]
  have : physInclude.mapMatrix (Matrix.of fun i j =>
      complete (((colBeta m).row i) - ((colBeta m).col j))) =
      (polyBoard (fun i : Fin (m + 1) => i.val + 1) (fun j : Fin (m + 1) => j.val)).submatrix
        Fin.revPerm Fin.revPerm := by
    refine Matrix.ext fun i j => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.submatrix_apply, polyBoard]
    rw [physInclude_complete]
    congr 1
    have hi := i.isLt
    have hj := j.isLt
    simp only [colBeta, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [this, Matrix.det_submatrix_equiv_self]

theorem colDet_irreducible (m : ℕ) : Irreducible (colDet (m + 1)) := by
  rw [colDet_eq_physInclude]
  exact SkewCoframeRigidity.Coframe.physInclude_irreducible
    (BetaDiagram.schur_irreducible _ (colBeta_connected m))

theorem colDet_hasUnitMin (w : ℕ) : HasUnitMin (colDet w) (Finsupp.single 1 w) := by
  have h := det_polyBoard_hasUnitMin (fun i : Fin w => i.val + 1) (fun j : Fin w => j.val)
    (fun a b hab => by simpa using hab) (fun a b hab => hab) (fun i => by omega)
  have e : permMon (fun i : Fin w => i.val + 1) (fun j : Fin w => j.val) 1 = Finsupp.single 1 w := by
    unfold permMon
    simp only [Equiv.Perm.coe_one, id_eq, Nat.add_sub_cancel]
    simp [entryMon, Finsupp.single_add, Finset.sum_const]
  rw [e] at h
  exact h

theorem eq_colDet_pow_of_dvd_unitMin (m u : ℕ) {P : CohRing} {μ : ℕ →₀ ℕ} (hP : HasUnitMin P μ)
    (hd : P ∣ (colDet (m + 1)) ^ u) :
    ∃ k, k ≤ u ∧ P = (colDet (m + 1)) ^ k ∧ μ = Finsupp.single 1 ((m + 1) * k) := by
  classical
  have hirr := colDet_irreducible m
  obtain ⟨k, hk, hass⟩ := (dvd_prime_pow hirr.prime u).mp hd
  obtain ⟨v, hv⟩ := hass
  obtain ⟨c, hcu, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp v.isUnit
  have hc0 : c ≠ 0 := hcu.ne_zero
  have hP' : P = MvPolynomial.C c⁻¹ * (colDet (m + 1)) ^ k := by
    have h1 : P * MvPolynomial.C c = (colDet (m + 1)) ^ k := by rw [← hc]; exact hv
    calc P = P * (MvPolynomial.C c * MvPolynomial.C c⁻¹) := by
          rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc0]; simp
      _ = MvPolynomial.C c⁻¹ * (colDet (m + 1)) ^ k := by
          rw [← mul_assoc, h1, mul_comm]
  have hpow : ∀ n, HasUnitMin ((colDet (m + 1)) ^ n) (Finsupp.single 1 ((m + 1) * n)) := by
    intro n
    induction n with
    | zero => simpa using hasUnitMin_one
    | succ n ih =>
      rw [pow_succ]
      have := ih.mul (colDet_hasUnitMin (m + 1))
      rw [← Finsupp.single_add] at this
      have e : (m + 1) * (n + 1) = (m + 1) * n + (m + 1) := by ring
      rw [e]
      exact this
  have hcoef := proportional_const_eq_one_of_min_monomials c⁻¹ hP' hP (hpow k)
  rw [hcoef] at hP'
  refine ⟨k, hk, by simpa using hP', ?_⟩
  have h1 : HasUnitMin P (Finsupp.single 1 ((m + 1) * k)) := by
    rw [hP']; simpa using hpow k
  by_contra hne
  have hmem : μ ∈ P.support := by rw [MvPolynomial.mem_support_iff, hP.1]; exact one_ne_zero
  have hmem' : Finsupp.single 1 ((m + 1) * k) ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, h1.1]; exact one_ne_zero
  have a1 := hP.2 _ hmem' (Ne.symm hne)
  have a2 := h1.2 _ hmem hne
  omega

/-- A strictly increasing list of naturals bounded by `w` has at most `w + 1` entries. -/
theorem strictMono_card_le {m w : ℕ} (r : Fin m → ℕ) (hr : StrictMono r) (hb : ∀ i, r i ≤ w) :
    m ≤ w + 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · omega
  · have h1 : ∀ n (hn : n < m), n ≤ r ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro hn; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have := hr (show (⟨n, by omega⟩ : Fin m) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
        have := ih (by omega)
        omega
    have := h1 (m - 1) (by omega)
    have := hb ⟨m - 1, by omega⟩
    omega

theorem totalDegree_pow_eq {A : CohRing} (hA : A ≠ 0) (n : ℕ) :
    (A ^ n).totalDegree = n * A.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero n hA) hA, ih]
    ring

theorem native_col_of_budget {ι : Type*} (s : Finset ι) (m : ι → ℕ) (r c : ∀ i, Fin (m i) → ℕ)
    (hr : ∀ i, StrictMono (r i)) (hc : ∀ i, StrictMono (c i))
    (hfeas : ∀ i ∈ s, ∀ a, c i a ≤ r i a) {w' u z : ℕ} (hb : ∀ i a, r i a ≤ w' + 1)
    (hprod : ∏ i ∈ s, (polyBoard (r i) (c i)).det = (colDet (w' + 1)) ^ u)
    (hs : s.card = u + z) (hsum : ∑ i ∈ s, m i = u * (w' + 1) + z * (w' + 2)) :
    ∀ i ∈ s, (m i = w' + 1 ∧ ∀ a, r i a = a.val + 1 ∧ c i a = a.val) ∨
      (m i = w' + 2 ∧ ∀ a, r i a = a.val ∧ c i a = a.val) := by
  classical
  have hk : ∀ i ∈ s, ∃ k, k ≤ u ∧ (polyBoard (r i) (c i)).det = (colDet (w' + 1)) ^ k ∧
      permMon (r i) (c i) 1 = Finsupp.single 1 ((w' + 1) * k) := by
    intro i hi
    have hd : (polyBoard (r i) (c i)).det ∣ (colDet (w' + 1)) ^ u :=
      hprod ▸ Finset.dvd_prod_of_mem _ hi
    obtain ⟨k, hku, hkP, hkμ⟩ := eq_colDet_pow_of_dvd_unitMin w' u
      (det_polyBoard_hasUnitMin (r i) (c i) (hr i) (hc i) (hfeas i hi)) hd
    exact ⟨k, hku, hkP, hkμ⟩
  choose! k hku hkP hkm using hk
  -- sum of the multiplicities
  have hAdeg : 0 < (colDet (w' + 1)).totalDegree := by
    have hmem : Finsupp.single 1 (w' + 1) ∈ (colDet (w' + 1)).support := by
      rw [MvPolynomial.mem_support_iff, (colDet_hasUnitMin (w' + 1)).1]; exact one_ne_zero
    have := MvPolynomial.le_totalDegree hmem
    have e : (Finsupp.single 1 (w' + 1)).sum (fun _ e => e) = w' + 1 := by
      rw [Finsupp.sum_single_index (by rfl)]
    omega
  have hsumk : ∑ i ∈ s, k i = u := by
    have h1 : ∏ i ∈ s, (polyBoard (r i) (c i)).det = (colDet (w' + 1)) ^ (∑ i ∈ s, k i) := by
      rw [Finset.prod_congr rfl hkP, Finset.prod_pow_eq_pow_sum]
    rw [h1] at hprod
    have := congrArg MvPolynomial.totalDegree hprod
    have hA0 : colDet (w' + 1) ≠ 0 := (colDet_irreducible w').ne_zero
    rw [totalDegree_pow_eq hA0, totalDegree_pow_eq hA0] at this
    exact Nat.eq_of_mul_eq_mul_right hAdeg this
  -- the entries
  have hent : ∀ i ∈ s, (∀ a, r i a - c i a = 0 ∨ r i a - c i a = 1) ∧
      (Finset.univ.filter (fun a => r i a - c i a = 1)).card = (w' + 1) * k i := fun i hi =>
    entries_of_permMon_eq_single (r i) (c i) (w := 1) (k := (w' + 1) * k i) (by omega) (hkm i hi)
  have hmle : ∀ i, m i ≤ w' + 2 := fun i => strictMono_card_le (r i) (hr i) (hb i)
  -- a board with a nonzero difference is not full
  have hfull : ∀ i ∈ s, m i = w' + 2 → ∀ a, r i a = a.val ∧ c i a = a.val := by
    intro i hi hmi a
    have key : ∀ (f : Fin (m i) → ℕ), StrictMono f → (∀ a, f a ≤ w' + 1) →
        ∀ a, f a = a.val := by
      intro f hf hfb
      have := strictMono_full (w := w' + 1) (fun a : Fin (w' + 2) => f (Fin.cast hmi.symm a))
        (fun x y hxy => hf (by simpa using hxy)) (fun a => hfb _)
      intro a
      have := this (Fin.cast hmi a)
      simpa using this
    exact ⟨key (r i) (hr i) (hb i) a, key (c i) (hc i) (fun a => (hfeas i hi a).trans (hb i a)) a⟩
  have hk01 : ∀ i ∈ s, (k i = 0 ∧ (∀ a, r i a = c i a)) ∨ (k i = 1 ∧ m i = w' + 1 ∧
      ∀ a, r i a = c i a + 1) := by
    intro i hi
    obtain ⟨hd01, hcnt⟩ := hent i hi
    rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
    · left
      refine ⟨h0, fun a => ?_⟩
      have : (Finset.univ.filter (fun a => r i a - c i a = 1)).card = 0 := by rw [hcnt, h0]; simp
      have hnone := Finset.card_eq_zero.mp this
      have h1 : ¬ (r i a - c i a = 1) := fun h => by
        have : a ∈ Finset.univ.filter (fun a => r i a - c i a = 1) := by simp [h]
        rw [hnone] at this; simp at this
      have := hfeas i hi a
      rcases hd01 a with h | h
      · omega
      · exact absurd h h1
    · right
      -- a board with a difference equal to one cannot have rank `w + 2`
      have hn1 : 0 < (Finset.univ.filter (fun a => r i a - c i a = 1)).card := by
        rw [hcnt]; exact Nat.mul_pos (by omega) hpos
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hn1
      have ha0' : r i a0 - c i a0 = 1 := (Finset.mem_filter.mp ha0).2
      have hnotfull : m i ≠ w' + 2 := fun h => by
        have := hfull i hi h a0
        omega
      have hm1 : m i ≤ w' + 1 := by have := hmle i; omega
      have hcard : (Finset.univ.filter (fun a => r i a - c i a = 1)).card ≤ m i :=
        (Finset.card_filter_le _ _).trans (by simp)
      rw [hcnt] at hcard
      have hk1 : k i = 1 := by
        by_contra hne
        have : 2 ≤ k i := by omega
        have : (w' + 1) * 2 ≤ (w' + 1) * k i := Nat.mul_le_mul_left _ this
        omega
      have hmi : m i = w' + 1 := by
        have : (w' + 1) * k i = w' + 1 := by rw [hk1]; ring
        omega
      refine ⟨hk1, hmi, fun a => ?_⟩
      have hall : (Finset.univ.filter (fun a => r i a - c i a = 1)).card = m i := by
        rw [hcnt, hk1, hmi]; ring
      have huniv : (Finset.univ.filter (fun a => r i a - c i a = 1)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hall]; simp)
      have := Finset.mem_univ a
      rw [← huniv] at this
      have h1 := (Finset.mem_filter.mp this).2
      have := hfeas i hi a
      omega
  -- the multiplicities are at most one, and exactly `u` boards are columns
  have hk10 : ∀ i ∈ s, k i = 0 ∨ k i = 1 := fun i hi => by
    rcases hk01 i hi with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hT1 : (s.filter (fun i => k i = 1)).card = u := by
    rw [Finset.card_filter, ← hsumk]
    exact Finset.sum_congr rfl fun i hi => by
      rcases hk10 i hi with h | h <;> simp [h]
  have hT0 : (s.filter (fun i => ¬ k i = 1)).card = z := by
    have := Finset.card_filter_add_card_filter_not (s := s) (fun i => k i = 1)
    omega
  have hmsum : ∑ i ∈ s.filter (fun i => ¬ k i = 1), m i =
      ∑ i ∈ s.filter (fun i => ¬ k i = 1), (w' + 2) := by
    have h1 := Finset.sum_filter_add_sum_filter_not s (fun i => k i = 1) m
    have h2 : ∑ i ∈ s.filter (fun i => k i = 1), m i = u * (w' + 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => w' + 1) (fun i hi => by
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
        rcases hk01 i hi1 with ⟨h, -⟩ | ⟨-, h, -⟩
        · omega
        · exact h)]
      simp [hT1]
    rw [Finset.sum_const, hT0]
    simp only [smul_eq_mul]
    omega
  have hm0 : ∀ i ∈ s.filter (fun i => ¬ k i = 1), m i = w' + 2 := by
    have := (Finset.sum_eq_sum_iff_of_le (fun i hi => by
      have := hmle i; exact this)).mp hmsum
    exact this
  intro i hi
  rcases hk01 i hi with ⟨h0, hrc⟩ | ⟨h1, hmi, hrc⟩
  · right
    have hmi : m i = w' + 2 := hm0 i (Finset.mem_filter.mpr ⟨hi, by omega⟩)
    exact ⟨hmi, hfull i hi hmi⟩
  · left
    refine ⟨hmi, fun a => ?_⟩
    have hca : ∀ a, c i a = a.val := by
      intro a
      have := strictMono_full (w := w') (fun x : Fin (w' + 1) => c i (Fin.cast hmi.symm x))
        (fun x y hxy => hc i (by simpa using hxy)) (fun x => by
          have h1 := hrc (Fin.cast hmi.symm x)
          have h2 := hb i (Fin.cast hmi.symm x)
          omega)
      have := this (Fin.cast hmi a)
      simpa using this
    exact ⟨by rw [hrc a, hca a], hca a⟩

open scoped Classical in
theorem native_col_flags_of_budget {ι : Type*} (s : Finset ι) {w' : ℕ} (k : ι → ℕ)
    (R C : ι → Finset (Fin (w' + 2))) (hR : ∀ i, (R i).card = k i) (hC : ∀ i, (C i).card = k i)
    {u z : ℕ}
    (hprod : ∏ i ∈ s, setDetK (R i) (C i) (k i) (hR i) (hC i) =
      (physEval (colDet (w' + 1))) ^ u)
    (hs : s.card = u + z) (hsum : ∑ i ∈ s, k i = u * (w' + 1) + z * (w' + 2)) :
    ∀ i ∈ s, (R i = Finset.univ.filter (fun a : Fin (w' + 2) => 1 ≤ a.val) ∧
        C i = Finset.univ.filter (fun a : Fin (w' + 2) => a.val ≤ w')) ∨
      (R i = Finset.univ ∧ C i = Finset.univ) := by
  let r : ∀ i, Fin (k i) → ℕ := fun i a => (((R i).orderEmbOfFin (hR i) a : Fin (w' + 2)) : ℕ)
  let c : ∀ i, Fin (k i) → ℕ := fun i a => (((C i).orderEmbOfFin (hC i) a : Fin (w' + 2)) : ℕ)
  have hrs : ∀ i, StrictMono (r i) := fun i a b hab => ((R i).orderEmbOfFin (hR i)).strictMono hab
  have hcs : ∀ i, StrictMono (c i) := fun i a b hab => ((C i).orderEmbOfFin (hC i)).strictMono hab
  have hP : ∏ i ∈ s, (polyBoard (r i) (c i)).det = (colDet (w' + 1)) ^ u := by
    apply physEval_injective
    rw [map_prod, map_pow]
    rw [← hprod]
    exact Finset.prod_congr rfl fun i _ => (setDetK_eq_physEval_polyBoard _ _ _ _).symm
  have hne : ∀ i ∈ s, (polyBoard (r i) (c i)).det ≠ 0 := by
    intro i hi h0
    have : ∏ j ∈ s, (polyBoard (r j) (c j)).det = 0 := Finset.prod_eq_zero hi h0
    rw [hP] at this
    exact pow_ne_zero u (colDet_irreducible w').ne_zero this
  have hfeas : ∀ i ∈ s, ∀ a, c i a ≤ r i a := fun i hi =>
    sorted_feasible_of_det_ne_zero (r i) (c i) (hrs i) (hcs i) (hne i hi)
  have hb : ∀ i a, r i a ≤ w' + 1 := fun i a => by
    have := ((R i).orderEmbOfFin (hR i) a).isLt
    show (((R i).orderEmbOfFin (hR i) a : Fin (w' + 2)) : ℕ) ≤ w' + 1
    omega
  have key := native_col_of_budget s k r c hrs hcs hfeas (w' := w') (u := u) (z := z) hb hP hs hsum
  intro i hi
  rcases key i hi with ⟨hm, hall⟩ | ⟨hm, hall⟩
  · left
    have hmem : ∀ x, x ∈ R i ↔ ∃ a : Fin (k i), ((R i).orderEmbOfFin (hR i) a) = x := by
      intro x
      constructor
      · intro hx
        have : x ∈ Set.range ((R i).orderEmbOfFin (hR i)) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      · rintro ⟨a, rfl⟩
        exact Finset.orderEmbOfFin_mem _ _ _
    have hmemC : ∀ x, x ∈ C i ↔ ∃ a : Fin (k i), ((C i).orderEmbOfFin (hC i) a) = x := by
      intro x
      constructor
      · intro hx
        have : x ∈ Set.range ((C i).orderEmbOfFin (hC i)) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      · rintro ⟨a, rfl⟩
        exact Finset.orderEmbOfFin_mem _ _ _
    refine ⟨?_, ?_⟩
    · ext x
      rw [hmem x]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        have := (hall a).1
        change (((R i).orderEmbOfFin (hR i) _ : Fin (w' + 2)) : ℕ) = _ at this
        try simp only [Fin.val_mk] at this
        omega
      · intro hx
        refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
        have := (hall ⟨x.val - 1, by omega⟩).1
        change (((R i).orderEmbOfFin (hR i) _ : Fin (w' + 2)) : ℕ) = _ at this
        try simp only [Fin.val_mk] at this
        omega
    · ext x
      rw [hmemC x]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        have := (hall a).2
        change (((C i).orderEmbOfFin (hC i) _ : Fin (w' + 2)) : ℕ) = _ at this
        try simp only [Fin.val_mk] at this
        have := a.isLt
        omega
      · intro hx
        refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
        have := (hall ⟨x.val, by omega⟩).2
        change (((C i).orderEmbOfFin (hC i) _ : Fin (w' + 2)) : ℕ) = _ at this
        try simp only [Fin.val_mk] at this
        omega
  · right
    refine ⟨Finset.eq_univ_of_card _ (by rw [hR i, hm]; simp), Finset.eq_univ_of_card _ (by rw [hC i, hm]; simp)⟩

open scoped Classical in
theorem native_col_flags_of_budget' {ι : Type*} (s : Finset ι) {w : ℕ} (hw : 1 ≤ w) (k : ι → ℕ)
    (R C : ι → Finset (Fin (w + 1))) (hR : ∀ i, (R i).card = k i) (hC : ∀ i, (C i).card = k i)
    {u z : ℕ}
    (hprod : ∏ i ∈ s, setDetK (R i) (C i) (k i) (hR i) (hC i) = (physEval (colDet w)) ^ u)
    (hs : s.card = u + z) (hsum : ∑ i ∈ s, k i = u * w + z * (w + 1)) :
    ∀ i ∈ s, (R i = Finset.univ.filter (fun a : Fin (w + 1) => 1 ≤ a.val) ∧
        C i = Finset.univ.filter (fun a : Fin (w + 1) => a.val ≤ w - 1)) ∨
      (R i = Finset.univ ∧ C i = Finset.univ) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have := native_col_flags_of_budget s (w' := w') k R C hR hC (u := u) (z := z) hprod hs hsum
  intro i hi
  rcases this i hi with ⟨h1, h2⟩ | h
  · left
    refine ⟨h1, ?_⟩
    rw [h2]
    ext a
    simp
  · exact Or.inr h

end SkewRestorationBash
