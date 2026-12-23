/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadUnitMonomial
import SkewRestorationBash.Exit.StraightHeadReflection
import SkewRestorationBash.Exit.StraightHeadPhysicalBridge

/-!
# Boards whose determinants multiply to a power of one letter

A polynomial with a unique least-weight monomial of coefficient one that divides `h_w ^ u` is a power
of `h_w`, and its least-weight monomial is that power (`a27geometry:straight-head-consumer`, the
algebraic core: every head of the row budget is absent or the whole row).
-/

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohRing)

theorem eq_X_pow_of_dvd_unitMin (w u : ℕ) {P : CohRing} {μ : ℕ →₀ ℕ} (hP : HasUnitMin P μ)
    (hd : P ∣ (MvPolynomial.X w : CohRing) ^ u) :
    ∃ k, k ≤ u ∧ P = (MvPolynomial.X w : CohRing) ^ k ∧ μ = Finsupp.single w k := by
  classical
  obtain ⟨k, hk, hass⟩ := (dvd_prime_pow (MvPolynomial.X_prime (R := ℚ) (i := w)) u).mp hd
  obtain ⟨v, hv⟩ := hass
  have hvu : IsUnit (v : CohRing) := v.isUnit
  obtain ⟨c, hcu, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hvu
  have hc0 : c ≠ 0 := hcu.ne_zero
  have hP' : P = MvPolynomial.C c⁻¹ * (MvPolynomial.X w : CohRing) ^ k := by
    have h1 : P * MvPolynomial.C c = (MvPolynomial.X w : CohRing) ^ k := by rw [← hc]; exact hv
    calc P = P * (MvPolynomial.C c * MvPolynomial.C c⁻¹) := by
          rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc0]; simp
      _ = MvPolynomial.C c⁻¹ * (MvPolynomial.X w : CohRing) ^ k := by
          rw [← mul_assoc, h1, mul_comm]
  have hmem : μ ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, hP.1]; exact one_ne_zero
  have hμ : μ = Finsupp.single w k := by
    rw [hP', MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X_pow] at hmem
    by_contra hne
    apply hmem
    rw [if_neg (Ne.symm hne), mul_zero]
  have hcoef : c⁻¹ = 1 := by
    have := hP.1
    rw [hP', MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, hμ] at this
    simpa using this
  refine ⟨k, hk, ?_, hμ⟩
  rw [hP', hcoef]; simp

theorem entries_of_permMon_eq_single {m : ℕ} (r c : Fin m → ℕ) {w k : ℕ} (hw : 0 < w)
    (h : permMon r c 1 = Finsupp.single w k) :
    (∀ i, r i - c i = 0 ∨ r i - c i = w) ∧
      (Finset.univ.filter (fun i => r i - c i = w)).card = k := by
  classical
  have hcoord : ∀ j, ∑ i, (entryMon (r i - c i)) j = (Finsupp.single w k) j := by
    intro j
    rw [← h]
    unfold permMon
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [Finsupp.finset_sum_apply]
  have hentry : ∀ d j, (entryMon d) j = if d ≠ 0 ∧ d = j then 1 else 0 := by
    intro d j
    unfold entryMon
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, if_false, Finsupp.single_apply, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro i
    by_cases hd : r i - c i = 0
    · exact Or.inl hd
    · right
      have h1 := hcoord (r i - c i)
      simp only [hentry] at h1
      have hpos : 0 < ∑ x, (if r x - c x ≠ 0 ∧ r x - c x = r i - c i then 1 else 0) := by
        apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        exact ⟨i, Finset.mem_univ _, by simp [hd]⟩
      rw [h1, Finsupp.single_apply] at hpos
      by_contra hne
      rw [if_neg (by omega)] at hpos
      exact absurd hpos (lt_irrefl _)
  · have h1 := hcoord w
    simp only [hentry, Finsupp.single_eq_same] at h1
    rw [← h1, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hd : r i - c i = w
    · simp [hd, hw.ne']
    · simp [hd]

/-- Boards whose determinants multiply to `h_w ^ u` and whose total size is `u` are each absent or
the single entry `(w, 0)`.

**Differs from the paper's route.**  Each head determinant divides `h_w ^ u` with `h_w` prime, so it is a power of `h_w`
with that least-weight monomial; comparing the sizes with the total `u` forces every head to be
empty or the single pair `(w, 0)`.  The paper's row case cites the half-turn singleton class
instead, which handles rows and columns by one citation. -/
theorem native_of_budget {ι : Type*} (s : Finset ι) (m : ι → ℕ) (r c : ∀ i, Fin (m i) → ℕ)
    (hr : ∀ i, StrictMono (r i)) (hc : ∀ i, StrictMono (c i))
    (hfeas : ∀ i ∈ s, ∀ a, c i a ≤ r i a)
    {w u : ℕ} (hw : 0 < w) (hb : ∀ i a, r i a ≤ w)
    (hprod : ∏ i ∈ s, (polyBoard (r i) (c i)).det = (MvPolynomial.X w : CohRing) ^ u)
    (hsum : ∑ i ∈ s, m i = u) :
    ∀ i ∈ s, m i ≤ 1 ∧ ∀ a, r i a = w ∧ c i a = 0 := by
  classical
  have hk : ∀ i ∈ s, ∃ k, k ≤ u ∧ (polyBoard (r i) (c i)).det = (MvPolynomial.X w : CohRing) ^ k ∧
      permMon (r i) (c i) 1 = Finsupp.single w k := by
    intro i hi
    have hd : (polyBoard (r i) (c i)).det ∣ (MvPolynomial.X w : CohRing) ^ u :=
      hprod ▸ Finset.dvd_prod_of_mem _ hi
    exact eq_X_pow_of_dvd_unitMin w u (det_polyBoard_hasUnitMin (r i) (c i) (hr i) (hc i)
      (hfeas i hi)) hd
  choose! k hku hkP hkm using hk
  have hsumk : ∑ i ∈ s, k i = u := by
    have h1 : ∏ i ∈ s, (polyBoard (r i) (c i)).det = (MvPolynomial.X w : CohRing) ^ (∑ i ∈ s, k i) := by
      rw [Finset.prod_congr rfl hkP, Finset.prod_pow_eq_pow_sum]
    rw [h1] at hprod
    have := congrArg MvPolynomial.totalDegree hprod
    rwa [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow] at this
  have hent : ∀ i ∈ s, (∀ a, r i a - c i a = 0 ∨ r i a - c i a = w) ∧
      (Finset.univ.filter (fun a => r i a - c i a = w)).card = k i := fun i hi =>
    entries_of_permMon_eq_single (r i) (c i) hw (hkm i hi)
  have hle : ∀ i ∈ s, k i ≤ m i := by
    intro i hi
    rw [← (hent i hi).2]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have heq : ∀ i ∈ s, k i = m i := by
    have := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [hsumk, hsum])
    exact this
  intro i hi
  have hall : ∀ a, r i a - c i a = w := by
    intro a
    have hcard : (Finset.univ.filter (fun a => r i a - c i a = w)).card = m i := by
      rw [(hent i hi).2, heq i hi]
    have huniv : (Finset.univ.filter (fun a => r i a - c i a = w)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard]; simp)
    have := Finset.mem_univ a
    rw [← huniv] at this
    exact (Finset.mem_filter.mp this).2
  have hRC : ∀ a, r i a = w ∧ c i a = 0 := fun a => by
    have h1 := hall a
    have h2 := hfeas i hi a
    have h3 := hb i a
    omega
  refine ⟨?_, hRC⟩
  by_contra hgt
  push Not at hgt
  have h0 : (0 : ℕ) < m i := by omega
  have := (hr i).injective (show r i ⟨0, h0⟩ = r i ⟨1, hgt⟩ by rw [(hRC _).1, (hRC _).1])
  simp [Fin.ext_iff] at this

theorem setDetK_eq_physEval_polyBoard {N k : ℕ} (R C : Finset (Fin N)) (hR : R.card = k)
    (hC : C.card = k) :
    setDetK R C k hR hC = physEval (polyBoard (fun a => ((R.orderEmbOfFin hR a : Fin N) : ℕ))
      (fun a => ((C.orderEmbOfFin hC a : Fin N) : ℕ))).det := by
  unfold setDetK
  exact physical_board_det_eq (R.orderEmbOfFin hR).toEmbedding (C.orderEmbOfFin hC).toEmbedding

/-- Flag sets inside `[0, w]` whose determinants multiply to `h_w ^ u` and whose sizes add to `u`
are each empty or the single flag pair `(w, 0)`. -/
theorem native_flags_of_budget {ι : Type*} (s : Finset ι) {w : ℕ} (k : ι → ℕ)
    (R C : ι → Finset (Fin (w + 1))) (hR : ∀ i, (R i).card = k i) (hC : ∀ i, (C i).card = k i)
    {u : ℕ} (hw : 0 < w)
    (hprod : ∏ i ∈ s, setDetK (R i) (C i) (k i) (hR i) (hC i) =
      (physEval (MvPolynomial.X w)) ^ u)
    (hsum : ∑ i ∈ s, k i = u) :
    ∀ i ∈ s, (R i = ∅ ∧ C i = ∅) ∨ (R i = {⟨w, by omega⟩} ∧ C i = {⟨0, by omega⟩}) := by
  classical
  let r : ∀ i, Fin (k i) → ℕ := fun i a => (((R i).orderEmbOfFin (hR i) a : Fin (w + 1)) : ℕ)
  let c : ∀ i, Fin (k i) → ℕ := fun i a => (((C i).orderEmbOfFin (hC i) a : Fin (w + 1)) : ℕ)
  have hrs : ∀ i, StrictMono (r i) := fun i a b hab => ((R i).orderEmbOfFin (hR i)).strictMono hab
  have hcs : ∀ i, StrictMono (c i) := fun i a b hab => ((C i).orderEmbOfFin (hC i)).strictMono hab
  have hP : ∏ i ∈ s, (polyBoard (r i) (c i)).det = (MvPolynomial.X w : CohRing) ^ u := by
    apply physEval_injective
    rw [map_prod, map_pow]
    rw [← hprod]
    exact Finset.prod_congr rfl fun i _ => (setDetK_eq_physEval_polyBoard _ _ _ _).symm
  have hXne : (physEval (MvPolynomial.X w : CohRing)) ≠ 0 := by
    intro h
    exact (MvPolynomial.X_ne_zero w) (physEval_injective (by rw [h, map_zero]))
  have hne : ∀ i ∈ s, (polyBoard (r i) (c i)).det ≠ 0 := by
    intro i hi h0
    have : ∏ j ∈ s, (polyBoard (r j) (c j)).det = 0 := Finset.prod_eq_zero hi h0
    rw [hP] at this
    exact pow_ne_zero u (MvPolynomial.X_ne_zero w) this
  have hfeas : ∀ i ∈ s, ∀ a, c i a ≤ r i a := fun i hi =>
    sorted_feasible_of_det_ne_zero (r i) (c i) (hrs i) (hcs i) (hne i hi)
  have hb : ∀ i a, r i a ≤ w := fun i a => by
    have := ((R i).orderEmbOfFin (hR i) a).isLt
    exact Nat.lt_succ_iff.mp this
  have key := native_of_budget s k r c hrs hcs hfeas (w := w) (u := u) hw hb hP hsum
  intro i hi
  obtain ⟨hk1, hall⟩ := key i hi
  rcases Nat.lt_or_ge (k i) 1 with h0 | h1
  · left
    have hk0 : k i = 0 := by omega
    exact ⟨Finset.card_eq_zero.mp (by rw [hR i, hk0]), Finset.card_eq_zero.mp (by rw [hC i, hk0])⟩
  · right
    have hk1' : k i = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [hR i, hk1'])
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [hC i, hk1'])
    have h0 : (0 : ℕ) < k i := by omega
    have e := hall ⟨0, h0⟩
    have hxr : ((R i).orderEmbOfFin (hR i) ⟨0, h0⟩ : Fin (w + 1)) = x := by
      have h' : ((R i).orderEmbOfFin (hR i) ⟨0, h0⟩ : Fin (w + 1)) ∈ ({x} : Finset (Fin (w + 1))) := by
        rw [← hx]; exact Finset.orderEmbOfFin_mem (R i) (hR i) ⟨0, h0⟩
      exact Finset.mem_singleton.mp h'
    have hyc : ((C i).orderEmbOfFin (hC i) ⟨0, h0⟩ : Fin (w + 1)) = y := by
      have h' : ((C i).orderEmbOfFin (hC i) ⟨0, h0⟩ : Fin (w + 1)) ∈ ({y} : Finset (Fin (w + 1))) := by
        rw [← hy]; exact Finset.orderEmbOfFin_mem (C i) (hC i) ⟨0, h0⟩
      exact Finset.mem_singleton.mp h'
    have ex : (x : ℕ) = w := by have := e.1; simp only [r, hxr] at this; exact this
    have ey : (y : ℕ) = 0 := by have := e.2; simp only [c, hyc] at this; exact this
    refine ⟨?_, ?_⟩
    · rw [hx]; congr 1; exact Fin.ext ex
    · rw [hy]; congr 1; exact Fin.ext ey

/-- A strictly increasing list of `w + 1` naturals in `[0, w]` is `0, 1, …, w`. -/
theorem strictMono_full {w : ℕ} (r : Fin (w + 1) → ℕ) (hr : StrictMono r) (hb : ∀ i, r i ≤ w) :
    ∀ i, r i = i.val := by
  let g : Fin (w + 1) → Fin (w + 1) := fun i => ⟨r i, Nat.lt_succ_of_le (hb i)⟩
  have hg : StrictMono g := fun a b hab => hr hab
  have h1 : id ≤ g := hg.id_le
  let g' : Fin (w + 1) → Fin (w + 1) := fun i => Fin.rev (g (Fin.rev i))
  have hg' : StrictMono g' := fun a b hab =>
    Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hab))
  have h2 : id ≤ g' := hg'.id_le
  intro a
  have e1 := h1 a
  have e2 := h2 (Fin.rev a)
  simp only [id, g', g, Fin.le_def, Fin.val_rev, Fin.rev_rev] at e1 e2
  have := a.isLt
  have := hb a
  omega

end SkewRestorationBash
