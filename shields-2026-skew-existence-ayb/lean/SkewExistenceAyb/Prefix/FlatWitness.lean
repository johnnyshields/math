/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Flat
import SkewExistenceAyb.Prefix.Closing
import SkewExistenceAyb.Induction.Quotient
import SkewExistenceAyb.Algebra.LowestBridge
import SkewExistenceAyb.Layers.CapAmplitude
import SkewExistenceAyb.Coefficient.LagCorner

/-!
# A coequal pair of span `15` for `lem:principal-prefix`

The two ribbon compositions `α ∘ (1,2)` and `α* ∘ (1,2)` with `α` the ribbon with steps `1100`.
Both words are scalar at every proper position, so the pair satisfies the hypotheses of
`lem:principal-prefix` of `shields-2026-skew-existence-ayb.tex` with `p = 3`, `M = 5`, `c = 2`
and `φ = z`, with nonzero diagonal entries at `6` and `9`: the second alternative of the lemma
holds there.  The pair also satisfies the hypotheses of the results on a full diagonal.
-/

namespace SkewExistenceAyb.Flat

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb Matrix
open PowerSeries (coeff X)

/-- The proper letters `(1,1)` of the first word. -/
def SF : Finset ℕ := {1, 3, 4, 6, 7, 10, 13}

/-- The proper letters `(1,1)` of the second word. -/
def SG : Finset ℕ := {1, 4, 7, 9, 10, 12, 13}

theorem SF_proper : ∀ k ∈ SF, 0 < k ∧ k < 15 := by decide

theorem SG_proper : ∀ k ∈ SG, 0 < k ∧ k < 15 := by decide

noncomputable def F : Diagram := (exists_isFlat (N := 15) (by omega) SF_proper).choose

noncomputable def G : Diagram := (exists_isFlat (N := 15) (by omega) SG_proper).choose

theorem flatF : IsFlat F 15 SF := (exists_isFlat (N := 15) (by omega) SF_proper).choose_spec

theorem flatG : IsFlat G 15 SG := (exists_isFlat (N := 15) (by omega) SG_proper).choose_spec

/-! ## Coequality -/

private theorem signals : heat (U SF) 15 = heat (U SG) 15 := by
  have h0 : hK 0 = 1 := by rw [hK, hPos_zero, map_one]
  have mF : ∀ k, k ∈ SF ↔ k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 10 ∨ k = 13 := by
    intro k; simp [SF]
  have mG : ∀ k, k ∈ SG ↔ k = 1 ∨ k = 4 ∨ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 13 := by
    intro k; simp [SG]
  have z : ∀ (R : Finset ℕ) (k : ℕ), k ≠ 0 → k ∉ R → U R k = 0 := fun R k k0 kR => by
    rw [U_eq, ite_eq_right k0, ite_eq_right kR]
  have v : ∀ (R : Finset ℕ) (k : ℕ), k ≠ 0 → k ∈ R →
      U R k = -∑ j ∈ Finset.range k, hK (k - j) * U R j := fun R k k0 kR => by
    rw [U_eq, ite_eq_right k0, ite_eq_left kR]
  have u0 : ∀ R : Finset ℕ, U R 0 = 1 := fun R => by rw [U_eq]; rfl
  have f2 := z SF 2 (by omega) (by rw [mF]; omega)
  have f5 := z SF 5 (by omega) (by rw [mF]; omega)
  have f8 := z SF 8 (by omega) (by rw [mF]; omega)
  have f9 := z SF 9 (by omega) (by rw [mF]; omega)
  have f11 := z SF 11 (by omega) (by rw [mF]; omega)
  have f12 := z SF 12 (by omega) (by rw [mF]; omega)
  have f14 := z SF 14 (by omega) (by rw [mF]; omega)
  have f15 := z SF 15 (by omega) (by rw [mF]; omega)
  have g2 := z SG 2 (by omega) (by rw [mG]; omega)
  have g3 := z SG 3 (by omega) (by rw [mG]; omega)
  have g5 := z SG 5 (by omega) (by rw [mG]; omega)
  have g6 := z SG 6 (by omega) (by rw [mG]; omega)
  have g8 := z SG 8 (by omega) (by rw [mG]; omega)
  have g11 := z SG 11 (by omega) (by rw [mG]; omega)
  have g14 := z SG 14 (by omega) (by rw [mG]; omega)
  have g15 := z SG 15 (by omega) (by rw [mG]; omega)
  have f1 := v SF 1 (by omega) (by rw [mF]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, Nat.reduceSub, zero_add,
    mul_one] at f1
  have f3 := v SF 3 (by omega) (by rw [mF]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, f1, f2, Nat.reduceSub, zero_add,
    mul_one, mul_zero, add_zero] at f3
  have f4 := v SF 4 (by omega) (by rw [mF]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, f1, f2, f3, Nat.reduceSub,
    zero_add, mul_one, mul_zero, add_zero] at f4
  have f6 := v SF 6 (by omega) (by rw [mF]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, f1, f2, f3, f4, f5, Nat.reduceSub,
    zero_add, mul_one, mul_zero, add_zero] at f6
  have f7 := v SF 7 (by omega) (by rw [mF]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, f1, f2, f3, f4, f5, f6,
    Nat.reduceSub, zero_add, mul_one, mul_zero, add_zero] at f7
  have f10 := v SF 10 (by omega) (by rw [mF]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, f1, f2, f3, f4, f5, f6, f7, f8, f9,
    Nat.reduceSub, zero_add, mul_one, mul_zero, add_zero] at f10
  have f13 := v SF 13 (by omega) (by rw [mF]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, f1, f2, f3, f4, f5, f6, f7, f8, f9,
    f10, f11, f12, Nat.reduceSub, zero_add, mul_one, mul_zero, add_zero] at f13
  have g1 := v SG 1 (by omega) (by rw [mG]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, Nat.reduceSub, zero_add,
    mul_one] at g1
  have g4 := v SG 4 (by omega) (by rw [mG]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, g1, g2, g3, Nat.reduceSub,
    zero_add, mul_one, mul_zero, add_zero] at g4
  have g7 := v SG 7 (by omega) (by rw [mG]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, g1, g2, g3, g4, g5, g6,
    Nat.reduceSub, zero_add, mul_one, mul_zero, add_zero] at g7
  have g9 := v SG 9 (by omega) (by rw [mG]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, g1, g2, g3, g4, g5, g6, g7, g8,
    Nat.reduceSub, zero_add, mul_one, mul_zero, add_zero] at g9
  have g10 := v SG 10 (by omega) (by rw [mG]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, g1, g2, g3, g4, g5, g6, g7, g8, g9,
    Nat.reduceSub, zero_add, mul_one, mul_zero, add_zero] at g10
  have g12 := v SG 12 (by omega) (by rw [mG]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, g1, g2, g3, g4, g5, g6, g7, g8, g9,
    g10, g11, Nat.reduceSub, zero_add, mul_one, mul_zero, add_zero] at g12
  have g13 := v SG 13 (by omega) (by rw [mG]; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, g1, g2, g3, g4, g5, g6, g7, g8, g9,
    g10, g11, g12, Nat.reduceSub, zero_add, mul_one, mul_zero, add_zero] at g13
  unfold heat
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, u0, f2, f5, f8, f9, f11, f12, f14, f15,
    g2, g3, g5, g6, g8, g11, g14, g15, Nat.reduceSub, Nat.sub_self, h0, zero_add, mul_one,
    mul_zero, add_zero]
  rw [f13, f10, f7, f6, f4, f3, f1, g13, g12, g10, g9, g7, g4, g1]
  ring

theorem coequal : Coequal F G 15 := by
  refine ⟨flatF.connected, flatG.connected, ?_, flatF.span_eq⟩
  refine IsFractionRing.injective Lambda HField ?_
  rw [cellSchur_eq flatF, cellSchur_eq flatG, signals, show SF.card = SG.card by decide]

/-! ## The entries -/

theorem lowerF : coequal.Lower := lower coequal flatF flatG

private theorem diag_val {i : ℕ} (hi0 : 0 < i) (hi : i < 15) :
    coequal.diagK i = (if i ∈ SF then 1 else 0) - (if i ∈ SG then 1 else 0) :=
  diag coequal flatF flatG hi0 hi

private theorem diag_zero : coequal.diagK 0 = 0 := by
  unfold Coequal.diagK
  rw [ent_of_lt _ (by omega) (by omega)]
  exact coequal.xM_zero_row _

private theorem diag_top : coequal.diagK 15 = 0 := by
  unfold Coequal.diagK
  rw [ent_of_lt _ (by omega) (by omega)]
  exact coequal.xM_zero_col _

theorem diag_three : coequal.diagK 3 = 1 := by
  rw [diag_val (by omega) (by omega), ite_eq_left (by decide), ite_eq_right (by decide), sub_zero]

theorem diag_six : coequal.diagK 6 = 1 := by
  rw [diag_val (by omega) (by omega), ite_eq_left (by decide), ite_eq_right (by decide), sub_zero]

private theorem grid : ∀ i ≤ 15, coequal.diagK i ≠ 0 → 3 ∣ i := by
  intro i hi ne
  by_contra c
  refine ne ?_
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact diag_zero
  rcases hi.lt_or_eq with q | rfl
  swap
  · exact diag_top
  have m : i ∈ SF ↔ i ∈ SG := by
    have : ∀ j < 15, ¬ 3 ∣ j → (j ∈ SF ↔ j ∈ SG) := by decide
    exact this i q c
  rw [diag_val i0 q]
  simp [m]

theorem first : ActiveFirst coequal 3 := by
  refine ⟨lowerF, by omega, fun i hi => ?_, by rw [diag_three]; exact one_ne_zero⟩
  by_contra c
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero fun e => c (by rw [e]; exact diag_zero))
    (grid i (by omega) c)) (by omega)

/-! ## The rows off the grid -/

private theorem words {A : Diagram} {R : Finset ℕ} (f : IsFlat A 15 R) {k : ℕ} (hk : k ≤ 15) :
    wordX A k = (if k = 15 then 1 else if k = 0 then 0 else if k ∈ R then 1 else 0) ∧
      wordY A k = (if k = 0 then 1 else if k = 15 then 0 else if k ∈ R then 1 else 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp [wordX_zero, wordY_zero]
  rcases hk.lt_or_eq with q | rfl
  · obtain ⟨h1, h2⟩ := f.letters k k0 q
    rw [h1, h2, ite_eq_right q.ne, ite_eq_right k0.ne', ite_eq_right k0.ne', ite_eq_right q.ne]
    exact ⟨rfl, rfl⟩
  · have a := wordX_span f.connected
    have b := wordY_span f.connected
    rw [f.span_eq] at a b
    simp [a, b]

private theorem words5 {A : Diagram} {R : Finset ℕ} (f : IsFlat A 5 R) {k : ℕ} (hk : k ≤ 5) :
    wordX A k = (if k = 5 then 1 else if k = 0 then 0 else if k ∈ R then 1 else 0) ∧
      wordY A k = (if k = 0 then 1 else if k = 5 then 0 else if k ∈ R then 1 else 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp [wordX_zero, wordY_zero]
  rcases hk.lt_or_eq with q | rfl
  · obtain ⟨h1, h2⟩ := f.letters k k0 q
    rw [h1, h2, ite_eq_right q.ne, ite_eq_right k0.ne', ite_eq_right k0.ne', ite_eq_right q.ne]
    exact ⟨rfl, rfl⟩
  · have a := wordX_span f.connected
    have b := wordY_span f.connected
    rw [f.span_eq] at a b
    simp [a, b]

private theorem offSF : ∀ k < 15, k % 3 ≠ 0 → (k ∈ SF ↔ k % 3 = 1) := by decide

private theorem offSG : ∀ k < 15, k % 3 ≠ 0 → (k ∈ SG ↔ k % 3 = 1) := by decide

/-- The second input is the first times a series in `z^3`. -/
private theorem quotient : ∃ S : PowerSeries HField, PowerSeries.constantCoeff S = 1 ∧
    ∀ k < 15, uA flatG.connected k
      = coeff k (PowerSeries.expand 3 (by omega) S * uS flatF.connected) := by
  obtain ⟨E, fE⟩ := exists_isFlat (N := 5) (S := {1, 2}) (by omega) (by decide)
  have fE' := fE.rot
  have img : ({1, 2} : Finset ℕ).image (5 - ·) = {3, 4} := by decide
  rw [img] at fE'
  have port : ∀ {A D : Diagram} {R T : Finset ℕ} (f : IsFlat A 15 R) (g : IsFlat D 5 T),
      (∀ j ≤ 5, (3 * j = 0 ∨ 3 * j ∈ R ↔ j = 0 ∨ j ∈ T) ∧
        (3 * j = 15 ∨ 3 * j ∈ R ↔ j = 5 ∨ j ∈ T)) →
      (0 ∉ R ∧ 15 ∉ R ∧ 0 ∉ T ∧ 5 ∉ T) →
      ∀ j ≤ 5, support (wordX A) (wordY A) .Y (j * 3 + 0)
          = support (wordX D) (wordY D) .Y j ∧
        support (wordX A) (wordY A) .X (j * 3 + 0) = support (wordX D) (wordY D) .X j := by
    intro A D R T f g m n j hj
    obtain ⟨x1, y1⟩ := words f (show j * 3 + 0 ≤ 15 by omega)
    obtain ⟨x2, y2⟩ := words5 g hj
    have e : j * 3 + 0 = 3 * j := by omega
    obtain ⟨m1, m2⟩ := m j hj
    obtain ⟨n1, n2, n3, n4⟩ := n
    rw [e] at x1 y1 ⊢
    simp only [support, x1, x2, y1, y2]
    have a0 : (3 * j = 0) ↔ j = 0 := by omega
    have a5 : (3 * j = 15) ↔ j = 5 := by omega
    simp only [a0, a5] at m1 m2 ⊢
    by_cases c0 : j = 0
    · subst c0
      simp_all
    by_cases c5 : j = 5
    · subst c5
      simp_all
    have p1 : 3 * j ∈ R ↔ j ∈ T := by simpa [c0] using m1
    simp [c0, c5, p1]
  obtain ⟨S, S1, rel, -⟩ := Induction.port_quotient (F := F) (G := G) (D := E) (D' := rotate E)
    flatF.connected flatG.connected fE.connected fE'.connected (b := 3) (w := 0) (M := 5)
    (by omega) (by omega) flatF.span_eq flatG.span_eq fE.span_eq fE'.span_eq
    (cellSchur_rotate E).symm (pY := (.Y, 0)) (pX := (.X, 0)) le_rfl le_rfl (by simp)
    (port flatF fE (by decide) (by decide)) (port flatG fE' (by decide) (by decide))
    (fun l r hr h1 h2 => by
      have r0 : r ≠ 0 := by
        rintro rfl
        cases l
        · exact h2 rfl
        · exact h1 rfl
      have val : ∀ {A : Diagram} {R : Finset ℕ} (f : IsFlat A 15 R),
          (∀ k < 15, k % 3 = r → (k ∈ R ↔ r = 1)) → ∀ k ≤ 5 * 3 + 0, k % 3 = r →
            support (wordX A) (wordY A) l k
              = if l = Label.Y then (if r = 1 then 1 else 0) else (if r = 1 then 0 else 1) := by
        intro A R f m k hk kr
        have k15 : k ≠ 15 := fun c => r0 (by omega)
        have k0 : k ≠ 0 := fun c => r0 (by omega)
        obtain ⟨x1, y1⟩ := words f (show k ≤ 15 by omega)
        have mk := m k (by omega) kr
        cases l
        all_goals
          simp [support, x1, y1, k15, k0, mk]
          try (split_ifs <;> rfl)
      exact ⟨_, fun k hk kr =>
        ⟨val flatF (fun i hi ir => (offSF i hi (ir ▸ r0)).trans (by rw [ir])) k hk kr,
          val flatG (fun i hi ir => (offSG i hi (ir ▸ r0)).trans (by rw [ir])) k hk kr⟩⟩)
  exact ⟨S, S1, fun k hk => rel k hk⟩

/-- Rows off `3 ℤ` vanish from column `1` on. -/
theorem rows {i j : ℕ} (hi : i ≤ 14) (pi : ¬ 3 ∣ i) (hj : 1 ≤ j) : coequal.rx i j = 0 := by
  obtain ⟨S, S1, rel⟩ := quotient
  have three : (3 : ℕ) ≠ 0 := by omega
  set E := PowerSeries.expand 3 three S with hE
  have ccS : PowerSeries.constantCoeff S ≠ 0 := by rw [S1]; exact one_ne_zero
  have ccE : PowerSeries.constantCoeff E ≠ 0 := by
    rw [hE, PowerSeries.constantCoeff_expand]; exact ccS
  have ccF : PowerSeries.constantCoeff (uS flatF.connected) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have ccG : PowerSeries.constantCoeff (uS flatG.connected) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have ag : Agree 14 (uS flatG.connected) (E * uS flatF.connected) := fun k hk => by
    rw [uS, PowerSeries.coeff_mk]
    exact rel k (by omega)
  have ccP : PowerSeries.constantCoeff (E * uS flatF.connected) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero ccE ccF
  have inv : Agree 14 (uS flatG.connected)⁻¹ (E * uS flatF.connected)⁻¹ := by
    have h := ((show Agree 14 (uS flatG.connected)⁻¹ (uS flatG.connected)⁻¹ from
      fun _ _ => rfl).mul (show Agree 14 (E * uS flatF.connected) (uS flatG.connected) from
        fun k hk => (ag k hk).symm)).mul
      (show Agree 14 (E * uS flatF.connected)⁻¹ (E * uS flatF.connected)⁻¹ from fun _ _ => rfl)
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ ccP, mul_one, PowerSeries.inv_mul_cancel _ ccG,
      one_mul] at h
    exact h
  have invE : E⁻¹ = PowerSeries.expand 3 three S⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one ccE, hE, ← map_mul, PowerSeries.inv_mul_cancel _ ccS,
      map_one]
  have raw : ∀ s : ℕ+, coeff i (qS coequal.right s) - coeff i (qS coequal.left s) = 0 := by
    intro s
    have dE : dS s E = PowerSeries.expand 3 three (dS s S) := by
      ext n
      rw [dS, PowerSeries.coeff_mk, hE, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
      split_ifs
      · rw [dS, PowerSeries.coeff_mk]
      · exact dh_zero s
    have dag : Agree 14 (dS s (uS flatG.connected)) (dS s (E * uS flatF.connected)) :=
      fun k hk => by rw [dS, dS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ag k hk]
    have G' := dag.mul inv
    have split : dS s (E * uS flatF.connected) * (E * uS flatF.connected)⁻¹
        = PowerSeries.expand 3 three (dS s S * S⁻¹) + qS flatF.connected s := by
      rw [dS_mul, PowerSeries.mul_inv_rev, qS, map_mul, ← dE, ← invE]
      have h1 := uS_mul_inv flatF.connected
      have h2 := PowerSeries.mul_inv_cancel E ccE
      linear_combination (dS s E * E⁻¹) * h1 + (dS s (uS flatF.connected)
        * (uS flatF.connected)⁻¹) * h2
    change coeff i (qS flatG.connected s) - coeff i (qS flatF.connected s) = 0
    rw [qS, G' i hi, split, map_add, add_sub_cancel_right, PowerSeries.coeff_expand,
      ite_eq_right pi]
  exact row_zero coequal (by omega) one_pos (fun s _ _ => raw s) j hj

/-! ## The setting of `lem:principal-prefix` -/

private theorem substXY_X {K : Type*} [Field K] (M : ℕ → ℕ → K) (a b : ℕ) :
    substXY PowerSeries.X M a b = M a b := by
  have pw : ∀ i p : ℕ, powC (PowerSeries.X : PowerSeries K) i p = if i = p then 1 else 0 :=
    fun i p => PowerSeries.coeff_X_pow i p
  rw [substXY, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [pw, pw, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
  · intro q _ q0
    rw [pw b q, ite_eq_right q0.symm, mul_zero, zero_mul]
  · exact fun c => absurd (Finset.self_mem_range_succ b) c
  · intro i _ i0
    exact Finset.sum_eq_zero fun q _ => by rw [pw a i, ite_eq_right i0.symm, zero_mul, zero_mul]
  · exact fun c => absurd (Finset.self_mem_range_succ a) c

/-- The principal square through `c = 2` vanishes. -/
private theorem above (a b : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) (h1 : 15 < a + b)
    (h2 : a + b ≤ 17) : ent coequal.xM a b = 0 := by
  have direct : ∀ a b, a ≤ 12 → b ≤ 12 → ¬ 3 ∣ a → ent coequal.xM a b = 0 := by
    intro a b ha hb pa
    have := rows (i := a) (j := 15 - b) (by omega) pa (by omega)
    rwa [Coequal.rx, show 15 - (15 - b) = b by omega] at this
  by_cases pa : 3 ∣ a
  · rw [coequal.ent_skew, direct b a hb ha (by omega), neg_zero]
  · exact direct a b ha hb pa

/-- **The hypotheses of `lem:principal-prefix`**, with `p = 3`, `M = 5`, `c = 2`, `φ = z`. -/
theorem principalSquare : PrincipalSquare coequal 3 5 2 PowerSeries.X 1 where
  toActiveFirst := first
  span_eq := by norm_num
  three_le := by omega
  grid := grid
  lt_lag := by omega
  zero := PowerSeries.constantCoeff_X
  one := PowerSeries.coeff_one_X
  unit := map_one _
  inverse := by
    rw [mul_one]
    exact PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero'
      PowerSeries.constantCoeff_X)
  above a b ha hb h1 h2 := by
    rw [substXY_X]
    exact above a b (by omega) (by omega) h1 (by omega)

/-- **The second alternative of `lem:principal-prefix` is not empty**: the pair has a nonzero
diagonal entry off `3` and `12`, and `c = 2`. -/
theorem principalSquare_other : ¬ ∀ a ≤ 15, coequal.diagK a ≠ 0 → a = 3 ∨ a = 15 - 3 := by
  intro two
  rcases two 6 (by omega) (by rw [diag_six]; exact one_ne_zero) with h | h <;> omega

/-- **Non-vacuity of `lem:principal-prefix`**: the hypotheses hold together with `p = 3`, `c = 2`
and a diagonal not supported on `{p, N - p}`. -/
theorem principal_prefix_consistent :
    ∃ (N p M c : ℕ) (F G : Diagram) (h : Coequal F G N) (φ V : PowerSeries HField),
      PrincipalSquare h p M c φ V ∧ 1 < p ∧ 0 < c ∧
        ¬ ∀ a ≤ N, h.diagK a ≠ 0 → a = p ∨ a = N - p :=
  ⟨15, 3, 5, 2, F, G, coequal, _, _, principalSquare, by omega, by omega, principalSquare_other⟩

/-! ## The hypotheses on a full diagonal -/

theorem flatRG : IsFlat (rotate G) 15 {2, 3, 5, 6, 8, 11, 14} := by
  have := flatG.rot
  rwa [show SG.image (15 - ·) = {2, 3, 5, 6, 8, 11, 14} by decide] at this

/-- **The hypotheses on a coequal pair on a full diagonal** of `sec:top` hold together: both
matrices vanish below total `N`, the diagonal of `X` starts at `q = 3` with an interior pair, and
the opposite diagonal starts earlier. -/
theorem full_diagonal_consistent :
    ∃ (F G : Diagram) (N q : ℕ) (h : Coequal F G N), ¬ IsTranslate F G ∧
      VanishesBelow (ent h.xM) N N ∧ VanishesBelow (ent h.turn.xM) N N ∧
      diagList (ent h.xM) N q ≠ 0 ∧ (∀ i < q, diagList (ent h.xM) N i = 0) ∧
      (∃ t < q, diagList (ent h.turn.xM) N t ≠ 0) ∧
      (∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) ∧
      AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) N)))
        = AddSubgroup.zmultiples (q : ℤ) := by
  have dl : ∀ i ≤ 15, diagList (ent coequal.xM) 15 i = coequal.diagK i := fun i hi => by
    rw [diagList, ite_eq_left hi, Coequal.diagK]
  have low : ∀ {A B : Diagram} (h : Coequal A B 15), h.Lower → VanishesBelow (ent h.xM) 15 15 :=
    fun h l => Coequal.Lower.vanishesBelow l
  refine ⟨F, G, 15, 3, coequal, fun t => ?_, low _ lowerF,
    low _ (lower coequal.turn flatF flatRG), ?_, fun i hi => ?_, ⟨1, by omega, ?_⟩,
    ⟨6, by omega, by omega, ?_⟩, ?_⟩
  · have e : uA flatF.connected = uA flatG.connected :=
      uA_congr flatF.connected flatG.connected (flatF.span_eq.trans flatG.span_eq.symm)
        fun k hk => words_of_isTranslate flatF.connected t hk
    have d := diag_three
    rw [diag_val (by omega) (by omega)] at d
    have h3 := congrArg (dh ⟨3, by omega⟩) (congrFun e 3)
    have a := dh_U_top (S := SF) ⟨3, by omega⟩
    have b := dh_U_top (S := SG) ⟨3, by omega⟩
    rw [uA_eq flatF, uA_eq flatG] at h3
    change dh ⟨3, by omega⟩ (U SF 3) = _ at a
    change dh ⟨3, by omega⟩ (U SG 3) = _ at b
    rw [a, b] at h3
    change (if (3 : ℕ) ∈ SF then (-1 : HField) else 0) = if (3 : ℕ) ∈ SG then -1 else 0 at h3
    rw [ite_eq_left (show (3 : ℕ) ∈ SF by decide),
      ite_eq_right (show (3 : ℕ) ∉ SG by decide), neg_eq_zero] at h3
    exact one_ne_zero h3
  · rw [dl 3 (by omega), diag_three]; exact one_ne_zero
  · rw [dl i (by omega)]; exact first.first i hi
  · rw [diagList, ite_eq_left (by omega)]
    change coequal.turn.diagK 1 ≠ 0
    rw [diag coequal.turn flatF flatRG (by omega) (by omega), ite_eq_left (by decide),
      ite_eq_right (by decide), sub_zero]
    exact one_ne_zero
  · rw [dl 6 (by omega), diag_six]; exact one_ne_zero
  · refine le_antisymm ((AddSubgroup.closure_le _).mpr fun x hx => ?_)
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.subset_closure ?_))
    · rw [Function.mem_support, intList] at hx
      split_ifs at hx with x0
      swap
      · exact absurd rfl hx
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le x0
      rw [Int.toNat_natCast] at hx
      have n15 : n ≤ 15 := by
        by_contra c
        exact hx (ite_eq_right c)
      rw [dl n n15] at hx
      exact Int.mem_zmultiples_iff.mpr (by exact_mod_cast grid n n15 hx)
    · rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg 3), Int.toNat_natCast,
        dl 3 (by omega), diag_three]
      exact one_ne_zero

/-! ## The cap amplitude and the lag row below a cut -/

/-- **A nondegenerate instance of the cap amplitude** (`eq:cap-amplitude`): lag `t = 3`, `c = 0`,
amplitude `α = 1`, end pieces cut from the pair. -/
theorem cap_amplitude_consistent :
    ∃ (F G P Z : Diagram) (N t c : ℕ) (h : Coequal F G N) (hc : Coequal P Z (t + c))
      (α : HField), α ≠ 0 ∧ 0 < t ∧ t + c ≤ N ∧ (∀ k < t, uA h.right k = uA h.left k) ∧
      coeff t (uS h.right * (uS h.left)⁻¹) = α * chi hc.left ∧
      (∀ ℓ : ℕ+, c < (ℓ : ℕ) → (ℓ : ℕ) ≤ t + c → dh ℓ α = 0) ∧
      (∀ a < N - (t + c), ent h.xM t a = 0) ∧ (∀ k < t, uA hc.left k = uA h.left k) ∧
      ∀ k < t, uA (isConnectedSkew_rotate hc.right) k = uA (isConnectedSkew_rotate h.left) k := by
  obtain ⟨P, Z, hP, hZ, hPs, hZs, hPu, hZu⟩ := first.exists_caps
  have eqs := (first.cap_row hP hZ hPs hZs hPu hZu).1
  have hc : Coequal P Z (3 + 0) := ⟨hP, hZ, eqs, hPs⟩
  have sw := (first.switch hP hPs hPu).2
  have low := first.lag.2.1
  rw [diag_three, one_mul] at sw
  refine ⟨F, G, P, Z, 15, 3, 0, coequal, hc, 1, one_ne_zero, by omega, by omega,
    fun k hk => (low k hk).symm, ?_, fun ℓ _ _ => dh_one ℓ, fun a ha => ?_, hPu, hZu⟩
  · have key : uS coequal.right * (uS coequal.left)⁻¹ - 1
        = (uS coequal.right - uS coequal.left) * (uS coequal.left)⁻¹ := by
      rw [sub_mul, uS_mul_inv]
    have d : (PowerSeries.X : PowerSeries HField) ^ 3 ∣ uS coequal.right - uS coequal.left :=
      PowerSeries.X_pow_dvd_iff.mpr fun k hk => by
        rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, low k hk, sub_self]
    obtain ⟨g, hg⟩ := d
    have c0 : coeff 0 (uS coequal.left)⁻¹ = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
        PowerSeries.constantCoeff_mk, uA_zero, inv_one]
    have g0 : coeff 0 g = chi hP := by
      have := congrArg (coeff 3) hg
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sw,
        PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at this
      exact this.symm
    have e : uS coequal.right * (uS coequal.left)⁻¹
        = 1 + PowerSeries.X ^ 3 * (g * (uS coequal.left)⁻¹) := by
      linear_combination key + (uS coequal.left)⁻¹ * hg
    rw [e, map_add, PowerSeries.coeff_one, ite_eq_right (show (3 : ℕ) ≠ 0 by omega), zero_add,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, c0, g0, mul_one, one_mul]
  · have := lowerF 3 (15 - a) (by omega) (by omega)
    rwa [show 15 - (15 - a) = a by omega] at this

/-- **An instance of the lag row below a cut** (`lem:lag-marker`) on a pair which is not literal:
`D = 3`, `e = 5`, `J₀ = 0`, `δ = 1`. -/
theorem lag_marker_window_consistent :
    ∃ (F G : Diagram) (N D e J₀ δ : ℕ) (h : Coequal F G N), ¬ IsTranslate F G ∧ 0 < D ∧
      e < 2 * D ∧ (∀ i < D, uA h.left i = uA h.right i) ∧ uA h.left D ≠ uA h.right D ∧
      IsCut F e ∧ Coefficient.changes F G D e = 1 ∧ J₀ ≤ δ ∧ D + δ ≤ e ∧
      ent h.xM D (N - (D + J₀)) ≠ 0 ∧ (∀ a < N - (D + J₀), ent h.xM D a = 0) ∧
      (∀ a ≤ N - (D + δ), ent h.xM (D + δ) a = 0) ∧ ent h.xM (D + δ) (N - (D + J₀)) = 0 := by
  obtain ⟨-, low, ne, -, -, -, -, -⟩ := first.lag
  have nt' : ¬ IsTranslate F G := fun t => ne (by
    have : uA flatF.connected = uA flatG.connected :=
      uA_congr flatF.connected flatG.connected (flatF.span_eq.trans flatG.span_eq.symm)
        fun k hk => words_of_isTranslate flatF.connected t hk
    exact congrFun this 3)
  have row4 : ∀ a ≤ 11, ent coequal.xM 4 a = 0 := fun a ha => by
    have := rows (i := 4) (j := 15 - a) (by omega) (by omega) (by omega)
    rwa [Coequal.rx, show 15 - (15 - a) = a by omega] at this
  have cut : IsCut F 5 := by
    refine ⟨by rw [flatF.span_eq]; omega, ?_⟩
    have h5 : ∀ k ≤ 5, wordY F k - wordX F k = if k = 0 then 1 else 0 := by
      intro k hk
      obtain ⟨x, y⟩ := words flatF (show k ≤ 15 by omega)
      rw [x, y, ite_eq_right (show k ≠ 15 by omega), ite_eq_right (show k ≠ 15 by omega)]
      split_ifs <;> ring
    unfold heightB wordHeight
    rw [Finset.sum_congr rfl fun k hk => h5 k (by have := Finset.mem_range.mp hk; omega),
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos 5))]
  have one : Coefficient.changes F G 3 5 = 1 := by
    have bY : ∀ {A : Diagram} {R : Finset ℕ} (f : IsFlat A 15 R),
        (boundaryY A).filter (fun k => 3 ≤ k ∧ k ≤ 5) = R.filter (fun k => 3 ≤ k ∧ k ≤ 5) := by
      intro A R f
      ext k
      simp only [Finset.mem_filter, boundaryY, Finset.mem_range, f.span_eq]
      constructor
      · rintro ⟨⟨-, h1⟩, a, b⟩
        rw [(words f (show k ≤ 15 by omega)).2, ite_eq_right (show k ≠ 0 by omega),
          ite_eq_right (show k ≠ 15 by omega)] at h1
        split_ifs at h1 with c
        · exact ⟨c, a, b⟩
        · exact absurd h1 zero_ne_one
      · rintro ⟨c, a, b⟩
        refine ⟨⟨by omega, ?_⟩, a, b⟩
        rw [(words f (show k ≤ 15 by omega)).2, ite_eq_right (show k ≠ 0 by omega),
          ite_eq_right (show k ≠ 15 by omega), ite_eq_left c]
    have bX : ∀ {A : Diagram} {R : Finset ℕ} (f : IsFlat A 15 R),
        (boundaryX A).filter (fun k => 3 ≤ k ∧ k ≤ 5) = R.filter (fun k => 3 ≤ k ∧ k ≤ 5) := by
      intro A R f
      ext k
      simp only [Finset.mem_filter, boundaryX, Finset.mem_range, f.span_eq]
      constructor
      · rintro ⟨⟨-, h1⟩, a, b⟩
        rw [(words f (show k ≤ 15 by omega)).1, ite_eq_right (show k ≠ 15 by omega),
          ite_eq_right (show k ≠ 0 by omega)] at h1
        split_ifs at h1 with c
        · exact ⟨c, a, b⟩
        · exact absurd h1 zero_ne_one
      · rintro ⟨c, a, b⟩
        refine ⟨⟨by omega, ?_⟩, a, b⟩
        rw [(words f (show k ≤ 15 by omega)).1, ite_eq_right (show k ≠ 15 by omega),
          ite_eq_right (show k ≠ 0 by omega), ite_eq_left c]
    have sd : ∀ (s t : Finset ℕ) (P : ℕ → Prop) [DecidablePred P],
        s.filter P \ t = s.filter P \ t.filter P := by
      intro s t P _
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      tauto
    unfold Coefficient.changes
    rw [sd, sd (boundaryX F), bY flatG, bY flatF, bX flatF, bX flatG]
    decide
  refine ⟨F, G, 15, 3, 5, 0, 1, coequal, nt', by omega, by omega, low, ne, cut, one, by omega,
    by omega, ?_, fun a ha => ?_, fun a ha => row4 a (by omega), ?_⟩
  · change coequal.diagK 3 ≠ 0
    rw [diag_three]; exact one_ne_zero
  · have := lowerF 3 (15 - a) (by omega) (by omega)
    rwa [show 15 - (15 - a) = a by omega] at this
  · have := rows (i := 4) (j := 3) (by omega) (by omega) (by omega)
    rwa [Coequal.rx] at this

end SkewExistenceAyb.Flat
