/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateStabilizedCrossing
import SkewExistenceAyb.Boundary.PaddedArms

/-!
# The actual-row test for an opposite crossing

Across the width-zero lag head, a proper item cannot contain the two
crossing positions. A later real carrier instead provides a fitted
coefficient probe. Its sensitivity is a difference of two actual carrier
coefficients on the same diagonal, not merely the nonzero carrier itself.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- The actual width-zero lag head gives cuts on both heads of the opposite
comparison. Neither proper relative conjugation crosses these before-cuts. -/
theorem final_opposite_log_true_cuts {F G : Diagram} {N p D : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField}
    (D0 : 0 < D) (DN : D ≤ N) (Dp : D < p)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : PowerSeries.coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b) :
    IsCut F (D - 1) ∧ IsCut (rotate G) (D - 1) ∧ IsCut F D ∧ IsCut (rotate G) D := by
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 DN Dp low ne φ0 φ1 strict
  obtain ⟨E, _, _, _, _, _⟩ := LagMarker.head_of_subst h (m := D) D0 le_rfl (by omega)
    low ne φ0 φ1 (fun i _ hi hiD _ _ => by omega) pivot last
  have A := E.heads
  have B := E.turned
  refine ⟨⟨?_, A.cut_beforeF⟩, ⟨?_, B.cut_beforeG⟩,
    ⟨?_, by simpa using A.cut_afterF⟩, ⟨?_, by simpa using B.cut_afterG⟩⟩
  · have e := A.left; omega
  · have e := B.right; omega
  · simpa using A.left
  · simpa using B.right

private theorem no_item_across_cut {A : Diagram} {c a b : ℕ}
    (cut : IsCut A c) (start : a ≤ c) (last : c < b) :
    ¬ IsPositiveItem (wordX A) (wordY A) a b := by
  intro item
  have atCut := item.above c start last
  have h := cut.2
  change wordHeight (wordX A) (wordY A) c = 1 at h
  omega

/-- The two arguments of the crossing cannot belong to a single positive item
on a word with the true before-cut. -/
theorem final_opposite_log_no_crossing_item {A : Diagram} {D z i a b : ℕ}
    (i0 : 0 < i) (iz : i < z) (zd : z < D)
    (cut : IsCut A (D - 1)) (start : a ≤ D - z + i) (last : D + i ≤ b) :
    ¬ IsPositiveItem (wordX A) (wordY A) a b := by
  exact no_item_across_cut cut (by omega) (by omega)

/-- If the new carrier is at the small complementary index `D`, its skew
entry has output `D+a` and input `D`. This also crosses a true cut on both
opposite headings; it is not an entry internal to a positive item. -/
theorem final_opposite_log_small_carrier_cut {F G : Diagram} {D a b c : ℕ}
    (cutF : IsCut F D) (cutG : IsCut (rotate G) D)
    (a0 : 0 < a) (start : b ≤ D) (last : D + a ≤ c) :
    (¬ IsPositiveItem (wordX F) (wordY F) b c) ∧
      ¬ IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) b c :=
  ⟨no_item_across_cut cutF start (by omega), no_item_across_cut cutG start (by omega)⟩

private noncomputable def responseCell (I q : ℕ) (r : HField) (a b : ℕ) : HField :=
  if a = I ∧ b = q then r else 0

private noncomputable def responsePair (I q : ℕ) (r : HField) (a b : ℕ) : HField :=
  responseCell I q r a b - responseCell q I r a b

private theorem probe_hit {m I : ℕ} (fit : I ≤ m) (F : ℕ → HField) :
    (∑ j ∈ range (m + 1), if j = I then F j else 0) = F I := by
  rw [sum_eq_single I, ite_eq_left rfl]
  · intro j _ ne
    rw [ite_eq_right ne]
  · intro notMem
    exact (notMem (mem_range.mpr (by omega))).elim

private theorem probe_shift_hit {m I : ℕ} (fit : I ≤ m) (F : ℕ → HField) :
    (∑ j ∈ range (m + 1), if m - j = I then F j else 0) = F (m - I) := by
  rw [sum_eq_single (m - I), ite_eq_left (by omega : m - (m - I) = I)]
  · intro j hj ne
    have jm := mem_range.mp hj
    rw [ite_eq_right (by omega : m - j ≠ I)]
  · intro notMem
    exact (notMem (mem_range.mpr (by omega))).elim

private theorem linearPart_sub_response (C E X : ℕ → ℕ → HField) (a b k : ℕ) :
    linearPart (fun i j => C i j - E i j) X a b k =
      linearPart C X a b k - linearPart E X a b k := by
  unfold linearPart
  simp only [sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

private theorem responseCell_forward {X : ℕ → ℕ → HField} {A p I q : ℕ}
    (r : HField) (IA : I < A) (qp : p + I < q) (p0 : 0 < p) :
    linearPart (responseCell I q r) X A q (p + I) = r * (X A p - X (A - I) (p + I)) := by
  have ar : ∀ j, responseCell I q r A j = 0 := by simp [responseCell, ne_of_gt IA]
  have kr : ∀ j, responseCell I q r (p + I) j = 0 := by
    simp [responseCell, p0.ne']
  have kc : ∀ j, responseCell I q r j (p + I) = 0 := by
    simp [responseCell, ne_of_lt qp]
  have qc : ∀ j, responseCell I q r j q = if j = I then r else 0 := by
    simp [responseCell]
  simp only [linearPart, ar, kr, kc, qc, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
    sum_const_zero, mul_ite]
  rw [probe_shift_hit (by omega : I ≤ p + I), probe_hit IA.le, show p + I - I = p by omega]
  ring

private theorem responseCell_backward {X : ℕ → ℕ → HField} {A p I q : ℕ}
    (skX : ∀ a b, X a b = -X b a) (r : HField) (Iq : I < q) (qp : p + I < q) (p0 : 0 < p) :
    linearPart (responseCell q I r) X A q (p + I) =
      if A = q then -(r * (X A p - X (A - I) (p + I))) else 0 := by
  have qr : ∀ j, responseCell q I r j q = 0 := by simp [responseCell, ne_of_gt Iq]
  have kr : ∀ j, responseCell q I r (p + I) j = 0 := by simp [responseCell, ne_of_lt qp]
  have kc : ∀ j, responseCell q I r j (p + I) = 0 := by
    simp [responseCell, p0.ne']
  by_cases eq : A = q
  · subst A
    have ar : ∀ j, responseCell q I r q j = if j = I then r else 0 := by simp [responseCell]
    simp only [linearPart, ar, qr, kr, kc, zero_mul, mul_zero, add_zero, sub_zero,
      sum_const_zero, ite_mul, ite_true]
    rw [probe_hit (by omega : I ≤ p + I), probe_hit Iq.le, show p + I - I = p by omega,
      skX p q]
    ring
  · have ar : ∀ j, responseCell q I r A j = 0 := by simp [responseCell, eq]
    simp [linearPart, ar, qr, kr, kc, eq]

/-- Exact sensitivity of the ordered mixed coefficient on this same table.
The slope is a carrier difference, and the diagonal collision doubles it. -/
theorem final_opposite_log_probe_slope {X : ℕ → ℕ → HField} {A p I q : ℕ}
    (skX : ∀ a b, X a b = -X b a) (r : HField)
    (IA : I < A) (Iq : I < q) (qp : p + I < q) (p0 : 0 < p) :
    linearPart (responsePair I q r) X A q (p + I) =
      (if A = q then 2 else 1) * r * (X A p - X (A - I) (p + I)) := by
  unfold responsePair
  rw [linearPart_sub_response, responseCell_forward r IA qp p0,
    responseCell_backward skX r Iq qp p0]
  split_ifs <;> ring

private noncomputable def mixedCoefficient (X Y : ℕ → ℕ → HField) (a b c : ℕ) : HField :=
  polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b

private theorem reversed_sum (m : ℕ) (F : ℕ → HField) :
    (∑ j ∈ range (m + 1), F j) = ∑ j ∈ range (m + 1), F (m - j) := by
  simpa only [Nat.add_sub_cancel] using (sum_range_reflect F (m + 1)).symm

/-- For actual skew arrays the mixed linear term of the ordered identity
is the polarized cubic at the same physical coefficient. -/
theorem final_opposite_log_mixed_coefficient {X Y : ℕ → ℕ → HField}
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a) (a b k : ℕ) :
    linearPart Y X a b k = mixedCoefficient X Y a b k := by
  have flip (q m r : ℕ) :
      (∑ j ∈ range (m + 1), Y q j * X (m - j) r) =
        ∑ j ∈ range (m + 1), X r j * Y (m - j) q := by
    rw [reversed_sum m (fun j => Y q j * X (m - j) r)]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show m - (m - j) = j by omega, skX j r, skY q (m - j), neg_mul_neg, mul_comm]
  have term (a b c : ℕ) : polTerm X Y a b c =
      (∑ j ∈ range (b + 1), X a j * Y (b - j) c) +
      ∑ j ∈ range (a + 1), X b j * Y (a - j) c := by
    unfold polTerm
    congr 1
    exact sum_congr rfl fun j _ => by rw [skX j b, skY c (a - j), neg_mul_neg]
  have s4 : (∑ j ∈ range (b + 1), X a j * Y k (b - j)) =
      -(∑ j ∈ range (b + 1), X a j * Y (b - j) k) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [skY k (b - j), mul_neg]
  have s5 : (∑ j ∈ range (a + 1), X (a - j) k * Y j b) =
      -(∑ j ∈ range (a + 1), X k j * Y (a - j) b) := by
    rw [reversed_sum a (fun j => X (a - j) k * Y j b), ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show a - (a - j) = j by omega, skX j k, neg_mul]
  have s6 : (∑ j ∈ range (a + 1), Y (a - j) k * X j b) =
      -(∑ j ∈ range (a + 1), X b j * Y (a - j) k) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [skX j b, mul_neg, mul_comm (Y (a - j) k)]
  simp only [linearPart, mixedCoefficient, sum_add_distrib, sum_sub_distrib,
    term, flip, s4, s5, s6]
  ring

private theorem linearPart_add_response (C E X : ℕ → ℕ → HField) (a b k : ℕ) :
    linearPart (fun i j => C i j + E i j) X a b k =
      linearPart C X a b k + linearPart E X a b k := by
  unfold linearPart
  simp only [add_mul, mul_add, sum_add_distrib, sum_sub_distrib]
  ring

/-- A measured later carrier supplies a real coefficient probe without a
new width hypothesis. Orient the larger raw exponent as `A`; the other
one plus the crossing row stays strictly below the crossing column. -/
theorem final_opposite_log_probe_fits {X : ℕ → ℕ → HField} {N p D t a c z i : ℕ}
    (skX : ∀ b j, X b j = -X j b)
    (lag : ∀ j < D, ∀ b, X j b = 0)
    (two : 2 * D ≤ p) (wide : 4 * p ≤ N)
    (age : a ≤ t) (tD : t < D) (iz : i < z) (zD : z < D)
    (fit : c + a ≤ N) (active : carrierList X N a c ≠ 0) :
    ∃ A b, A + b = N + a ∧ A ≤ N ∧ D + i < A ∧
      0 < b ∧ b + (D + i) < N - D + z - i ∧ X A b ≠ 0 := by
  let A := max (N - c) (c + a)
  let b := min (N - c) (c + a)
  have sum : A + b = N + a := by
    dsimp [A, b]
    rw [max_add_min]
    omega
  have ba : b ≤ A := by dsimp [A, b]; exact (min_le_left _ _).trans (le_max_left _ _)
  have AN : A ≤ N := max_le (Nat.sub_le _ _) fit
  have active' : X A b ≠ 0 := by
    by_cases h : c + a ≤ N - c
    · simpa [A, b, max_eq_left h, min_eq_right h, carrierList] using active
    · have h' : N - c ≤ c + a := by omega
      have e : X (c + a) (N - c) ≠ 0 := by
        rw [skX (c + a) (N - c)]
        exact neg_ne_zero.mpr active
      simpa [A, b, max_eq_right h', min_eq_left h'] using e
  have bD : D ≤ b := by
    by_contra h
    exact active' (by rw [skX, lag b (by omega) A, neg_zero])
  exact ⟨A, b, sum, AN, by omega, by omega, by omega, active'⟩

/-- Clear only the two entries of the crossing in the tested coefficient.
This is a bookkeeping operation on the actual table, not a second physical
array. With nonzero slope, substituting the true reference response passes
exactly when the compared crossing agrees. -/
theorem final_opposite_log_same_table {X Y : ℕ → ℕ → HField}
    {A p I q : ℕ} (ref : HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (IA : I < A) (Iq : I < q) (qp : p + I < q) (p0 : 0 < p)
    (balance : mixedCoefficient X Y A q (p + I) = 0)
    (slope : X A p ≠ X (A - I) (p + I)) :
    let E a b := Y a b + responsePair I q (ref - Y I q) a b
    linearPart E X A q (p + I) = 0 ↔ Y I q = ref := by
  dsimp only
  have e := final_opposite_log_mixed_coefficient skX skY A q (p + I)
  rw [balance] at e
  rw [linearPart_add_response, e, zero_add,
    final_opposite_log_probe_slope skX (ref - Y I q) IA Iq qp p0]
  constructor
  · intro z
    have nz : (if A = q then (2 : HField) else 1) ≠ 0 := by split_ifs <;> norm_num
    have e0 := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr slope)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left nz)).symm
  · intro h
    rw [h, sub_self, mul_zero, zero_mul]

/-- The same actual coefficient gives no test at all if its carrier-difference
slope vanishes. The residual test is then zero for every candidate value of
the crossing. -/
theorem final_opposite_log_same_table_blind {X Y : ℕ → ℕ → HField} {A p I q : ℕ}
    (ref : HField) (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (IA : I < A) (Iq : I < q) (qp : p + I < q) (p0 : 0 < p)
    (balance : mixedCoefficient X Y A q (p + I) = 0)
    (slope : X A p = X (A - I) (p + I)) :
    linearPart (fun a b => Y a b + responsePair I q (ref - Y I q) a b) X A q (p + I) = 0 := by
  have e := final_opposite_log_mixed_coefficient skX skY A q (p + I)
  rw [balance] at e
  rw [linearPart_add_response, e, final_opposite_log_probe_slope skX _ IA Iq qp p0,
    slope, sub_self, mul_zero, zero_add]

/-- The ordered equations on the zero direct row itself are blind to the
crossing. The conjugate column of the crossing is too far to meet any
nonzero row of the direct lag array within the true box. -/
theorem final_opposite_log_zero_row_blind {X : ℕ → ℕ → HField} {N D I q b k : ℕ}
    (r : HField) (Iq : I < q) (long : N < q + D) (bN : b ≤ N) (kN : k ≤ N)
    (row : ∀ a, X I a = 0) (lag : ∀ a < D, ∀ c, X a c = 0) (D0 : 0 < D) :
    linearPart (responsePair I q r) X I b k = 0 := by
  unfold linearPart
  simp only [row, zero_mul, add_zero, sub_zero]
  have s1 : (∑ j ∈ range (k + 1), responsePair I q r I j * X (k - j) b) = 0 := by
    apply sum_eq_zero
    intro j hj
    by_cases e : j = q
    · subst j
      rw [lag _ (by omega) _, mul_zero]
    · simp [responsePair, responseCell, e, ne_of_lt Iq]
  have s2 : (∑ j ∈ range (b + 1), responsePair I q r I j * X (b - j) k) = 0 := by
    apply sum_eq_zero
    intro j hj
    by_cases e : j = q
    · subst j
      rw [lag _ (by omega) _, mul_zero]
    · simp [responsePair, responseCell, e, ne_of_lt Iq]
  have s3 : (∑ j ∈ range (I + 1),
      (X (I - j) k * responsePair I q r j b + responsePair I q r (I - j) k * X j b)) = 0 := by
    apply sum_eq_zero
    intro j hj
    have jl := mem_range.mp hj
    have h1 : X (I - j) k * responsePair I q r j b = 0 := by
      by_cases e : j = I
      · rw [e, Nat.sub_self, lag 0 D0, zero_mul]
      · simp [responsePair, responseCell, e, show j ≠ q by omega]
    have h2 : responsePair I q r (I - j) k * X j b = 0 := by
      by_cases e : I - j = I
      · by_cases j0 : j = 0
        · rw [j0, lag 0 D0, mul_zero]
        · have : 0 < I := by omega
          omega
      · simp [responsePair, responseCell, e, show I - j ≠ q by omega]
    rw [h1, h2, zero_add]
  rw [s1, s2, s3, zero_add, sub_zero]

/-- The fitted later carrier test is exactly a test of the true opposite log
derivative, when its carrier-difference slope is nonzero. Its right side
is one coefficient of the same physical table with the two compared entries
substituted in the sum; it is not asserted to be another polarized array. -/
theorem final_opposite_log_derivative_test {F G : Diagram} {N D f z i A p : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField}
    (zf : z < f) (fD : f ≤ D) (fit : D + i ≤ N)
    (AN : A ≤ N) (IA : D + i < A)
    (qp : p + (D + i) < N - (D - z + i)) (p0 : 0 < p)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : PowerSeries.coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ z + 1 → PowerSeries.coeff t φ = 0)
    (below : ∀ a b, a + b < N → ent h.turn.xM a b = 0)
    (older : ∀ v < z,
      ent h.turn.xM (D + i) (N - (D + i) + v) =
        ent h.turn.xM (f + i) (N - (f + i) + v))
    (slope : substXY φ (ent h.xM) A p ≠
      substXY φ (ent h.xM) (A - (D + i)) (p + (D + i))) :
    let X := substXY φ (ent h.xM)
    let Y := substXY φ (ent h.turn.xM)
    let I := D + i
    let q := N - (D - z + i)
    let ref := Y (f + i) (N - (f - z + i))
    dh (D - z + i).toPNat' (logRow h.turn.left h.turn.right (D + i)) =
        dh (f - z + i).toPNat' (logRow h.turn.left h.turn.right (f + i)) ↔
      linearPart (fun a b => Y a b + responsePair I q (ref - Y I q) a b) X A q (p + I) = 0 := by
  let X := substXY φ (ent h.xM)
  let Y := substXY φ (ent h.turn.xM)
  let I := D + i
  let q := N - (D - z + i)
  let ref := Y (f + i) (N - (f - z + i))
  have cubic : mixedCoefficient X Y A q (p + I) = 0 :=
    polarized_subst (φ := φ) φ0 (ent h.xM) (ent h.turn.xM) (N := N)
      (fun a ha b hb c hc => h.polarized ha hb hc) AN (by dsimp [q]; omega)
      (by dsimp [I, q] at *; omega)
  have col : Y I q = ent h.turn.xM (D + i) (N - (D - z + i)) :=
    History.substXY_eq_of_flat φ0 φ1 flat below (by omega)
  have col' : ref = ent h.turn.xM (f + i) (N - (f - z + i)) :=
    History.substXY_eq_of_flat φ0 φ1 flat below (by omega)
  have r := final_opposite_log_same_table ref (substXY_skew φ (ent h.xM) h.ent_skew)
    (substXY_skew φ (ent h.turn.xM) h.turn.ent_skew) IA (by omega)
    qp p0 cubic slope
  have e := final_stabilized_crossing_iff_log h.turn (I := D + i) (J := f + i) (z := z)
    (by omega) (by omega) fit (by omega) below older
  have logTest : Y I q = ref ↔
      dh (D - z + i).toPNat' (logRow h.turn.left h.turn.right (D + i)) =
        dh (f - z + i).toPNat' (logRow h.turn.left h.turn.right (f + i)) := by
    rw [col, col']
    simpa only [show N - (D + i) + z = N - (D - z + i) by omega,
      show N - (f + i) + z = N - (f - z + i) by omega,
      show D + i - z = D - z + i by omega, show f + i - z = f - z + i by omega] using e
  exact logTest.symm.trans r.symm

/-- The visible lag pivot already furnishes a nonzero coefficient probe.
Its translated companion is an actual visible off-grid diagonal, so it
vanishes without a new slope hypothesis. -/
theorem final_opposite_log_visible_pivot_slope {X : ℕ → ℕ → HField} {N D i : ℕ}
    (room : 2 * D + i ≤ N) (i0 : 0 < i) (iD : i < D)
    (pivot : X (N - D) D ≠ 0)
    (grid : ∀ a b, a + b = N → X a b ≠ 0 → D ∣ a ∧ D ∣ b) :
    X (N - D) D ≠ X (N - D - (D + i)) (D + (D + i)) := by
  have z : X (N - D - (D + i)) (D + (D + i)) = 0 := by
    by_contra nz
    have d := (grid _ _ (by omega) nz).2
    have h := Nat.dvd_sub (Nat.dvd_sub d (dvd_refl D)) (dvd_refl D)
    rw [show D + (D + i) - D - D = i by omega] at h
    exact (Nat.not_dvd_of_pos_of_lt i0 iD) h
  simpa [z] using pivot

/-- The nonzero visible-pivot probe is not an independent crossing comparison:
its genuinely fitted coefficient is precisely the already measured `D`-step.
All positive carrier terms in this test are paid by the original minimum,
since the total remaining grade is only `z < n/2 + 1`. -/
theorem final_opposite_log_visible_pivot_read {X Y : ℕ → ℕ → HField} {N p D n z i : ℕ}
    (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ w b, 0 < w → w ≤ z → w + (b + p) ≤ N →
      oppositeList Y N w (b + p) = oppositeList Y N w b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (Dp : D ∣ p) (small : D < p) (wide : 4 * p ≤ N)
    (i0 : 0 < i) (iz : i < z) (zD : z < D) (zn : 2 * z ≤ n)
    (lag : ∀ a < D, ∀ b, X a b = 0)
    (pivot : carrierList X N 0 D ≠ 0)
    (support : ∀ a, ¬ D ∣ a → carrierList X N 0 a = 0)
    (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (growth : ∀ v, 0 < v → v ≤ n →
      v < periodLCM (fun w => listPeriod (fittedCompletion Y N p F₀ w)) v)
    (minimum : MinWeight (carrierList X N) (fittedCompletion Y N p F₀) n p) :
    fittedCompletion Y N p F₀ z (D - z + i + D) =
      fittedCompletion Y N p F₀ z (D - z + i) := by
  let W := fittedCompletion Y N p F₀
  let j := D - z + i
  let k := N - (2 * D + i)
  have hs : D + j + k + z = N := by dsimp [j, k]; omega
  have kD : ¬ D ∣ k := by
    intro kD
    have d := Nat.dvd_sub (Nat.dvd_sub (Dp.trans pN) kD) (dvd_mul_left D 2)
    rw [show N - k - 2 * D = i by dsimp [k]; omega] at d
    exact (Nat.not_dvd_of_pos_of_lt i0 (by omega)) d
  have jD : ¬ D ∣ j := Nat.not_dvd_of_pos_of_lt (by dsimp [j]; omega) (by dsimp [j]; omega)
  have offD := Nat.not_dvd_of_pos_of_lt (by omega : 0 < D) small
  have offj : ¬ p ∣ j := fun h => jD (Dp.trans h)
  have offk : ¬ p ∣ k := fun h => kD (Dp.trans h)
  have x0 : carrierList X N z 0 = 0 := by
    simp only [carrierList, Nat.zero_add, Nat.sub_zero]
    rw [skX N z, lag z zD N, neg_zero]
  have hp : 0 < p := by omega
  have per := fittedCompletion_periodic Y N p F₀
  have read0 := paired_zero_from_private skX skY pN hs x0 (Or.inr offD) (Or.inr offj) (Or.inr offk)
    (fittedCompletion_private F₀ hp base step) (fittedCompletion_caps (Y := Y) F₀ pN hzero)
  have balance : cycSum (carrierList X N) W z D j k = 0 :=
    fitted_box_equation skX pol vY hs
      (admissible_of_strict strict pN (by omega) (Or.inr offD))
      (admissible_of_strict strict pN (by omega) (Or.inr offj))
      (admissible_of_strict strict pN (by omega) (Or.inr offk))
      (fittedCompletion_agrees F₀ fitPeriod) read0
  have pay (a c b : ℕ) (a0 : 0 < a) (az : a ≤ z) (fit : c + a ≤ N) (off : ¬ p ∣ c) :
      mv (carrierList X N) W z a c b = 0 := by
    by_cases ps : p ∣ c + a
    · unfold mv
      have e : W (z - a) (b + (c + a)) = W (z - a) b :=
        periodic_of_dvd (per (z - a)) ps b
      rw [show b + c + a = b + (c + a) by omega, e, sub_self, mul_zero]
    · have earlier : n - a < periodLCM (fun w => listPeriod (W w)) (n - a) :=
        growth (n - a) (by omega) (by omega)
      have forbidden : ¬ periodLCM (fun w => listPeriod (W w)) (n - a) ∣ a :=
        Nat.not_dvd_of_pos_of_lt a0 (by omega)
      exact mv_eq_zero_of_x
        (final_direct_lag_forbidden_cost skX pN per minimum (by omega) fit off ps forbidden) b
  unfold cycSum at balance
  rw [sum_range_succ', sum_eq_zero, zero_add] at balance
  · unfold triple at balance
    rw [mv_eq_zero_of_x (support j jD), mv_eq_zero_of_x (support k kD), add_zero, add_zero] at balance
    unfold mv at balance
    simp only [Nat.sub_zero, Nat.add_zero] at balance
    exact (sub_eq_zero.mp ((mul_eq_zero.mp balance).resolve_left pivot)).symm
  · intro a ha
    have az := mem_range.mp ha
    unfold triple
    rw [pay (a + 1) D j (by omega) (by omega) (by omega) offD,
      pay (a + 1) j k (by omega) (by omega) (by omega) offj,
      pay (a + 1) k D (by omega) (by omega) (by omega) offk, zero_add, zero_add]

/-- The sensitivity of the fitted mixed coefficient to its selected opposite
entry. The extra copy at an exterior collision is included. -/
noncomputable def oppositeLogSlope (X : ℕ → ℕ → HField) (A p I q : ℕ) : HField :=
  (if A = q then 2 else 1) * (X A p - X (A - I) (p + I))

/-- The actual terms left in a mixed coefficient after omitting the selected
entry and its transposed occurrence. This only groups terms of a sum. -/
noncomputable def oppositeLogRemainder (X Y : ℕ → ℕ → HField) (A p I q : ℕ) : HField :=
  linearPart (fun a b => Y a b - responsePair I q (Y I q) a b) X A q (p + I)

theorem final_opposite_log_actual_remainder {X Y : ℕ → ℕ → HField} {A p I q : ℕ}
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (IA : I < A) (Iq : I < q) (qp : p + I < q) (p0 : 0 < p)
    (balance : mixedCoefficient X Y A q (p + I) = 0) :
    oppositeLogRemainder X Y A p I q = -oppositeLogSlope X A p I q * Y I q := by
  have e := final_opposite_log_mixed_coefficient skX skY A q (p + I)
  rw [balance] at e
  unfold oppositeLogRemainder oppositeLogSlope
  rw [linearPart_sub_response, e, final_opposite_log_probe_slope skX _ IA Iq qp p0]
  ring

/-- The paired probe condition expressed solely on the same physical table.
The reference coefficient, output, and slope are all kept; a nonzero
later carrier alone does not identify either remainder. -/
theorem final_opposite_log_paired_probe {X Y : ℕ → ℕ → HField}
    {A p I q J r : ℕ}
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (IA : I < A) (Iq : I < q) (qp : p + I < q)
    (JA : J < A) (Jr : J < r) (rp : p + J < r) (p0 : 0 < p)
    (one : mixedCoefficient X Y A q (p + I) = 0)
    (two : mixedCoefficient X Y A r (p + J) = 0)
    (slope : oppositeLogSlope X A p I q ≠ 0) :
    Y I q = Y J r ↔
      oppositeLogRemainder X Y A p I q - oppositeLogRemainder X Y A p J r =
        (oppositeLogSlope X A p J r - oppositeLogSlope X A p I q) * Y J r := by
  rw [final_opposite_log_actual_remainder skX skY IA Iq qp p0 one,
    final_opposite_log_actual_remainder skX skY JA Jr rp p0 two]
  constructor
  · intro e
    rw [e]
    ring
  · intro e
    have z : oppositeLogSlope X A p I q * (Y I q - Y J r) = 0 := by
      linear_combination -e
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left slope)

/-- The old synthetic control already has a nonzero same-table slope at the
visible pivot, but its paired remainder comparison fails. This is only a
fact about the synthetic polarized arrays, not diagram kernels or an
example of later stabilization. -/
theorem final_opposite_log_paired_probe_obstruction :
    ∃ (X Y : ℕ → ℕ → HField),
      mixedCoefficient X Y 280 284 81 = 0 ∧ mixedCoefficient X Y 280 316 49 = 0 ∧
      oppositeLogSlope X 280 40 41 284 ≠ 0 ∧
      oppositeLogRemainder X Y 280 40 41 284 - oppositeLogRemainder X Y 280 40 9 316 ≠
        (oppositeLogSlope X 280 40 9 316 - oppositeLogSlope X 280 40 41 284) * Y 9 316 := by
  obtain ⟨X, Y, W, skX, skY, pol, _, grid, _, _, reads, _, _, _, _, _, _, _, _, _, _, _, _,
    miss, row, _, _, _⟩ := final_short_direct_polarized_obstruction
  have one : mixedCoefficient X Y 280 284 81 = 0 := pol _ (by decide) _ (by decide) _ (by decide)
  have two : mixedCoefficient X Y 280 316 49 = 0 := pol _ (by decide) _ (by decide) _ (by decide)
  have raw : X 40 280 = 1 := by simpa using row 0 (by decide)
  have nz : X 280 40 ≠ 0 := by rw [skX 280 40, raw]; norm_num
  have s : X 280 40 ≠ X (280 - 41) (40 + 41) :=
    final_opposite_log_visible_pivot_slope (N := 320) (D := 40) (i := 1)
      (by decide) (by decide) (by decide) nz
      (fun a b e h => grid a b e.le h)
  have slope : oppositeLogSlope X 280 40 41 284 ≠ 0 := by
    simpa [oppositeLogSlope] using sub_ne_zero.mpr s
  have left : Y 41 284 = -W 5 36 := by
    rw [skY 41 284, reads 5 36 (by decide)]
    rfl
  have right : Y 9 316 = -W 5 4 := by
    rw [skY 9 316, reads 5 4 (by decide)]
    rfl
  refine ⟨X, Y, one, two, slope, ?_⟩
  intro missing
  have e := (final_opposite_log_paired_probe skX skY
    (A := 280) (p := 40) (I := 41) (q := 284) (J := 9) (r := 316)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    one two slope).mpr missing
  rw [left, right, neg_inj] at e
  exact miss e

end SkewExistenceAyb.CyclicPass
