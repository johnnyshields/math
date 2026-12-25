/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.SeparatedHeads

/-!
# The letters of two compared windows

`lem:short-slab` compares slab windows whose inclusive upper triangles agree except at corners
`(x, x + c)`.  The letters of a weak window are determined by its inclusive upper triangle, one
position at a time (`letters_of_upper`), so two compared windows carry equal letters at every
position which no differing corner covers.

* `window_rank`: the rank of a block of the individual kernel counts the letters.
* `SlabPair`: two slab windows with equal upper triangles off the corners;
  `SlabPair.letters` gives equal letters at every position not covered.
* `passage_of_upper`: the passage through a head, with the equalities of letters derived from the
  upper triangles of the windows before and after the head.
* `slabPair_nonzero`: a compared pair whose corner difference is not zero.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words Finset Matrix

variable {M M' N n s s' c D φ : ℕ} {A B : Diagram}
  {hA : IsConnectedSkew A} {hM : span A = M} {hB : IsConnectedSkew B} {hM' : span B = M'}

/-- **Block ranks of a window** (`eq:flag-count`): for initial segments `Q ⊆ R`, the block of the
individual kernel on the rows `R` and the columns outside `Q` has rank `|S ∩ R| - |P ∩ Q|`. -/
theorem window_rank (w : Window hA hM s n) (R Q : Finset (Fin n))
    (hR : ∀ x ∈ R, ∀ y ≤ x, y ∈ R) (hQ : ∀ x ∈ Q, ∀ y ≤ x, y ∈ Q) (hQR : Q ⊆ R) :
    rectRank (wK w) R Qᶜ + (wP w ∩ Q).card = (wS w ∩ R).card := by
  have htri : ∀ (f : PowerSeries HField) (i j : Fin n), i < j → lower n f i j = 0 := by
    intro f i j hij
    simp only [lower, of_apply]
    exact ite_eq_right (by rw [Fin.lt_def] at hij; omega)
  have hdiag : ∀ {E : Diagram} (hE : IsConnectedSkew E) (i : Fin n),
      lower n (uS hE)⁻¹ i i ≠ 0 := by
    intro E hE i
    simp only [lower, of_apply, le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    refine inv_ne_zero ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have e : wK w = (-lower n (uS hA)⁻¹) * wL w
      * lower n (uS (isConnectedSkew_rotate hA))⁻¹ := by
    rw [wK_eq w, Matrix.neg_mul, Matrix.neg_mul]
  rw [e, rectRank_lower_mul _ _ _ (fun i j h => by rw [Matrix.neg_apply, htri _ i j h, neg_zero])
    (fun i => by rw [Matrix.neg_apply]; exact neg_ne_zero.2 (hdiag hA i)) (htri _)
    (hdiag (isConnectedSkew_rotate hA)) R Qᶜ hR
    (fun x hx y hxy => mem_compl.2 fun hy => (mem_compl.1 hx) (hQ y hy x hxy))]
  exact rectRank_weak_inverse (htri _) (isPaddedInverse_window w) R Q hR hQ hQR

private lemma card_inter_Iic (S : Finset (Fin n)) (r : Fin n) :
    (S ∩ Iic r).card = (S ∩ Iio r).card + if r ∈ S then 1 else 0 := by
  rw [← Iio_insert]
  split_ifs with h
  · rw [inter_insert_of_mem h, card_insert_of_notMem]
    exact fun c => lt_irrefl r (mem_Iio.1 (mem_inter.1 c).2)
  · rw [inter_insert_of_notMem h, add_zero]

/-- **The letters at a position are read from the upper triangle.**  Two weak windows whose
entries `(i, j)` with `i ≤ r ≤ j` agree carry the same input and test at `r`. -/
theorem letters_of_upper (w : Window hA hM s n) (w' : Window hB hM' s' n) (r : Fin n)
    (h : ∀ i j : Fin n, i ≤ r → r ≤ j → wK w i j = wK w' i j) :
    (r ∈ wS w ↔ r ∈ wS w') ∧ (r ∈ wP w ↔ r ∈ wP w') := by
  have iic : ∀ x ∈ Iic r, ∀ y ≤ x, y ∈ Iic r := fun x hx y hy =>
    mem_Iic.2 (hy.trans (mem_Iic.1 hx))
  have iio : ∀ x ∈ Iio r, ∀ y ≤ x, y ∈ Iio r := fun x hx y hy =>
    mem_Iio.2 (lt_of_le_of_lt hy (mem_Iio.1 hx))
  have same : ∀ R Q : Finset (Fin n), (∀ i ∈ R, i ≤ r) → (∀ j ∉ Q, r ≤ j) →
      rectRank (wK w) R Qᶜ = rectRank (wK w') R Qᶜ := fun R Q hR hQ =>
    rectRank_congr fun i hi j hj => h i j (hR i hi) (hQ j (mem_compl.1 hj))
  have le : ∀ i ∈ Iic r, i ≤ r := fun i hi => mem_Iic.1 hi
  have lt : ∀ i ∈ Iio r, i ≤ r := fun i hi => (mem_Iio.1 hi).le
  have ge : ∀ j ∉ Iio r, r ≤ j := fun j hj => not_lt.1 fun c => hj (mem_Iio.2 c)
  have gt : ∀ j ∉ Iic r, r ≤ j := fun j hj => (not_le.1 fun c => hj (mem_Iic.2 c)).le
  have sub : Iio r ⊆ Iic r := Iio_subset_Iic_self
  have a := window_rank w (Iic r) (Iio r) iic iio sub
  have a' := window_rank w' (Iic r) (Iio r) iic iio sub
  have b := window_rank w (Iio r) (Iio r) iio iio subset_rfl
  have b' := window_rank w' (Iio r) (Iio r) iio iio subset_rfl
  have d := window_rank w (Iic r) (Iic r) iic iic subset_rfl
  have d' := window_rank w' (Iic r) (Iic r) iic iic subset_rfl
  rw [same _ _ le ge] at a
  rw [same _ _ lt ge] at b
  rw [same _ _ le gt] at d
  rw [card_inter_Iic (wS w)] at a d
  rw [card_inter_Iic (wS w')] at a' d'
  rw [card_inter_Iic (wP w)] at d
  rw [card_inter_Iic (wP w')] at d'
  constructor
  · have e : (if r ∈ wS w then 1 else 0) = if r ∈ wS w' then (1 : ℕ) else 0 := by omega
    by_cases x : r ∈ wS w <;> by_cases y : r ∈ wS w' <;> simp [x, y] at e ⊢
  · have e : (if r ∈ wP w then 1 else 0) = if r ∈ wP w' then (1 : ℕ) else 0 := by
      have f : (if r ∈ wS w then 1 else 0) = if r ∈ wS w' then (1 : ℕ) else 0 := by omega
      omega
    by_cases x : r ∈ wP w <;> by_cases y : r ∈ wP w' <;> simp [x, y] at e ⊢

/-- `letters_of_upper` on the positions of the words. -/
theorem word_letters_of_upper (w : Window hA hM s n) (w' : Window hB hM' s' n) (r : Fin n)
    (h : ∀ i j : Fin n, i ≤ r → r ≤ j → wK w i j = wK w' i j) :
    (s + 1 + r.val ∈ boundaryY A ↔ s' + 1 + r.val ∈ boundaryY B) ∧
      ((s + 1 + r.val ∈ boundaryX A ∧ s + 1 + r.val ≠ M) ↔
        (s' + 1 + r.val ∈ boundaryX B ∧ s' + 1 + r.val ≠ M')) := by
  have H := letters_of_upper w w' r h
  unfold wS wP at H
  simp only [mem_filter] at H
  exact ⟨⟨fun c => (H.1.1 ⟨mem_univ _, c⟩).2, fun c => (H.1.2 ⟨mem_univ _, c⟩).2⟩,
    ⟨fun c => (H.2.1 ⟨mem_univ _, c⟩).2, fun c => (H.2.2 ⟨mem_univ _, c⟩).2⟩⟩

/-! ## The compared windows -/

/-- **The two compared slab windows** of `lem:short-slab`: their inclusive upper triangles agree
except at corners `(x, x + c)` with `D ∣ φ + x`. -/
structure SlabPair (hA : IsConnectedSkew A) (hM : span A = M) (hB : IsConnectedSkew B)
    (hM' : span B = M') (s s' n c D φ : ℕ) : Prop where
  left : Window hA hM s n
  right : Window hB hM' s' n
  upper : CornersOnly left right c D φ

/-- The position `r` is covered by a corner carrying a difference. -/
def SlabPair.Covered (p : SlabPair hA hM hB hM' s s' n c D φ) (r : Fin n) : Prop :=
  ∃ x y : Fin n, y.val = x.val + c ∧ D ∣ φ + x.val ∧ x ≤ r ∧ r ≤ y ∧
    wK p.left x y ≠ wK p.right x y

/-- Off the covered positions the two windows have the same upper entries. -/
theorem SlabPair.upper_eq (p : SlabPair hA hM hB hM' s s' n c D φ) {r : Fin n}
    (hr : ¬p.Covered r) {i j : Fin n} (hi : i ≤ r) (hj : r ≤ j) :
    wK p.left i j = wK p.right i j := by
  by_contra hne
  have h := p.upper i j (hi.trans hj) (by rwa [Matrix.sub_apply, sub_ne_zero])
  exact hr ⟨i, j, h.1, h.2, hi, hj, hne⟩

/-- **Equal letters** at every position which no differing corner covers. -/
theorem SlabPair.letters (p : SlabPair hA hM hB hM' s s' n c D φ) {r : Fin n}
    (hr : ¬p.Covered r) :
    (s + 1 + r.val ∈ boundaryY A ↔ s' + 1 + r.val ∈ boundaryY B) ∧
      ((s + 1 + r.val ∈ boundaryX A ∧ s + 1 + r.val ≠ M) ↔
        (s' + 1 + r.val ∈ boundaryX B ∧ s' + 1 + r.val ≠ M')) :=
  word_letters_of_upper p.left p.right r fun _ _ => p.upper_eq hr

/-! ## The passage through a head -/

/-- **The passage through a head** (`lem:short-slab`), from kernels.  The windows of `A` and `B`
start at `s + 1`, `s' + 1`; the head is at position `g` of each, with a cut before it.  Before the
head the two words have equal upper triangles; after it each of them has, up to a cut, the upper
triangle of the root's window following its first head; and both heads are below the first head
of the root.  Then the entries of the two words agree at every row after the opening of the
head. -/
theorem passage_of_upper {g k : ℕ} {R : Diagram} {hR : IsConnectedSkew R} {hN : span R = N}
    (w : Window hA hM s (g + (c + 1 + k))) (w' : Window hB hM' s' (g + (c + 1 + k)))
    (pre : Window hA hM s g) (pre' : Window hB hM' s' g)
    (tail : Window hA hM (s + 1 + g + c) k) (tail' : Window hB hM' (s' + 1 + g + c) k)
    (root : Window hR hN c k)
    (units : CommonUnits hR hA (g + (c + 1 + k))) (units' : CommonUnits hR hB (g + (c + 1 + k)))
    (before : ∀ i j : Fin g, i ≤ j → wK pre i j = wK pre' i j)
    (after : ∀ i j : Fin k, i ≤ j → wK tail i j = wK root i j)
    (after' : ∀ i j : Fin k, i ≤ j → wK tail' i j = wK root i j)
    (head : ∀ t ≤ c, (s + 1 + g + t ∈ boundaryY A → t ∈ boundaryY R) ∧
      (t ∈ boundaryX R → t ≠ span R →
        s + 1 + g + t ∈ boundaryX A ∧ s + 1 + g + t ≠ span A))
    (head' : ∀ t ≤ c, (s' + 1 + g + t ∈ boundaryY B → t ∈ boundaryY R) ∧
      (t ∈ boundaryX R → t ≠ span R →
        s' + 1 + g + t ∈ boundaryX B ∧ s' + 1 + g + t ≠ span B))
    {i j : Fin (g + (c + 1 + k))} (hi : g < i.val) : wK w i j = wK w' i j := by
  have below : ∀ {K t : ℕ} {E : Diagram} {hE : IsConnectedSkew E} {hK : span E = K}
      (v : Window hE hK (t + 1 + g + c) k), (∀ i j : Fin k, i ≤ j → wK v i j = wK root i j) →
      (∀ u ≤ c, (t + 1 + g + u ∈ boundaryY E → u ∈ boundaryY R) ∧
        (u ∈ boundaryX R → u ≠ span R →
          t + 1 + g + u ∈ boundaryX E ∧ t + 1 + g + u ≠ span E)) →
      LiesBelow R E (t + 1 + g) (c + 1 + k) := by
    intro K t E hE hK v hv hh
    refine LiesBelow.of_head hh fun u hu hum => ?_
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, u = c + 1 + r := ⟨u - (c + 1), by omega⟩
    have H := word_letters_of_upper v root ⟨r, by omega⟩ fun a b ha hb => hv a b (ha.trans hb)
    change (t + 1 + g + c + 1 + r ∈ boundaryY E ↔ c + 1 + r ∈ boundaryY R) ∧
      ((t + 1 + g + c + 1 + r ∈ boundaryX E ∧ t + 1 + g + c + 1 + r ≠ K) ↔
        (c + 1 + r ∈ boundaryX R ∧ c + 1 + r ≠ N)) at H
    have e : t + 1 + g + (c + 1 + r) = t + 1 + g + c + 1 + r := by omega
    rw [e, hK, hN]
    exact ⟨H.1, H.2.symm⟩
  have sep : Sep hR hN (g + (c + 1 + k) - g - 1) := by
    rw [show g + (c + 1 + k) - g - 1 = c + k by omega]
    exact root.right
  have m : g + (c + 1 + k) - g = c + 1 + k := by omega
  have le : g + (c + 1 + k) - g ≤ N + 1 := by have := root.le; omega
  have letters := fun r : Fin g =>
    word_letters_of_upper pre pre' r fun a b ha hb => before a b (ha.trans hb)
  exact passage_of_heads w w' pre (by omega) le sep units units'
    (fun t ht => (letters ⟨t, ht⟩).1) (fun t ht => (letters ⟨t, ht⟩).2)
    (by rw [m]; exact below tail after head) (by rw [m]; exact below tail' after' head') hi

/-- The hypotheses of `passage_of_upper` hold on the row of five cells with `g = 2`, `c = 1`,
`k = 1`.  All entries vanish, so this shows consistency only. -/
theorem passage_of_upper_nonvacuous :
    ∃ (R : Diagram) (hR : IsConnectedSkew R) (_ : Window hR rfl 0 (2 + (1 + 1 + 1)))
      (_ : Window hR rfl 0 2) (tail : Window hR rfl (0 + 1 + 2 + 1) 1)
      (root : Window hR rfl 1 1),
      (∀ i j : Fin 1, i ≤ j → wK tail i j = wK root i j) ∧
      ∀ t ≤ 1, (0 + 1 + 2 + t ∈ boundaryY R → t ∈ boundaryY R) ∧
        (t ∈ boundaryX R → t ≠ span R →
          0 + 1 + 2 + t ∈ boundaryX R ∧ 0 + 1 + 2 + t ≠ span R) := by
  have hA : IsConnectedSkew (rowCells 0 5) := isConnectedSkew_rowCells (by norm_num)
  have hs : span (rowCells 0 5) = 5 := by unfold rowCells; decide
  have hY : boundaryY (rowCells 0 5) = {0} := by unfold rowCells; decide
  have hX : boundaryX (rowCells 0 5) = {5} := by unfold rowCells; decide
  have c : ∀ k, k = 1 ∨ k = 2 ∨ k = 4 → Sep hA rfl k := by
    intro k hk
    refine sep_of_isCut hA rfl ⟨by rw [hs]; omega, ?_⟩
    rcases hk with rfl | rfl | rfl <;>
    · unfold rowCells heightB wordHeight
      decide
  have last : Sep hA rfl 5 := hs ▸ sep_end hA rfl
  have zero : ∀ {s : ℕ} (v : Window hA rfl s 1), 0 < s → wK v = 0 := by
    intro s v h0
    have : wL v = 0 := by
      ext x y
      refine (isProperInv_lM hA rfl).row_eq_zero (fun h => ?_) _
      rw [hY, mem_singleton] at h
      simp only [pos_val] at h
      omega
    rw [wK_eq, this, mul_zero, zero_mul, neg_zero]
  have w : Window hA rfl 0 (2 + (1 + 1 + 1)) := ⟨by omega, sep_zero hA rfl, last⟩
  have pre : Window hA rfl 0 2 := ⟨by omega, sep_zero hA rfl, c 2 (by omega)⟩
  have tail : Window hA rfl (0 + 1 + 2 + 1) 1 := ⟨by omega, c 4 (by omega), last⟩
  have root : Window hA rfl 1 1 := ⟨by omega, c 1 (by omega), c 2 (by omega)⟩
  refine ⟨_, hA, w, pre, tail, root,
    fun i j _ => by rw [zero tail (by omega), zero root (by omega)], fun t ht => ⟨?_, ?_⟩⟩
  · rw [hY, mem_singleton]
    omega
  · rw [hX, mem_singleton]
    omega

/-! ## A compared pair with a nonzero difference -/

/-- A row of five cells under a row of five cells, overlapping in two columns. -/
private def twoRows : Diagram :=
  {(1, 0), (1, 1), (1, 2), (1, 3), (0, 3), (1, 4), (0, 4), (0, 5), (0, 6), (0, 7)}

private def walk : Fin 11 → ℤ × ℤ :=
  ![(1, 0), (1, 1), (1, 2), (1, 3), (0, 3), (0, 4), (1, 4), (0, 4), (0, 5), (0, 6), (0, 7)]

private lemma twoRows_connected : IsConnectedSkew twoRows := by
  have adj : ∀ i : Fin 10, CellAdj (walk i.castSucc) (walk i.succ) ∧
      CellAdj (walk i.succ) (walk i.castSucc) := by
    unfold CellAdj walk
    decide
  have hs : IsSkew twoRows := by unfold twoRows; decide
  have mem : ∀ i, walk i ∈ twoRows := by unfold walk twoRows; decide
  have onto : ∀ x ∈ twoRows, ∃ i, walk i = x := by unfold walk twoRows; decide
  refine ⟨hs, ⟨⟨walk 0, mem 0⟩, ?_⟩⟩
  set E := fun a b => a ∈ twoRows ∧ b ∈ twoRows ∧ CellAdj a b with hE
  have both : ∀ i : Fin 11, Relation.ReflTransGen E (walk 0) (walk i) ∧
      Relation.ReflTransGen E (walk i) (walk 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  obtain ⟨i, rfl⟩ := onto x hx
  obtain ⟨j, rfl⟩ := onto y hy
  exact (both i).2.trans (both j).1

/-- A unit with no term in degree one acts as the identity on two positions. -/
private lemma lower_two_eq_one {E : Diagram} (hE : IsConnectedSkew E) (h : 1 ∉ boundaryY E) :
    lower 2 (uS hE)⁻¹ = 1 := by
  have u0 : PowerSeries.constantCoeff (uS hE) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
    exact one_ne_zero
  have d : (PowerSeries.X : PowerSeries HField) ^ 2 ∣ 1 - uS hE := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, uS, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    interval_cases k
    · rw [uA_zero, ite_eq_left rfl, sub_self]
    · rw [(isInput_uA hE).support 1 h, ite_eq_right one_ne_zero, sub_self]
  have d' : (PowerSeries.X : PowerSeries HField) ^ 2 ∣ (uS hE)⁻¹ - 1 := by
    have e : (uS hE)⁻¹ - 1 = (uS hE)⁻¹ * (1 - uS hE) := by
      rw [mul_sub, mul_one, PowerSeries.inv_mul_cancel _ u0]
    rw [e]
    exact dvd_mul_of_dvd_right d _
  have c : ∀ k < 2, PowerSeries.coeff k (uS hE)⁻¹
      = PowerSeries.coeff k (1 : PowerSeries HField) := fun k hk => by
    have := PowerSeries.X_pow_dvd_iff.1 d' k hk
    rwa [map_sub, sub_eq_zero] at this
  ext i j
  simp only [lower, of_apply, one_apply]
  fin_cases i <;> fin_cases j <;> simp [c 0, c 1, PowerSeries.coeff_one]

/-- **A compared pair with a nonzero difference** (`c = 1`, `D = 2`, `φ = 0`): two windows of one
word, with all the upper entries equal except at the corner `(0, 1)`. -/
theorem slabPair_nonzero :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (p : SlabPair hA rfl hA rfl 3 0 2 1 2 0),
      CommonUnits hA hA 2 ∧ wK p.left 0 1 ≠ wK p.right 0 1 := by
  have hA := twoRows_connected
  have hs : span twoRows = 9 := by unfold twoRows; decide
  have hY : boundaryY twoRows = {0, 4} := by unfold twoRows; decide
  have hX : boundaryX twoRows = {5, 9} := by unfold twoRows; decide
  have hY' : boundaryY (rotate twoRows) = {0, 4} := by unfold twoRows; decide
  have cut : ∀ k, k = 2 ∨ k = 3 ∨ k = 5 → Sep hA rfl k := by
    intro k hk
    refine sep_of_isCut hA rfl ⟨by rw [hs]; omega, ?_⟩
    rcases hk with rfl | rfl | rfl <;>
    · unfold twoRows heightB wordHeight
      decide
  have w : Window hA rfl 3 2 := ⟨by omega, cut 3 (by omega), cut 5 (by omega)⟩
  have w' : Window hA rfl 0 2 := ⟨by omega, sep_zero hA rfl, cut 2 (by omega)⟩
  have D : lower 2 (uS hA)⁻¹ = 1 := lower_two_eq_one hA (by rw [hY]; decide)
  have E : lower 2 (uS (isConnectedSkew_rotate hA))⁻¹ = 1 :=
    lower_two_eq_one (isConnectedSkew_rotate hA) (by rw [hY']; decide)
  have K : ∀ {s : ℕ} (v : Window hA rfl s 2), wK v = -wL v := fun v => by
    rw [wK_eq v, D, E, one_mul, mul_one]
  have supp := (isPaddedInverse_window w).support
  have noS : ∀ x : Fin 2, x ∈ wS w → x = 0 := by
    intro x hx
    simp only [wS, mem_filter, mem_univ, true_and, hY, mem_insert, mem_singleton, pos_val] at hx
    exact Fin.ext (by change x.val = 0; omega)
  have noP : ∀ x : Fin 2, x ∈ wP w → x = 1 := by
    intro x hx
    simp only [wP, mem_filter, mem_univ, true_and, hX, mem_insert, mem_singleton, pos_val] at hx
    have := x.isLt
    exact Fin.ext (by change x.val = 1; omega)
  have zero : wK w' = 0 := by
    have : wL w' = 0 := by
      ext x y
      by_contra hne
      have h := ((isPaddedInverse_window w').support x y hne).1
      simp only [wS, mem_filter, mem_univ, true_and, hY, mem_insert, mem_singleton, pos_val] at h
      have := x.isLt
      omega
    rw [K, this, neg_zero]
  have diag : ∀ i : Fin 2, wK w i i = 0 := by
    intro i
    rw [K, Matrix.neg_apply, neg_eq_zero]
    by_contra hne
    have h := supp i i hne
    exact zero_ne_one ((noS i h.1).symm.trans (noP i h.2))
  have upper : CornersOnly w w' 1 2 0 := by
    intro i j hij hne
    rw [Matrix.sub_apply, zero, Matrix.zero_apply, sub_zero] at hne
    have h1 : i ≠ j := fun c => hne (c ▸ diag i)
    have h2 := Fin.le_def.1 hij
    have h3 : i.val ≠ j.val := fun c => h1 (Fin.ext c)
    have := j.isLt
    exact ⟨by omega, by rw [show i.val = 0 by omega]; exact dvd_zero _⟩
  refine ⟨_, hA, ⟨w, w', upper⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun e => ?_⟩
  have same : ∀ i j : Fin 2, i ≤ 0 → 0 ≤ j → wK w i j = wK w' i j := by
    intro i j hi _
    obtain rfl : i = 0 := Fin.le_zero_iff.1 hi
    fin_cases j
    · change wK w 0 0 = wK w' 0 0
      rw [diag, zero, Matrix.zero_apply]
    · exact e
  have h := (letters_of_upper w w' 0 same).1
  have m : (0 : Fin 2) ∈ wS w := by
    simp only [wS, mem_filter, mem_univ, true_and, hY, mem_insert, mem_singleton, pos_val]
    decide
  have m' := h.1 m
  simp only [wS, mem_filter, mem_univ, true_and, hY, mem_insert, mem_singleton, pos_val] at m'
  revert m'
  decide

end SkewExistenceAyb.Slab
