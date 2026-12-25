/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.SlabCorner
import SkewExistenceAyb.Cases.FullDiagonal

/-!
# Stationarity of the labels from the cell squares

The end of `subsec:full-read`.  The visible entries of the individual kernel on a weak window read
its two masks (`eq:flag-count`, `lem:visible`); hence equal visible entries on the cells of a
word give the same labels at every cell, and a proper chart.  The entries off the diagonal give the
rank flags, so that only a simultaneous change of both labels survives them.  `zero_delay` is the
step of `subsec:empty-colors` which removes such a change at delay zero.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewGluing SkewRestorationClock
  SkewRestorationClock.Words SkewExistenceAyb.Slab Matrix Finset

variable {N N' n s s' : ℕ} {A A' : Diagram}
  {hA : IsConnectedSkew A} {hN : span A = N} {hA' : IsConnectedSkew A'} {hN' : span A' = N'}

private theorem lower_low (f : PowerSeries HField) : ∀ i j : Fin n, i < j → lower n f i j = 0 :=
  fun i j h => by
    change (if j.val ≤ i.val then _ else 0) = 0
    exact ite_eq_right (not_le.2 h)

private theorem lower_diag {f : PowerSeries HField} (hf : PowerSeries.coeff 0 f ≠ 0) :
    ∀ i : Fin n, lower n f i i ≠ 0 := fun i => by
  change (if i.val ≤ i.val then PowerSeries.coeff (i.val - i.val) f else 0) ≠ 0
  rwa [ite_eq_left le_rfl, Nat.sub_self]

private theorem coeff_uS_inv {E : Diagram} (hE : IsConnectedSkew E) :
    PowerSeries.coeff 0 (uS hE)⁻¹ ≠ 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
  exact inv_ne_zero (constantCoeff_uS _)

/-- The rank of the kernel on initial rows and final columns is that of the proper inverse. -/
theorem rectRank_wK (w : Window hA hN s n) (R C : Finset (Fin n))
    (hR : ∀ x ∈ R, ∀ y ≤ x, y ∈ R) (hC : ∀ x ∈ C, ∀ y, x ≤ y → y ∈ C) :
    rectRank (wK w) R C = rectRank (wL w) R C := by
  have neg : rectRank (wK w) R C = rectRank (lower n (uS hA)⁻¹ * wL w
      * lower n (uS (isConnectedSkew_rotate hA))⁻¹) R C := by
    rw [wK_eq]
    unfold rectRank
    rw [show ∀ M : Matrix (Fin n) (Fin n) HField,
        (-M).submatrix (Subtype.val : R → Fin n) (Subtype.val : C → Fin n)
          = -(M.submatrix Subtype.val Subtype.val) from fun M => rfl,
      ← neg_one_smul HField, rank_smul_of_mem_nonZeroDivisors]
    exact mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.2 one_ne_zero)
  rw [neg]
  exact rectRank_lower_mul _ _ _ (lower_low _) (lower_diag (coeff_uS_inv hA)) (lower_low _)
    (lower_diag (coeff_uS_inv _)) R C hR hC

/-- **`eq:flag-count` on a window**: for initial segments `Q ⊆ D`. -/
theorem flag_count (w : Window hA hN s n) (D Q : Finset (Fin n))
    (hD : ∀ x ∈ D, ∀ y ≤ x, y ∈ D) (hQ : ∀ x ∈ Q, ∀ y ≤ x, y ∈ Q) (hQD : Q ⊆ D) :
    rectRank (wK w) D Qᶜ + (Slab.wP w ∩ Q).card = (Slab.wS w ∩ D).card := by
  rw [rectRank_wK w D Qᶜ hD fun x hx y hxy => mem_compl.2 fun c =>
    mem_compl.1 hx (hQ y c x hxy)]
  exact rectRank_weak_inverse (lower_low hS) (isPaddedInverse_window w) D Q hD hQ hQD

private theorem iic_closed (k : ℕ) : ∀ x ∈ iic n k, ∀ y ≤ x, y ∈ iic n k := fun x hx y hy => by
  simp only [iic, mem_filter, mem_univ, true_and] at hx ⊢
  exact lt_of_le_of_lt hy hx

private theorem card_iic_succ (S : Finset (Fin n)) (i : Fin n) :
    (S ∩ iic n (i.val + 1)).card = (S ∩ iic n i.val).card + if i ∈ S then 1 else 0 := by
  have e : iic n (i.val + 1) = insert i (iic n i.val) := by
    ext x
    simp only [iic, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have ni : i ∉ iic n i.val := by simp [iic]
  rw [e]
  split_ifs with h
  · rw [inter_insert_of_mem h, card_insert_of_notMem fun c => ni (mem_inter.1 c).2]
  · rw [inter_insert_of_notMem h, add_zero]

private theorem rank_eq (w : Window hA hN s n) (w' : Window hA' hN' s' n) (k k' : ℕ)
    (h : ∀ i j : Fin n, i.val < k → k' ≤ j.val → wK w i j = wK w' i j) :
    rectRank (wK w) (iic n k) (iic n k')ᶜ = rectRank (wK w') (iic n k) (iic n k')ᶜ := by
  unfold rectRank
  congr 1
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [iic, mem_filter, mem_univ, true_and, mem_compl, not_lt] at hi hj
  exact h _ _ hi hj

/-- **Strict entries read the difference of the labels**: windows with equal entries above the
diagonal have the same `[i ∈ S] - [i ∈ P]` at every position, so only a simultaneous change of
the two labels is left. -/
theorem labels_of_strict (w : Window hA hN s n) (w' : Window hA' hN' s' n)
    (h : ∀ i j : Fin n, i < j → wK w i j = wK w' i j) (i : Fin n) :
    ((if i ∈ Slab.wS w then 1 else 0 : ℤ) - if i ∈ Slab.wP w then 1 else 0)
      = (if i ∈ Slab.wS w' then 1 else 0 : ℤ) - if i ∈ Slab.wP w' then 1 else 0 := by
  have charge : ∀ k, (Slab.wS w ∩ iic n k).card + (Slab.wP w' ∩ iic n k).card
      = (Slab.wS w' ∩ iic n k).card + (Slab.wP w ∩ iic n k).card := by
    intro k
    have a := flag_count w (iic n k) (iic n k) (iic_closed k) (iic_closed k) subset_rfl
    have b := flag_count w' (iic n k) (iic n k) (iic_closed k) (iic_closed k) subset_rfl
    have r := rank_eq w w' k k fun i j h1 h2 => h i j (Fin.lt_def.2 (by omega))
    omega
  have c0 := charge i.val
  have c1 := charge (i.val + 1)
  rw [card_iic_succ, card_iic_succ, card_iic_succ, card_iic_succ] at c1
  split_ifs at c1 ⊢ <;> omega

/-- **The visible entries read both labels** (`eq:flag-count`, `lem:visible`): windows with equal
entries on and above the diagonal have the same two masks. -/
theorem masks_of_visible (w : Window hA hN s n) (w' : Window hA' hN' s' n)
    (h : ∀ i j : Fin n, i ≤ j →
      wK w i j = wK w' i j) : Slab.wS w = Slab.wS w' ∧ Slab.wP w = Slab.wP w' := by
  have S : ∀ k, (Slab.wS w ∩ iic n k).card + (Slab.wP w' ∩ iic n k).card
      = (Slab.wS w' ∩ iic n k).card + (Slab.wP w ∩ iic n k).card := by
    intro k
    have a := flag_count w (iic n k) (iic n k) (iic_closed k) (iic_closed k) subset_rfl
    have b := flag_count w' (iic n k) (iic n k) (iic_closed k) (iic_closed k) subset_rfl
    have r := rank_eq w w' k k fun i j h1 h2 => h i j (Fin.le_def.2 (by omega))
    omega
  have T : ∀ k, (Slab.wS w ∩ iic n (k + 1)).card + (Slab.wP w' ∩ iic n k).card
      = (Slab.wS w' ∩ iic n (k + 1)).card + (Slab.wP w ∩ iic n k).card := by
    intro k
    have sub : iic n k ⊆ iic n (k + 1) := fun x hx => by
      simp only [iic, mem_filter, mem_univ, true_and] at hx ⊢
      omega
    have a := flag_count w (iic n (k + 1)) (iic n k) (iic_closed _) (iic_closed k) sub
    have b := flag_count w' (iic n (k + 1)) (iic n k) (iic_closed _) (iic_closed k) sub
    have r := rank_eq w w' (k + 1) k fun i j h1 h2 => h i j (Fin.le_def.2 (by omega))
    omega
  have both : ∀ i : Fin n, (i ∈ Slab.wS w ↔ i ∈ Slab.wS w') ∧ (i ∈ Slab.wP w ↔ i ∈ Slab.wP w') := by
    intro i
    have c0 := S i.val
    have c1 := S (i.val + 1)
    have t := T i.val
    rw [card_iic_succ, card_iic_succ, card_iic_succ, card_iic_succ] at c1
    rw [card_iic_succ, card_iic_succ] at t
    constructor
    · by_cases a : i ∈ Slab.wS w <;> by_cases b : i ∈ Slab.wS w' <;>
      simp only [a, b, ite_true, ite_false]
        at c1 t ⊢ <;> omega
    · by_cases a : i ∈ Slab.wP w <;> by_cases b : i ∈ Slab.wP w' <;>
      simp only [a, b, ite_true, ite_false]
        at c1 t ⊢ <;> split_ifs at c1 t <;> omega
  exact ⟨Finset.ext fun i => (both i).1, Finset.ext fun i => (both i).2⟩

/-- The converse: windows of one word with the same masks have the same kernel.  Hence, for the
cells of a word, the hypothesis of `stationary_of_cells` is equivalent to stationary masks. -/
theorem wK_of_masks (w : Window hA hN s n) (w' : Window hA hN s' n) (hS' : Slab.wS w = Slab.wS w')
    (hP' : Slab.wP w = Slab.wP w') : wK w = wK w' := by
  have L1 := isPaddedInverse_window w
  have L2 := isPaddedInverse_window w'
  rw [← hS', ← hP'] at L2
  have e : wL w = wL w' := by
    ext x y
    by_cases h : x ∈ Slab.wS w ∧ y ∈ Slab.wP w
    swap
    · rw [show wL w x y = 0 from by_contra fun c => h (L1.support x y c),
        show wL w' x y = 0 from by_contra fun c => h (L2.support x y c)]
    have left : (wL w * lower n hS * wL w') x y = wL w' x y := by
      rw [mul_apply, Finset.sum_eq_single x]
      · rw [L1.left x h.1 x h.1, ite_eq_left rfl, one_mul]
      · intro z _ hz
        by_cases hzS : z ∈ Slab.wS w
        · rw [L1.left x h.1 z hzS, ite_eq_right hz.symm, zero_mul]
        · rw [show wL w' z y = 0 from by_contra fun c => hzS (L2.support z y c).1, mul_zero]
      · simp
    have right : (wL w * lower n hS * wL w') x y = wL w x y := by
      rw [Matrix.mul_assoc, mul_apply, Finset.sum_eq_single y]
      · rw [L2.right y h.2 y h.2, ite_eq_left rfl, mul_one]
      · intro z _ hz
        by_cases hzP : z ∈ Slab.wP w
        · rw [L2.right z hzP y h.2, ite_eq_right hz, mul_zero]
        · rw [show wL w x z = 0 from by_contra fun c => hzP (L1.support x z c).2, zero_mul]
      · simp
    rw [← right, left]
  rw [wK_eq, wK_eq, e]

/-- **Stationary private labels from the visible entries of the cells** (`subsec:full-read`): if
each cell `(kg, kg+g)` of `A` is a window and the individual entries on and above the diagonal are
those of the first cell, both labels at `kg + a` are independent of `k`. -/
theorem stationary_of_cells (hA : IsConnectedSkew A) (hN : span A = N) {g M : ℕ}
    (hM : N = M * g) (win : ∀ k < M, Window hA hN (k * g) (g - 1))
    (cells : ∀ k < M, ∀ a b : ℕ, 0 < a → a ≤ b → b < g →
      SkewExistenceAyb.ent (cM hA hN) (k * g + a) (N - (k * g + b))
        = SkewExistenceAyb.ent (cM hA hN) a (N - b)) :
    StationaryPrivate A g := by
  intro ℓ a k ha hag hk
  have g0 : 0 < g := by omega
  have kM : k < M := by
    refine lt_of_mul_lt_mul_right (lt_of_lt_of_le (show k * g < k * g + a by omega) ?_)
      (Nat.zero_le g)
    rwa [hN, hM] at hk
  have M0 : 0 < M := by omega
  have lt : ∀ k < M, k * g + a < N := fun k h => by
    have : (k + 1) * g ≤ M * g := Nat.mul_le_mul_right g h
    rw [Nat.succ_mul] at this
    omega
  set w := win k kM
  set w₀ := win 0 M0
  have eq := masks_of_visible w w₀ fun i j hij => by
    change SkewExistenceAyb.ent (cM hA hN) (k * g + 1 + i.val) (N - (k * g + 1 + j.val))
      = SkewExistenceAyb.ent (cM hA hN) (0 * g + 1 + i.val) (N - (0 * g + 1 + j.val))
    have hi := i.isLt
    have hj := j.isLt
    have c := cells k kM (1 + i.val) (1 + j.val) (by omega)
      (by have := Fin.le_def.1 hij; omega) (by omega)
    rw [zero_mul, zero_add, add_assoc, add_assoc]
    exact c
  set i : Fin (g - 1) := ⟨a - 1, by omega⟩ with hi
  have p : (pos w i).val = k * g + a := by rw [pos_val]; change k * g + 1 + (a - 1) = _; omega
  have p0 : (pos w₀ i).val = a := by
    rw [pos_val]; change 0 * g + 1 + (a - 1) = _; rw [zero_mul]; omega
  have ak := lt k kM
  have a0 : a < N := by
    have := lt 0 M0
    rwa [zero_mul, zero_add] at this
  have cw := closedWord_wordX_wordY hA
  have bin := cw.binary (k * g + a) (by omega) (by omega)
  have bin0 := cw.binary a ha (by omega)
  have mS : (wordY A (k * g + a) = 1 ↔ wordY A a = 1) := by
    have h1 : (i ∈ Slab.wS w) ↔ (i ∈ Slab.wS w₀) := by rw [eq.1]
    have m : ∀ (s : ℕ) (v : Window hA hN s (g - 1)) (q : ℕ), (pos v i).val = q → q < N →
        (i ∈ Slab.wS v ↔ wordY A q = 1) := by
      intro s v q hq hqN
      unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, hq]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    rwa [m _ w _ p (by omega), m _ w₀ _ p0 a0] at h1
  have mP : (wordX A (k * g + a) = 1 ↔ wordX A a = 1) := by
    have h1 : (i ∈ Slab.wP w) ↔ (i ∈ Slab.wP w₀) := by rw [eq.2]
    have m : ∀ (s : ℕ) (v : Window hA hN s (g - 1)) (q : ℕ), (pos v i).val = q → q < N →
        (i ∈ Slab.wP v ↔ wordX A q = 1) := by
      intro s v q hq hqN
      unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, hq]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
    rwa [m _ w _ p (by omega), m _ w₀ _ p0 a0] at h1
  cases ℓ
  · change wordX A (k * g + a) = wordX A a
    rcases bin.1 with h | h <;> rcases bin0.1 with h' | h' <;> simp [h, h'] at mP ⊢
  · change wordY A (k * g + a) = wordY A a
    rcases bin.2 with h | h <;> rcases bin0.2 with h' | h' <;> simp [h, h'] at mS ⊢

/-- **A proper chart from the visible entries of the cells**: the last step of
`FullReadingStatement`, from cell squares to the chart. -/
theorem chart_of_cells (hA : IsConnectedSkew A) (hN : span A = N) {g M : ℕ} (hg : 2 ≤ g)
    (hM2 : 2 ≤ M) (hM : N = M * g) (win : ∀ k < M, Window hA hN (k * g) (g - 1))
    (cells : ∀ k < M, ∀ a b : ℕ, 0 < a → a ≤ b → b < g →
      SkewExistenceAyb.ent (cM hA hN) (k * g + a) (N - (k * g + b))
        = SkewExistenceAyb.ent (cM hA hN) a (N - b)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A ∧ χ.period = g :=
  FullDiagonal.exists_chart_of_stationary hA hg hM2 (hN.trans hM)
    (stationary_of_cells hA hN hM win cells)

/-- **The change at delay zero** (`subsec:empty-colors`, `n = 0`): `c₀` is the nonzero change at
the phase `a`, `Δ t` that of the diagonal entry at `a + t`, `idem` compensated idempotence and
`row` the ordered row.  Then `a` is a period of `B`. -/
theorem zero_delay {d : ℕ} [NeZero d] {K : Type*} [Field K] [CharZero K] (B : ZMod d → K)
    (odd : ∀ i, B (-i) = -B i) (least : ∀ p, (∀ i, B (p + i) = B i) → p = 0) {a : ZMod d}
    {c₀ : K} (hc : c₀ ≠ 0) {Δ : ZMod d → K} (idem0 : 2 * B a * c₀ = 0)
    (row : ∀ t, a + t ≠ 0 → (B (a + t) - B t) * c₀ + (B a + B t) * Δ t = 0)
    (idem : ∀ t, 2 * B (a + t) * Δ t = 0) : a = 0 := by
  classical
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have Ba : B a = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 idem0).resolve_right hc)).resolve_left h2
  have B0 : B 0 = 0 := by
    have := odd 0
    rw [neg_zero] at this
    exact (mul_eq_zero.1 (show (2 : K) * B 0 = 0 by linear_combination this)).resolve_left h2
  have zero : ∀ t, B t = 0 → B (a + t) = 0 := by
    intro t ht
    rcases eq_or_ne (a + t) 0 with h | h
    · rw [h, B0]
    have := row t h
    rw [ht, Ba, add_zero, zero_mul, add_zero, sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hc
  set Z : Finset (ZMod d) := univ.filter fun t => B t = 0 with hZ
  have img : Z.image (a + ·) = Z := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      simp only [hZ, mem_filter, mem_univ, true_and] at ht ⊢
      exact zero t ht
    · rw [card_image_of_injective _ (add_right_injective a)]
  refine least a fun t => ?_
  by_cases ht : B t = 0
  · rw [zero t ht, ht]
  have ne : B (a + t) ≠ 0 := fun c => by
    have : a + t ∈ Z.image (a + ·) := by
      rw [img, hZ, mem_filter]
      exact ⟨mem_univ _, c⟩
    obtain ⟨u, hu, e⟩ := mem_image.1 this
    rw [add_right_injective a e, hZ, mem_filter] at hu
    exact ht hu.2
  have h0 : a + t ≠ 0 := fun c => ne (by rw [c, B0])
  have D0 : Δ t = 0 :=
    (mul_eq_zero.1 (idem t)).resolve_left (mul_ne_zero h2 ne)
  have := row t h0
  rw [D0, mul_zero, add_zero] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hc)

end SkewExistenceAyb.Placements
