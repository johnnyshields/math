/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.NaturalCaps
import SkewExistenceAyb.CellComp.Private
import SkewExistenceAyb.LagMarker.Continuation
import SkewExistenceAyb.Layers.WholeLayerAnchor
import SkewExistenceAyb.Slab.WindowCopy

/-!
# The natural window at a single period

The `D = b` case of `lem:physical-window`, from the physical direct lag and the grid of
`eq:lag-prices`. The posts are actual words. A two-period comparison word retains the exact
initial and second-period flags, including the deletion at the intervening head.
-/

namespace SkewExistenceAyb

open Finset SkewGluing SkewRestorationClock.Words CellsSec Caps CellComp LagMarker Layers LastColumn
open PowerSeries (coeff)
open Coefficient (constantCoeff_uS_one)

variable {A F G P : Diagram} {N b c : ℕ}

/-- The true lag and the normalized direct grid on the grades used by `eq:lag-prices`. -/
structure NaturalLag (h : Coequal F G N) (b c : ℕ) (φ : PowerSeries HField) : Prop where
  low : ∀ i < b, uA h.left i = uA h.right i
  lag : uA h.left b ≠ uA h.right b
  contact : substXY φ (ent h.xM) b (N - (b + c)) ≠ 0
  last : ∀ a < N - (b + c), substXY φ (ent h.xM) b a = 0
  grid : ∀ i j, i ≤ N → j ≤ N → i + j < N - c + b →
    (¬ b ∣ i ∨ ¬ b ∣ j) → substXY φ (ent h.xM) i j = 0

variable {φ : PowerSeries HField} {h : Coequal F G N}

/-- The visible direct triangle in `lem:short-return` is its first layer alone. The positive
costs below `b` vanish, so the grid of that layer suffices for the natural-window tests. -/
theorem NaturalLag.of_short_layer
    (low : ∀ i < b, uA h.left i = uA h.right i)
    (lag : uA h.left b ≠ uA h.right b)
    (contact : substXY φ (ent h.xM) b (N - (b + c)) ≠ 0)
    (below : ∀ i j, i + j < N - c → substXY φ (ent h.xM) i j = 0)
    (at_layer : ∀ i j, i + j = N - c → substXY φ (ent h.xM) i j ≠ 0 → b ∣ i ∧ b ∣ j)
    (cost : ∀ i j, i ≤ N → j ≤ N → N - c < i + j → i + j < N - c + b →
      substXY φ (ent h.xM) i j = 0) :
    NaturalLag h b c φ := by
  refine ⟨low, lag, contact, fun a ha => below b a (by omega), fun i j hi hj deg off => ?_⟩
  rcases lt_trichotomy (i + j) (N - c) with lt | eq | gt
  · exact below i j lt
  · by_contra ne
    exact off.elim (fun hi => hi (at_layer i j eq ne).1) (fun hj => hj (at_layer i j eq ne).2)
  · exact cost i j hi hj gt deg

private theorem NaturalLag.turn (L : NaturalLag h b c φ) (hb : 0 < b) (hr : b < N)
    (contact : ent h.xM b (N - (b + c)) ≠ 0) : NaturalLag h.rot b c φ := by
  obtain ⟨low, lag⟩ := turned_lag h hb hr L.low contact
  refine ⟨low, lag, ?_, ?_, ?_⟩
  · rw [substXY_rot h]; exact neg_ne_zero.mpr L.contact
  · intro a ha; rw [substXY_rot h, L.last a ha, neg_zero]
  · intro i j hi hj deg off; rw [substXY_rot h, L.grid i j hi hj deg off, neg_zero]

private theorem not_dvd_offset (k : ℕ) (hk : b ∣ k) {i : ℕ} (hi : 0 < i) (hib : i < b) :
    ¬ b ∣ k + i := fun d => (Nat.not_le_of_lt hib) (Nat.le_of_dvd hi ((Nat.dvd_add_right hk).1 d))

private theorem lag_tests (L : NaturalLag h b c φ) (hc : c < b)
    (room : 2 * b + c < N) (gridEnd : b ∣ N - (b + c)) :
    (∀ i j, b < i → i ≤ b + (b - 1) → i ≤ j → j ≤ N → substXY φ (ent h.xM) i (N - j) = 0) ∧
    (∀ y, b + c < y → y ≤ b + (b - 1) → y + (b + c) ≤ N →
      substXY φ (ent h.xM) (y + b) (N - (y + (b + c))) = 0) ∧
    ∀ j, 0 < j → j < b → substXY φ (ent h.xM) b (N - (b + c) + j) = 0 := by
  refine ⟨fun i j hi hi' ij jN => L.grid i (N - j) (by omega) (by omega) (by omega) (Or.inl ?_),
    fun y hy hy' hyN => L.grid _ _ (by omega) (by omega) (by omega) (Or.inl ?_),
    fun j hj hjb => ?_⟩
  · rw [show i = b + (i - b) by omega]; exact not_dvd_offset b dvd_rfl (by omega) (by omega)
  · rw [show y + b = (b + b) + (y - b) by omega]
    exact not_dvd_offset _ (dvd_add dvd_rfl dvd_rfl) (by omega) (by omega)
  · exact L.grid _ _ (by omega) (by omega) (by omega) (Or.inr (not_dvd_offset _ gridEnd hj hjb))

/-- The actual cap-input data and the restriction of the stopped copies to their open slabs,
on one orientation of the direct pair. -/
structure NaturalHeadCopies (F G : Diagram) (N b c : ℕ) : Prop where
  ends : EndData F G N b c
  transverse : ∀ j, 0 < j → j < b → ent ends.pair.xM b (N - (b + c) + j) = 0
  response : ∀ i, 0 < i → i ≤ c → ent ends.pair.xM (b + i) (N - (b + c)) = 0
  post : ∀ k, c < k → k < b →
    (wordX F (b + k) = wordX F k ∧ wordY F (b + k) = wordY F k) ∧
    (wordX G (b + k) = wordX G k ∧ wordY G (b + k) = wordY G k)

/-- Produce the actual heads and posts of `lem:cap-input` from the two grid tests of
`subsec:natural-references`, on one orientation. The nonzero raw contact permits turning. -/
theorem natural_head_copies (L : NaturalLag h b c φ) (hb : 0 < b)
    (hc : c < b) (room : 2 * b + c < N) (gridEnd : b ∣ N - (b + c))
    (hφ₀ : PowerSeries.constantCoeff φ = 0) (hφ₁ : coeff 1 φ = 1) :
    ent h.xM b (N - (b + c)) ≠ 0 ∧ NaturalHeadCopies F G N b c := by
  obtain ⟨vis, far, trans⟩ := lag_tests L hc room gridEnd
  have mx : max c (b - 1) = b - 1 := max_eq_right (by omega)
  have v : ∀ i j, b < i → i ≤ b + max c (b - 1) → i ≤ j → j ≤ N →
      substXY φ (ent h.xM) i (N - j) = 0 := by simpa only [mx] using vis
  have e : ∀ j, 0 < j → j ≤ b - 1 → substXY φ (ent h.xM) (b + j) (N - (b + c)) = 0 :=
    fun j j0 jb =>
      L.grid _ _ (by omega) (by omega) (by omega) (Or.inl (not_dvd_offset b dvd_rfl j0 (by omega)))
  have t : ∀ j, 0 < j → j ≤ b - 1 → substXY φ (ent h.xM) b (N - (b + c) + j) = 0 :=
    fun j j0 jb => trans j j0 (by omega)
  obtain ⟨E, -, -, -, contact, -⟩ := head_of_subst h hb (m := b + c) (by omega) (by omega)
    L.low L.lag hφ₀ hφ₁ (fun i j a d e f => vis i j a (by omega) e f) L.contact L.last
  obtain ⟨stop, W, hW, stopB, stopF, -, spanW, union, ag, -, lead, -, factor⟩ :=
    lag_polynomial_union h hb hc (δ := b - 1) (by omega) L.low L.lag
      hφ₀ hφ₁ v L.contact L.last (by simpa only [mx] using far)
  obtain ⟨-, rows⟩ := lag_marker_tests_subst h hb hc (s := b - 1) (by omega)
    L.low L.lag hφ₀ hφ₁ v L.contact L.last far e t
  refine ⟨contact, ⟨by simpa using E, fun j j0 jb => (rows j j0 (by omega)).1,
    fun i i0 ic => (rows i i0 (by omega)).2.1 _ (by omega), ?_⟩⟩
  have Δ : coeff b (uS h.right * (uS h.left)⁻¹) ≠ 0 := by
    rw [lead]
    exact sub_ne_zero.mpr L.lag.symm
  have zero : ∀ j, 0 < j → j < b → coeff j (uS hW * (uS h.left)⁻¹) = 0 := by
    intro j j0 jb
    have row := (h.row_eq_zero_iff (i := b + j) (by omega) (by omega)).1
      (rows j j0 (by omega)).2.1
    have dz := Coefficient.zlog_sub h hb L.low (b + j) (by omega)
    rw [row, sub_self, eq_comm] at dz
    have r := (mul_eq_zero.mp dz).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    rw [(factor j (by omega)).1] at r
    exact (mul_eq_zero.mp r).resolve_left Δ
  have dvd : (PowerSeries.X : PowerSeries HField) ^ b ∣ uS hW - uS h.left := by
    have id : uS hW - uS h.left = (uS hW * (uS h.left)⁻¹ - 1) * uS h.left := by
      rw [sub_mul, one_mul, mul_assoc,
        PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.left), mul_one]
    rw [id]
    refine Dvd.dvd.mul_right (PowerSeries.X_pow_dvd_iff.mpr fun j jb => ?_) _
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one, mul_one, map_one, sub_self]
    · rw [map_sub, zero j j0 jb, PowerSeries.coeff_one, ite_eq_right j0.ne', sub_zero]
  intro k kc kb
  rw [mx] at stopB
  have sF := h.span_left
  have stopN : stop < N := sF ▸ stopF.1
  have word : ∀ B (hB : IsConnectedSkew B), span B = N →
      (∀ j < b, uA hW j = uA hB j) → wordX W k = wordX B k ∧ wordY W k = wordY B k := by
    intro B hB sB same
    have eq := labels_eq_iff.mp (labels_of_uA_eq hW hB (c := b - 1) (by omega) (by omega)
      (fun j jb => same j (by omega))) k (by omega)
    simp only [zero_add, boundaryX, boundaryY, mem_filter, mem_range,
      show k < span W + 1 by omega, show k < span B + 1 by omega, true_and] at eq
    obtain ⟨x, y⟩ := (closedWord_wordX_wordY hW).binary_le (by omega : k ≤ span W)
    obtain ⟨x', y'⟩ := (closedWord_wordX_wordY hB).binary_le (by omega : k ≤ span B)
    omega
  have matchF : ∀ j < b, uA hW j = uA h.left j := fun j jb => by
    have r := PowerSeries.X_pow_dvd_iff.mp dvd j jb
    rwa [map_sub, sub_eq_zero, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at r
  have wF := word F h.left sF matchF
  have wG := word G h.right h.span_right (fun j jb => (matchF j jb).trans (L.low j jb))
  obtain ⟨X, Y⟩ := ag (b + k) (by omega) (by omega)
  obtain ⟨U, V⟩ := union k (by omega)
  rw [X, min_self] at U
  rw [Y, max_self] at V
  exact ⟨⟨U.symm.trans wF.1, V.symm.trans wF.2⟩,
    ⟨X.trans (U.symm.trans wG.1), Y.trans (V.symm.trans wG.2)⟩⟩

private theorem height_eq_of_bits {A B : Diagram} {k : ℕ}
    (bits : ∀ i ≤ k, wordX B i = wordX A i ∧ wordY B i = wordY A i) :
    heightB B k = heightB A k := by
  unfold heightB wordHeight
  exact sum_congr rfl fun i hi => by
    have h := bits i (by simpa using hi)
    rw [h.1, h.2]

private theorem after_height {A : Diagram} {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (before : heightB A (p - 1) = heightB A (q - 1))
    (bits : ∀ i ≤ k, wordX A (p + i) = wordX A (q + i) ∧ wordY A (p + i) = wordY A (q + i)) :
    heightB A (p + k) = heightB A (q + k) := by
  unfold heightB wordHeight at *
  simp only [show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega] at before
  rw [show p + k + 1 = p + (k + 1) by omega, show q + k + 1 = q + (k + 1) by omega,
    sum_range_add _ p (k + 1), sum_range_add _ q (k + 1), before]
  congr 1
  exact sum_congr rfl fun i hi => by
    have t := bits i (by simpa using hi)
    rw [t.1, t.2]

/-- Close the actual two-period prefix with the final fragment of the cap. -/
private theorem close_prefix (hA : IsConnectedSkew A) (hP : IsConnectedSkew P)
    (hb : 0 < b) (sP : span P = b + c) (cutA : IsCut A (2 * b - 1))
    (cutP : IsCut P (b - 1)) :
    ∃ Q : Diagram, IsConnectedSkew Q ∧ span Q = 2 * b + c ∧
      (∀ k < 2 * b, wordX Q k = wordX A k ∧ wordY Q k = wordY A k) ∧
      (∀ k ≤ c, wordX Q (2 * b + k) = wordX P (b + k) ∧
        wordY Q (2 * b + k) = wordY P (b + k)) := by
  let X k := if k < 2 * b then wordX A k else wordX P (k - b)
  let Y k := if k < 2 * b then wordY A k else wordY P (k - b)
  have lo : ∀ k < 2 * b, X k = wordX A k ∧ Y k = wordY A k :=
    fun k hk => by simp [X, Y, hk]
  have hi : ∀ k, 2 * b ≤ k → X k = wordX P (k - b) ∧ Y k = wordY P (k - b) :=
    fun k hk => by simp [X, Y, Nat.not_lt.mpr hk]
  have below : ∀ k < 2 * b, wordHeight X Y k = heightB A k := by
    intro k hk
    unfold wordHeight heightB
    exact sum_congr rfl fun i hi => by
      have x := lo i (by rw [mem_range] at hi; omega)
      rw [x.1, x.2]
  have above : ∀ k, wordHeight X Y (2 * b + k) = heightB P (b + k) := by
    intro k
    unfold heightB wordHeight
    rw [show 2 * b + k + 1 = 2 * b + (k + 1) by omega,
      show b + k + 1 = b + (k + 1) by omega, sum_range_add _ (2 * b) (k + 1),
      sum_range_add _ b (k + 1)]
    have pre := below (2 * b - 1) (by omega)
    unfold wordHeight heightB at pre
    rw [show 2 * b - 1 + 1 = 2 * b by omega] at pre
    have p := cutP.2
    unfold heightB wordHeight at p
    rw [show b - 1 + 1 = b by omega] at p
    rw [pre, show wordHeight (wordX A) (wordY A) (2 * b - 1) = 1 from cutA.2, p]
    congr 1
    exact sum_congr rfl fun i _ => by
      have t := hi (2 * b + i) (by omega)
      rw [t.1, t.2, show 2 * b + i - b = b + i by omega]
  have Qword : ClosedWord (2 * b + c) X Y := by
    have a := closedWord_wordX_wordY hA
    have p := closedWord_wordX_wordY hP
    have left := cutA.1
    refine ⟨by omega, ?_, ?_, fun k _ hk => ?_, fun k hk => ?_, ?_⟩
    · rw [(lo 0 (by omega)).1, (lo 0 (by omega)).2]
      exact a.cap_zero
    · rw [(hi _ (by omega)).1, (hi _ (by omega)).2, show 2 * b + c - b = span P by omega]
      exact p.cap_span
    · by_cases h : k < 2 * b
      · rw [(lo k h).1, (lo k h).2]; exact a.binary_le (by omega)
      · rw [(hi k (by omega)).1, (hi k (by omega)).2]; exact p.binary_le (by omega)
    · by_cases h : k < 2 * b
      · rw [below k h]; exact a.height_pos k (by omega)
      · rw [show k = 2 * b + (k - 2 * b) by omega, above]
        exact p.height_pos _ (by omega)
    · rw [above, ← sP]; exact p.height_span
  obtain ⟨Q, hQ, sQ, wQ, -⟩ := exists_connectedSkew_of_closedWord Qword
  refine ⟨Q, hQ, sQ, fun k hk => ?_, fun k hk => ?_⟩
  · rw [(wQ k (by omega)).1, (wQ k (by omega)).2]; exact lo k hk
  · rw [(wQ _ (by omega)).1, (wQ _ (by omega)).2, (hi _ (by omega)).1, (hi _ (by omega)).2,
      show 2 * b + k - b = b + k by omega]
    exact ⟨rfl, rfl⟩

private def flag : Label → Bool
  | .X => false
  | .Y => true

private def flagLabel (q : ℕ × Bool) : Label × ℕ :=
  (if q.2 then .Y else .X, q.1)

private theorem flagLabel_flag (ℓ : Label) (r : ℕ) : flagLabel (r, flag ℓ) = (ℓ, r) := by
  cases ℓ <;> rfl

private theorem flag_mem {A : Diagram} (hA : IsConnectedSkew A) (ℓ : Label) {p k : ℕ}
    (hk : k ≤ c) (h : p + k ≤ span A) :
    (k, flag ℓ) ∈ labels A p c ↔ support (wordX A) (wordY A) ℓ (p + k) = 1 := by
  have fit : p + k < span A + 1 := by omega
  have bits := (closedWord_wordX_wordY hA).binary_le h
  cases ℓ
  · change (k, false) ∈ labels A p c ↔ 1 - wordX A (p + k) = 1
    simp only [mem_labels_false, boundaryX, mem_filter, mem_range, fit, hk, true_and]
    omega
  · simp [flag, mem_labels_true, boundaryY, fit, hk, support]

private theorem same_letter_of_flags {A : Diagram} (hA : IsConnectedSkew A) (ℓ : Label)
    {i j : ℕ} (hi : i ≤ span A) (hj : j ≤ span A)
    (same : (support (wordX A) (wordY A) ℓ i = 1) ↔ support (wordX A) (wordY A) ℓ j = 1) :
    word (wordX A) (wordY A) ℓ i = word (wordX A) (wordY A) ℓ j := by
  have a := support_binary hA ℓ hi
  have b := support_binary hA ℓ hj
  have e : support (wordX A) (wordY A) ℓ i = support (wordX A) (wordY A) ℓ j := by omega
  cases ℓ
  · simp only [word, support] at e ⊢; omega
  · exact e

private theorem marked_of_two_slabs {Q : Diagram} (hQ : IsConnectedSkew Q) (_hb : 0 < b)
    (hc : c < b) (sQ : span Q = 2 * b + c)
    (slab : ∀ k, c < k → k < b → wordX Q (b + k) = wordX Q k ∧ wordY Q (b + k) = wordY Q k)
    (mid : labels Q b c ⊆ labels Q 0 c) (last : labels Q (2 * b) c ⊆ labels Q b c)
    (size : (labels Q 0 c \ labels Q (2 * b) c).card ≤ 2) :
    (diagramVariesSet Q b).card ≤ 2 := by
  refine (card_le_card (t := (labels Q 0 c \ labels Q (2 * b) c).image flagLabel) ?_).trans
    (card_image_le.trans size)
  rintro ⟨ℓ, r⟩ m
  obtain ⟨rb, i, hi, j, hj, ir, jr, ne⟩ := mem_variesSet.mp m
  dsimp at rb ir jr ne
  rw [mem_range] at hi hj
  by_contra out
  have constant : ∀ k ≤ span Q, k % b = r →
      word (wordX Q) (wordY Q) ℓ k = word (wordX Q) (wordY Q) ℓ r := by
    intro k hk kr
    have div := Nat.div_add_mod k b
    rw [kr] at div
    have lt : k / b < 3 := Nat.div_lt_of_lt_mul (by omega)
    generalize k / b = q at lt div
    have head : r ≤ c → (word (wordX Q) (wordY Q) ℓ (b + r) = word (wordX Q) (wordY Q) ℓ r) ∧
        (word (wordX Q) (wordY Q) ℓ (2 * b + r) = word (wordX Q) (wordY Q) ℓ r) := by
      intro rc
      have keep : (r, flag ℓ) ∈ labels Q 0 c → (r, flag ℓ) ∈ labels Q (2 * b) c := by
        intro h₁
        by_contra h₂
        exact out (mem_image.mpr ⟨_, mem_sdiff.mpr ⟨h₁, h₂⟩, flagLabel_flag ℓ r⟩)
      have a := flag_mem hQ ℓ (p := 0) rc (by omega)
      simp only [zero_add] at a
      refine ⟨same_letter_of_flags hQ ℓ (by omega) (by omega) ?_,
        same_letter_of_flags hQ ℓ (by omega) (by omega) ?_⟩
      · rw [← a, ← flag_mem hQ ℓ rc (by omega : b + r ≤ span Q)]
        exact ⟨fun h => mid h, fun h => last (keep h)⟩
      · rw [← a, ← flag_mem hQ ℓ rc (by omega : 2 * b + r ≤ span Q)]
        exact ⟨fun h => mid (last h), keep⟩
    obtain h | h | h : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    · rw [h, mul_zero, zero_add] at div; rw [div]
    · rw [h, mul_one] at div
      rw [← div]
      by_cases rc : r ≤ c
      · exact (head rc).1
      · cases ℓ
        · exact (slab r (by omega) rb).1
        · exact (slab r (by omega) rb).2
    · rw [h, Nat.mul_comm b 2] at div
      rw [← div]
      exact (head (by omega)).2
  exact ne ((constant i (by omega) ir).trans (constant j (by omega) jr).symm)

/-- The real cuts and the two individual copies of the first open slab. -/
structure NaturalSlabs (A : Diagram) (N b c : ℕ) : Prop where
  cut_initial : IsCut A c
  cut_before : IsCut A (b - 1)
  cut_after : IsCut A (b + c)
  cut_next : IsCut A (2 * b - 1)
  post : ∀ k, c < k → k < b → wordX A (b + k) = wordX A k ∧ wordY A (b + k) = wordY A k
  final : ∀ k, c < k → k < b →
    wordX A k = wordX A (N - (b + c) + k) ∧ wordY A k = wordY A (N - (b + c) + k)

/-- The two actual slabs have equal **whole** kernel squares, including lower entries. The two
cut windows have identical supports, and each uses the same ambient two units. -/
theorem NaturalSlabs.slab_square (S : NaturalSlabs A N b c) (hA : IsConnectedSkew A)
    (hN : span A = N) {i j : ℕ} (ci : c < i) (ib : i < b) (cj : c < j) (jb : j < b) :
    kernelEntry hA hN (b + i) (b + j) = kernelEntry hA hN i j := by
  have right₀ : IsCut A (c + (b - c - 1)) := by
    simpa only [show c + (b - c - 1) = b - 1 by omega] using S.cut_before
  have right₁ : IsCut A (b + c + (b - c - 1)) := by
    simpa only [show b + c + (b - c - 1) = 2 * b - 1 by omega] using S.cut_next
  have e := Slab.ent_eq_of_cut_words (hF := hA) (hN := hN)
    (n := b - c - 1) (Or.inr S.cut_after) (Or.inr S.cut_initial) right₁ right₀
    (fun k k0 kn => by
      simpa only [Nat.add_assoc] using S.post (c + k) (by omega) (by omega))
    (i := i - (c + 1)) (j := j - (c + 1)) (by omega) (by omega)
  simpa only [kernelEntry, show b + c + 1 + (i - (c + 1)) = b + i by omega,
    show b + c + 1 + (j - (c + 1)) = b + j by omega,
    show c + 1 + (i - (c + 1)) = i by omega, show c + 1 + (j - (c + 1)) = j by omega] using e

private theorem heading_slabs (hN : span A = N) (hb : 0 < b) (hc : c < b)
    (room : 2 * b + c < N) (init : heightB A c = 1) (before : heightB A (b - 1) = 1)
    (after : heightB A (b + c) = 1)
    (post : ∀ k, c < k → k < b → wordX A (b + k) = wordX A k ∧ wordY A (b + k) = wordY A k)
    (final : ∀ k, c < k → k < b →
      wordX A k = wordX A (N - (b + c) + k) ∧ wordY A k = wordY A (N - (b + c) + k)) :
    NaturalSlabs A N b c := by
  refine ⟨⟨by omega, init⟩, ⟨by omega, before⟩, ⟨by omega, after⟩, ⟨by omega, ?_⟩,
    post, final⟩
  by_cases empty : c + 1 = b
  · rwa [show 2 * b - 1 = b + c by omega]
  have e := after_height (A := A) (p := b + c + 1) (q := c + 1) (k := b - c - 2)
    (by omega) (by omega) (by simp [after, init]) (fun i hi => by
      have d := post (c + 1 + i) (by omega) (by omega)
      rwa [← Nat.add_assoc] at d)
  rwa [show b + c + 1 + (b - c - 2) = 2 * b - 1 by omega,
    show c + 1 + (b - c - 2) = b - 1 by omega, before] at e

private theorem masks_eq_of_bits {A B : Diagram} {p q : ℕ}
    (hp : p + c ≤ span A) (hq : q + c ≤ span B)
    (bits : ∀ k ≤ c, wordX A (p + k) = wordX B (q + k) ∧ wordY A (p + k) = wordY B (q + k)) :
    labels A p c = labels B q c := by
  rw [labels_eq_iff]
  intro k hk
  simp only [boundaryY, boundaryX, mem_filter, mem_range,
    show p + k < span A + 1 by omega, show q + k < span B + 1 by omega, true_and,
    (bits k hk).1, (bits k hk).2, iff_self, and_self]

private theorem heading_private (hA : IsConnectedSkew A) (hN : span A = N) (hb : 2 ≤ b)
    (hc : c < b) (hr : 2 * b ≤ N) (S : NaturalSlabs A N b c)
    (hP : IsConnectedSkew P) (sP : span P = b + c)
    (prefix_bits : ∀ k < b, wordX P k = wordX A k ∧ wordY P k = wordY A k)
    (mid : labels A b c ⊆ labels A 0 c) (last : labels P b c ⊆ labels A b c)
    (size : (labels A 0 c \ labels P b c).card ≤ 2) :
    PrivateUpperRows hA hN b c 2 ∧ StationaryTransition A b c 0 := by
  have cutP : IsCut P (b - 1) := ⟨by omega,
    (height_eq_of_bits (fun i hi => prefix_bits i (by omega))).trans S.cut_before.2⟩
  obtain ⟨Q, hQ, sQ, low, high⟩ := close_prefix hA hP (by omega) sP S.cut_next cutP
  have m₀ : labels Q 0 c = labels A 0 c := masks_eq_of_bits (by omega) (by omega) fun k hk => by
    simpa using low k (by omega)
  have m₁ : labels Q b c = labels A b c :=
    masks_eq_of_bits (by omega) (by omega) fun k hk => low _ (by omega)
  have m₂ : labels Q (2 * b) c = labels P b c := masks_eq_of_bits (by omega) (by omega) high
  have mark := marked_of_two_slabs hQ (by omega) hc sQ (fun k kc kb => by
    obtain ⟨u, v⟩ := S.post k kc kb
    exact ⟨(low _ (by omega)).1.trans (u.trans (low _ (by omega)).1.symm),
      (low _ (by omega)).2.trans (v.trans (low _ (by omega)).2.symm)⟩)
    (by rwa [m₀, m₁]) (by rwa [m₁, m₂]) (by rwa [m₀, m₂])
  have cutQ : IsCut Q (2 * b - 1) := ⟨by omega,
    (height_eq_of_bits fun i hi => low i (by omega)).trans S.cut_next.2⟩
  have rows := private_upper_of_agree hQ hb (M := 2) le_rfl hc sQ mark hA hN hr low
    (fun i hi => (Induction.uA_eq_of_cut hA hQ S.cut_next.1 cutQ.1 S.cut_next.2
      (fun j hj => low j (by omega)) i (by omega)).symm)
  exact ⟨rows, stationary_of_agree (t := 2 * b) le_rfl hc low
    (stationary_of_marked hQ hb (M := 2) le_rfl hc sQ mark (i := 0) (by omega))⟩

private theorem forward_window (H : NaturalHeadCopies F G N b c) (hb : 2 ≤ b)
    (hc : c < b) (room : 2 * b + c < N) (h : Coequal F G N) :
    (NaturalSlabs F N b c ∧ PrivateUpperRows h.left h.span_left b c 2 ∧
      StationaryTransition F b c 0) ∧
    (NaturalSlabs G N b c ∧ PrivateUpperRows h.right h.span_right b c 2 ∧
      StationaryTransition G b c 0) := by
  let E := H.ends
  obtain ⟨union, inter, -, -⟩ := heads_union_inter E hc le_rfl H.transverse H.response
  obtain ⟨count, initF⟩ := head_counts E union
  obtain ⟨P, Zs, C, agree, last, -, -, -⟩ := end_pieces E hc le_rfl H.transverse
  have sZ := C.capFs.span_P
  have both := words_eq_of_uA_eq_below (isConnectedSkew_rotate C.right) C.left
    (span_rotate.trans sZ) C.capF.span_P (by omega) agree
  have cap_slab : ∀ (A : Diagram), IsConnectedSkew A → span A = N →
      Cap A P b c → Cap (rotate A) Zs b c → ∀ k, c < k → k < b →
      wordX A k = wordX A (N - (b + c) + k) ∧ wordY A k = wordY A (N - (b + c) + k) := by
    intro A hA sA Pcap Zcap k kc kb
    have u := Pcap.agree k kb
    have v := Zcap.agree (b + c - k) (by omega)
    have e := both k kb
    rw [wordX_rotate C.right (by omega), wordY_rotate C.right (by omega), sZ,
      v.1, v.2, wordX_rotate hA (by omega), wordY_rotate hA (by omega), sA,
      show N - (b + c - k) = N - (b + c) + k by omega] at e
    exact ⟨u.1.symm.trans e.1.symm, u.2.symm.trans e.2.symm⟩
  have initG : heightB G c = 1 := by
    have eq := height_eq_of_bits (A := G) (B := F) (k := c)
      fun k hk => E.heads.agree k (by omega)
    exact eq.symm.trans initF
  have initMasks : labels G 0 c = labels F 0 c := masks_eq_of_bits
    (by rw [h.span_right]; omega) (by rw [h.span_left]; omega) (fun k hk => by
      have d := E.heads.agree k (by omega)
      simpa using And.intro d.1.symm d.2.symm)
  have SF := heading_slabs h.span_left (by omega) hc room initF
    E.heads.cut_beforeF E.heads.cut_afterF (fun k kc kb => (H.post k kc kb).1)
    (cap_slab F h.left h.span_left C.capF C.capFs)
  have SG := heading_slabs h.span_right (by omega) hc room initG
    E.heads.cut_beforeG E.heads.cut_afterG (fun k kc kb => (H.post k kc kb).2)
    (cap_slab G h.right h.span_right C.capG C.capGs)
  have term : labels P b c = labels F b c ∩ labels G b c := last.trans inter.symm
  have size : (labels F 0 c \ labels P b c).card ≤ 2 := by
    have sub : labels F b c ∩ labels G b c ⊆ labels F 0 c :=
      union ▸ inter_subset_left.trans subset_union_left
    have e := card_sdiff_add_card_eq_card sub
    rw [term]
    omega
  refine ⟨⟨SF, heading_private h.left h.span_left hb hc (by omega) SF C.left C.capF.span_P
    C.capF.agree (union ▸ subset_union_left) (term ▸ inter_subset_left) size⟩,
    ⟨SG, heading_private h.right h.span_right hb hc (by omega) SG C.left C.capG.span_P
    C.capG.agree (by rw [initMasks, ← union]; exact subset_union_right)
    (term ▸ inter_subset_right) (by rwa [initMasks])⟩⟩

/-- `lem:physical-window`, first alternative at `D = b`, starting with the natural heads and
stopped copies. The auxiliary marked word retains the actual flags and inputs of each heading
through the real cut before `2b`. -/
theorem natural_window_of_copies (W : WindowData) (H : NaturalHeadCopies W.F W.G W.N W.b W.ρ)
    (Ht : NaturalHeadCopies (rotate W.F) (rotate W.G) W.N W.b W.ρ)
    (room : 2 * W.b + W.ρ < W.N) :
    W.Conclusion ∧ ∀ A, W.IsHeading A → NaturalSlabs A W.N W.b W.ρ := by
  have hb := W.two_le
  have hc : W.ρ < W.b := W.rem.symm ▸ Nat.mod_lt _ (by omega)
  obtain ⟨⟨SF, RF, TF⟩, ⟨SG, RG, TG⟩⟩ := forward_window H hb hc room W.pair
  obtain ⟨⟨SFr, RFr, TFr⟩, ⟨SGr, RGr, TGr⟩⟩ := forward_window Ht hb hc room W.pair.rot
  constructor
  · intro A side hA hN
    rcases side with e | e | e | e <;> subst A
    exacts [⟨RF, TF⟩, ⟨RG, TG⟩, ⟨RFr, TFr⟩, ⟨RGr, TGr⟩]
  · intro A side
    rcases side with e | e | e | e <;> subst A
    exacts [SF, SG, SFr, SGr]

/-- `lem:physical-window` at the one-period natural lag from the normalized grid of
`subsec:natural-references`, without taking the natural heads or stopped copies as premises. -/
theorem natural_window (W : WindowData) (L : NaturalLag W.pair W.b W.ρ φ)
    (room : 2 * W.b + W.ρ < W.N)
    (hφ₀ : PowerSeries.constantCoeff φ = 0) (hφ₁ : coeff 1 φ = 1) :
    W.Conclusion ∧ ∀ A, W.IsHeading A → NaturalSlabs A W.N W.b W.ρ := by
  have hb := W.two_le
  have hc : W.ρ < W.b := W.rem.symm ▸ Nat.mod_lt _ (by omega)
  have decomp := Nat.div_add_mod W.N W.b
  rw [← W.rem] at decomp
  have gridEnd : W.b ∣ W.N - (W.b + W.ρ) := by
    rw [show W.N - (W.b + W.ρ) = W.b * (W.N / W.b) - W.b by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) dvd_rfl
  obtain ⟨contact, H⟩ := natural_head_copies L (by omega) hc room gridEnd hφ₀ hφ₁
  obtain ⟨-, Ht⟩ := natural_head_copies (L.turn (by omega) (by omega) contact)
    (by omega) hc room gridEnd hφ₀ hφ₁
  exact natural_window_of_copies W H Ht room

/-- The full interface is inhabited by the positive-width marker of span `7`, at `b = 2`.
The open slab is empty on this instance, but the two natural heads are distinct. -/
example : ∃ W : WindowData, W.b = 2 ∧ W.ρ = 1 ∧ W.N = 7 ∧
    NaturalLag W.pair W.b W.ρ PowerSeries.X ∧ W.Conclusion := by
  obtain ⟨F, h, low, lag, far, visible, input, last, vertical, transverse⟩ :=
    LagMarker.Witness.data
  have h0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries HField) = 0 :=
    PowerSeries.constantCoeff_X
  have h1 : coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := PowerSeries.coeff_one_X
  obtain ⟨-, r⟩ := lag_marker_tests_subst h (D := 2) (J₀ := 1) (s := 1)
    two_pos (by omega) (by omega) low lag h0 h1 (by simpa [substXY_X] using visible)
    (by simpa [substXY_X] using input) (by simpa [substXY_X] using last)
    (by simpa [substXY_X] using far) vertical transverse
  have lo : ∀ i j, i < 2 → j ≤ 7 → ent h.xM i j = 0 := fun i j hi hj =>
    Coefficient.rows_below_lag h two_pos low hi (by omega) j hj
  have off : ∀ j ≤ 7, ent h.xM 3 j = 0 := (r 1 one_pos le_rfl).2.1
  have grid : ∀ i j, i + j < 8 → (¬ 2 ∣ i ∨ ¬ 2 ∣ j) → ent h.xM i j = 0 := by
    intro i j deg ng
    by_cases hi : i < 2
    · exact lo i j hi (by omega)
    by_cases hj : j < 2
    · rw [h.ent_skew, lo j i hj (by omega), neg_zero]
    by_cases i3 : i = 3
    · subst i; exact off j (by omega)
    by_cases j3 : j = 3
    · subst j; rw [h.ent_skew, off i (by omega), neg_zero]
    have eq : (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) := by
      rcases ng with a | a
      · have a' := Nat.dvd_iff_mod_eq_zero.not.mp a
        omega
      · have a' := Nat.dvd_iff_mod_eq_zero.not.mp a
        omega
    rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (r 1 one_pos le_rfl).1
    · rw [h.ent_skew, (r 1 one_pos le_rfl).1, neg_zero]
  let W : WindowData := ⟨F, rotate F, 7, 2, 1, h, by decide, by decide, rfl⟩
  have L : NaturalLag W.pair W.b W.ρ PowerSeries.X :=
    ⟨low, lag, by simpa [W, substXY_X] using input, by simpa [W, substXY_X] using last,
      fun i j _ _ deg ng => by rw [substXY_X]; exact grid i j deg ng⟩
  exact ⟨W, rfl, rfl, rfl, L, (natural_window W L (by change 5 < 7; omega) h0 h1).1⟩

end SkewExistenceAyb
