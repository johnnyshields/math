/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.GlobalSortedReceiverNonempty
import SkewExistenceAyb.Induction.Orientation

/-!
# Turning the pair: the port over the minimum receiver

`subsec:reverse-sort`, large-exit case. Turning exchanges the two support labels, reverses every
slot list and complements it. The ratio of the turned pair is the inverse of the ratio through
the span, so the grid, the lag (`IsLag.rotate`) and the minimality of the counterexample are unchanged. The turned
padded pair is padded again, with the parities chosen after turning: the turned maximum receiver
`r₂` becomes the minimum receiver and the turned `r₁` the maximum receiver. The port over `r₁`
of the sorted chart therefore becomes a port over the maximum receiver of the new chart, where it
is excluded.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewExistenceAyb.Classification

/-! ## The ratio of the turned pair -/

section Ratio

variable {A B : Diagram}

private theorem constantCoeff_mk_uA (hA : IsConnectedSkew A) : constantCoeff (mk (uA hA)) = 1 := by
  rw [constantCoeff_mk, uA_zero]

private theorem constantCoeff_ratio_one (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) :
    constantCoeff (ratio hA hB) = 1 := by
  rw [ratio, map_mul, constantCoeff_inv, constantCoeff_mk_uA, constantCoeff_mk_uA, inv_one,
    mul_one]

/-- Through the span, the ratio of the turned pair is the inverse of the ratio. -/
theorem turn_ratio_mul (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) :
    (X : HField⟦X⟧) ^ (span A + 1) ∣
      ratio (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) * ratio hA hB - 1 := by
  have paired : (X : HField⟦X⟧) ^ (span A + 1) ∣ wS hB - wS hA := by
    refine X_pow_dvd_iff.2 fun n hn => ?_
    rw [map_sub, coeff_wS, coeff_wS, paired_input hA hB co (by omega), sub_self]
  have unit : constantCoeff (wS hA) ≠ 0 := by
    change constantCoeff (mk (uA hA) * mk (uA (isConnectedSkew_rotate hA))) ≠ 0
    rw [map_mul, constantCoeff_mk_uA, constantCoeff_mk_uA, mul_one]
    exact one_ne_zero
  have e : ratio (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) * ratio hA hB
      = wS hB * (wS hA)⁻¹ := by
    change mk (uA (isConnectedSkew_rotate hB)) * (mk (uA (isConnectedSkew_rotate hA)))⁻¹ *
        (mk (uA hB) * (mk (uA hA))⁻¹)
      = mk (uA hB) * mk (uA (isConnectedSkew_rotate hB)) *
        (mk (uA hA) * mk (uA (isConnectedSkew_rotate hA)))⁻¹
    rw [PowerSeries.mul_inv_rev]
    ring
  have one : ratio (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) * ratio hA hB - 1
      = (wS hB - wS hA) * (wS hA)⁻¹ := by
    rw [e, sub_mul, PowerSeries.mul_inv_cancel _ unit]
  rw [one]
  exact dvd_mul_of_dvd_left paired _

private theorem coeff_mul_eq_zero_of_dvd {f g : HField⟦X⟧} {N j : ℕ}
    (h : (X : HField⟦X⟧) ^ (N + 1) ∣ g * f - 1) (j0 : 0 < j) (jN : j ≤ N) :
    coeff j (g * f) = 0 := by
  have := X_pow_dvd_iff.1 h j (by omega)
  rwa [map_sub, coeff_one, ite_eq_right (by omega), sub_zero] at this

/-- The turned pair lies on every grid the pair lies on. -/
theorem turn_grid (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {p : ℕ}
    (grid : ∀ j ≤ span A, ¬p ∣ j → coeff j (ratio hA hB) = 0) :
    ∀ j ≤ span A, ¬p ∣ j →
      coeff j (ratio (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB)) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro jN pj
    have j0 : 0 < j := Nat.pos_of_ne_zero fun z => pj (z ▸ dvd_zero p)
    have z := coeff_mul_eq_zero_of_dvd (turn_ratio_mul hA hB co) j0 jN
    rw [coeff_mul, sum_eq_single (j, 0)] at z
    · simpa [coeff_zero_eq_constantCoeff_apply, constantCoeff_ratio_one hA hB] using z
    · rintro ⟨a, b⟩ m ne
      rw [HasAntidiagonal.mem_antidiagonal] at m
      have b0 : 0 < b := Nat.pos_of_ne_zero fun z => ne (by simp [z, ← m])
      by_cases pb : p ∣ b
      · rw [ih a (by omega) (by omega) (fun pa => pj (m ▸ dvd_add pa pb)), zero_mul]
      · rw [grid b (by omega) pb, mul_zero]
    · exact fun c => (c (by simp)).elim

/-- The coefficients of the ratio below and at a lag. -/
private theorem lag_coeff (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {k : ℕ}
    (lag : IsLag hA hB k) :
    (∀ j, 0 < j → j < k → coeff j (ratio hA hB) = 0) ∧ coeff k (ratio hA hB) ≠ 0 := by
  have k0 : 0 < k := Nat.pos_of_ne_zero fun z => lag.differ (by rw [z, uA_zero, uA_zero])
  have unit : constantCoeff (mk (uA hA)) ≠ 0 := by
    rw [constantCoeff_mk_uA]
    exact one_ne_zero
  have diff : ratio hA hB - 1 = (mk (uA hB) - mk (uA hA)) * (mk (uA hA))⁻¹ := by
    rw [ratio, sub_mul, PowerSeries.mul_inv_cancel _ unit]
  have low : (X : HField⟦X⟧) ^ k ∣ mk (uA hB) - mk (uA hA) :=
    X_pow_dvd_iff.2 fun n hn => by rw [map_sub, coeff_mk, coeff_mk, lag.agree n hn, sub_self]
  refine ⟨fun j j0 jk => ?_, ?_⟩
  · have d : (X : HField⟦X⟧) ^ k ∣ ratio hA hB - 1 := diff ▸ dvd_mul_of_dvd_left low _
    have := X_pow_dvd_iff.1 d j jk
    rwa [map_sub, coeff_one, ite_eq_right (by omega), sub_zero] at this
  · obtain ⟨d, hd⟩ := low
    have c : constantCoeff d = uA hB k - uA hA k := by
      have := congrArg (coeff k) hd
      rw [map_sub, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_mk] at this
      exact this.symm
    have : coeff k (ratio hA hB - 1) = uA hB k - uA hA k := by
      rw [diff, hd, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, map_mul, c, constantCoeff_inv, constantCoeff_mk_uA,
        inv_one, mul_one]
    rw [map_sub, coeff_one, ite_eq_right (by omega), sub_zero] at this
    rw [this]
    exact sub_ne_zero.2 lag.differ

/-- The exact divisor is unchanged by turning. -/
theorem turn_gridDivisor (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) :
    gridDivisor (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) = gridDivisor hA hB := by
  have co' : cellSchur (rotate A) = cellSchur (rotate B) := by
    rw [cellSchur_rotate, cellSchur_rotate, co]
  have grid {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D) :
      ∀ j ≤ span C, ¬gridDivisor hC hD ∣ j → coeff j (ratio hC hD) = 0 := by
    intro j hj nd
    by_contra nz
    exact nd (gridDivisor_dvd (Nat.pos_of_ne_zero fun z => nd (z ▸ dvd_zero _)) hj nz)
  refine Nat.dvd_antisymm (dvd_gridDivisor fun j hj nz => not_not.1 fun nd => ?_)
    (dvd_gridDivisor fun j hj nz => ?_)
  swap
  · rw [span_rotate] at hj
    exact not_not.1 fun nd => nz (turn_grid hA hB co (grid hA hB) j hj nd)
  have back : ∀ (C D : Diagram) (hC : IsConnectedSkew C) (hD : IsConnectedSkew D), C = A →
      D = B → ratio hC hD = ratio hA hB := by
    rintro C D hC hD rfl rfl
    rfl
  have down := turn_grid (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) co'
    (grid (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB)) j
    (by rwa [span_rotate]) nd
  rw [back _ _ _ _ rotate_rotate rotate_rotate] at down
  exact nz down

theorem not_isTranslate_of_lag (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (s : span B = span A) {k : ℕ} (lag : IsLag hA hB k) : ¬IsTranslate A B := by
  intro tr
  refine lag.differ ?_
  rw [SkewExistenceAyb.uA_congr hB hA s fun j hj => by
    have w := words_of_isTranslate hA tr (k := j) (by omega)
    exact ⟨w.1.symm, w.2.symm⟩]

end Ratio

/-! ## Turned slot coordinates -/

/-- The turned slot of the slot `r` at pitch `p`, with top phase `w`. -/
def turnSlot (p w r : ℕ) : ℕ := if r ≤ w then w - r else p + w - r

section Slots

variable {p n r : ℕ}

private theorem turnSlot_lt (p0 : 0 < p) (rp : r < p) : turnSlot p (n % p) r < p := by
  have := Nat.mod_lt n p0
  unfold turnSlot
  split_ifs <;> omega

private theorem turnSlot_turnSlot (p0 : 0 < p) (rp : r < p) :
    turnSlot p (n % p) (turnSlot p (n % p) r) = r := by
  have := Nat.mod_lt n p0
  unfold turnSlot
  split_ifs <;> omega

private theorem horizon_turnSlot (p0 : 0 < p) (rp : r < p) :
    horizon n p (turnSlot p (n % p) r) = horizon n p r := by
  have := Nat.mod_lt n p0
  have side : turnSlot p (n % p) r ≤ n % p ↔ r ≤ n % p := by
    unfold turnSlot
    split_ifs <;> omega
  simp only [horizon, side]

/-- Turning reverses the ages of a slot on its own horizon. -/
private theorem turn_position (p0 : 0 < p) (rp : r < p) (M0 : 0 < n / p) {t : ℕ}
    (ht : t ≤ horizon n p r) :
    p * t + turnSlot p (n % p) r + (p * (horizon n p r - t) + r) = n := by
  have dec := Nat.div_add_mod n p
  have wp := Nat.mod_lt n p0
  have split : p * t + p * (horizon n p r - t) = p * horizon n p r := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' ht]
  unfold turnSlot
  unfold horizon at split ht ⊢
  split_ifs at split ht ⊢ with c
  · omega
  · have : p * (n / p - 1) + p = p * (n / p) := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega

/-- The turned position of `k` lies on the turned slot of `k % p`. -/
private theorem turn_mod (p0 : 0 < p) (M0 : 0 < n / p) {k : ℕ} (hk : k ≤ n) :
    (n - k) % p = turnSlot p (n % p) (k % p) := by
  have rp := Nat.mod_lt k p0
  have dec := Nat.div_add_mod k p
  have le : k / p ≤ horizon n p (k % p) := (age_le_horizon p0 rp M0).2 (by omega)
  have pos := turn_position p0 rp M0 (t := horizon n p (k % p) - k / p) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self le] at pos
  have e : n - k = p * (horizon n p (k % p) - k / p) + turnSlot p (n % p) (k % p) := by omega
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (turnSlot_lt p0 rp)]

variable {A B : Diagram}

private theorem turn_slot_bit (hA : IsConnectedSkew A) (sA : span A = n) (p0 : 0 < p)
    (rp : r < p) (M0 : 0 < n / p) (l : Label) {t : ℕ} (ht : t ≤ horizon n p r) :
    bit (rotate A) l (p * t + turnSlot p (n % p) r)
      = 1 - bit A l.swap (p * (horizon n p r - t) + r) := by
  have pos := turn_position p0 rp M0 ht
  rw [bit_rotate hA (by omega), sA]
  congr 2
  omega

end Slots

/-! ## Minimality of the turned pair -/

section Minimal

variable {N p : ℕ} {A B : Diagram}

theorem _root_.SkewExistenceAyb.Grids.Counterexample.turn (h : Counterexample N A B p) :
    Counterexample N (rotate A) (rotate B) p := by
  have p0 := Nat.zero_lt_of_lt h.one_lt
  have hA := isConnectedSkew_rotate h.left
  have hB := isConnectedSkew_rotate h.right
  have co : cellSchur (rotate A) = cellSchur (rotate B) := by
    rw [cellSchur_rotate, cellSchur_rotate, h.coequal]
  obtain ⟨j, j0, jN, hj, du, dl⟩ := exists_first_coeff_ratio h.left h.right h.coequal h.nonliteral
  have lag := IsLag.rotate h.left h.right h.coequal ⟨jN, dl, du⟩
  have ne : ¬IsTranslate (rotate A) (rotate B) :=
    not_isTranslate_of_lag hA hB (by rw [span_rotate, span_rotate, h.spans]) lag
  have divisor : gridDivisor hA hB = p :=
    (turn_gridDivisor h.left h.right h.coequal).trans h.divisor
  refine ⟨hA, hB, co, ne, divisor, h.one_lt, by rw [span_rotate]; exact h.blocks, fun t => ?_⟩
  have := commonTemplate_rotate hA hB t
  rw [rotate_rotate, rotate_rotate] at this
  exact h.noTemplate this

private theorem turn_slotData (h : Counterexample N A B p) {x : Label × ℕ} (xp : x.2 < p) :
    let x' := (x.1.swap, turnSlot p (span A % p) x.2)
    (SlotConstant (rotate A) (rotate B) p x' ↔ SlotConstant A B p x) ∧
      (slotData (rotate A) (rotate B) p x').1 = (slotData A B p x).1 ∧
      ∀ i ≤ horizon (span A) p x.2, (slotData (rotate A) (rotate B) p x').2 i =
        (1 - ((slotData A B p x).2 (horizon (span A) p x.2 - i)).1,
          1 - ((slotData A B p x).2 (horizon (span A) p x.2 - i)).2) := by
  intro x'
  have p0 := Nat.zero_lt_of_lt h.one_lt
  have M0 := h.blocks_pos
  have hor : horizon (span (rotate A)) p x'.2 = horizon (span A) p x.2 := by
    rw [span_rotate]
    exact horizon_turnSlot p0 xp
  have bits (t : ℕ) (ht : t ≤ horizon (span A) p x.2) :
      bit (rotate A) x'.1 (p * t + x'.2) = 1 - bit A x.1 (p * (horizon (span A) p x.2 - t) + x.2) ∧
      bit (rotate B) x'.1 (p * t + x'.2)
        = 1 - bit B x.1 (p * (horizon (span A) p x.2 - t) + x.2) := by
    constructor
    · have := turn_slot_bit h.left rfl p0 xp M0 x.1.swap ht
      rwa [Label.swap_swap] at this
    · have := turn_slot_bit h.right h.spans p0 xp M0 x.1.swap ht
      rwa [Label.swap_swap] at this
  refine ⟨⟨fun ⟨c, hc⟩ => ⟨1 - c, fun t ht => ?_⟩, fun ⟨c, hc⟩ => ⟨1 - c, fun t ht => ?_⟩⟩, ?_,
    fun i hi => ?_⟩
  · have le := Nat.sub_le (horizon (span A) p x.2) t
    have a := hc (horizon (span A) p x.2 - t) (hor.symm ▸ le)
    have b := bits (horizon (span A) p x.2 - t) le
    rw [Nat.sub_sub_self ht] at b
    omega
  · rw [hor] at ht
    have a := hc (horizon (span A) p x.2 - t) (Nat.sub_le _ _)
    have b := bits t ht
    omega
  · have wp := Nat.mod_lt (span A) p0
    simp only [slotData, x', span_rotate]
    refine decide_eq_decide.2 (not_congr ?_)
    unfold turnSlot
    split_ifs <;> omega
  · simp only [slotData, hor]
    rw [ite_eq_left hi, ite_eq_left (Nat.sub_le _ _)]
    exact Prod.ext (bits i hi).1 (bits i hi).2

/-- Turning a minimal counterexample gives a minimal counterexample: the turned slot lists are
the reversed complements. -/
theorem _root_.SkewExistenceAyb.Grids.IsMinimal.turn (h : IsMinimal N A B p) : IsMinimal N (rotate A) (rotate B) p := by
  classical
  have p0 := Nat.zero_lt_of_lt h.one_lt
  set τ : Label × ℕ → Label × ℕ := fun x => (x.1.swap, turnSlot p (span A % p) x.2) with hτ
  have swap2 (l : Label) : l.swap.swap = l := by cases l <;> rfl
  have inv (x : Label × ℕ) (xp : x.2 < p) : τ (τ x) = x :=
    Prod.ext (swap2 _) (turnSlot_turnSlot p0 xp)
  have mem (x : Label × ℕ) (xp : x.2 < p) :
      τ x ∈ varying (rotate A) (rotate B) p ↔ x ∈ varying A B p := by
    rw [mem_varying, mem_varying]
    exact and_congr (iff_of_true (turnSlot_lt p0 xp) xp)
      (not_congr (turn_slotData h.toCounterexample xp).1)
  have image : varying (rotate A) (rotate B) p = (varying A B p).image τ := by
    ext y
    rw [mem_image]
    constructor
    · intro hy
      have yp := (mem_varying.1 hy).1
      have tp : (τ y).2 < p := turnSlot_lt p0 yp
      exact ⟨τ y, (mem _ tp).1 (by rwa [inv y yp]), inv y yp⟩
    · rintro ⟨x, hx, rfl⟩
      exact (mem x (mem_varying.1 hx).1).2 hx
  have sum {M : Type} [AddCommMonoid M] (f : Label × ℕ → M) :
      ∑ y ∈ varying (rotate A) (rotate B) p, f y = ∑ x ∈ varying A B p, f (τ x) := by
    rw [image, sum_image]
    intro a ha b hb e
    rw [← inv a (mem_varying.1 ha).1, e, inv b (mem_varying.1 hb).1]
  have blocks : span (rotate A) / p = span A / p := by rw [span_rotate]
  have data (x : Label × ℕ) (hx : x ∈ varying A B p) :=
    turn_slotData h.toCounterexample (mem_varying.1 hx).1
  have age (x : Label × ℕ) : Grids.lastAge (span A / p) (slotData A B p x).1 = horizon (span A) p x.2 :=
    (horizon_eq_lastAge A B p x).symm
  have len : listLength (rotate A) (rotate B) p = listLength A B p := by
    unfold listLength
    rw [sum, blocks]
    exact sum_congr rfl fun x hx => by rw [(data x hx).2.1]
  have first : sortFirst (rotate A) (rotate B) p = sortFirst A B p := by
    unfold sortFirst
    rw [sum, blocks]
    refine sum_congr rfl fun x hx => ?_
    rw [(data x hx).2.1, age x]
    conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hi' : i ≤ horizon (span A) p x.2 := by omega
    rw [(data x hx).2.2 i hi', show horizon (span A) p x.2 + 1 - 1 - i
      = horizon (span A) p x.2 - i by omega]
    have weight : (2 : ℤ) * (i : ℕ) + (if (slotData A B p x).1 then 1 else 0) - (span A / p : ℕ)
        = -(2 * ((horizon (span A) p x.2 - i : ℕ) : ℤ)
          + (if (slotData A B p x).1 then 1 else 0) - (span A / p : ℕ)) := by
      have e := age x
      have M0 := h.blocks_pos
      unfold Grids.lastAge at e
      rw [Int.natCast_sub hi', ← e]
      cases (slotData A B p x).1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte]
        rw [Int.natCast_sub (show 1 ≤ span A / p by omega)]
        omega
    rw [weight]
    ring
  have second : sortSecond (rotate A) (rotate B) p = sortSecond A B p := by
    unfold sortSecond
    rw [sum, blocks]
    refine sum_congr rfl fun x hx => ?_
    rw [(data x hx).2.1, age x]
    have rev (g : ℕ × ℕ → ℤ) (g' : ℤ × ℤ → ℤ) (neg : ∀ v : ℤ × ℤ,
        2 * g' (1 - v.1, 1 - v.2) - 1 = -(2 * g' v - 1)) :
        (∑ i ∈ range (horizon (span A) p x.2 + 1),
            (2 * g' ((slotData (rotate A) (rotate B) p (τ x)).2 i) - 1)) ^ 2
          = (∑ i ∈ range (horizon (span A) p x.2 + 1),
            (2 * g' ((slotData A B p x).2 i) - 1)) ^ 2 := by
      rw [← neg_sq (∑ i ∈ range (horizon (span A) p x.2 + 1),
        (2 * g' ((slotData A B p x).2 i) - 1)), ← sum_neg_distrib]
      conv_rhs => rw [← sum_range_reflect]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [(data x hx).2.2 i (by omega), neg,
        show horizon (span A) p x.2 + 1 - 1 - i = horizon (span A) p x.2 - i by omega]
    congr 1
    · exact rev (fun _ => 0) Prod.fst fun v => by dsimp only; ring
    · exact rev (fun _ => 0) Prod.snd fun v => by dsimp only; ring
  refine ⟨h.toCounterexample.turn, fun A' B' p' c => ?_, fun A' B' p' c e => ?_,
    fun A' B' p' c e l => ?_, fun A' B' p' c e l f => ?_⟩
  · rw [blocks]
    exact h.minBlocks A' B' p' c
  · rw [len]
    exact h.minLength A' B' p' c (e.trans blocks)
  · rw [first]
    exact h.maxFirst A' B' p' c (e.trans blocks) (l.trans len)
  · rw [second]
    exact h.maxSecond A' B' p' c (e.trans blocks) (l.trans len) (f.trans first)

end Minimal

/-! ## The sorted chart with no port over the minimum receiver -/

/-- At the padded pitch both receivers are nonconstant, so two ports one of which lies over
neither receiver cannot carry them. -/
private theorem gridDivisor_ne_of_port_off {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a : ℕ}
    (S : SameAgeSorted P r₁ r₂ a) (lt : r₂ < r₁) (r₁F : r₁ < P.F - 1)
    (ends : ∀ r, r = r₁ ∨ r = r₂ → bit P.A .Y r = 1 ∧ bit P.B .Y r = 1 ∧
      bit P.A .Y (P.q * (span P.A / P.q) + r) = 0 ∧
      bit P.B .Y (P.q * (span P.A / P.q) + r) = 0)
    {M w : ℕ} {pY pX : Label × ℕ} (hN : span P.A = M * gridDivisor S.hD S.hE + w)
    (off : ∀ l : Label, ∀ r < gridDivisor S.hD S.hE, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * gridDivisor S.hD S.hE + w, k % gridDivisor S.hD S.hE = r →
        bit S.D l k = c ∧ bit S.E l k = c)
    (outside : (pY.2 % P.q ≠ r₁ ∧ pY.2 % P.q ≠ r₂) ∨ (pX.2 % P.q ≠ r₁ ∧ pX.2 % P.q ≠ r₂)) :
    gridDivisor S.hD S.hE ≠ P.q := by
  intro e
  have shortRoom := P.shortRoom
  have r₁q : r₁ < P.q := by omega
  have r₂q := lt.trans r₁q
  have q0 := Nat.zero_lt_of_lt r₁q
  have mem (r : ℕ) (hr : r = r₁ ∨ r = r₂) : (Label.Y, r) = pY ∨ (Label.Y, r) = pX := by
    by_contra! c
    have rq : r < P.q := by omega
    have rF : r < P.F - 1 := by omega
    have dv : span P.A / P.q = span C / p := by
      rw [P.spanA, Nat.mul_add_div q0, Nat.div_eq_of_lt (show P.F - 1 < P.q by omega), add_zero]
    have le : P.q * (span P.A / P.q) + r ≤ span P.A := by
      rw [dv, P.spanA]
      omega
    have rN : r ≤ span P.A := by omega
    have md : (P.q * (span P.A / P.q) + r) % P.q = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rq]
    have dm : (P.q * (span P.A / P.q) + r) / P.q * P.q = P.q * (span P.A / P.q) := by
      rw [Nat.mul_add_div q0, Nat.div_eq_of_lt rq, add_zero, mul_comm]
    obtain ⟨v, hv⟩ := off .Y r (e.symm ▸ rq) c.1 c.2
    have z := (hv r (rN.trans hN.le) (by rw [e, Nat.mod_eq_of_lt rq])).1
    have t := (hv _ (le.trans hN.le) (by rw [e, md])).1
    have h₁ := ends r₁ (.inl rfl)
    have h₂ := ends r₂ (.inr rfl)
    have at0 : bit S.D .Y r = 1 := by
      rw [S.DY r rN, Nat.mod_eq_of_lt rq, Nat.div_eq_of_lt rq, zero_mul, zero_add, zero_add,
        h₁.1, h₂.1, (ends r hr).1]
      simp only [min_self, max_self, ite_self]
    have last : bit S.D .Y (P.q * (span P.A / P.q) + r) = 0 := by
      rw [S.DY _ le, md, dm, h₁.2.2.1, h₂.2.2.1, (ends r hr).2.2.1]
      simp only [min_self, max_self, ite_self]
    omega
  have d₁₂ : (Label.Y, r₁) ≠ (Label.Y, r₂) := fun c => lt.ne' (Prod.mk.inj c).2
  have atRes (z : Label × ℕ) (r : ℕ) (rq : r < P.q) (e : (Label.Y, r) = z) : z.2 % P.q = r := by
    rw [← e, Nat.mod_eq_of_lt rq]
  rcases outside with o | o
  · rcases mem r₁ (.inl rfl) with m₁ | m₁
    · exact o.1 (atRes _ _ r₁q m₁)
    rcases mem r₂ (.inr rfl) with m₂ | m₂
    · exact o.2 (atRes _ _ r₂q m₂)
    exact d₁₂ (m₁.trans m₂.symm)
  · rcases mem r₁ (.inl rfl) with m₁ | m₁
    swap
    · exact o.1 (atRes _ _ r₁q m₁)
    rcases mem r₂ (.inr rfl) with m₂ | m₂
    swap
    · exact o.2 (atRes _ _ r₂q m₂)
    exact d₁₂ (m₁.trans m₂.symm)

/-! ## The padding chosen after turning -/

/-- A listed first-label position of a padded block reads its item. -/
private theorem padBit_item {C : Diagram} {p J t i : ℕ} {L : List (Option (Label × ℕ))}
    {x : Label × ℕ} (get : L[i]? = some (some x)) :
    padBit C p J L .Y t (J + i) = bit C x.1 (p * t + x.2) := by
  have len := (List.getElem?_eq_some_iff.1 get).1
  unfold padBit
  rw [ite_eq_right (show ¬J + i < J by omega),
    ite_eq_left (show J + i < J + L.length by omega), Nat.add_sub_cancel_left, get]
  rfl

/-- Items padded on the right sit at the even indices. -/
-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/SortForm/GlobalSortedExit.lean
--   (private there)
private theorem even_of_get_interleave {α : Type*} (l : List α) (t : List (Option α))
    (ht : t = [] ∨ t = [none]) {i : ℕ} {y : α}
    (get : (interleave (fun _ => true) l ++ t)[i]? = some (some y)) : i % 2 = 0 := by
  induction l generalizing i with
  | nil =>
    rcases ht with rfl | rfl
    · simp [interleave] at get
    · cases i <;> simp [interleave] at get
  | cons x l ih =>
    match i with
    | 0 => rfl
    | 1 => simp [interleave] at get
    | i + 2 =>
      have : (interleave (fun _ => true) l ++ t)[i]? = some (some y) := by
        simpa [interleave] using get
      have := ih this
      omega

/-- **The layout of `subsec:reverse-sort` for a minimal pair and two chosen full slots.** The
slot `x` is placed at the odd position `2p+3`, the slot `y` at the even position `2p+2`, every
other nonconstant slot at an even first-label position, and the period is even. -/
-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/SortForm/GlobalSortedExit.lean
--   (the layout inside `exists_sorted_chart_of_large_exit`, for given operands)
private theorem exists_turned_layout {N p : ℕ} {C C' : Diagram} (h : IsMinimal N C C' p)
    {x y : Label × ℕ} (ne : x ≠ y) (xvar : x ∈ varying C C' p) (yvar : y ∈ varying C C' p)
    (xw : x.2 ≤ span C % p) (yw : y.2 ≤ span C % p) :
    ∃ (LF LS : List (Option (Label × ℕ))) (P : SortPadding N p C C' LF LS) (a : ℕ),
      IsLag h.left h.right (p * a) ∧
      IsLag P.counterexample.left P.counterexample.right (P.q * a) ∧
      IsMinimal N P.A P.B P.q ∧ LF.reduceOption.Nodup ∧ LS.reduceOption.Nodup ∧
      (∀ u, some u ∈ LF ↔ u ∈ varying C C' p ∧ u.2 ≤ span C % p) ∧
      (∀ u, some u ∈ LS ↔ u ∈ varying C C' p ∧ span C % p < u.2) ∧
      LF[2]? = some (some x) ∧ LF[1]? = some (some y) ∧ Even P.q ∧ Odd P.F ∧
      ∀ u ∈ varying P.A P.B P.q, u.1 = .Y ∧ (u.2 ≠ 2 * p + 1 + 2 → Even u.2) := by
  classical
  have M0 := h.toCounterexample.blocks_pos
  set VF := (varying C C' p).filter fun u => u.2 ≤ span C % p with hVF
  set VS := (varying C C' p).filter fun u => span C % p < u.2 with hVS
  set R := ((VF.erase x).erase y).toList with hR
  set base : List (Option (Label × ℕ)) :=
    [none, some y, some x] ++ interleave (fun _ => true) R with hbase
  set baseS : List (Option (Label × ℕ)) := interleave (fun _ => true) VS.toList with hbaseS
  set cF : ℤ := base.length + ∑ u ∈ VF, bit C u.1 u.2 - heightTo C (span C % p + 1) with hcF
  set cS : ℤ := baseS.length + ∑ u ∈ VS, bit C u.1 u.2 -
    (heightTo C p - heightTo C (span C % p + 1)) with hcS
  set tF : List (Option (Label × ℕ)) := if Even cF then [none] else [] with htF
  set tS : List (Option (Label × ℕ)) := if Even cS then [none] else [] with htS
  have tF' : tF = [] ∨ tF = [none] := by
    rw [htF]
    split_ifs <;> simp
  have tS' : tS = [] ∨ tS = [none] := by
    rw [htS]
    split_ifs <;> simp
  set LF := base ++ tF with hLF
  set LS := baseS ++ tS with hLS
  have ro (t : List (Option (Label × ℕ))) (ht : t = [] ∨ t = [none]) : t.reduceOption = [] := by
    rcases ht with rfl | rfl <;> rfl
  have roF : LF.reduceOption = y :: x :: R := by
    rw [hLF, hbase, List.reduceOption_append, List.reduceOption_append, reduceOption_interleave,
      ro tF tF', List.append_nil]
    rfl
  have roS : LS.reduceOption = VS.toList := by
    rw [hLS, hbaseS, List.reduceOption_append, reduceOption_interleave, ro tS tS', List.append_nil]
  have xF : x ∈ VF := mem_filter.2 ⟨xvar, xw⟩
  have yF : y ∈ VF := mem_filter.2 ⟨yvar, yw⟩
  have memR (u : Label × ℕ) : u ∈ R ↔ u ≠ y ∧ u ≠ x ∧ u ∈ VF := by
    rw [hR, mem_toList, mem_erase, mem_erase]
  have ndF : LF.reduceOption.Nodup := by
    rw [roF, List.nodup_cons, List.nodup_cons, List.mem_cons, memR, memR]
    exact ⟨fun c => c.elim (fun e => ne e.symm) (fun c => c.1 rfl), fun c => c.2.1 rfl,
      nodup_toList _⟩
  have ndS : LS.reduceOption.Nodup := roS.symm ▸ nodup_toList _
  have setF : LF.reduceOption.toFinset = VF := by
    ext u
    rw [roF, List.mem_toFinset, List.mem_cons, List.mem_cons, memR]
    constructor
    · rintro (rfl | rfl | c)
      exacts [yF, xF, c.2.2]
    · intro hu
      by_cases e₁ : u = y
      · exact .inl e₁
      by_cases e₂ : u = x
      · exact .inr (.inl e₂)
      exact .inr (.inr ⟨e₁, e₂, hu⟩)
  have setS : LS.reduceOption.toFinset = VS := by rw [roS, toList_toFinset]
  have memF : ∀ u, some u ∈ LF ↔ u ∈ varying C C' p ∧ u.2 ≤ span C % p := fun u => by
    rw [← List.reduceOption_mem_iff, ← List.mem_toFinset, setF, hVF, mem_filter]
  have memS : ∀ u, some u ∈ LS ↔ u ∈ varying C C' p ∧ span C % p < u.2 := fun u => by
    rw [← List.reduceOption_mem_iff, ← List.mem_toFinset, setS, hVS, mem_filter]
  obtain ⟨P, a, oldLag, padLag⟩ := exists_sortPadding h.toCounterexample LF LS ndF ndS memF memS
  have hP := P.isMinimal h ndF ndS memF memS
  have lengths := P.block_lengths M0 ndF ndS
  rw [setF, setS] at lengths
  have oddF : Odd (P.F : ℤ) := by
    have e : (P.F : ℤ) = 2 * (2 * p + 1 : ℕ) + (cF + tF.length) := by
      rw [lengths.1, hLF, List.length_append, hcF]
      push_cast
      ring
    rw [e, Int.odd_iff, htF]
    split_ifs with c <;> rw [Int.even_iff] at c <;> simp <;> omega
  have oddS : Odd ((P.q : ℤ) - P.F) := by
    have e : (P.q : ℤ) - P.F = 2 * (2 * p + 1 : ℕ) + (cS + tS.length) := by
      rw [lengths.2, hLS, List.length_append, hcS]
      push_cast
      ring
    rw [e, Int.odd_iff, htS]
    split_ifs with c <;> rw [Int.even_iff] at c <;> simp <;> omega
  have oF : Odd P.F := by exact_mod_cast oddF
  have evenq : Even P.q := by
    have : Even (P.q : ℤ) := by
      have := oddS.add_odd oddF
      rwa [sub_add_cancel] at this
    exact_mod_cast this
  have Fm := Nat.odd_iff.1 oF
  refine ⟨LF, LS, P, a, oldLag, padLag, hP, ndF, ndS, memF, memS, rfl, rfl, evenq, oF,
    fun u hu => ?_⟩
  obtain ⟨lab, cases⟩ := P.listed_of_varying hu
  refine ⟨lab, fun ne => Nat.even_iff.2 ?_⟩
  rcases cases with ⟨i, v, get, e⟩ | ⟨i, v, get, e⟩
  · have i0 : i ≠ 0 := by
      rintro rfl
      cases get
    have i2 : i ≠ 2 := fun c => ne (c ▸ e)
    have parity : i % 2 = 1 := by
      by_cases i1 : i = 1
      · rw [i1]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      have : (interleave (fun _ => true) R ++ tF)[j]? = some (some v) := by
        simpa [hLF, hbase] using get
      have := even_of_get_interleave R tF tF' this
      omega
    omega
  · have := even_of_get_interleave VS.toList tS tS' get
    omega

/-! ## The turned sorted pair on the turned slots -/

/-- Turning a same-age sort of two full slots is the same-age sort of the turned pair, with the
turned maximum receiver receiving the minimum. -/
private theorem turned_sort_bit {V T : Diagram} (hV : IsConnectedSkew V)
    (hT : IsConnectedSkew T) {n q r₁ r₂ : ℕ} (sV : span V = n) (sT : span T = n)
    (lt : r₂ < r₁) (r₁q : r₁ < q) (r₁w : r₁ ≤ n % q) (M0 : 0 < n / q)
    (TX : ∀ k ≤ n, bit T .X k = bit V .X k)
    (TY : ∀ k ≤ n, bit T .Y k =
      if k < n ∧ k % q = r₁ then min (bit V .Y k) (bit V .Y (k / q * q + r₂))
      else if k < n ∧ k % q = r₂ then max (bit V .Y (k / q * q + r₁)) (bit V .Y k)
      else bit V .Y k)
    {k : ℕ} (hk : k ≤ n) (l : Label) :
    bit (rotate T) l k =
      if l = .X ∧ k % q = n % q - r₂ then
        min (bit (rotate V) .X k) (bit (rotate V) .X (k / q * q + (n % q - r₁)))
      else if l = .X ∧ k % q = n % q - r₁ then
        max (bit (rotate V) .X (k / q * q + (n % q - r₂))) (bit (rotate V) .X k)
      else bit (rotate V) l k := by
  have q0 := Nat.zero_lt_of_lt r₁q
  have turnedV (j : ℕ) (hj : j ≤ n) (l : Label) :
      bit (rotate V) l j = 1 - bit V l.swap (n - j) := by
    rw [bit_rotate hV (sV.symm ▸ hj), sV]
  rw [bit_rotate hT (sT.symm ▸ hk), sT]
  cases l
  swap
  · simp only [reduceCtorEq, false_and, ↓reduceIte]
    rw [turnedV k hk .Y, show Label.Y.swap = .X from rfl, TX _ (Nat.sub_le _ _)]
  simp only [true_and, show Label.X.swap = .Y from rfl]
  have decn := Nat.div_add_mod' n q
  have dec := Nat.div_add_mod' k q
  have le := Nat.mul_le_mul_right q (Nat.div_le_div_right (c := q) hk)
  -- the reflected position of a turned receiver
  have reflect (r : ℕ) (rw' : r ≤ n % q) (rq : r < q) (e : k % q = n % q - r) :
      (n - k) % q = r ∧ (n - k) / q * q + k / q * q + n % q = n := by
    have sub : (n / q - k / q) * q = n / q * q - k / q * q := Nat.sub_mul _ _ _
    have eq : n - k = (n / q - k / q) * q + r := by omega
    refine ⟨by rw [eq, Nat.mul_add_mod', Nat.mod_eq_of_lt rq], ?_⟩
    have d : (n - k) / q = n / q - k / q := by
      rw [eq, Nat.add_comm, Nat.add_mul_div_right _ _ q0, Nat.div_eq_of_lt rq, zero_add]
    rw [d, sub]
    omega
  have inner (r : ℕ) (rw' : r ≤ n % q) (fit : k / q * q + (n % q - r) ≤ n) :
      n - (k / q * q + (n % q - r)) + (k / q * q + n % q) = n + r := by omega
  have other (r : ℕ) (rw' : r ≤ n % q) (e : (n - k) % q = r) : k % q = n % q - r := by
    have := turn_mod (n := n) q0 M0 (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk, e, turnSlot, ite_eq_left rw'] at this
    exact this
  rw [turnedV k hk .X, show Label.X.swap = .Y from rfl, TY _ (Nat.sub_le _ _)]
  by_cases c₂ : k % q = n % q - r₂
  · obtain ⟨md, sum⟩ := reflect r₂ (by omega) (by omega) c₂
    have fit : k / q * q + (n % q - r₁) ≤ n := by omega
    have pos : n - (k / q * q + (n % q - r₁)) = (n - k) / q * q + r₁ := by
      have := inner r₁ r₁w fit
      omega
    have below : n - k < n := by
      refine lt_of_le_of_ne (Nat.sub_le _ _) fun e => ?_
      rw [e] at md
      omega
    rw [ite_eq_right (fun c => lt.ne (md.symm.trans c.2)), ite_eq_left ⟨below, md⟩,
      ite_eq_left c₂, turnedV _ fit .X, show Label.X.swap = .Y from rfl, pos]
    omega
  rw [ite_eq_right c₂]
  by_cases c₁ : k % q = n % q - r₁
  · obtain ⟨md, sum⟩ := reflect r₁ r₁w r₁q c₁
    have fit : k / q * q + (n % q - r₂) ≤ n := by omega
    have pos : n - (k / q * q + (n % q - r₂)) = (n - k) / q * q + r₂ := by
      have := inner r₂ (by omega) fit
      omega
    have below : n - k < n := by
      refine lt_of_le_of_ne (Nat.sub_le _ _) fun e => c₂ ?_
      rw [e] at md
      omega
    rw [ite_eq_left ⟨below, md⟩, ite_eq_left c₁, turnedV _ fit .X,
      show Label.X.swap = .Y from rfl, pos]
    omega
  rw [ite_eq_right (fun c => c₁ (other r₁ r₁w c.2)),
    ite_eq_right (fun c => c₂ (other r₂ (by omega) c.2)), ite_eq_right c₁]

/-- A list without repeated items has at most one position for each item. -/
-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/SortForm/GlobalSortedExit.lean
--   (private there)
private theorem idxOf_item {α : Type*} [BEq α] [LawfulBEq α] {L : List (Option α)}
    (nd : L.reduceOption.Nodup) {i : ℕ} {x : α} (hi : L[i]? = some (some x)) :
    L.idxOf (some x) = i := by
  have mem := List.mem_of_getElem? hi
  have lt := List.idxOf_lt_length_iff.2 mem
  obtain ⟨il, ei⟩ := List.getElem?_eq_some_iff.1 hi
  have pw := List.pairwise_iff_getElem.1 (List.pairwise_filterMap.1 nd)
  have ej : L[L.idxOf (some x)] = some x := List.getElem_idxOf lt
  rcases lt_trichotomy (L.idxOf (some x)) i with h | h | h
  · exact (pw _ _ lt il h x ej x ei rfl).elim
  · exact h
  · exact (pw _ _ il lt h x ei x ej rfl).elim

private theorem padBit_congr {C C' : Diagram} {p J t z : ℕ} {L : List (Option (Label × ℕ))}
    {l : Label}
    (h : l = .Y → J ≤ z → ∀ u, L[z - J]? = some (some u) →
      bit C u.1 (p * t + u.2) = bit C' u.1 (p * t + u.2)) :
    padBit C p J L l t z = padBit C' p J L l t z := by
  unfold padBit
  by_cases low : z < J
  · simp [low]
  by_cases high : z < J + L.length
  swap
  · simp [low, high]
  rw [ite_eq_right low, ite_eq_right low, ite_eq_left high, ite_eq_left high]
  cases e : (L[z - J]?).join with
  | none => rfl
  | some u =>
    change (if l = .Y then bit C u.1 (p * t + u.2) else 1) =
      if l = .Y then bit C' u.1 (p * t + u.2) else 1
    by_cases hl : l = .Y
    · rw [ite_eq_left hl, ite_eq_left hl,
        h hl (not_lt.1 low) u (Option.join_eq_some_iff.1 e)]
    · rw [ite_eq_right hl, ite_eq_right hl]

/-- **The sort of the padding of the turned pair is the padding of the turned sorted pair.**
`V`, `T` are one word before and after the original sort, `W`, `U` the corresponding word of the
padding of the turned pair before and after the new sort. -/
private theorem padBit_turned_sort {V T W U : Diagram} (hV : IsConnectedSkew V)
    (hT : IsConnectedSkew T) {n q r₁ r₂ Q F J : ℕ} (sV : span V = n) (sT : span T = n)
    (lt : r₂ < r₁) (r₁q : r₁ < q) (r₁w : r₁ ≤ n % q) (M0 : 0 < n / q)
    (TX : ∀ k ≤ n, bit T .X k = bit V .X k)
    (TY : ∀ k ≤ n, bit T .Y k =
      if k < n ∧ k % q = r₁ then min (bit V .Y k) (bit V .Y (k / q * q + r₂))
      else if k < n ∧ k % q = r₂ then max (bit V .Y (k / q * q + r₁)) (bit V .Y k)
      else bit V .Y k)
    {LF LS : List (Option (Label × ℕ))} (ndF : LF.reduceOption.Nodup)
    (memF : ∀ u, some u ∈ LF → u.2 ≤ n % q) (memS : ∀ u, some u ∈ LS → n % q < u.2 ∧ u.2 < q)
    (get₂ : LF[2]? = some (some (.X, n % q - r₂)))
    (get₁ : LF[1]? = some (some (.X, n % q - r₁)))
    (FQ : F < Q) (room : J + 2 < F - 1) {N' : ℕ} (sN : N' = Q * (n / q) + (F - 1))
    (fullW : ∀ l t s, s < F → Q * t + s ≤ N' →
      bit W l (Q * t + s) = padBit (rotate V) q J LF l t s)
    (shortW : ∀ l t s, F + s < Q → Q * t + (F + s) ≤ N' →
      bit W l (Q * t + (F + s)) = padBit (rotate V) q J LS l t s)
    (UX : ∀ k ≤ N', bit U .X k = bit W .X k)
    (UY : ∀ k ≤ N', bit U .Y k =
      if k < N' ∧ k % Q = J + 2 then min (bit W .Y k) (bit W .Y (k / Q * Q + (J + 1)))
      else if k < N' ∧ k % Q = J + 1 then max (bit W .Y (k / Q * Q + (J + 2))) (bit W .Y k)
      else bit W .Y k) :
    (∀ l t s, s < F → Q * t + s ≤ N' →
      bit U l (Q * t + s) = padBit (rotate T) q J LF l t s) ∧
    ∀ l t s, F + s < Q → Q * t + (F + s) ≤ N' →
      bit U l (Q * t + (F + s)) = padBit (rotate T) q J LS l t s := by
  have Q0 : 0 < Q := Nat.zero_lt_of_lt FQ
  have q0 := Nat.zero_lt_of_lt r₁q
  have wq := Nat.mod_lt n q0
  have decn := Nat.div_add_mod n q
  have decomp (t s : ℕ) (s' : s < Q) : (Q * t + s) % Q = s ∧ (Q * t + s) / Q = t :=
    ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s'],
      by rw [Nat.mul_add_div Q0, Nat.div_eq_of_lt s', add_zero]⟩
  have decq (t s : ℕ) (s' : s < q) : (q * t + s) % q = s ∧ (q * t + s) / q = t :=
    ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s'],
      by rw [Nat.mul_add_div q0, Nat.div_eq_of_lt s', add_zero]⟩
  have age (t s : ℕ) (s' : s ≤ F - 1 ∨ F ≤ s) (le : Q * t + s ≤ N') (sF : s < Q) :
      t ≤ n / q ∧ (F ≤ s → t + 1 ≤ n / q) := by
    have t1 : t ≤ n / q := by
      by_contra! gt
      have := Nat.mul_le_mul_left Q (show n / q + 1 ≤ t by omega)
      rw [mul_add, mul_one] at this
      omega
    refine ⟨t1, fun Fs => ?_⟩
    rcases t1.lt_or_eq with h | rfl
    · omega
    · omega
  have turned (k : ℕ) (hk : k ≤ n) (l : Label) :=
    turned_sort_bit hV hT sV sT lt r₁q r₁w M0 TX TY hk l
  have fit (t r : ℕ) (ht : t ≤ n / q) (rw' : r ≤ n % q) : q * t + r ≤ n := by
    have := Nat.mul_le_mul_left q ht
    omega
  -- away from the two receivers nothing moves
  have still (t r : ℕ) (rq : r < q) (le : q * t + r ≤ n) (l : Label)
      (h : l = .X → r ≠ n % q - r₂ ∧ r ≠ n % q - r₁) :
      bit (rotate V) l (q * t + r) = bit (rotate T) l (q * t + r) := by
    rw [turned _ le l, (decq t r rq).1,
      ite_eq_right (fun c => (h c.1).1 c.2), ite_eq_right (fun c => (h c.1).2 c.2)]
  have xbit (k : ℕ) (hk : k ≤ N') : bit U .X k = bit W .X k := UX k hk
  refine ⟨fun l t s sF le => ?_, fun l t s sQ le => ?_⟩
  · have sQ : s < Q := sF.trans FQ
    obtain ⟨tM, -⟩ := age t s (.inl (by omega)) le sQ
    have other (l : Label) (h : l = .Y → s ≠ J + 2 ∧ s ≠ J + 1) :
        padBit (rotate V) q J LF l t s = padBit (rotate T) q J LF l t s := by
      refine padBit_congr fun hl Js u get => ?_
      have uw := memF u (List.mem_of_getElem? get)
      refine still t u.2 (by omega) (fit t _ tM uw) u.1 fun e => ⟨fun c => (h hl).1 ?_,
        fun c => (h hl).2 ?_⟩
      · have : u = (.X, n % q - r₂) := Prod.ext e c
        have := (idxOf_item ndF (this ▸ get)).symm.trans (idxOf_item ndF get₂)
        omega
      · have : u = (.X, n % q - r₁) := Prod.ext e c
        have := (idxOf_item ndF (this ▸ get)).symm.trans (idxOf_item ndF get₁)
        omega
    cases l
    · rw [xbit _ le, fullW _ t s sF le]
      exact other .X (fun c => by cases c)
    rw [UY _ le, (decomp t s sQ).1, (decomp t s sQ).2, mul_comm t Q]
    have pos (s' : ℕ) (s'F : s' < F - 1) :
        Q * t + s' ≤ N' ∧ bit W .Y (Q * t + s') = padBit (rotate V) q J LF .Y t s' := by
      have le' : Q * t + s' ≤ N' := by
        rw [sN]
        exact Nat.add_le_add (Nat.mul_le_mul_left Q tM) s'F.le
      exact ⟨le', fullW _ t s' (by omega) le'⟩
    have below (s' : ℕ) (s'F : s' < F - 1) : Q * t + s' < N' := by
      rw [sN]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left Q tM) s'F
    have bitW (i u : ℕ) (iF : J + i < F - 1) (ge : LF[i]? = some (some (.X, u))) :
        bit W .Y (Q * t + (J + i)) = bit (rotate V) .X (q * t + u) := by
      rw [(pos _ iF).2, padBit_item ge]
    have bitT (i u : ℕ) (ge : LF[i]? = some (some (.X, u))) :
        padBit (rotate T) q J LF .Y t (J + i) = bit (rotate T) .X (q * t + u) := padBit_item ge
    have at₂ := fit t (n % q - r₂) tM (Nat.sub_le _ _)
    have at₁ := fit t (n % q - r₁) tM (Nat.sub_le _ _)
    have m₂ := decq t (n % q - r₂) (by omega)
    have m₁ := decq t (n % q - r₁) (by omega)
    by_cases e₂ : s = J + 2
    · subst e₂
      rw [ite_eq_left ⟨below _ room, rfl⟩, bitW 2 _ room get₂, bitW 1 _ (by omega) get₁,
        bitT 2 _ get₂, turned _ at₂ .X, ite_eq_left ⟨rfl, m₂.1⟩, m₂.2, mul_comm t q]
    rw [ite_eq_right (fun c => e₂ c.2)]
    by_cases e₁ : s = J + 1
    · subst e₁
      rw [ite_eq_left ⟨below _ (by omega), rfl⟩, bitW 2 _ room get₂, bitW 1 _ (by omega) get₁,
        bitT 1 _ get₁, turned _ at₁ .X,
        ite_eq_right (fun c => by have := m₁.1.symm.trans c.2; omega),
        ite_eq_left ⟨rfl, m₁.1⟩, m₁.2, mul_comm t q]
    rw [ite_eq_right (fun c => e₁ c.2), fullW _ t s sF le]
    exact other .Y fun _ => ⟨e₂, e₁⟩
  · have sF : F + s < Q := sQ
    obtain ⟨-, tM⟩ := age t (F + s) (.inr (by omega)) le sF
    have tM := tM (by omega)
    have same : padBit (rotate V) q J LS l t s = padBit (rotate T) q J LS l t s := by
      refine padBit_congr fun _ _ u get => ?_
      obtain ⟨wu, uq⟩ := memS u (List.mem_of_getElem? get)
      have le' : q * t + u.2 ≤ n := by
        have := Nat.mul_le_mul_left q tM
        rw [mul_add, mul_one] at this
        omega
      exact still t u.2 uq le' u.1 fun _ => by omega
    rw [← same, ← shortW l t s sQ le]
    cases l
    · exact xbit _ le
    · rw [UY _ le, (decomp t _ sF).1, ite_eq_right (fun c => by omega),
        ite_eq_right (fun c => by omega)]

/-- A difference outside the operands puts one port over neither receiver. -/
private theorem port_off_receivers {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a : ℕ}
    (S : SameAgeSorted P r₁ r₂ a) (qf : P.q ∣ gridDivisor S.hD S.hE)
    {M w : ℕ} {pY pX : Label × ℕ} (hN : span P.A = M * gridDivisor S.hD S.hE + w)
    (wf : w < gridDivisor S.hD S.hE)
    (off : ∀ l : Label, ∀ r < gridDivisor S.hD S.hE, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * gridDivisor S.hD S.hE + w, k % gridDivisor S.hD S.hE = r →
        bit S.D l k = c ∧ bit S.E l k = c)
    (diff : ∃ k ≤ span P.A, k % P.q ≠ r₁ ∧ k % P.q ≠ r₂ ∧ bit P.A .Y k ≠ bit P.B .Y k) :
    (pY.2 % P.q ≠ r₁ ∧ pY.2 % P.q ≠ r₂) ∨ (pX.2 % P.q ≠ r₁ ∧ pX.2 % P.q ≠ r₂) := by
  obtain ⟨k, kN, k₁, k₂, kd⟩ := diff
  set f := gridDivisor S.hD S.hE with hf
  have f0 : 0 < f := Nat.zero_lt_of_lt wf
  have res (n : ℕ) : n % f % P.q = n % P.q := Nat.mod_mod_of_dvd _ qf
  have outD : bit S.D .Y k = bit P.A .Y k := by
    rw [S.DY k kN, ite_eq_right (fun e => k₁ e.2), ite_eq_right (fun e => k₂ e.2)]
  have outE : bit S.E .Y k = bit P.B .Y k := by
    rw [S.EY k kN, ite_eq_right (fun e => k₁ e.2), ite_eq_right (fun e => k₂ e.2)]
  have port : (Label.Y, k % f) = pY ∨ (Label.Y, k % f) = pX := by
    by_contra! c
    obtain ⟨v, hv⟩ := off .Y (k % f) (Nat.mod_lt _ f0) c.1 c.2
    have z := hv k (by omega) rfl
    exact kd (by rw [← outD, ← outE, z.1, z.2])
  rcases port with o | o
  · rw [← o]
    exact .inl (by simpa only [res] using And.intro k₁ k₂)
  · rw [← o]
    exact .inr (by simpa only [res] using And.intro k₁ k₂)

/-! ## The large-exit case -/

/-- **The large-exit case does not occur.** A minimal counterexample with exit height at least
two, with all smaller oriented charts, is impossible. -/
theorem false_of_large_exit {N p : ℕ} {C C' : Diagram} (h : IsMinimal N C C' p)
    (large : 2 ≤ heightTo C (span C % p + 1)) (below : OrientedBelow N) : False := by
  classical
  obtain ⟨q₁, A₁, B₁, LF₀, LS₀, P, r₁, r₂, a, S, hP, -, lt, r₁F, -, -, -, -, -, r₂0, first,
    second, agree, evenq, oF, odd₁, even₂, positions, ends, diff⟩ :=
    exists_sorted_chart_of_large_exit h large
  have q0 := Nat.zero_lt_of_lt hP.one_lt
  have shortRoom := P.shortRoom
  have r₁q : r₁ < P.q := by omega
  have r₂q := lt.trans r₁q
  obtain ⟨qf, F, G, Q, hF, hG, M, w, pY, pX, ⟨hQ, sQ, pre⟩,
    ⟨sF, sG, coFG, neFG, prim, M0, twoM⟩, ⟨hN, wf, yw, xw, ne⟩, portD, portE, off,
    ⟨varY, varX⟩, firstAge, undo⟩ :=
    S.exists_ports hP lt r₁q r₂0 (.inl r₁F) first second agree
  set f := gridDivisor S.hD S.hE with hf
  -- no port is over `r₂`: the other would lie off both receivers
  have noMax : pY.2 % P.q ≠ r₂ ∧ pX.2 % P.q ≠ r₂ := by
    have outside := port_off_receivers S qf hN wf off diff
    have gone (noMin : pY.2 % P.q ≠ r₁ ∧ pX.2 % P.q ≠ r₁) : False :=
      false_of_no_port_over_minimum S hP below lt r₁F r₂0 evenq oF odd₁ even₂ positions ends
        qf hF hG hQ sQ pre sF sG coFG neFG prim M0 twoM hN wf yw xw ne portD portE off varY varX
        firstAge undo noMin.1 noMin.2 outside
    refine ⟨fun y => gone ?_, fun x => gone ?_⟩
    · have o := outside.resolve_left fun c => c.2 y
      exact ⟨fun c => lt.ne (y.symm.trans c), o.1⟩
    · have o := outside.resolve_right fun c => c.2 x
      exact ⟨o.1, fun c => lt.ne (x.symm.trans c)⟩
  -- the turned coordinates
  set n := span P.A with hn
  have width : n % P.q = P.F - 1 := by
    rw [hn, P.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have M1 : 0 < n / P.q := hP.toCounterexample.blocks_pos
  have r₁w : r₁ ≤ n % P.q := by omega
  have r₂w : r₂ ≤ n % P.q := by omega
  set x' : Label × ℕ := (.X, n % P.q - r₂) with hx'
  set y' : Label × ℕ := (.X, n % P.q - r₁) with hy'
  have sB : span P.B = n := P.spanB
  have turned (u : Label × ℕ) (hu : u ∈ varying P.A P.B P.q) :
      (u.1.swap, turnSlot P.q (n % P.q) u.2) ∈ varying (rotate P.A) (rotate P.B) P.q := by
    have uq := (mem_varying.1 hu).1
    exact mem_varying.2 ⟨turnSlot_lt q0 uq, fun c =>
      (mem_varying.1 hu).2 ((turn_slotData hP.toCounterexample uq).1.1 c)⟩
  have receiverVar (r : ℕ) (hr : r = r₁ ∨ r = r₂) : (Label.Y, r) ∈ varying P.A P.B P.q := by
    have rq : r < P.q := by rcases hr with rfl | rfl <;> omega
    have rw' : r ≤ n % P.q := by rcases hr with rfl | rfl <;> omega
    refine mem_varying.2 ⟨rq, fun ⟨c, hc⟩ => ?_⟩
    have hor : horizon n P.q r = n / P.q := by rw [horizon, ite_eq_left rw']
    have z₀ := (hc 0 (Nat.zero_le _)).1
    have z₁ := (hc (n / P.q) hor.ge).1
    simp only [mul_zero, zero_add] at z₀
    have e := ends r hr
    rw [z₀] at e
    rw [z₁] at e
    omega
  have sr : span (rotate P.A) % P.q = n % P.q := by rw [span_rotate]
  have turnedReceiver (r : ℕ) (hr : r = r₁ ∨ r = r₂) :
      (Label.X, n % P.q - r) ∈ varying (rotate P.A) (rotate P.B) P.q ∧
        n % P.q - r ≤ span (rotate P.A) % P.q := by
    have rw' : r ≤ n % P.q := by rcases hr with rfl | rfl <;> omega
    have := turned _ (receiverVar r hr)
    rw [turnSlot, ite_eq_left rw'] at this
    exact ⟨this, sr.symm ▸ Nat.sub_le _ _⟩
  have ne' : x' ≠ y' := fun e => by
    have := (Prod.mk.inj e).2
    omega
  obtain ⟨LF, LS, P', a', turnedLag, padLag, hP', ndF, ndS, memF, memS, get₂, get₁, evenq', oF',
    positions'⟩ :=
    exists_turned_layout hP.turn ne' (turnedReceiver r₂ (.inr rfl)).1
      (turnedReceiver r₁ (.inl rfl)).1 (turnedReceiver r₂ (.inr rfl)).2
      (turnedReceiver r₁ (.inl rfl)).2
  have Q0 := Nat.zero_lt_of_lt hP'.one_lt
  -- the lag of the turned pair is not before the lag of the sorted pair
  have aa : a ≤ a' := by
    have j0 : 0 < P.q * a := Nat.pos_of_ne_zero fun z => S.lag.differ (by rw [z, uA_zero, uA_zero])
    have jn : P.q * a < n := by
      have := S.lag.lt_span
      rwa [S.spanD] at this
    have cut : heightB P.A (P.q * a - 1) = 1 := by
      have e := heightTo_eq_of_same_age_sort r₁q r₂q lt.ne' S.DX S.DY a jn.le
      have c := cutAtLag S.D S.E S.hD S.hE S.coequal _ S.lag
      rw [show P.q * a = P.q * a - 1 + 1 by omega] at e
      exact e.symm.trans c
    have low : ∀ i < P.q * a, uA hP.right i = uA hP.left i := fun i hi =>
      uA_eq_of_cut hP.left hP.right (c := P.q * a - 1) (by omega) (by omega) cut
        (fun k hk => by
          have x := agree k (by omega) (by omega) .X
          change 1 - wordX P.A k = 1 - wordX P.B k at x
          exact ⟨by omega, (agree k (by omega) (by omega) .Y).symm⟩) i (by omega)
    obtain ⟨j, -, jN, -, du, dl⟩ :=
      exists_first_coeff_ratio hP.left hP.right hP.coequal hP.nonliteral
    have ja : P.q * a ≤ j := by
      by_contra! c
      exact du (low j c)
    have lagj := IsLag.rotate hP.left hP.right hP.coequal (q := j) ⟨jN, dl, du⟩
    have eq : j = P.q * a' := by
      rcases lt_trichotomy j (P.q * a') with lo | eq | hi
      · exact (lagj.differ (turnedLag.agree _ lo)).elim
      · exact eq
      · exact (turnedLag.differ (lagj.agree _ hi)).elim
    exact Nat.le_of_mul_le_mul_left (eq ▸ ja) q0
  -- the new receivers
  set s₁ := 2 * P.q + 1 + 2 with hs₁
  set s₂ := 2 * P.q + 1 + 1 with hs₂
  have item₂ := P'.item false (i := 2) (x := x') get₂
  have item₁ := P'.item false (i := 1) (x := y') get₁
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ← hs₁, ← hs₂] at item₂ item₁
  obtain ⟨-, s₁q, s₁F, bits₁⟩ := item₂
  obtain ⟨-, s₂q, s₂F, bits₂⟩ := item₁
  have lt' : s₂ < s₁ := by omega
  have FQ : P'.F < P'.q := by have := P'.shortRoom; omega
  have FQ' : P'.F - 1 < P'.q := by omega
  set m := n / P.q with hm
  have mr : span (rotate P.A) / P.q = m := by rw [span_rotate]
  have sP' : span P'.A = P'.q * m + (P'.F - 1) := by rw [P'.spanA, mr]
  have blocks' : span P'.A / P'.q = m := by
    rw [sP', Nat.mul_add_div Q0, Nat.div_eq_of_lt FQ', add_zero]
  have width' : span P'.A % P'.q = P'.F - 1 := by
    rw [sP', Nat.mul_add_mod, Nat.mod_eq_of_lt FQ']
  have fit' (t r : ℕ) (ht : t ≤ m) (rF : r < P'.F - 1) : P'.q * t + r ≤ span P'.A := by
    have le := Nat.mul_le_mul_left P'.q ht
    rw [sP']
    omega
  -- the sort of the new padded pair
  have end₁ : span P'.A % P'.q ≠ s₁ := by rw [width']; omega
  have end₂ : span P'.A % P'.q ≠ s₂ := by rw [width']; omega
  have same (t : ℕ) : P'.q * t + s₁ < span P'.A ↔ P'.q * t + s₂ < span P'.A := by
    rw [sP']
    rcases lt_trichotomy t m with lo | rfl | hi
    · have step := Nat.mul_le_mul_left P'.q (show t + 1 ≤ m by omega)
      rw [mul_add, mul_one] at step
      omega
    · omega
    · have step := Nat.mul_le_mul_left P'.q (show m + 1 ≤ t by omega)
      rw [mul_add, mul_one] at step
      omega
  obtain ⟨D, E, hD, hE, sD, sE, DX, EX, DY, EY, coDE, gridDE⟩ :=
    sort_same_horizon P'.counterexample.left P'.counterexample.right P'.counterexample.coequal
      rfl s₁q lt' (by omega : 0 < s₂) end₁ end₂ same P'.counterexample.grid
  have gg : ∀ j ≤ span D, ¬P'.q ∣ j → coeff j (ratio hD hE) = 0 := fun j hj => gridDE j (sD ▸ hj)
  -- the padding of the turned sorted pair
  have sn : span (rotate P.A) = n := span_rotate
  have rD := isConnectedSkew_rotate S.hD
  have rE := isConnectedSkew_rotate S.hE
  have srD : span (rotate S.D) = n := span_rotate.trans S.spanD
  have coR : cellSchur (rotate S.D) = cellSchur (rotate S.E) := by
    rw [cellSchur_rotate, cellSchur_rotate, S.coequal]
  have lagR := IsLag.rotate S.hD S.hE S.coequal S.lag
  have neR := not_isTranslate_of_lag rD rE
    (by rw [span_rotate, span_rotate, S.spanD, S.spanE]) lagR
  have gridR : ∀ j ≤ span (rotate S.D), ¬P.q ∣ j → coeff j (ratio rD rE) = 0 := fun j hj =>
    turn_grid S.hD S.hE S.coequal S.grid j (span_rotate (D := S.D) ▸ hj)
  have memF' : ∀ u, some u ∈ LF → u.2 ≤ n % P.q := fun u hu => sn ▸ ((memF u).1 hu).2
  have memS' : ∀ u, some u ∈ LS → n % P.q < u.2 ∧ u.2 < P.q := fun u hu =>
    ⟨sn ▸ ((memS u).1 hu).2, (mem_varying.1 ((memS u).1 hu).1).1⟩
  have turnedT {V T : Diagram} (hV : IsConnectedSkew V) (hT : IsConnectedSkew T)
      (sV : span V = n) (sT : span T = n) (TX : ∀ k ≤ n, bit T .X k = bit V .X k)
      (TY : ∀ k ≤ n, bit T .Y k =
        if k < n ∧ k % P.q = r₁ then min (bit V .Y k) (bit V .Y (k / P.q * P.q + r₂))
        else if k < n ∧ k % P.q = r₂ then max (bit V .Y (k / P.q * P.q + r₁)) (bit V .Y k)
        else bit V .Y k)
      (l : Label) (r t : ℕ) (rq : r < P.q) (le : P.q * t + r ≤ n)
      (nx : (l, r) ≠ x') (ny : (l, r) ≠ y') :
      bit (rotate T) l (P.q * t + r) = bit (rotate V) l (P.q * t + r) := by
    have md : (P.q * t + r) % P.q = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rq]
    rw [turned_sort_bit hV hT sV sT lt r₁q r₁w M1 TX TY le l, md,
      ite_eq_right (fun c => nx (Prod.ext c.1 c.2)),
      ite_eq_right (fun c => ny (Prod.ext c.1 c.2))]
  have hconst : ∀ l r, r < P.q → some (l, r) ∉ LF → some (l, r) ∉ LS →
      (bit (rotate P.A) l r = 0 ∨ bit (rotate P.A) l r = 1) ∧
        ∀ t, P.q * t + r ≤ span (rotate S.D) →
          bit (rotate S.D) l (P.q * t + r) = bit (rotate P.A) l r ∧
            bit (rotate S.E) l (P.q * t + r) = bit (rotate P.A) l r := by
    intro l r rq nf ns
    have con : SlotConstant (rotate P.A) (rotate P.B) P.q (l, r) := by
      by_contra nc
      have v := mem_varying.2 ⟨rq, nc⟩
      rcases le_or_gt r (span (rotate P.A) % P.q) with le | gt
      · exact nf ((memF _).2 ⟨v, le⟩)
      · exact ns ((memS _).2 ⟨v, gt⟩)
    obtain ⟨c, hc⟩ := con
    have e : bit (rotate P.A) l r = c := by simpa using (hc 0 (Nat.zero_le _)).1
    have rn : r ≤ n := by
      have := Nat.div_add_mod n P.q
      have := Nat.le_mul_of_pos_right P.q M1
      omega
    refine ⟨Grids.bit_binary (isConnectedSkew_rotate hP.left) l (sn.symm ▸ rn), fun t ht => ?_⟩
    rw [srD] at ht
    have vals := hc t ((age_le_horizon q0 rq (mr.symm ▸ M1)).2 (sn.symm ▸ ht))
    have nx : (l, r) ≠ x' := fun c => nf (c ▸ List.mem_of_getElem? get₂)
    have ny : (l, r) ≠ y' := fun c => nf (c ▸ List.mem_of_getElem? get₁)
    refine ⟨?_, ?_⟩
    · rw [turnedT hP.left S.hD hn.symm S.spanD S.DX S.DY l r t rq ht nx ny, e]
      exact vals.1
    · rw [turnedT hP.right S.hE sB S.spanE S.EX S.EY l r t rq ht nx ny, e]
      exact vals.2
  obtain ⟨Qd, Fd, Dp, Ep, hDp, hEp, -, FQd, -, -, formF, formS, sDp, sEp, fullP, shortP, -, -,
    zeros, offgrid, -⟩ :=
    exists_padded_formula rD rE coR neR q0 gridR LF LS ndF ndS
      (fun u hu => by rw [srD]; exact memF' u hu) (fun u hu => by rw [srD]; exact memS' u hu)
      (fun l r => bit (rotate P.A) l r) hconst
  -- the two paddings have the same block lengths
  have mD : span (rotate S.D) / P.q = m := by rw [srD]
  obtain ⟨eF, eQ⟩ : Fd = P'.F ∧ Qd = P'.q := by
    have lengths := P'.block_lengths (mr.symm ▸ M1) ndF ndS
    set w₀ := n % P.q with hw₀
    have w₀q : w₀ < P.q := Nat.mod_lt _ q0
    rw [sn, ← hw₀] at lengths
    rw [srD, ← hw₀] at formF formS
    have full := heightTo_block (rotate P.A) P.q 0 0 (w₀ + 1)
    have short := heightTo_block (rotate P.A) P.q 0 (w₀ + 1) (P.q - (w₀ + 1))
    have zero : heightTo (rotate P.A) 0 = 0 := by simp [heightTo]
    simp only [mul_zero, zero_add, ← range_eq_Ico] at full short
    rw [zero, zero_add] at full
    rw [show w₀ + 1 + (P.q - (w₀ + 1)) = P.q by omega] at short
    have KF : LF.reduceOption.toFinset ⊆ ({.X, .Y} : Finset Label) ×ˢ range (w₀ + 1) := by
      intro u hu
      have := memF' u (List.reduceOption_mem_iff.1 (List.mem_toFinset.1 hu))
      refine mem_product.2 ⟨?_, mem_range.2 (by omega)⟩
      cases u.1 <;> simp
    have KS : LS.reduceOption.toFinset ⊆ ({.X, .Y} : Finset Label) ×ˢ Ico (w₀ + 1) P.q := by
      intro u hu
      have := memS' u (List.reduceOption_mem_iff.1 (List.mem_toFinset.1 hu))
      refine mem_product.2 ⟨?_, mem_Ico.2 (by omega)⟩
      cases u.1 <;> simp
    have splitF := sum_sdiff (f := fun u : Label × ℕ => bit (rotate P.A) u.1 u.2) KF
    have splitS := sum_sdiff (f := fun u : Label × ℕ => bit (rotate P.A) u.1 u.2) KS
    have cast : ((P.q - (w₀ + 1) : ℕ) : ℤ) = P.q - (w₀ + 1 : ℕ) := Int.natCast_sub (by omega)
    rw [cast] at short
    have eF : (Fd : ℤ) = P'.F := by
      rw [formF, lengths.1]
      push_cast at full splitF ⊢
      omega
    have eS : (Qd : ℤ) - Fd = (P'.q : ℤ) - P'.F := by
      rw [formS, lengths.2]
      push_cast at full short splitS ⊢
      omega
    omega
  subst Fd Qd
  rw [mD] at sDp sEp zeros
  have shortRoom' := P'.shortRoom
  -- the sorted new pair is the padding of the turned sorted pair
  have room : 2 * P.q + 1 + 2 < P'.F - 1 := s₁F
  have blockD := padBit_turned_sort (W := P'.A) (U := D) (J := 2 * P.q + 1) hP.left S.hD hn.symm
    S.spanD lt r₁q r₁w M1 S.DX S.DY ndF memF' memS' get₂ get₁ FQ room sP'
    (fun l t s sF le => (P'.fullBits l t s sF le).1)
    (fun l t s sF le => (P'.shortBits l t s sF le).1) DX DY
  have blockE := padBit_turned_sort (W := P'.B) (U := E) (J := 2 * P.q + 1) hP.right S.hE sB
    S.spanE lt r₁q r₁w M1 S.EX S.EY ndF memF' memS' get₂ get₁ FQ room sP'
    (fun l t s sF le => (P'.fullBits l t s sF le).2)
    (fun l t s sF le => (P'.shortBits l t s sF le).2) EX EY
  have words {U V T : Diagram} (hU : IsConnectedSkew U) (hV : IsConnectedSkew V)
      (sU : span U = span P'.A) (sV : span V = P'.q * m + (P'.F - 1))
      (block : (∀ l t s, s < P'.F → P'.q * t + s ≤ span P'.A →
          bit U l (P'.q * t + s) = padBit T P.q (2 * P.q + 1) LF l t s) ∧
        ∀ l t s, P'.F + s < P'.q → P'.q * t + (P'.F + s) ≤ span P'.A →
          bit U l (P'.q * t + (P'.F + s)) = padBit T P.q (2 * P.q + 1) LS l t s)
      (bitsV : (∀ l t s, s < P'.F → P'.q * t + s ≤ span P'.A →
          bit V l (P'.q * t + s) = padBit T P.q (2 * P.q + 1) LF l t s) ∧
        ∀ l t s, P'.F + s < P'.q → P'.q * t + (P'.F + s) ≤ span P'.A →
          bit V l (P'.q * t + (P'.F + s)) = padBit T P.q (2 * P.q + 1) LS l t s) :
      uA hU = uA hV := by
    have bits (l : Label) (k : ℕ) (hk : k ≤ span P'.A) : bit U l k = bit V l k := by
      have dec := Nat.div_add_mod k P'.q
      have md := Nat.mod_lt k Q0
      by_cases sf : k % P'.q < P'.F
      · have e := block.1 l _ _ sf (dec.symm ▸ hk)
        have e' := bitsV.1 l _ _ sf (dec.symm ▸ hk)
        rw [dec] at e e'
        rw [e, e']
      · have es : P'.F + (k % P'.q - P'.F) = k % P'.q := by omega
        have e := block.2 l (k / P'.q) (k % P'.q - P'.F) (by rw [es]; exact md) (by rwa [es, dec])
        have e' := bitsV.2 l (k / P'.q) (k % P'.q - P'.F) (by rw [es]; exact md) (by rwa [es, dec])
        rw [es, dec] at e e'
        rw [e, e']
    refine SkewExistenceAyb.uA_congr hU hV (by rw [sU, sV, sP']) fun k hk => ?_
    rw [sU] at hk
    have x := bits .X k hk
    change 1 - wordX U k = 1 - wordX V k at x
    exact ⟨by omega, (bits .Y k hk).symm⟩
  have uD : uA hD = uA hDp := words hD hDp sD sDp blockD
    ⟨fun l t s sF le => (fullP l t s sF (by rw [sDp, ← sP']; exact le)).1,
      fun l t s sF le => (shortP l t s sF (by rw [sDp, ← sP']; exact le)).1⟩
  have uE : uA hE = uA hEp := words hE hEp sE sEp blockE
    ⟨fun l t s sF le => (fullP l t s sF (by rw [sDp, ← sP']; exact le)).2,
      fun l t s sF le => (shortP l t s sF (by rw [sDp, ← sP']; exact le)).2⟩
  have ratios : ratio hD hE = ratio hDp hEp := by rw [ratio, ratio, uD, uE]
  -- the lag of the new sorted pair
  obtain ⟨lowR, atR⟩ := lag_coeff rD rE lagR
  have am : a ≤ m := by
    have := lagR.lt_span
    rw [srD] at this
    rw [hm]
    exact (Nat.le_div_iff_mul_le q0).2 (by rw [mul_comm]; omega)
  have a0 : 0 < a := by
    refine Nat.pos_of_ne_zero fun z => S.lag.differ ?_
    rw [z, mul_zero, uA_zero, uA_zero]
  have lagD : IsLag hD hE (P'.q * a) := by
    refine lag_of_first_supported hD hE (Nat.mul_pos Q0 a0) ?_ ?_ fun i i0 hi => ?_
    · rw [sD, sP']
      have := Nat.mul_le_mul_left P'.q am
      omega
    · rw [ratios]
      exact fun c => atR ((zeros a am).1 c)
    rw [ratios]
    have iN : i ≤ span Dp := by
      have := Nat.mul_le_mul_left P'.q am
      omega
    by_cases qi : P'.q ∣ i
    swap
    · exact offgrid i iN qi
    obtain ⟨t, rfl⟩ := qi
    have ta : t < a := Nat.lt_of_mul_lt_mul_left hi
    exact (zeros t (ta.le.trans am)).2 (lowR _ (Nat.mul_pos q0 (Nat.pos_of_mul_pos_left i0))
      (Nat.mul_lt_mul_of_pos_left ta q0))
  let S' : SameAgeSorted P' s₁ s₂ a :=
    ⟨D, E, hD, hE, sD, sE, coDE, gg, lagD, DX, EX, DY, EY⟩
  -- the data of the new chart
  have vis (t r r' : ℕ) (ht : t ≤ m) (rq : r ≤ n % P.q)
      (bu : ∀ t, P'.q * t + r' ≤ span P'.A →
        bit P'.A .Y (P'.q * t + r') = bit (rotate P.A) .X (P.q * t + (n % P.q - r)) ∧
        bit P'.B .Y (P'.q * t + r') = bit (rotate P.B) .X (P.q * t + (n % P.q - r)))
      (r'F : r' < P'.F - 1) :
      bit P'.A .Y (P'.q * t + r') = 1 - bit P.A .Y (P.q * (m - t) + r) ∧
        bit P'.B .Y (P'.q * t + r') = 1 - bit P.B .Y (P.q * (m - t) + r) := by
    have le := Nat.mul_le_mul_left P.q ht
    have decn := Nat.div_add_mod n P.q
    rw [← hm] at decn
    have split : P.q * (m - t) + P.q * t = P.q * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel ht]
    have pos : n - (P.q * t + (n % P.q - r)) = P.q * (m - t) + r := by omega
    have fit : P.q * t + (n % P.q - r) ≤ n := by omega
    have b := bu t (fit' t r' ht r'F)
    rw [b.1, b.2, bit_rotate hP.left (hn ▸ fit), bit_rotate hP.right (sB.symm ▸ fit), ← hn, sB,
      pos]
    exact ⟨rfl, rfl⟩
  have hor₁ : horizon (span P'.A) P'.q s₁ = m := by
    rw [horizon, width', ite_eq_left s₁F.le, blocks']
  have hor₀ : horizon n P.q r₁ = m := by rw [horizon, ite_eq_left r₁w]
  have exceeds (u v u' v' : ℕ) (uw : u ≤ n % P.q) (vw : v ≤ n % P.q)
      (bu : ∀ t, P'.q * t + u' ≤ span P'.A →
        bit P'.A .Y (P'.q * t + u') = bit (rotate P.A) .X (P.q * t + (n % P.q - u)) ∧
        bit P'.B .Y (P'.q * t + u') = bit (rotate P.B) .X (P.q * t + (n % P.q - u)))
      (bv : ∀ t, P'.q * t + v' ≤ span P'.A →
        bit P'.A .Y (P'.q * t + v') = bit (rotate P.A) .X (P.q * t + (n % P.q - v)) ∧
        bit P'.B .Y (P'.q * t + v') = bit (rotate P.B) .X (P.q * t + (n % P.q - v)))
      (u'F : u' < P'.F - 1) (v'F : v' < P'.F - 1)
      (ex : Exceeds P.A P.B P.q m v u) : Exceeds P'.A P'.B P'.q m u' v' := by
    obtain ⟨t, ht, gt⟩ := ex
    refine ⟨m - t, Nat.sub_le _ _, ?_⟩
    have U := vis (m - t) u u' (Nat.sub_le _ _) uw bu u'F
    have V := vis (m - t) v v' (Nat.sub_le _ _) vw bv v'F
    rw [Nat.sub_sub_self ht] at U V
    rw [U.1, U.2, V.1, V.2]
    omega
  rw [hor₀] at first second
  have first' : Exceeds P'.A P'.B P'.q (horizon (span P'.A) P'.q s₁) s₁ s₂ :=
    hor₁.symm ▸ exceeds r₂ r₁ s₁ s₂ r₂w r₁w bits₁ bits₂ s₁F s₂F first
  have second' : Exceeds P'.A P'.B P'.q (horizon (span P'.A) P'.q s₁) s₂ s₁ :=
    hor₁.symm ▸ exceeds r₁ r₂ s₂ s₁ r₁w r₂w bits₂ bits₁ s₂F s₁F second
  have agree' : ∀ k ≤ span P'.A, k < P'.q * a → ∀ l, bit P'.A l k = bit P'.B l k := by
    intro k _ hk l
    have le := Nat.mul_le_mul_left P'.q aa
    have eq := word_eq_of_lt_lag P'.counterexample.left P'.counterexample.right P'.spanB.symm
      padLag (show k < P'.q * a' by omega)
    cases l
    · change 1 - wordX P'.A k = 1 - wordX P'.B k
      rw [eq.1]
    · exact eq.2.symm
  have ends' : ∀ r, r = s₁ ∨ r = s₂ → bit P'.A .Y r = 1 ∧ bit P'.B .Y r = 1 ∧
      bit P'.A .Y (P'.q * (span P'.A / P'.q) + r) = 0 ∧
      bit P'.B .Y (P'.q * (span P'.A / P'.q) + r) = 0 := by
    have one (r r' : ℕ) (hr : r = r₁ ∨ r = r₂) (r'F : r' < P'.F - 1)
        (bu : ∀ t, P'.q * t + r' ≤ span P'.A →
          bit P'.A .Y (P'.q * t + r') = bit (rotate P.A) .X (P.q * t + (n % P.q - r)) ∧
          bit P'.B .Y (P'.q * t + r') = bit (rotate P.B) .X (P.q * t + (n % P.q - r))) :
        bit P'.A .Y r' = 1 ∧ bit P'.B .Y r' = 1 ∧
          bit P'.A .Y (P'.q * (span P'.A / P'.q) + r') = 0 ∧
          bit P'.B .Y (P'.q * (span P'.A / P'.q) + r') = 0 := by
      have rw' : r ≤ n % P.q := by rcases hr with rfl | rfl <;> omega
      have z := vis 0 r r' (Nat.zero_le _) rw' bu r'F
      have e := vis m r r' le_rfl rw' bu r'F
      simp only [mul_zero, zero_add, Nat.sub_zero] at z
      simp only [Nat.sub_self, mul_zero, zero_add] at e
      have old := ends r hr
      rw [← hm] at old
      rw [blocks']
      omega
    rintro r (rfl | rfl)
    · exact one r₂ _ (.inr rfl) s₁F bits₁
    · exact one r₁ _ (.inl rfl) s₂F bits₂
  have diff' : ∃ k ≤ span P'.A, k % P'.q ≠ s₁ ∧ k % P'.q ≠ s₂ ∧
      bit P'.A .Y k ≠ bit P'.B .Y k := by
    obtain ⟨k, kN, k₁, k₂, kd⟩ := diff
    set j := n - k with hj
    have jn : j ≤ n := Nat.sub_le _ _
    have nj : n - j = k := Nat.sub_sub_self kN
    have changed : bit (rotate P.A) .X j ≠ bit (rotate P.B) .X j := by
      rw [bit_rotate hP.left (hn ▸ jn), bit_rotate hP.right (sB.symm ▸ jn), ← hn, sB, nj]
      change 1 - bit P.A .Y k ≠ 1 - bit P.B .Y k
      omega
    set u : Label × ℕ := (.X, j % P.q) with hu
    have uq : j % P.q < P.q := Nat.mod_lt _ q0
    have dec := Nat.div_add_mod j P.q
    have uvar : u ∈ varying (rotate P.A) (rotate P.B) P.q := by
      refine mem_varying.2 ⟨uq, fun ⟨c, hc⟩ => changed ?_⟩
      have hh := hc (j / P.q) ((age_le_horizon q0 uq (mr.symm ▸ M1)).2 (sn.symm ▸ dec ▸ jn))
      change bit (rotate P.A) .X (P.q * (j / P.q) + j % P.q) = c ∧
        bit (rotate P.B) .X (P.q * (j / P.q) + j % P.q) = c at hh
      rw [dec] at hh
      exact hh.1.trans hh.2.symm
    have notReceiver (r : ℕ) (rw' : r ≤ n % P.q) (kr : k % P.q ≠ r) : j % P.q ≠ n % P.q - r := by
      intro e
      have := turn_mod (n := n) q0 M1 jn
      rw [nj, e, turnSlot, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self rw'] at this
      exact kr this
    have ux : u ≠ x' := fun c => notReceiver r₂ r₂w k₂ (Prod.mk.inj c).2
    have uy : u ≠ y' := fun c => notReceiver r₁ r₁w k₁ (Prod.mk.inj c).2
    have witness (ρ : ℕ) (ρq : ρ < P'.q) (n₁ : ρ ≠ s₁) (n₂ : ρ ≠ s₂)
        (le : P'.q * (j / P.q) + ρ ≤ span P'.A)
        (bits : bit P'.A .Y (P'.q * (j / P.q) + ρ) = bit (rotate P.A) .X j ∧
          bit P'.B .Y (P'.q * (j / P.q) + ρ) = bit (rotate P.B) .X j) :
        ∃ k ≤ span P'.A, k % P'.q ≠ s₁ ∧ k % P'.q ≠ s₂ ∧
          bit P'.A .Y k ≠ bit P'.B .Y k := by
      have md : (P'.q * (j / P.q) + ρ) % P'.q = ρ := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ρq]
      refine ⟨_, le, md.symm ▸ n₁, md.symm ▸ n₂, ?_⟩
      rw [bits.1, bits.2]
      exact changed
    have jm : j / P.q ≤ m := Nat.div_le_div_right jn
    rcases le_or_gt (j % P.q) (n % P.q) with uw | uw
    · obtain ⟨i, hi, gi⟩ := List.getElem_of_mem ((memF u).2 ⟨uvar, sn.symm ▸ uw⟩)
      have get : LF[i]? = some (some u) := by rw [List.getElem?_eq_getElem hi, gi]
      have item := P'.item false (i := i) (x := u) get
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at item
      obtain ⟨-, ρq, ρF, bits⟩ := item
      have b := bits (j / P.q) (fit' _ _ jm ρF)
      change _ = bit (rotate P.A) .X (P.q * (j / P.q) + j % P.q) ∧
        _ = bit (rotate P.B) .X (P.q * (j / P.q) + j % P.q) at b
      rw [dec] at b
      refine witness _ ρq (fun e => ux ?_) (fun e => uy ?_) (fit' _ _ jm ρF) b
      · have : i = 2 := by omega
        rw [this, get₂] at get
        exact (Option.some.inj (Option.some.inj get)).symm
      · have : i = 1 := by omega
        rw [this, get₁] at get
        exact (Option.some.inj (Option.some.inj get)).symm
    · obtain ⟨i, hi, gi⟩ := List.getElem_of_mem ((memS u).2 ⟨uvar, sn.symm ▸ uw⟩)
      have get : LS[i]? = some (some u) := by rw [List.getElem?_eq_getElem hi, gi]
      have item := P'.item true (i := i) (x := u) get
      simp only [↓reduceIte] at item
      obtain ⟨-, ρq, ρF, bits⟩ := item
      have age : j / P.q + 1 ≤ m := by
        have decn := Nat.div_add_mod n P.q
        rw [← hm] at decn
        rcases jm.lt_or_eq with h | h
        · omega
        · rw [h] at dec
          omega
      have le : P'.q * (j / P.q) + (P'.F + (2 * P.q + 1 + i)) ≤ span P'.A := by
        have := Nat.mul_le_mul_left P'.q age
        rw [mul_add, mul_one] at this
        rw [sP']
        omega
      have b := bits (j / P.q) le
      change _ = bit (rotate P.A) .X (P.q * (j / P.q) + j % P.q) ∧
        _ = bit (rotate P.B) .X (P.q * (j / P.q) + j % P.q) at b
      rw [dec] at b
      exact witness _ ρq (by omega) (by omega) le b
  have lt₁F : s₁ < P'.F - 1 := s₁F
  obtain ⟨qf', F', G', Q', hF', hG', M', w', pY', pX', ⟨hQ', sQ', pre'⟩,
    ⟨sF', sG', coFG', neFG', prim', M0', twoM'⟩, ⟨hN', wf', yw', xw', nep⟩, portD', portE', off',
    ⟨varY', varX'⟩, firstAge', undo'⟩ :=
    S'.exists_ports hP' lt' s₁q (by omega : 0 < s₂) (.inl s₁F) first' second' agree'
  -- the new exact divisor is divisible by the old one, in ages
  obtain ⟨e, fe⟩ := qf
  have fR : gridDivisor rD rE = P.q * e :=
    (turn_gridDivisor S.hD S.hE S.coequal).trans fe
  have eqf : P'.q * e ∣ gridDivisor S'.hD S'.hE := by
    refine dvd_gridDivisor fun j hj nz => ?_
    change j ≤ span D at hj
    change coeff j (ratio hD hE) ≠ 0 at nz
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · exact dvd_zero _
    obtain ⟨t, rfl⟩ : P'.q ∣ j := not_not.1 fun nd => nz (gg j hj nd)
    have tm : t ≤ m := by
      by_contra! c
      have := Nat.mul_le_mul_left P'.q (show m + 1 ≤ t by omega)
      rw [mul_add, mul_one] at this
      rw [sD, sP'] at hj
      omega
    rw [ratios] at nz
    have tn : P.q * t ≤ span (rotate S.D) := by
      have := Nat.mul_le_mul_left P.q tm
      have := Nat.div_add_mod n P.q
      rw [← hm] at this
      omega
    have d := gridDivisor_dvd (hA := rD) (hB := rE) (i := P.q * t)
      (Nat.mul_pos q0 (Nat.pos_of_mul_pos_left j0)) tn fun z => nz ((zeros t tm).2 z)
    rw [fR] at d
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mul_dvd_mul_left q0 d)
  -- hence no new port lies over the new minimum receiver
  have noMin (u : Label × ℕ) (ulab : u.1 = .Y)
      (uvar : (u.1, u.2 % P'.q) ∈ varying P'.A P'.B P'.q) (uw : u.2 ≤ w')
      (V : Diagram) (hV : IsConnectedSkew V) (sV : span V = M') (l : Label)
      (port : ∀ j ≤ M', bit S'.D u.1 (j * gridDivisor S'.hD S'.hE + u.2) = bit V l j) :
      u.2 % P'.q ≠ s₁ := by
    intro ur
    obtain ⟨c, hc⟩ := eqf.trans' dvd_rfl
    have ends01 : bit V l 0 = 1 ∧ bit V l M' = 0 := by
      have cw := closedWord_wordX_wordY hV
      subst sV
      cases l
      · change 1 - wordX V 0 = 1 ∧ 1 - wordX V (span V) = 0
        rw [cw.cap_zero.2, cw.cap_span.2]
        decide
      · exact ⟨cw.cap_zero.1, cw.cap_span.1⟩
    set t₀ := u.2 / P'.q with ht₀
    have ud : u.2 = P'.q * t₀ + s₁ := by rw [← ur, ht₀, Nat.div_add_mod]
    -- both ends of the port as positions of the old chart
    have old (j : ℕ) (hj : j ≤ M') :
        t₀ + j * (e * c) ≤ m ∧
          bit S.D .Y (P.q * (m - (t₀ + j * (e * c))) + r₂) = 1 - bit V l j := by
      set t := t₀ + j * (e * c) with ht
      have pos : j * gridDivisor S'.hD S'.hE + u.2 = P'.q * t + s₁ := by
        rw [hc, ud, ht]
        ring
      have le : P'.q * t + s₁ ≤ span D := by
        have := Nat.mul_le_mul_right (gridDivisor S'.hD S'.hE) hj
        have hs : span S'.D = M' * gridDivisor S'.hD S'.hE + w' :=
          (S'.spanD.trans hN')
        change span D = _ at hs
        omega
      have tm : t ≤ m := by
        by_contra! gt
        have := Nat.mul_le_mul_left P'.q (show m + 1 ≤ t by omega)
        rw [mul_add, mul_one] at this
        rw [sD, sP'] at le
        omega
      have val := port j hj
      rw [ulab, pos] at val
      change bit D .Y (P'.q * t + s₁) = bit V l j at val
      have eqD := blockD.1 .Y t s₁ (by omega) (sD ▸ le)
      have item : padBit (rotate S.D) P.q (2 * P.q + 1) LF .Y t s₁
          = bit (rotate S.D) .X (P.q * t + (n % P.q - r₂)) := padBit_item get₂
      have split : P.q * (m - t) + P.q * t = P.q * m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel tm]
      have decn := Nat.div_add_mod n P.q
      rw [← hm] at decn
      have le' := Nat.mul_le_mul_left P.q tm
      have fit : P.q * t + (n % P.q - r₂) ≤ n := by omega
      have back : n - (P.q * t + (n % P.q - r₂)) = P.q * (m - t) + r₂ := by omega
      refine ⟨tm, ?_⟩
      rw [eqD, item, bit_rotate S.hD (S.spanD.symm ▸ fit), S.spanD, ← hn, back] at val
      change 1 - bit S.D .Y (P.q * (m - t) + r₂) = bit V l j at val
      omega
    obtain ⟨-, z₀⟩ := old 0 (Nat.zero_le _)
    obtain ⟨tM, z₁⟩ := old M' le_rfl
    rw [ends01.1, zero_mul, add_zero] at z₀
    rw [ends01.2, sub_zero] at z₁
    rw [zero_mul, add_zero] at tM
    -- the two positions are in one class of the old chart, which no port occupies
    set k₀ := P.q * (m - (t₀ + M' * (e * c))) + r₂ with hk₀
    have far : P.q * (m - t₀) + r₂ = k₀ + f * (M' * c) := by
      have t₀m : t₀ ≤ m := by omega
      have : m - t₀ = m - (t₀ + M' * (e * c)) + M' * (e * c) := by omega
      rw [this, hk₀, fe]
      ring
    have f0 : 0 < f := Nat.zero_lt_of_lt wf
    have res : k₀ % f % P.q = r₂ := by
      rw [Nat.mod_mod_of_dvd _ (⟨e, fe⟩ : P.q ∣ f), hk₀, Nat.mul_add_mod,
        Nat.mod_eq_of_lt r₂q]
    have free (v : Label × ℕ) (nv : v.2 % P.q ≠ r₂) : (Label.Y, k₀ % f) ≠ v := fun eq =>
      nv (by rw [← eq]; exact res)
    obtain ⟨v, hv⟩ := off .Y (k₀ % f) (Nat.mod_lt _ f0) (free pY noMax.1) (free pX noMax.2)
    have inN : P.q * (m - t₀) + r₂ ≤ n := by
      have := Nat.mul_le_mul_left P.q (Nat.sub_le m t₀)
      have := Nat.div_add_mod n P.q
      rw [← hm] at this
      omega
    have v₀ := (hv (P.q * (m - t₀) + r₂) (by omega)
      (by rw [far, Nat.add_mul_mod_self_left])).1
    have v₁ := (hv k₀ (by omega) rfl).1
    omega
  have labY' : pY'.1 = .Y := (positions' _ varY').1
  have labX' : pX'.1 = .Y := (positions' _ varX').1
  have noY : pY'.2 % P'.q ≠ s₁ :=
    noMin pY' labY' varY' yw' F' hF' sF' .Y fun j hj => (portD' j hj).1
  have noX : pX'.2 % P'.q ≠ s₁ :=
    noMin pX' labX' varX' xw' F' hF' sF' .X fun j hj => (portD' j hj).2
  have odd₁' : Odd s₁ := by
    rw [Nat.odd_iff]
    omega
  have even₂' : Even s₂ := by
    rw [Nat.even_iff]
    omega
  exact false_of_no_port_over_minimum S' hP' below lt' s₁F (by omega) evenq' oF' odd₁' even₂'
    positions' ends' qf' hF' hG' hQ' sQ' pre' sF' sG' coFG' neFG' prim' M0' twoM' hN' wf' yw'
    xw' nep portD' portE' off' varY' varX' firstAge' undo' noY noX
    (port_off_receivers S' qf' hN' wf' off' diff')

end SkewExistenceAyb.PhaseCoords.SortForm
