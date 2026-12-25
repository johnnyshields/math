/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CapInstance.Border
import SkewExistenceAyb.CapInstance.ClassGauge
import SkewExistenceAyb.Cases.CapAlign

/-!
# The leaves of width `b + c` (`subsec:cap-read`, `lem:two-caps`)

On a comparison with the leading cycle and the full lists at the center `η = c - a ≥ 0`, a matched
item of width `b + c` has both its gauges one through `c`, its intrinsic word has no positive item
of width `≥ b`, and its individual entries of reach at least `b` are those of the full extreme.
The same holds for the positive items of that width of the two end pieces.
-/

namespace SkewExistenceAyb.CapLeaf

open SkewExistenceAyb SkewGluing SkewRestorationClock SkewRestorationClock.Words
  SkewExistenceAyb.Layers SkewExistenceAyb.Placements SkewExistenceAyb.LeadingCycle
  SkewExistenceAyb.Induction.CapRead Finset
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N b c d a a₀ : ℕ} {h : Coequal F G N} {B : ZMod d → HField}
  {g : ℕ → ZMod b → HField}

/-- **The row gauge of a leaf is one through `c`.**  `corner` is the list at `v = i = w`, which
at `a = c` is an entry of the column `0`. -/
theorem leaf_nu (H : LeadingCycle h (c - a) b c d B) (L : FullLists h (c - a) b c g)
    (M : Matched (D := D) (D' := D') h a₀ (b + c)) (hda : d ∣ a₀) (a0 : 0 < a) (ac : a ≤ c)
    (cd : c < d) (corner : ∀ w, 0 < w → w ≤ c → h.rx w (c - a) = g w w) : ∀ s, 0 < s → s ≤ c →
coeff s (M.left.nu h.left) = 0 := by
  have b0 := H.pos
  have db := H.step_dvd
  have dle : d ≤ b := Nat.le_of_dvd b0 db
  have : NeZero b := ⟨by omega⟩
  have hlN : a₀ + (b + c) < N := h.span_left ▸ M.left.lt_span
  have ea : ((c - a : ℕ) : ZMod b) = c - a := Nat.cast_sub ac
  have lead : ∀ i, 1 ≤ i → i + (c - a) < N → h.rx i (i + (c - a)) = B i := fun i i1 iN =>
    H.values i i1 iN (fun e => by omega)
  have a1 : 1 ≤ a₀ := M.left.one_le
  have aZ : (a₀ : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hda
  -- the excluded position of the lists
  have free : ∀ w, w ≤ c → ∀ z < b, z + w < b + a → (w + a = b → z ≠ a) → ∀ x : ℕ,
      (w + a = b → b ∣ x → b ∣ z + w) → 1 ≤ z + w →
      ¬((c : ZMod b) - ((c - a : ℕ) : ZMod b) + w = 0 ∧ (x : ZMod b) = 0) := by
    rintro w wc z zb zw off x dvd zw1 ⟨h1, h2⟩
    rw [ea, sub_sub_cancel, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have e : a + w = b := by
      obtain ⟨q, hq⟩ := h1
      have q1 : q = 1 := by
        have p : 0 < q := Nat.pos_of_ne_zero fun z => by rw [z] at hq; omega
        have : q < 2 := by
          by_contra h3
          have := Nat.mul_le_mul_left b (show 2 ≤ q by omega)
          omega
        omega
      rw [q1] at hq
      omega
    obtain ⟨q, hq⟩ := dvd (by omega) h2
    have q1 : q = 1 := by
      have p : 0 < q := Nat.pos_of_ne_zero fun z => by rw [z] at hq; omega
      have : q < 2 := by
        by_contra h3
        have := Nat.mul_le_mul_left b (show 2 ≤ q by omega)
        omega
      omega
    rw [q1, mul_one] at hq
    exact off (by omega) (by omega)
  refine leaf_vanish (b := b) (d := d) (c := c) (a := a) (A := a₀) B g
    (fun s => coeff s (M.left.nu h.left)) db b0 cd ac hda (fun x => ?_) H.blank H.least ?_
  · have := H.odd x
    rwa [show ((c - a : ℕ) : ZMod d) = c - a from Nat.cast_sub ac, sub_sub_cancel] at this
  intro w w0 wc prev z zb zw off
  have cb : c < b := by omega
  -- only the offsets `0` and `w` contribute
  have only : ∀ T : ℕ → HField,
      ∑ s ∈ range (w + 1), coeff s (M.left.nu h.left) * T s
        = T 0 + coeff w (M.left.nu h.left) * T w := by
    intro T
    rw [sum_range_succ, sum_eq_single 0]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1,
        one_mul]
    · intro s hs s0
      rw [prev s (by omega) (mem_range.1 hs), zero_mul]
    · exact fun x => absurd (mem_range.2 w0) x
  -- the list of grade `w` at the position `x`
  have list : ∀ x y : ℕ, 1 ≤ x → x ≤ a₀ + z + w → w < x + (c - a) →
      y = x + (c - a) - w →
      (w + a = b → b ∣ x → b ∣ z + w) → 1 ≤ z + w → h.rx x y = g w x := by
    intro x y x1 xn xw hy dvd zw1
    rw [hy]
    exact L w (by omega) x x1 xw (by omega) (by omega)
      (free w wc z zb zw off x dvd zw1)
  -- `b ∣ a₀` in the exceptional case
  have ex : w + a = b → b ∣ a₀ := fun e => by
    have q : d = b := by
      obtain ⟨m, hm⟩ := db
      have : m < 2 := by
        by_contra h3
        have := Nat.mul_le_mul_left d (show 2 ≤ m by omega)
        omega
      have : 0 < m := Nat.pos_of_ne_zero fun z => by rw [z] at hm; omega
      have : m = 1 := by omega
      rw [this, mul_one] at hm
      exact hm.symm
    rwa [q] at hda
  have shift : ((a₀ + z + w : ℕ) : ZMod d) = ((z + w : ℕ) : ZMod d) := by
    rw [show a₀ + z + w = a₀ + (z + w) by omega, Nat.cast_add, aZ, zero_add]
  rcases Nat.eq_zero_or_pos z with rfl | z0
  · -- input zero
    have conj := M.kernel_conjugation_center H.reach (w := w) (by omega)
    rw [only (fun s => h.rx (a₀ + w) (a₀ + (c - a) + s))] at conj
    have right : ∑ s ∈ range w, coeff s (M.left.nu h.left) * h.rx (w - s) (c - a)
        = h.rx w (c - a) := by
      rw [sum_eq_single 0]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1,
          one_mul, Nat.sub_zero]
      · intro s hs s0
        rw [prev s (by omega) (mem_range.1 hs), zero_mul]
      · exact fun x => absurd (mem_range.2 w0) x
    rw [right, Nat.add_zero] at conj
    have v1 : h.rx (a₀ + w) (a₀ + (c - a)) = g w (a₀ + w : ℕ) :=
      list _ _ (by omega) (by omega) (by omega) (by omega)
        (fun e x => by rw [Nat.zero_add]; exact (Nat.dvd_add_right (ex e)).1 x) (by omega)
    have v2 : h.rx w (c - a) = g w (w : ℕ) := corner w w0 wc
    have v3 : h.rx (a₀ + w) (a₀ + (c - a) + w) = B (w : ℕ) := by
      rw [show a₀ + (c - a) + w = a₀ + w + (c - a) by omega,
        lead (a₀ + w) (by omega) (by omega), Nat.cast_add, aZ, zero_add]
    have v4 : h.rx a₀ (a₀ + (c - a)) = B (0 : ℕ) := by
      rw [lead a₀ a1 (by omega), aZ, Nat.cast_zero]
    rw [v1, v2, v3, v4] at conj
    simp only [Nat.add_zero, Nat.zero_add]
    linear_combination conj
  · have conj := M.kernel_conjugation H.reach (j := z) (w := w) z0 (by omega)
    rw [only (fun s => h.rx (a₀ + z + w) (a₀ + z + (c - a) + s)
      - h.rx (z + w - s) (z + (c - a)))] at conj
    rw [Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel] at conj
    have v1 : h.rx (a₀ + z + w) (a₀ + z + (c - a)) = g w (a₀ + z + w : ℕ) :=
      list _ _ (by omega) (by omega) (by omega) (by omega)
        (fun e x => by
          rw [Nat.add_assoc] at x
          exact (Nat.dvd_add_right (ex e)).1 x) (by omega)
    have v2 : h.rx (z + w) (z + (c - a)) = g w (z + w : ℕ) :=
      list _ _ (by omega) (by omega) (by omega) (by omega) (fun _ x => x) (by omega)
    have v3 : h.rx (a₀ + z + w) (a₀ + z + (c - a) + w) = B (z + w : ℕ) := by
      rw [show a₀ + z + (c - a) + w = a₀ + z + w + (c - a) by omega,
        lead (a₀ + z + w) (by omega) (by omega), shift]
    have v4 : h.rx z (z + (c - a)) = B (z : ℕ) := lead z z0 (by omega)
    rw [v1, v2, v3, v4] at conj
    exact conj

/-- **Both gauges of a leaf are one through `c`.** -/
theorem leaf_gauges (H : LeadingCycle h (c - a) b c d B) (L : FullLists h (c - a) b c g)
    (M : Matched (D := D) (D' := D') h a₀ (b + c)) (hda : d ∣ a₀) (a0 : 0 < a) (ac : a ≤ c)
    (cd : c < d) (corner : ∀ w, 0 < w → w ≤ c → h.rx w (c - a) = g w w) :
    (∀ s, 0 < s → s ≤ c → coeff s (M.left.nu h.left) = 0) ∧
      ∀ s, 0 < s → s ≤ c → coeff s (M.left.mu h.left) = 0 := by
  have hlN : a₀ + (b + c) < N := h.span_left ▸ M.left.lt_span
  have turned : d ∣ N - (a₀ + (b + c)) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlN.le, H.span_eq, Nat.cast_add, Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).2 hda, (ZMod.natCast_eq_zero_iff _ _).2 H.step_dvd,
      zero_add, zero_add, sub_self]
  refine ⟨leaf_nu H L M hda a0 ac cd corner, leaf_nu H.turn L.turn M.turn turned a0 ac cd
    fun w w0 wc => ?_⟩
  rw [h.rx_rot, corner w w0 wc]
  rfl

/-! ## The inside of a leaf -/

/-- **The intrinsic comparison of a leaf has the leading cycle of its parent.** -/
theorem leaf_cycle (H : LeadingCycle h (c - a) b c d B)
    (M : Matched (D := D) (D' := D') h a₀ (b + c)) (hda : d ∣ a₀) (a0 : 0 < a) (ac : a ≤ c) :
    LeadingCycle M.coequal (c - a) b c d B := by
  have hlN : a₀ + (b + c) < N := h.span_left ▸ M.left.lt_span
  have rD := M.reach_interior H.reach
  refine ⟨rD, H.lt_step, H.step_dvd, H.pos, ?_, fun i i1 il _ => ?_, H.blank, H.odd, H.least⟩
  · rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 H.step_dvd, zero_add]
  have parent : h.rx (a₀ + i) (a₀ + i + (c - a)) = B i := by
    have one : 1 ≤ a₀ := M.left.one_le
    rw [H.values (a₀ + i) (by omega) (by omega) (fun e => by omega), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).2 hda, zero_add]
  have block := M.block_eq H.reach (i := i) (c := i + (c - a)) (by omega) (by omega) (by omega)
  rw [show a₀ + (i + (c - a)) = a₀ + i + (c - a) by omega, parent, sum_eq_single i] at block
  rotate_left
  · intro p hp pi
    have := mem_range.1 hp
    rw [sum_eq_zero, mul_zero]
    intro t _
    rw [Coequal.rx_of_reach rD (by omega), zero_mul]
  · exact fun x => absurd (mem_range.2 (Nat.lt_succ_self _)) x
  rw [sum_eq_single 0, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1,
    (constantCoeff_nu M.left h.left).2, one_mul, mul_one, Nat.add_zero] at block
  · exact block.symm
  · intro t _ t0
    rw [Coequal.rx_of_reach rD (by omega), zero_mul]
  · exact fun x => absurd (mem_range.2 (Nat.succ_pos _)) x

/-- **No proper subitem of a leaf has width `≥ b`**: a positive item of the intrinsic word ending
inside it has width `< b`. -/
theorem leaf_no_subitem (H : LeadingCycle h (c - a) b c d B)
    (M : Matched (D := D) (D' := D') h a₀ (b + c)) (hda : d ∣ a₀) (a0 : 0 < a) (ac : a ≤ c)
    (cd : c < d) {a₁ l₁ : ℕ} {E : Diagram} (hE : ItemOf D a₁ l₁ E)
    (hpos : IsPositiveItem (wordX D) (wordY D) a₁ (a₁ + l₁)) (hin : a₁ + l₁ < b + c) :
    l₁ < b := by
  by_contra wide
  have dle : d ≤ b := Nat.le_of_dvd H.pos H.step_dvd
  have one := hpos.one_le
  have cl := ((leaf_cycle H M hda a0 ac).proper_alignment hE hpos (by omega)).2
  have := width_eq (l := l₁) H.step_dvd cd (by omega) (by omega) cl H.pos
  omega

/-- **The intrinsic entries of a leaf of reach `≥ b` vanish**: `[C_D]_{x, b+c-y} = 0` at
`x + y ≤ c`. -/
theorem leaf_interior (H : LeadingCycle h (c - a) b c d B)
    (M : Matched (D := D) (D' := D') h a₀ (b + c)) (hda : d ∣ a₀) (a0 : 0 < a) (ac : a ≤ c)
    (cd : c < d) {x y : ℕ} (hxy : x + y ≤ c) :
    ent (cM M.left.connected M.left.span_eq) x y = 0 := by
  have cb : c < b := lt_of_lt_of_le cd (Nat.le_of_dvd H.pos H.step_dvd)
  rcases Nat.eq_zero_or_pos x with rfl | x0
  · exact ent_cM_row_zero _ _ _
  rcases Nat.eq_zero_or_pos y with rfl | y0
  · exact ent_cM_col_zero _ _ _
  by_contra ne
  have ne' : ent (cM M.left.connected M.left.span_eq) x (b + c - (b + c - y)) ≠ 0 := by
    rwa [show b + c - (b + c - y) = y by omega]
  obtain ⟨a₁, b₁, h1, h2, item, hb⟩ := exists_item_of_cM_ne_zero M.left.connected
    M.left.span_eq (u := x) (v := b + c - y) x0 (by omega) (by omega) ne'
  obtain ⟨E, hE⟩ := exists_itemOf M.left.connected item hb
  have lt := item.lt
  have span : span D = b + c := M.left.span_eq
  have := leaf_no_subitem H M hda a0 ac cd hE
    (by rwa [show a₁ + (b₁ - a₁) = b₁ by omega]) (by omega)
  omega

/-- **Only the full extreme** (`lem:two-caps`, "a reach `≥ b` in the leaf"): the individual
entries of either word at the leaf positions `a₀ + x`, `a₀ + b + c - y` with `x + y ≤ c`, that is
of reach at least `b`, vanish except at `x = y = 0`, where they are `-1/χ_D`. -/
theorem leaf_full_extreme (H : LeadingCycle h (c - a) b c d B) (L : FullLists h (c - a) b c g)
    (M : Matched (D := D) (D' := D') h a₀ (b + c)) (hda : d ∣ a₀) (a0 : 0 < a) (ac : a ≤ c)
    (cd : c < d) (corner : ∀ w, 0 < w → w ≤ c → h.rx w (c - a) = g w w) {x y : ℕ}
    (hxy : x + y ≤ c) :
    ent (cM h.left h.span_left) (a₀ + x) (N - (a₀ + (b + c) - y))
        = (if x = 0 ∧ y = 0 then -(chi M.left.connected)⁻¹ else 0) ∧
      ent (cM h.right h.span_right) (a₀ + x) (N - (a₀ + (b + c) - y))
        = if x = 0 ∧ y = 0 then -(chi M.left.connected)⁻¹ else 0 := by
  have hlN : a₀ + (b + c) < N := h.span_left ▸ M.left.lt_span
  have cb : c < b := lt_of_lt_of_le cd (Nat.le_of_dvd H.pos H.step_dvd)
  obtain ⟨nu, mu⟩ := leaf_gauges H L M hda a0 ac cd corner
  have left : ent (cM h.left h.span_left) (a₀ + x) (N - (a₀ + (b + c) - y))
      = if x = 0 ∧ y = 0 then -(chi M.left.connected)⁻¹ else 0 := by
    rw [M.left.local_block h.left h.span_left (x := x) (y := y) (by omega) (by omega),
      sum_eq_single 0, sum_eq_single 0]
    · rw [leaf_interior H M hda a0 ac cd (x := 0) (y := 0) (by omega),
        ite_eq_left ⟨rfl, rfl⟩, Nat.sub_zero, Nat.sub_zero, zero_sub]
      have unit : ∀ (f : PowerSeries HField), PowerSeries.constantCoeff f = 1 →
          (∀ s, 0 < s → s ≤ c → coeff s f = 0) → ∀ s ≤ c,
            coeff s f = if s = 0 then 1 else 0 := by
        intro f f0 z s sc
        split_ifs with h0
        · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, f0]
        · exact z s (Nat.pos_of_ne_zero h0) sc
      rw [unit _ (constantCoeff_nu M.left h.left).1 nu x (by omega),
        unit _ (constantCoeff_nu M.left h.left).2 mu y (by omega)]
      by_cases x0 : x = 0 <;> by_cases y0 : y = 0 <;> simp [x0, y0]
    · intro q hq q0
      have := mem_range.1 hq
      rw [leaf_interior H M hda a0 ac cd (x := 0) (y := q) (by omega),
        ite_eq_right (fun e => q0 e.2), sub_zero, mul_zero]
    · exact fun e => absurd (mem_range.2 (Nat.succ_pos _)) e
    · intro p hp p0
      refine sum_eq_zero fun q hq => ?_
      have := mem_range.1 hp
      have := mem_range.1 hq
      rw [leaf_interior H M hda a0 ac cd (x := p) (y := q) (by omega),
        ite_eq_right (fun e => p0 e.1), sub_zero, mul_zero]
    · exact fun e => absurd (mem_range.2 (Nat.succ_pos _)) e
  refine ⟨left, ?_⟩
  have zero := H.reach.entry (i := a₀ + x) (j := a₀ + (b + c) - y) (by omega) (by omega)
  rw [h.ent_xM, sub_eq_zero] at zero
  rw [zero, left]

/-! ## The two end pieces -/

/-- **The leaves of the two end pieces** (`lem:two-caps`, "At `l' = b + c`"): a positive item
`[a₀, a₀ + b + c]` of `P` or of `Z^*` starts on `d ℤ`; both its gauges are one through `c`; its
intrinsic word has no positive item of width `≥ b`; and its entries of reach at least `b` are
those of the full extreme. -/
theorem cap_leaf {F G P Zs A X : Diagram} {N t : ℕ} {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f) (side : X = P ∨ X = Zs)
    (hA : ItemOf X a₀ (b + c) A)
    (hpos : IsPositiveItem (wordX X) (wordY X) a₀ (a₀ + (b + c))) :
    d ∣ a₀ ∧ ∃ hX : IsConnectedSkew X, ∃ sX : span X = t + c,
      ((∀ s, 0 < s → s ≤ c → coeff s (hA.nu hX) = 0) ∧
        ∀ s, 0 < s → s ≤ c → coeff s (hA.mu hX) = 0) ∧
      (∀ a₁ l₁ E, ItemOf A a₁ l₁ E → IsPositiveItem (wordX A) (wordY A) a₁ (a₁ + l₁) →
        a₁ + l₁ < b + c → l₁ < b) ∧
      ∀ x y, x + y ≤ c → ent (cM hX sX) (a₀ + x) (t + c - (a₀ + (b + c) - y))
        = if x = 0 ∧ y = 0 then -(chi hA.connected)⁻¹ else 0 := by
  have a0 := S.lists.pos
  have ac := S.lists.le
  have cd := S.lists.lt
  have db := S.lists.dvd
  have cb := S.cb
  have bt := S.bt
  have room := S.lists.room
  have b0 : 0 < b := by omega
  have dle : d ≤ b := Nat.le_of_dvd b0 db
  have : NeZero b := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  set Q := capPair S.cap with hQ
  -- the leading list on `ℤ / d`
  set B := SkewExistenceAyb.Induction.CapRead.lead d f with hB
  have leading : ∀ r : ZMod b, f 0 r = B (ZMod.castHom db (ZMod d) r) := by
    intro r
    have v : (ZMod.castHom db (ZMod d) r).val = r.val % d := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have e : r = ((r.val % d : ℕ) : ZMod b) + ((r.val / d : ℕ) : ZMod b) * (d : ZMod b) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, mul_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]
    rw [hB]
    unfold SkewExistenceAyb.Induction.CapRead.lead
    rw [v]
    conv_lhs => rw [e]
    exact S.lists.lead_period.nat_mul _ _
  have lift : ∀ x : ZMod d, ZMod.castHom db (ZMod d) (x.val : ZMod b) = x := fun x => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have eca : ((c : ZMod d) - ((c - a : ℕ) : ZMod d)) = a := by
    rw [Nat.cast_sub ac]
    ring
  have H : LeadingCycle Q (c - a) b c d B := by
    refine ⟨S.cap_reach, by omega, db, b0, ?_, fun i i1 iN _ => ?_, fun k k1 kc => ?_,
      fun x => ?_, fun p hp => ?_⟩
    · rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (db.trans S.dvd_t), zero_add]
    · have := S.cap_lists (v := 0) (i := i) b0 i1 (by omega) (by omega) (by omega)
        (fun e => by omega)
      rw [Nat.sub_zero] at this
      change SkewExistenceAyb.ent Q.xM i (t + c - (i + (c - a))) = _
      rw [this, leading, map_natCast]
    · have h1 := leading (-(k : ZMod b))
      have z := S.lists.lead_blank (-(k : ℤ)) (Or.inl ⟨by omega, by omega⟩)
      rw [Int.cast_neg, Int.cast_natCast] at z
      rw [z, map_neg, map_natCast] at h1
      exact h1.symm
    · rw [eca]
      have h1 := S.lists.reflect 0 b0 (x.val : ZMod b)
      rw [Nat.cast_zero, add_zero, leading, leading (x.val : ZMod b), map_sub, map_natCast,
        lift] at h1
      exact h1
    · have per : Function.Periodic (f 0) (p.val : ZMod b) := fun r => by
        rw [leading, leading r, map_add, lift]
        exact hp _
      have h1 := S.lists.lead_least _ per
      have pd := ZMod.val_lt p
      rw [ZMod.val_natCast_of_lt (by omega)] at h1
      exact (ZMod.val_eq_zero p).1 (Nat.eq_zero_of_dvd_of_lt h1 pd)
  have L : FullLists Q (c - a) b c f := by
    intro u ub i i1 ui iN ile om
    refine S.cap_lists ub i1 ile (by omega) iN fun e => om ⟨?_, ?_⟩
    · rw [Nat.cast_sub ac, show (c : ZMod b) - ((c : ZMod b) - a) + u = ((a + u : ℕ) : ZMod b) by
        push_cast; ring, show a + u = b by have := e.1; omega, ZMod.natCast_self]
    · exact (ZMod.natCast_eq_zero_iff _ _).2 e.2
  have corner : ∀ w, 0 < w → w ≤ c → Q.rx w (c - a) = f w w := by
    intro w w0 wc
    have := S.cap_lists (v := w) (i := w) (by omega) w0 (by omega) (by omega) (by omega)
      (fun e => by
        have := Nat.le_of_dvd w0 e.2
        omega)
    rw [show w + (c - a) - w = c - a by omega] at this
    exact this
  have one : ∀ {Y Z : Diagram} {k : Coequal Y Z (t + c)} {B : ZMod d → HField}
      {g : ℕ → ZMod b → HField}, LeadingCycle k (c - a) b c d B → FullLists k (c - a) b c g →
      (∀ w, 0 < w → w ≤ c → k.rx w (c - a) = g w w) →
      ∀ (hA : ItemOf Y a₀ (b + c) A),
      IsPositiveItem (wordX Y) (wordY Y) a₀ (a₀ + (b + c)) →
      d ∣ a₀ ∧ ((∀ s, 0 < s → s ≤ c → coeff s (hA.nu k.left) = 0) ∧
        ∀ s, 0 < s → s ≤ c → coeff s (hA.mu k.left) = 0) ∧
      (∀ a₁ l₁ E, ItemOf A a₁ l₁ E → IsPositiveItem (wordX A) (wordY A) a₁ (a₁ + l₁) →
        a₁ + l₁ < b + c → l₁ < b) ∧
      ∀ x y, x + y ≤ c → ent (cM k.left k.span_left) (a₀ + x) (t + c - (a₀ + (b + c) - y))
        = if x = 0 ∧ y = 0 then -(chi hA.connected)⁻¹ else 0 := by
    intro Y Z k B g H L corner hA hpos
    have da := (H.proper_alignment hA hpos (by omega)).1
    obtain ⟨A', M, -⟩ := k.reach_match_item H.reach hA hpos (by omega)
    exact ⟨da, leaf_gauges H L M da a0 ac cd corner,
      fun a₁ l₁ E hE hp hin => leaf_no_subitem H M da a0 ac cd hE hp hin,
      fun x y hxy => (leaf_full_extreme H L M da a0 ac cd corner hxy).1⟩
  rcases side with rfl | rfl
  · obtain ⟨da, rest⟩ := one H L corner hA hpos
    exact ⟨da, Q.left, Q.span_left, rest⟩
  · have H' : LeadingCycle Q.swap (c - a) b c d (-B) := by
      refine ⟨Q.vanish_swap H.reach, H.lt_step, H.step_dvd, H.pos, H.span_eq,
        fun i i1 iN om => ?_, fun k k1 kc => ?_, fun x => ?_, fun p hp => H.least p fun x => ?_⟩
      · have := H.values i i1 iN om
        change SkewExistenceAyb.ent Q.swap.xM i (t + c - (i + (c - a))) = _
        rw [Q.ent_swap]
        exact congrArg Neg.neg this
      · rw [Pi.neg_apply, H.blank k k1 kc, neg_zero]
      · rw [Pi.neg_apply, Pi.neg_apply, H.odd]
      · have := hp x
        rwa [Pi.neg_apply, Pi.neg_apply, neg_inj] at this
    have swapped : ∀ i j, Q.swap.rx i j = -Q.rx i j := fun i j => by
      change SkewExistenceAyb.ent Q.swap.xM i (t + c - j) = _
      rw [Q.ent_swap]
      rfl
    have L' : FullLists Q.swap (c - a) b c (-f) := fun u ub i i1 ui iN ile om => by
      rw [swapped, L u ub i i1 ui iN ile om]
      rfl
    have corner' : ∀ w, 0 < w → w ≤ c → Q.swap.rx w (c - a) = (-f) w w := fun w w0 wc => by
      rw [swapped, corner w w0 wc]
      rfl
    obtain ⟨da, rest⟩ := one H' L' corner' hA hpos
    exact ⟨da, Q.right, Q.swap.span_left, rest⟩

end SkewExistenceAyb.CapLeaf
