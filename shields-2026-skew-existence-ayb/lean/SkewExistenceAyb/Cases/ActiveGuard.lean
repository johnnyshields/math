/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Box
import SkewExistenceAyb.Cases.Later
import SkewExistenceAyb.Layers.WholeLayerAnchor
import SkewExistenceAyb.Algebra.Age

/-!
# The old sites of the second reading (`eq:active-guard`)

For `n ≤ m` and after any common change of variable, the layer `V_s(I) = Y'_{I,n+s-I}` of cost
`s < m - n + v_Y` vanishes at the active sites of the first diagonal of `X` and on the residues
`z` modulo `p` with `s - (m - n) < z < v_Y`.  `Guard.active_guard` is the statement on two arrays
satisfying `eq:polarized`; `activeGuard_of_entry` is its instance on an entry of
`sec:consequences` with `n < m`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification Finset Function
  SkewExistenceAyb.Layers

/-- Two arrays with the data of `eq:active-guard`: skew, satisfying `eq:polarized` on the box of
side `m`, with lowest totals `m` and `n ≤ m`, the rows of `Y` below `v` vanishing, and the sites of
the first diagonal of `X` generating `p ℤ`. -/
structure Guard (X Y : ℕ → ℕ → HField) (m n v p : ℕ) : Prop where
  skX : ∀ i j, X i j = -X j i
  skY : ∀ i j, Y i j = -Y j i
  rowX : ∀ j, X 0 j = 0
  pol : ∀ a ≤ m, ∀ b ≤ m, ∀ c ≤ m,
    (∑ q ∈ range (b + 1), X a q * Y (b - q) c + ∑ q ∈ range (a + 1), X q b * Y c (a - q))
      + (∑ q ∈ range (c + 1), X b q * Y (c - q) a + ∑ q ∈ range (b + 1), X q c * Y a (b - q))
      + (∑ q ∈ range (a + 1), X c q * Y (a - q) b + ∑ q ∈ range (c + 1), X q a * Y b (c - q)) = 0
  belowX : ∀ i j, i + j < m → X i j = 0
  belowY : ∀ i j, i + j < n → Y i j = 0
  rows : ∀ i < v, ∀ j, Y i j = 0
  nm : n ≤ m
  v_pos : 0 < v
  room : m - n + v < p
  p_dvd : p ∣ m
  three : 3 * p ≤ m
  supp : ∀ x ≤ m, X x (m - x) ≠ 0 → p ∣ x
  gen : AddSubgroup.closure {z : ℤ | ∃ x ≤ m, X x (m - x) ≠ 0 ∧ (x : ℤ) = z} =
    AddSubgroup.zmultiples (p : ℤ)

namespace Guard

variable {X Y : ℕ → ℕ → HField} {m n v p : ℕ}

/-- `V_s(c) = Y_{c,n+s-c}`, zero when `c > n + s`. -/
noncomputable def layer (Y : ℕ → ℕ → HField) (n s c : ℕ) : HField := if c ≤ n + s then Y c (n +
    s - c) else 0

theorem layer_skew (G : Guard X Y m n v p) {s c : ℕ} (c' : c ≤ n + s) :
    layer Y n s c = -layer Y n s (n + s - c) := by
  rw [layer, layer, ite_eq_left c', ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self c', G.skY]

theorem layer_rows (G : Guard X Y m n v p) {s c : ℕ} (hc : c < v ∨ n + s < c + v) :
    layer Y n s c = 0 := by
  unfold layer
  split_ifs with c'
  swap
  · rfl
  rcases hc with hc | hc
  · exact G.rows c hc _
  · rw [G.skY, G.rows _ (by omega), neg_zero]

/-- One half of a cyclic coefficient of `eq:polarized` at total `m + n + s`, by layers. -/
theorem half (G : Guard X Y m n v p) {a b c s : ℕ} (am : a ≤ m) (bm : b ≤ m)
    (sum : a + b + c = m + n + s) :
    ∑ q ∈ range (b + 1), X a q * Y (b - q) c + ∑ q ∈ range (a + 1), X q b * Y c (a - q)
      = ∑ u ∈ range (s + 1),
          (X (m + u - b) b - X a (m + u - a)) * layer Y n (s - u) c := by
  have key : ∀ (L o : ℕ) (f : ℕ → HField), L ≤ m → (∀ q < o, f q = 0) →
      (∀ q ≤ L, o + s < q → f q = 0) →
      ∑ q ∈ range (L + 1), f q
        = ∑ u ∈ range (s + 1), if o + u ≤ L then f (o + u) else 0 := by
    intro L o f _ low high
    set g : ℕ → HField := fun q => if q ≤ L then f q else 0 with hg
    have e1 : ∑ q ∈ range (L + 1), f q = ∑ q ∈ range (o + (L + s + 1)), g q := by
      rw [← sum_subset (range_mono (show L + 1 ≤ o + (L + s + 1) by omega))]
      · exact sum_congr rfl fun q hq => (ite_eq_left (by
          have := mem_range.1 hq
          omega)).symm
      · intro q _ hq
        rw [mem_range] at hq
        exact ite_eq_right (by omega)
    have e2 : ∑ q ∈ range o, g q = 0 := sum_eq_zero fun q hq => by
      change (if q ≤ L then f q else 0) = 0
      rw [low q (mem_range.1 hq), ite_self]
    rw [e1, sum_range_add, e2, zero_add]
    symm
    refine sum_subset (range_mono (by omega)) fun u _ hu => ?_
    rw [mem_range] at hu
    change (if o + u ≤ L then f (o + u) else 0) = 0
    split_ifs with c'
    · exact high _ c' (by omega)
    · rfl
  have first : ∑ q ∈ range (b + 1), X a q * Y (b - q) c
      = ∑ u ∈ range (s + 1), -(X a (m + u - a) * layer Y n (s - u) c) := by
    rw [key b (m - a) _ bm (fun q hq => by rw [G.belowX _ _ (by omega), zero_mul])
      (fun q _ hq => by rw [G.belowY _ _ (by omega), mul_zero])]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    by_cases c1 : m - a + u ≤ b
    · rw [ite_eq_left c1, layer, ite_eq_left (show c ≤ n + (s - u) by omega),
        show m - a + u = m + u - a by omega, G.skY,
        show b - (m + u - a) = n + (s - u) - c by omega, mul_neg]
    · rw [ite_eq_right c1, layer, ite_eq_right (by omega), mul_zero, neg_zero]
  have second : ∑ q ∈ range (a + 1), X q b * Y c (a - q)
      = ∑ u ∈ range (s + 1), X (m + u - b) b * layer Y n (s - u) c := by
    rw [key a (m - b) _ am (fun q hq => by rw [G.belowX _ _ (by omega), zero_mul])
      (fun q _ hq => by rw [G.belowY _ _ (by omega), mul_zero])]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    by_cases c1 : m - b + u ≤ a
    · rw [ite_eq_left c1, layer, ite_eq_left (show c ≤ n + (s - u) by omega),
        show m - b + u = m + u - b by omega, show a - (m + u - b) = n + (s - u) - c by omega]
    · rw [ite_eq_right c1, layer, ite_eq_right (by omega), mul_zero]
  rw [first, second, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- The equation of `eq:polarized` at total `m + n + s` when the lower layers vanish at the three
sites. -/
theorem lowest_three (G : Guard X Y m n v p) {a b c s : ℕ} (am : a ≤ m) (bm : b ≤ m)
    (cm : c ≤ m) (sum : a + b + c = m + n + s)
    (la : ∀ s' < s, layer Y n s' a = 0) (lb : ∀ s' < s, layer Y n s' b = 0)
    (lc : ∀ s' < s, layer Y n s' c = 0) :
    (X a (m - a) + X b (m - b)) * layer Y n s c
      + (X b (m - b) + X c (m - c)) * layer Y n s a
      + (X c (m - c) + X a (m - a)) * layer Y n s b = 0 := by
  have one : ∀ a b c : ℕ, a ≤ m → b ≤ m → a + b + c = m + n + s →
      (∀ s' < s, layer Y n s' c = 0) →
      ∑ q ∈ range (b + 1), X a q * Y (b - q) c + ∑ q ∈ range (a + 1), X q b * Y c (a - q)
        = -((X a (m - a) + X b (m - b)) * layer Y n s c) := by
    intro a b c am bm sum lc
    rw [G.half am bm sum, sum_eq_single 0]
    · rw [Nat.add_zero, Nat.sub_zero, G.skX (m - b) b]
      ring
    · intro u hu u0
      rw [mem_range] at hu
      rw [lc (s - u) (by omega), mul_zero]
    · exact fun c' => absurd (mem_range.2 (by omega)) c'
  have pol := G.pol a am b bm c cm
  rw [one a b c am bm sum lc, one b c a bm cm (by omega) la,
    one c a b cm am (by omega) lb] at pol
  linear_combination -pol

/-- A function on the sites of one residue which is moved to itself by the active shifts is
constant. -/
theorem constant_of_shifts (G : Guard X Y m n v p) (g : ℕ → HField)
    (step : ∀ j k, j < m / p → k < m / p → X (p * j) (m - p * j) ≠ 0 →
      g k = g (if j ≤ k then k - j else k + m / p - j)) :
    ∀ k < m / p, g k = g 0 := by
  have p0 : 0 < p := by have := G.room; omega
  set M := m / p with hM
  have mM : p * M = m := Nat.mul_div_cancel' G.p_dvd
  have M3 : 3 ≤ M := (Nat.le_div_iff_mul_le p0).2 G.three
  have : NeZero M := ⟨by omega⟩
  set f : ZMod M → HField := fun z => g z.val with hf
  have X0 : X 0 (m - 0) = 0 := G.rowX _
  have Xm : X m (m - m) = 0 := by rw [G.skX, Nat.sub_self, G.rowX, neg_zero]
  have per : ∀ j < M, X (p * j) (m - p * j) ≠ 0 → Periodic f (-(j : ZMod M)) := by
    intro j jM ne z
    have zl := z.val_lt
    have e : (z + -(j : ZMod M)).val = if j ≤ z.val then z.val - j else z.val + M - j := by
      have : z + -(j : ZMod M)
          = ((if j ≤ z.val then z.val - j else z.val + M - j : ℕ) : ZMod M) := by
        split_ifs with c
        · rw [Nat.cast_sub c, ZMod.natCast_zmod_val]
          ring
        · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val]
          ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt]
      split_ifs <;> omega
    simp only [hf, e]
    exact (step j z.val jM zl ne).symm
  have top : ∀ w : ℤ, Periodic f (w : ZMod M) := by
    have sub : ∀ x : ℤ, x ∈ AddSubgroup.closure
        {z : ℤ | ∃ x ≤ m, X x (m - x) ≠ 0 ∧ (x : ℤ) = z} →
        ∃ w : ℤ, x = p * w ∧ Periodic f (w : ZMod M) := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨x, xm, ne, rfl⟩ := hy
        obtain ⟨j, rfl⟩ := G.supp x xm ne
        have jM : j < M := by
          have le : j ≤ M := Nat.le_of_mul_le_mul_left (mM.symm ▸ xm) p0
          refine lt_of_le_of_ne le fun c => ne ?_
          rw [c, mM]
          exact Xm
        refine ⟨j, by push_cast; ring, ?_⟩
        have := (per j jM ne).neg
        rw [neg_neg] at this
        rwa [Int.cast_natCast]
      | zero => exact ⟨0, by simp, fun z => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, rfl, pa⟩ := hx
        obtain ⟨b, rfl, pb⟩ := hy
        refine ⟨a + b, by ring, ?_⟩
        rw [Int.cast_add]
        exact pa.add_period pb
      | neg x _ hx =>
        obtain ⟨a, rfl, pa⟩ := hx
        refine ⟨-a, by ring, ?_⟩
        rw [Int.cast_neg]
        exact pa.neg
    intro w
    obtain ⟨w', e, per'⟩ := sub (p * w) (by
      rw [G.gen, Int.mem_zmultiples_iff]
      exact dvd_mul_right _ _)
    have : w = w' := mul_left_cancel₀ (by exact_mod_cast p0.ne') e
    rwa [this]
  intro k kM
  have := top k 0
  rw [zero_add] at this
  simpa only [hf, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt kM, ZMod.val_zero] using this

/-- **`eq:active-guard`.** -/
theorem active_guard (G : Guard X Y m n v p) :
    ∀ s < m - n + v, ∀ I ≤ m,
      (X I (m - I) ≠ 0 → layer Y n s I = 0) ∧
      ∀ z : ℤ, (p : ℤ) ∣ (I : ℤ) - z → (s : ℤ) - (m - n : ℕ) < z → z < v →
        layer Y n s I = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IH =>
  intro sH
  have p0 : 0 < p := by have := G.room; omega
  have nm := G.nm
  have room := G.room
  have v0 := G.v_pos
  set H := m - n with hH
  have mM : p * (m / p) = m := Nat.mul_div_cancel' G.p_dvd
  have M3 : 3 ≤ m / p := (Nat.le_div_iff_mul_le p0).2 G.three
  -- the lower layers
  have lower : ∀ c ≤ m, ∀ z : ℤ, (p : ℤ) ∣ (c : ℤ) - z → (s : ℤ) - H ≤ z → z < v →
      ∀ s' < s, layer Y n s' c = 0 := fun c cm z dz z1 z2 s' s's =>
    (IH s' s's (by omega) c cm).2 z dz (by omega) z2
  have lowerA : ∀ c ≤ m, X c (m - c) ≠ 0 → ∀ s' < s, layer Y n s' c = 0 := fun c cm ne s' s's =>
    (IH s' s's (by omega) c cm).1 ne
  have lowerm : ∀ s' < s, layer Y n s' m = 0 := fun s' s's => G.layer_rows (Or.inr (by omega))
  have atm : layer Y n s m = 0 := G.layer_rows (Or.inr (by omega))
  have at0 : layer Y n s 0 = 0 := G.layer_rows (Or.inl v0)
  have Xm : X m (m - m) = 0 := by rw [G.skX, Nat.sub_self, G.rowX, neg_zero]
  have compl : ∀ x ≤ m, X (m - x) (m - (m - x)) = -X x (m - x) := fun x xm => by
    rw [Nat.sub_sub_self xm, G.skX]
  have notdvd : ∀ c : ℕ, ∀ w : ℤ, (p : ℤ) ∣ (c : ℤ) - w → 0 < w ∨ w < 0 → -(p : ℤ) < w →
      w < p → c ≤ m → X c (m - c) = 0 := by
    intro c w dw w0 w1 w2 cm
    by_contra ne
    have := dvd_sub (Int.natCast_dvd_natCast.2 (G.supp c cm ne)) dw
    rw [show (c : ℤ) - ((c : ℤ) - w) = w by ring] at this
    have := Int.le_of_dvd (abs_pos.2 (by omega)) ((dvd_abs _ _).2 this)
    rcases abs_cases w with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  -- the residues off `p ℤ`
  have residues : ∀ z : ℤ, ¬(p : ℤ) ∣ z → (s : ℤ) - H < z → z < v →
      ∀ I ≤ m, (p : ℤ) ∣ (I : ℤ) - z → layer Y n s I = 0 := by
    intro z nz z1 z2
    -- translation by an old active site
    have shift : ∀ x I : ℕ, 0 < x → x < I → I ≤ m → X x (m - x) ≠ 0 →
        (p : ℤ) ∣ (I : ℤ) - z → layer Y n s I = layer Y n s (I - x) := by
      intro x I x0 xI Im ne dz
      have px : (p : ℤ) ∣ x := by exact_mod_cast G.supp x (by omega) ne
      have dz' : (p : ℤ) ∣ ((I - x : ℕ) : ℤ) - z := by
        rw [show ((I - x : ℕ) : ℤ) - z = (I : ℤ) - z - x by omega]
        exact dvd_sub dz px
      by_cases big : n + s < I - x
      · rw [layer, layer, ite_eq_right (by omega), ite_eq_right (by omega)]
      have pos : (s : ℤ) - H ≤ ((I - x : ℕ) : ℤ) := by
        rcases le_or_gt (s : ℤ) H with c | c
        · omega
        by_contra c'
        have d := dvd_sub (dvd_neg.2 dz') (dvd_zero (p : ℤ))
        rw [sub_zero, neg_sub] at d
        have := Int.le_of_dvd (by omega) d
        omega
      set c3 := n + s - (I - x) with hc3
      have c3m : c3 ≤ m := by omega
      have dc : (p : ℤ) ∣ (c3 : ℤ) - ((s : ℤ) - H - z) := by
        rw [show (c3 : ℤ) - ((s : ℤ) - H - z) = (m : ℤ) - (((I - x : ℕ) : ℤ) - z) by omega]
        exact dvd_sub (by exact_mod_cast G.p_dvd) dz'
      have l3 : ∀ s' < s, layer Y n s' c3 = 0 := by
        intro s' s's
        by_cases c : c3 ≤ n + s'
        swap
        · exact ite_eq_right c
        rw [G.layer_skew c]
        have J : n + s' - c3 = I - x - (s - s') := by omega
        have Jm : n + s' - c3 ≤ m := by omega
        rw [neg_eq_zero]
        refine (IH s' s's (by omega) _ Jm).2 (z - ((s : ℤ) - s')) ?_ (by omega) (by omega)
        rw [show ((n + s' - c3 : ℕ) : ℤ) - (z - ((s : ℤ) - s'))
          = ((I - x : ℕ) : ℤ) - z by omega]
        exact dz'
      have mx : X (m - x) (m - (m - x)) ≠ 0 := by
        rw [compl x (by omega)]
        exact neg_ne_zero.2 ne
      have eq := G.lowest_three (a := m - x) (b := I) (c := c3) (s := s) (Nat.sub_le _ _) Im c3m
        (by omega) (lowerA _ (Nat.sub_le _ _) mx) (lower I Im z dz z1.le z2) l3
      have aI : X I (m - I) = 0 := by
        by_contra c
        have := dvd_sub (Int.natCast_dvd_natCast.2 (G.supp I Im c)) dz
        rw [show (I : ℤ) - ((I : ℤ) - z) = z by ring] at this
        exact nz this
      have a3 : X c3 (m - c3) = 0 :=
        notdvd c3 ((s : ℤ) - H - z) dc (Or.inr (by omega)) (by omega) (by omega) c3m
      rw [aI, a3, add_zero, zero_add, zero_add, zero_mul, add_zero] at eq
      have : X (m - x) (m - (m - x)) * (layer Y n s c3 + layer Y n s I) = 0 := by
        linear_combination eq
      have sum := (mul_eq_zero.1 this).resolve_left mx
      have rf := G.layer_skew (s := s) (c := c3) (by omega)
      rw [show n + s - c3 = I - x by omega] at rf
      linear_combination sum - rf
    intro I Im dz
    -- the representatives of the residue
    set r : ℕ := (z % (p : ℤ)).toNat with hr
    have r0 := Int.emod_nonneg z (by omega : (p : ℤ) ≠ 0)
    have r1 := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < p)
    have rz : (p : ℤ) ∣ (r : ℤ) - z := by
      rw [hr, Int.toNat_of_nonneg r0, Int.emod_def]
      exact ⟨-(z / p), by ring⟩
    have rpos : 0 < r := by
      refine Nat.pos_of_ne_zero fun c => nz ?_
      rw [c] at rz
      simpa using rz
    have rp : r < p := by omega
    have site : ∀ k < m / p, r + p * k ≤ m ∧ (p : ℤ) ∣ ((r + p * k : ℕ) : ℤ) - z := by
      intro k kM
      constructor
      · have : p * (k + 1) ≤ p * (m / p) := Nat.mul_le_mul_left _ kM
        rw [mul_add, mul_one] at this
        omega
      · rw [show ((r + p * k : ℕ) : ℤ) - z = ((r : ℤ) - z) + p * k by push_cast; ring]
        exact dvd_add rz (dvd_mul_right _ _)
    set g : ℕ → HField := fun k => layer Y n s (r + p * k) with hg
    have cst := G.constant_of_shifts g (fun j k jM kM ne => by
      have j0 : 0 < j := by
        refine Nat.pos_of_ne_zero fun c => ne ?_
        rw [c, mul_zero]
        exact G.rowX _
      have pj : 0 < p * j := Nat.mul_pos p0 j0
      obtain ⟨sm, sz⟩ := site k kM
      split_ifs with c
      · have le : p * j ≤ p * k := Nat.mul_le_mul_left _ c
        have := shift (p * j) (r + p * k) pj (by omega) sm ne sz
        simp only [hg]
        rw [this, Nat.mul_sub, show r + p * k - p * j = r + (p * k - p * j) by omega]
      · -- use the complementary shift
        have le : p * j ≤ p * (m / p) := Nat.mul_le_mul_left _ jM.le
        have lt : p * k < p * j := Nat.mul_lt_mul_of_pos_left (by omega) p0
        have e : r + p * (k + m / p - j) = r + p * k + (m - p * j) := by
          rw [Nat.mul_sub, Nat.mul_add, mM]
          omega
        have mj : X (m - p * j) (m - (m - p * j)) ≠ 0 := by
          rw [compl _ (by omega)]
          exact neg_ne_zero.2 ne
        have kM' : k + m / p - j < m / p := by omega
        obtain ⟨sm', sz'⟩ := site _ kM'
        have := shift (m - p * j) (r + p * (k + m / p - j)) (by
          have : p * (j + 1) ≤ p * (m / p) := Nat.mul_le_mul_left _ jM
          rw [mul_add, mul_one] at this
          omega) (by omega) sm' mj sz'
        simp only [hg]
        rw [this, show r + p * (k + m / p - j) - (m - p * j) = r + p * k by omega])
    have zero : ∃ k < m / p, g k = 0 := by
      rcases lt_trichotomy z 0 with c | c | c
      · -- the top representative exceeds the total
        have rv : (r : ℤ) = z + p := by
          have : z % (p : ℤ) = z + p := by
            rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        refine ⟨m / p - 1, by omega, ?_⟩
        have e : r + p * (m / p - 1) = r + (m - p) := by
          rw [Nat.mul_sub, mM, mul_one]
        have pm : p ≤ m := le_trans (by omega) G.three
        simp only [hg, e]
        exact ite_eq_right (by omega)
      · exact absurd (c ▸ dvd_zero _) nz
      · have rv : (r : ℤ) = z := by
          have : z % (p : ℤ) = z := Int.emod_eq_of_lt c.le (by omega)
          omega
        refine ⟨0, by omega, ?_⟩
        simp only [hg, mul_zero, add_zero]
        exact G.layer_rows (Or.inl (by omega))
    obtain ⟨k₀, k₀M, gk⟩ := zero
    have I0 : (I : ℤ) % p = r := by
      have d : (p : ℤ) ∣ (I : ℤ) - r := by
        have := dvd_sub dz rz
        rwa [show (I : ℤ) - z - ((r : ℤ) - z) = (I : ℤ) - r by ring] at this
      have e : (r : ℤ) ≡ I [ZMOD p] := Int.modEq_iff_dvd.2 d
      have e' := Int.natCast_modEq_iff.1 e
      rw [Nat.ModEq, Nat.mod_eq_of_lt rp] at e'
      exact_mod_cast e'.symm
    have In : I % p = r := by exact_mod_cast I0
    have split : r + p * (I / p) = I := by
      rw [← In]
      exact Nat.mod_add_div I p
    have kM : I / p < m / p := by
      refine lt_of_le_of_ne (Nat.div_le_div_right Im) fun c => ?_
      rw [c, mM] at split
      omega
    have : g (I / p) = 0 := by rw [cst _ kM, ← cst _ k₀M, gk]
    simpa only [hg, split] using this
  -- the multiples of `p` before the cost `H`
  have multiples : s < H → ∀ i ≤ m / p, layer Y n s (p * i) = 0 := by
    intro c
    set W : ℕ → HField := fun i => if H ≤ p * i + s then layer Y n s (p * i + s - H) else 0 with hW
    set A : ℕ → HField := fun i => X (p * i) (m - p * i) with hA
    have pi : ∀ i < m / p, p * i + p ≤ m := fun i hi => by
      have : p * (i + 1) ≤ p * (m / p) := Nat.mul_le_mul_left _ hi
      rw [mul_add, mul_one] at this
      omega
    have refl : ∀ i < m / p, layer Y n s (m - p * i) = -W i := by
      intro i hi
      have := pi i hi
      simp only [hW]
      split_ifs with c'
      · rw [G.layer_skew (by omega)]
        congr 2
        omega
      · rw [neg_zero]
        exact ite_eq_right (by omega)
    have ages := age_eq_zero (K := HField) M3 (A := A) (W := W)
      (by simp only [hA, mul_zero]; exact G.rowX _)
      (by simp only [hW, mul_zero, zero_add]; exact ite_eq_right (by omega))
      (fun i i0 iM ne => by
        have := pi i iM
        have e : p * (m / p - i) = m - p * i := by rw [Nat.mul_sub, mM]
        simp only [hA] at ne ⊢
        rw [e, compl _ (by omega)]
        exact neg_ne_zero.2 ne)
      (by
        rw [eq_top_iff]
        rintro w -
        obtain ⟨y, rfl⟩ := ZMod.intCast_surjective w
        have sub : ∀ x : ℤ, x ∈ AddSubgroup.closure
            {z : ℤ | ∃ x ≤ m, X x (m - x) ≠ 0 ∧ (x : ℤ) = z} →
            ∃ u : ℤ, x = p * u ∧ (u : ZMod (m / p)) ∈ AddSubgroup.closure
              {z : ZMod (m / p) | ∃ i, i < m / p ∧ A i ≠ 0 ∧ (i : ZMod (m / p)) = z} := by
          intro x hx
          induction hx using AddSubgroup.closure_induction with
          | mem y hy =>
            obtain ⟨x, xm, ne, rfl⟩ := hy
            obtain ⟨j, rfl⟩ := G.supp x xm ne
            have jM : j < m / p := by
              have le : j ≤ m / p := Nat.le_of_mul_le_mul_left (mM.symm ▸ xm) p0
              refine lt_of_le_of_ne le fun c' => ne ?_
              rw [c', mM]
              exact Xm
            refine ⟨j, by push_cast; ring, AddSubgroup.subset_closure ⟨j, jM, ne, ?_⟩⟩
            rw [Int.cast_natCast]
          | zero => exact ⟨0, by simp, by simp⟩
          | add x y _ _ hx hy =>
            obtain ⟨a, rfl, pa⟩ := hx
            obtain ⟨b, rfl, pb⟩ := hy
            refine ⟨a + b, by ring, ?_⟩
            rw [Int.cast_add]
            exact add_mem pa pb
          | neg x _ hx =>
            obtain ⟨a, rfl, pa⟩ := hx
            refine ⟨-a, by ring, ?_⟩
            rw [Int.cast_neg]
            exact neg_mem pa
        obtain ⟨u, e, mem⟩ := sub (p * y) (by
          rw [G.gen, Int.mem_zmultiples_iff]
          exact dvd_mul_right _ _)
        have : y = u := mul_left_cancel₀ (by exact_mod_cast p0.ne') e
        rwa [this])
      (fun i j ij => by
        rcases Nat.eq_zero_or_pos (i + j) with z | pos
        · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
          have : W 0 = 0 := by
            simp only [hW, mul_zero, zero_add]
            exact ite_eq_right (by omega)
          rw [add_zero, this, mul_zero, mul_zero, add_zero]
        have i1 := pi i (by omega)
        have j1 := pi j (by omega)
        have ij1 := pi (i + j) ij
        have big : p ≤ p * (i + j) := Nat.le_mul_of_pos_right p pos
        have split : p * (i + j) = p * i + p * j := Nat.mul_add _ _ _
        set c3 := p * (i + j) + s - H with hc3
        have c3m : c3 ≤ m := by omega
        have dm : ∀ k, (p : ℤ) ∣ ((m - p * k : ℕ) : ℤ) - 0 := fun k => by
          rw [sub_zero]
          exact_mod_cast Nat.dvd_sub G.p_dvd (dvd_mul_right p k)
        have dc : (p : ℤ) ∣ (c3 : ℤ) - ((s : ℤ) - H) := by
          rw [show (c3 : ℤ) - ((s : ℤ) - H) = (p : ℤ) * ((i + j : ℕ) : ℤ) by
            rw [← Nat.cast_mul]
            omega]
          exact dvd_mul_right _ _
        have eq := G.lowest_three (a := m - p * i) (b := m - p * j) (c := c3) (s := s)
          (Nat.sub_le _ _) (Nat.sub_le _ _) c3m (by omega)
          (lower _ (Nat.sub_le _ _) 0 (dm i) (by omega) (by omega))
          (lower _ (Nat.sub_le _ _) 0 (dm j) (by omega) (by omega))
          (lower _ c3m _ dc le_rfl (by omega))
        have a3 : X c3 (m - c3) = 0 :=
          notdvd c3 ((s : ℤ) - H) dc (Or.inr (by omega)) (by omega) (by omega) c3m
        have wc : layer Y n s c3 = W (i + j) := by
          simp only [hW]
          rw [ite_eq_left (by omega)]
        rw [a3, compl _ (by omega), compl _ (by omega), refl i (by omega), refl j (by omega),
          wc] at eq
        simp only [hA]
        linear_combination -eq)
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [mul_zero]
      exact at0
    rcases eq_or_lt_of_le hi with rfl | iM
    · rw [mM]
      exact atm
    have iM' : m / p - i < m / p := by omega
    have := refl _ iM'
    rw [ages _ iM', neg_zero, Nat.mul_sub, mM] at this
    have le : p * i ≤ m := by have := pi i iM; omega
    rwa [Nat.sub_sub_self le] at this
  intro I Im
  constructor
  · intro ne
    obtain ⟨i, rfl⟩ := G.supp I Im ne
    have iM : i ≤ m / p := Nat.le_of_mul_le_mul_left (mM.symm ▸ Im) p0
    rcases lt_trichotomy s H with c | c | c
    · exact multiples c i iM
    · have eq := G.lowest_three (a := p * i) (b := m) (c := m - p * i) (s := s) Im le_rfl
        (Nat.sub_le _ _) (by omega) (lowerA _ Im ne) lowerm
        (lowerA _ (Nat.sub_le _ _) (by
          rw [compl _ Im]
          exact neg_ne_zero.2 ne))
      have rf := G.layer_skew (s := s) (c := p * i) (by omega)
      rw [show n + s - p * i = m - p * i by omega] at rf
      rw [Xm, compl _ Im, add_zero, zero_add, atm, mul_zero, add_zero] at eq
      have two : (2 : HField) * (X (p * i) (m - p * i) * layer Y n s (p * i)) = 0 := by
        linear_combination -eq + X (p * i) (m - p * i) * rf
      exact (mul_eq_zero.1 ((mul_eq_zero.1 two).resolve_left two_ne_zero)).resolve_left ne
    · by_cases big : n + s < p * i
      · exact ite_eq_right (by omega)
      have i0 : 0 < i := by
        refine Nat.pos_of_ne_zero fun z => ne ?_
        rw [z, mul_zero]
        exact G.rowX _
      have pi : p ≤ p * i := Nat.le_mul_of_pos_right p i0
      set c3 := n + s - p * i with hc3
      have c3m : c3 ≤ m := by omega
      have dc : (p : ℤ) ∣ (c3 : ℤ) - ((s : ℤ) - H) := by
        rw [show (c3 : ℤ) - ((s : ℤ) - H) = (m : ℤ) - ((p * i : ℕ) : ℤ) by omega]
        exact dvd_sub (by exact_mod_cast G.p_dvd) (by exact_mod_cast dvd_mul_right p i)
      have eq := G.lowest_three (a := p * i) (b := m) (c := c3) (s := s) Im le_rfl c3m (by omega)
        (lowerA _ Im ne) lowerm (lower _ c3m _ dc le_rfl (by omega))
      have a3 : X c3 (m - c3) = 0 :=
        notdvd c3 ((s : ℤ) - H) dc (Or.inl (by omega)) (by omega) (by omega) c3m
      have rf := G.layer_skew (s := s) (c := p * i) (by omega)
      rw [Xm, a3, add_zero, zero_add, zero_mul, add_zero, atm, mul_zero, add_zero] at eq
      rw [rf, (mul_eq_zero.1 eq).resolve_left ne, neg_zero]
  · intro z dz z1 z2
    by_cases pz : (p : ℤ) ∣ z
    · have z0 : z = 0 := by
        by_contra c
        have := Int.le_of_dvd (abs_pos.2 c) ((dvd_abs _ _).2 pz)
        rcases abs_cases z with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
      subst z0
      rw [sub_zero] at dz
      obtain ⟨i, rfl⟩ := Int.natCast_dvd_natCast.1 dz
      exact multiples (by omega) i (Nat.le_of_mul_le_mul_left (mM.symm ▸ Im) p0)
    · exact residues z pz z1 z2 I Im dz

end Guard

/-- `Guard` is satisfiable with a nonzero first diagonal (`m = n = 6`, `p = 2`, sites `2`, `4`);
the second array of this instance is zero. -/
example : Guard (fun i j => if i = 2 ∧ j = 4 then 1 else if i = 4 ∧ j = 2 then -1 else 0)
    (fun _ _ => 0) 6 6 1 2 where
  skX i j := by
    split_ifs <;> first | omega | simp
  skY _ _ := by simp
  rowX j := by simp
  pol _ _ _ _ _ _ := by simp
  belowX i j h := by
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  belowY _ _ _ := rfl
  rows _ _ _ := rfl
  nm := le_rfl
  v_pos := one_pos
  room := by omega
  p_dvd := by omega
  three := le_rfl
  supp x hx ne := by
    split_ifs at ne with h1 h2
    · omega
    · omega
    · exact absurd rfl ne
  gen := by
    refine le_antisymm ?_ ?_
    · rw [AddSubgroup.closure_le]
      rintro z ⟨x, hx, ne, rfl⟩
      rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
      split_ifs at ne with h1 h2
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
      · exact absurd rfl ne
    · rw [AddSubgroup.zmultiples_eq_closure, AddSubgroup.closure_le]
      rintro z rfl
      exact AddSubgroup.subset_closure ⟨2, by omega, by norm_num, rfl⟩

/-! ## On an entry of `sec:consequences` -/

/-- **The inequalities of `eq:higher-data`** at `n < m`: `q₀` divides `H = m - n`, `n` and `l`,
and `H + 2 t + q₀ ≤ l`. -/
theorem higherData_bounds {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l W) (tl : t < l) (q0l : q₀ ∣ l) :
    q₀ ∣ m - n ∧ q₀ ∣ n ∧ q₀ ≤ t ∧ m - n + 2 * t + q₀ ≤ l := by
  have p0 := LD.p_pos
  have l0 := LD.l_pos
  have lp : l ≤ p := Nat.le_of_dvd p0 LD.l_dvd
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have tn : t ≤ n := by
    by_contra c
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun z => data.activeY ?_
    rw [z]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_row _, rfl]
  have tn' : t < n := by
    refine lt_of_le_of_ne tn fun c => data.activeY ?_
    rw [c, Nat.sub_self]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have val : ∀ j : ℕ, j ≤ n → intList (diagList (ent h.turn.xM) n) j
      = ent h.turn.xM j (n - j) := fun j jn => by
    rw [intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, diagList, ite_eq_left jn]
  have nN := data.nN
  have mem : ∀ j : ℕ, j ≤ n → ent h.turn.xM j (n - j) ≠ 0 → q₀ ∣ j := by
    intro j jn ne
    have : (j : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) := by
      rw [← data.gcdY]
      refine AddSubgroup.subset_closure ?_
      rw [mem_support, val j jn]
      exact ne
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  have qt : q₀ ∣ t := mem t tn data.activeY
  have mirror : ent h.turn.xM (n - t) (n - (n - t)) ≠ 0 := by
    rw [Nat.sub_sub_self tn, h.turn.ent_skew]
    exact neg_ne_zero.2 data.activeY
  have qn : q₀ ∣ n := by
    have := Nat.dvd_add (mem (n - t) (Nat.sub_le _ _) mirror) qt
    rwa [Nat.sub_add_cancel tn] at this
  have qm : q₀ ∣ m := q0l.trans (LD.l_dvd.trans LD.p_dvd)
  have qH : q₀ ∣ m - n := Nat.dvd_sub qm qn
  have qle : q₀ ≤ t := Nat.le_of_dvd t0 qt
  refine ⟨qH, qn, qle, ?_⟩
  -- the values of the profile
  have shiftl : ∀ x y : ℤ, (l : ℤ) ∣ x - y → W x = W y := by
    intro x y ⟨k, hk⟩
    rw [show x = y + k * (l : ℤ) by rw [mul_comm]; omega]
    exact LD.least_periodic.int_mul k y
  have lm : (l : ℤ) ∣ m := by exact_mod_cast LD.l_dvd.trans LD.p_dvd
  have low : ∀ j : ℕ, 0 < j → j < t → W j = 0 := by
    intro j j0 jt
    have jp : j < p := by omega
    have e : intList (diagList (ent h.turn.xM) n) j = 0 := by
      rw [val j (by omega)]
      exact data.minY j jt
    by_cases pn : p ∣ n
    · rw [← (LD.grid pn).2 j (by omega) (by omega) (fun c => by
        have := Int.le_of_dvd (by omega) c
        omega)]
      exact e
    · rw [← LD.free pn j (by omega) (by omega)]
      exact e
  have blank : ∀ i : ℤ, -((m - n : ℕ) : ℤ) ≤ i → i ≤ 0 → W i = 0 := by
    intro i i1 i2
    rw [shiftl i (i + m) (by rw [show i - (i + m) = -(m : ℤ) by ring]; exact lm.neg_right)]
    exact LD.short nm _ (by omega) (by omega)
  have Wref : ∀ i : ℤ, W (-((m - n : ℕ) : ℤ) - i) = -W i := by
    intro i
    rw [← LD.odd i]
    refine shiftl _ _ ?_
    rw [show -((m - n : ℕ) : ℤ) - i - ((n : ℤ) - i) = -(m : ℤ) by omega]
    exact lm.neg_right
  have Wt : W t ≠ 0 := by
    by_cases pn : p ∣ n
    · rw [← (LD.grid pn).2 t (by omega) (by omega) (fun c => by
        have := Int.le_of_dvd (by omega) c
        omega), val t tn]
      exact data.activeY
    · rw [← LD.free pn t (by omega) (by omega), val t tn]
      exact data.activeY
  -- the representative of the reflected site
  set x : ℤ := (-((m - n : ℕ) : ℤ) - t) % l with hx
  have r0 := Int.emod_nonneg (-((m - n : ℕ) : ℤ) - t) (by omega : (l : ℤ) ≠ 0)
  have r1 := Int.emod_lt_of_pos (-((m - n : ℕ) : ℤ) - t) (by omega : (0 : ℤ) < l)
  have dx : (l : ℤ) ∣ x - (-((m - n : ℕ) : ℤ) - t) := by
    rw [hx, Int.emod_def]
    exact ⟨-((-((m - n : ℕ) : ℤ) - t) / l), by ring⟩
  have Wx : W x = -W t := by rw [shiftl _ _ dx, Wref]
  have Wxne : W x ≠ 0 := by
    rw [Wx]
    exact neg_ne_zero.2 Wt
  have x1 : (t : ℤ) ≤ x := by
    by_contra c
    rcases eq_or_lt_of_le r0 with e | e
    · exact Wxne (blank x (by omega) (by omega))
    · have := low x.toNat (by omega) (by omega)
      rw [Int.toNat_of_nonneg r0] at this
      exact Wxne this
  have x2 : x ≤ (l : ℤ) - (m - n : ℕ) - t := by
    by_contra c
    -- reflect into the blank below `t`
    have dy : (l : ℤ) ∣ x - (l : ℤ) - (-((m - n : ℕ) : ℤ) - ((l : ℤ) - (m - n : ℕ) - x)) := by
      rw [show x - (l : ℤ) - (-((m - n : ℕ) : ℤ) - ((l : ℤ) - (m - n : ℕ) - x)) = 0 by ring]
      exact dvd_zero _
    have e : W x = -W ((l : ℤ) - (m - n : ℕ) - x) := by
      rw [shiftl x (x - l) (by rw [sub_sub_cancel]), shiftl _ _ dy, Wref]
    refine Wxne (e.trans (neg_eq_zero.2 ?_))
    rcases le_or_gt ((l : ℤ) - (m - n : ℕ) - x) 0 with c' | c'
    · exact blank _ (by omega) c'
    · have := low ((l : ℤ) - (m - n : ℕ) - x).toNat (by omega) (by omega)
      rwa [Int.toNat_of_nonneg c'.le] at this
  have x3 : x ≠ t := by
    intro e
    have : W t = -W t := by
      conv_lhs => rw [← e, Wx]
    have two : (2 : HField) * W t = 0 := by linear_combination this
    exact Wt ((mul_eq_zero.1 two).resolve_left two_ne_zero)
  have qx : (q₀ : ℤ) ∣ x - t := by
    have ql : (q₀ : ℤ) ∣ l := by exact_mod_cast q0l
    have h1 := ql.trans dx
    have h2 : (q₀ : ℤ) ∣ -((m - n : ℕ) : ℤ) - 2 * t :=
      dvd_sub (dvd_neg.2 (by exact_mod_cast qH)) (dvd_mul_of_dvd_right (by exact_mod_cast qt) _)
    have := dvd_add h1 h2
    rwa [show x - (-((m - n : ℕ) : ℤ) - t) + (-((m - n : ℕ) : ℤ) - 2 * t) = x - t by ring] at this
  have := Int.le_of_dvd (by omega) qx
  omega

/-- What a common change of variable keeps: skewness, the zero rows, `eq:polarized` on the box of
the span, the two lowest totals, the rows of `Y` below `v` and the first diagonal of `X`. -/
theorem changed_keeps {F B : Diagram} {N m n Q t D q₀ v : ℕ} {h : Coequal F B N}
    (data : Entry h m n Q t D q₀) {X' Y' : ℕ → ℕ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (rows : ∀ i < v, ∀ j ≤ N, ent h.turn.xM i j = 0) :
    (∀ i j, X' i j = -X' j i) ∧ (∀ i j, Y' i j = -Y' j i) ∧ (∀ j, X' 0 j = 0) ∧
      (∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
        (∑ q ∈ range (b + 1), X' a q * Y' (b - q) c + ∑ q ∈ range (a + 1), X' q b * Y' c (a - q))
          + (∑ q ∈ range (c + 1), X' b q * Y' (c - q) a
            + ∑ q ∈ range (b + 1), X' q c * Y' a (b - q))
          + (∑ q ∈ range (a + 1), X' c q * Y' (a - q) b
            + ∑ q ∈ range (c + 1), X' q a * Y' b (c - q)) = 0) ∧
      (∀ i j, i + j < m → X' i j = 0) ∧ (∀ i j, i + j < n → Y' i j = 0) ∧
      (∀ i < v, ∀ j, Y' i j = 0) ∧ ∀ i j, i + j = m → X' i j = ent h.xM i j := by
  have mN := data.mN
  induction ch with
  | refl =>
    refine ⟨h.ent_skew, h.turn.ent_skew, fun j => ?_,
      fun a ha b hb c hc => h.polarized ha hb hc,
      fun i j c => data.vX i j (by omega) (by omega) c,
      fun i j c => data.vY i j (by have := data.nN; omega) (by have := data.nN; omega) c,
      fun i hi j => ?_, fun _ _ _ => rfl⟩
    · unfold ent
      split_ifs
      exacts [h.xM_zero_row _, rfl]
    · by_cases hj : j ≤ N
      · exact rows i hi j hj
      · exact dite_eq_right fun c => hj (by omega)
  | step θ r hr _ ih =>
    obtain ⟨sX, sY, rX, pol, bX, bY, rY, dX⟩ := ih
    have h0 := constantCoeff_shift θ r
    have h1 := coeff_one_shift θ hr
    refine ⟨substXY_skew _ _ sX, substXY_skew _ _ sY, substXY_row_zero _ _ rX,
      fun a ha b hb c hc => polarized_subst (φ := shift θ r) h0 _ _ pol ha hb hc,
      fun i j c => substXY_eq_zero bX c, fun i j c => substXY_eq_zero bY c,
      fun i hi j => substXY_row rY hi j, fun i j c => ?_⟩
    rw [substXY_diag h0 h1 bX c]
    exact dX i j c

/-- The first diagonal of `X` is unchanged. -/
theorem changed_diag {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}
    (data : Entry h m n Q t D q₀) {X' Y' : ℕ → ℕ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y') :
    ∀ x ≤ m, X' x (m - x) = ent h.xM x (m - x) := fun x xm => by
  have := (changed_keeps (v := 0) data ch (fun i hi => by omega)).2.2.2.2.2.2.2
  exact this _ _ (by omega)

/-- **The `Guard` of an entry** after any common change of variable. -/
theorem guard_of_changed {F B : Diagram} {N m n Q t D q₀ p l v : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m)
    {X' Y' : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y') (v0 : 0 < v)
    (rows : ∀ i < v, ∀ j ≤ N, ent h.turn.xM i j = 0) (Hv : m - n + v < p) :
    Guard X' Y' m n v p := by
  have mN := data.mN
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have p0 := LD.p_pos
  have pleQ : p ≤ Q := Nat.le_of_dvd Q0 pQ
  obtain ⟨sX, sY, rX, pol, bX, bY, rY, -⟩ := changed_keeps data ch rows
  have diag := changed_diag data ch
  have mem : ∀ x : ℕ, intList (diagList (ent h.xM) m) x ≠ 0 ↔ x ≤ m ∧ ent h.xM x (m - x) ≠ 0 := by
    intro x
    rw [intList, ite_eq_left (Int.natCast_nonneg x), Int.toNat_natCast, diagList]
    split_ifs with c
    · exact ⟨fun k => ⟨c, k⟩, fun k => k.2⟩
    · exact ⟨fun k => absurd rfl k, fun k => absurd k.1 c⟩
  exact
    { skX := sX
      skY := sY
      rowX := rX
      pol := fun a ha b hb c hc => pol a (by omega) b (by omega) c (by omega)
      belowX := bX
      belowY := bY
      rows := rY
      nm := nm.le
      v_pos := v0
      room := Hv
      p_dvd := LD.p_dvd
      three := by omega
      supp := fun x xm ne => by
        rw [diag x xm] at ne
        have : (x : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) :=
          LD.gen ▸ AddSubgroup.subset_closure (by
            rw [mem_support]
            exact (mem x).2 ⟨xm, ne⟩)
        exact_mod_cast Int.mem_zmultiples_iff.1 this
      gen := by
        rw [← LD.gen]
        congr 1
        ext z
        constructor
        · rintro ⟨x, xm, ne, rfl⟩
          rw [diag x xm] at ne
          exact (mem x).2 ⟨xm, ne⟩
        · intro hz
          rw [mem_support] at hz
          obtain ⟨x, rfl⟩ : ∃ x : ℕ, (x : ℤ) = z := by
            refine ⟨z.toNat, Int.toNat_of_nonneg (not_lt.1 fun c => hz ?_)⟩
            exact ite_eq_right (by omega)
          obtain ⟨xm, ne⟩ := (mem x).1 hz
          exact ⟨x, xm, by rwa [diag x xm], rfl⟩ }

/-- **`eq:active-guard` on an entry** with `n < m`: after any common change of variable, for any `v`
below which the rows of the second reading vanish. -/
theorem activeGuard_of_entry {F B : Diagram} {N m n Q t D q₀ p l v : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m) (tl : t < l)
    {X' Y' : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y') (v0 : 0 < v)
    (rows : ∀ i < v, ∀ j ≤ N, ent h.turn.xM i j = 0) :
    ∀ s < m - n + v, ∀ I ≤ m,
      (ent h.xM I (m - I) ≠ 0 ∨
        ∃ z : ℤ, (p : ℤ) ∣ (I : ℤ) - z ∧ (s : ℤ) - (m - n : ℕ) < z ∧ z < v) →
      Guard.layer Y' n s I = 0 := by
  have mN := data.mN
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have p0 := LD.p_pos
  have lp : l ≤ p := Nat.le_of_dvd p0 LD.l_dvd
  have pleQ : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have tn : t ≤ n := by
    by_contra c
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun z => data.activeY ?_
    rw [z]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_row _, rfl]
  have tn' : t < n := by
    refine lt_of_le_of_ne tn fun c => data.activeY ?_
    rw [c, Nat.sub_self]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have vt : v ≤ t := by
    by_contra c
    exact data.activeY (rows t (by omega) (n - t) (by have := data.nN; omega))
  -- the leading profile at `t`
  have val : intList (diagList (ent h.turn.xM) n) t = ent h.turn.xM t (n - t) := by
    rw [intList, ite_eq_left (Int.natCast_nonneg t), Int.toNat_natCast, diagList, ite_eq_left tn]
  have Wt : W t ≠ 0 := by
    by_cases pn : p ∣ n
    · rw [← (LD.grid pn).2 t (by omega) (by omega) (fun c => by
        have := Int.le_of_dvd (by omega) c
        omega), val]
      exact data.activeY
    · rw [← LD.free pn t (by omega) (by omega), val]
      exact data.activeY
  have Hp : m - n + t < p := by
    by_contra c
    have per : ∀ x y : ℤ, (p : ℤ) ∣ x - y → W x = W y := by
      intro x y ⟨k, hk⟩
      rw [show x = y + k * (p : ℤ) by rw [mul_comm]; omega]
      exact LD.periodic.int_mul k y
    have pm : (p : ℤ) ∣ m := by exact_mod_cast LD.p_dvd
    have zero : W ((m : ℤ) + p - (m - n : ℕ) - t) = 0 :=
      LD.short nm _ (by omega) (by omega)
    have : W ((n : ℤ) - t) = 0 := by
      rw [per ((n : ℤ) - t) ((m : ℤ) + p - (m - n : ℕ) - t) (by
        rw [show (n : ℤ) - t - ((m : ℤ) + p - (m - n : ℕ) - t) = -(p : ℤ) by omega]
        exact (dvd_refl _).neg_right)]
      exact zero
    rw [LD.odd] at this
    exact Wt (neg_eq_zero.mp this)
  have G := guard_of_changed data nm LD pQ room ch v0 rows (show m - n + v < p by omega)
  have diag := changed_diag data ch
  intro s sv I Im cond
  rcases cond with ne | ⟨z, dz, z1, z2⟩
  · exact (G.active_guard s sv I Im).1 (by rwa [diag I Im])
  · exact (G.active_guard s sv I Im).2 z dz z1 z2

end SkewExistenceAyb.Induction
