/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Stationarity
import SkewExistenceAyb.FullDiagonal.WordData
import SkewExistenceAyb.Boundary.Active

/-!
# The cells at the stable step

`subsec:full-read`, last paragraph.  With `P(g)`, no item of `F` wider than `g` and the cuts at
the first site `q`, each cell `(kg, kg+g)` is either a weak window of `F` or an aligned leaf of
width `g` whose two gauges are one through `g - 1`, so that its squares are those of the
intrinsic word.  `stationary_of_diag` then leaves only the diagonal entries.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix Finset

variable {N g H q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}

/-- The first site of a full first total is an active first site. -/
theorem activeFirst_of_entry {n t D q₀ : ℕ} (data : Entry h N n q t D q₀) (q0 : 0 < q) :
    ActiveFirst h q := by
  refine ⟨fun i j hij hj => data.vX _ _ (by omega) (Nat.sub_le _ _) (by omega), q0,
    fun i hi => data.minX i hi, data.activeX⟩

/-- The proper inverse separates before the terminal position. -/
theorem sep_pred {A : Diagram} (hA : IsConnectedSkew A) {L : ℕ} (hL : span A = L) :
    Sep hA hL (L - 1) := fun y x _ hx => by
  have e : x = Fin.last L := Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
  rw [e]
  exact (isProperInv_lM hA hL).col_eq_zero (x := Fin.last L) (by simp) y

/-- A positive item opening at `a` leaves no separation at `a`: its extreme entry is nonzero.
So an aligned leaf at a grid site is not bounded by a window of the word. -/
theorem not_sep_of_item {A D : Diagram} {a l L : ℕ} (I : ItemOf A a l D)
    (hA : IsConnectedSkew A) (hL : SkewGluing.span A = L) : ¬Sep hA hL a := by
  intro sep
  have hlt : a + l < L := hL ▸ I.lt_span
  have zero : SkewExistenceAyb.ent (cM hA hL) a (L - (a + l)) = 0 := by
    rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hL, Matrix.neg_apply, submatrix_apply, id_eq,
      neg_eq_zero, mul_apply]
    have hrev : (⟨L - (a + l), by omega⟩ : Fin (L + 1)).rev = ⟨a + l, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have one := I.one_le
    have len : 0 < l := by
      have := I.connected
      have := I.span_eq
      by_contra c
      exact absurd (SkewGluing.span_pos I.connected) (by omega)
    rw [hrev]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : a + l ≤ q.val
    swap
    · have : toep L (uS (isConnectedSkew_rotate hA))⁻¹ q ⟨a + l, by omega⟩ = 0 := by
        simp only [toep, of_apply]
        exact ite_eq_right fun h => hq h
      rw [this, mul_zero]
    rw [mul_apply, Finset.sum_eq_zero, zero_mul]
    intro p _
    by_cases hp : p.val ≤ a
    · rw [sep p q hp (by omega), mul_zero]
    · have : toep L (uS hA)⁻¹ ⟨a, by omega⟩ p = 0 := by
        simp only [toep, of_apply]
        exact ite_eq_right fun h => hp h
      rw [this, zero_mul]
  have row := I.opening_row hA hL (y := 0) (Nat.zero_le _)
  rw [Nat.sub_zero, zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (constantCoeff_nu I hA).2, one_mul, eq_comm, neg_eq_zero, inv_eq_zero] at row
  exact chi_ne_zero I.connected row

/-- The data of the reading at the stable step. -/
structure AtStable (g H q M : ℕ) (h : Coequal F B N)
    (hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0) : Prop where
  two : 2 ≤ g
  site : ActiveFirst h q
  dvd : g ∣ q
  span : N = M * g
  short : ShortItems F g
  /-- `P(g)`. -/
  same : ∀ T, 1 ≤ T → T ≤ g → ∀ y y' : ℤ, 0 ≤ y → y + T ≤ N → 0 ≤ y' → y' + T ≤ N →
    (y : ZMod g) = (y' : ZMod g) → ((y : ZMod g) ≠ 0 ∨ (y : ZMod g) + T ≠ 0) →
    entry h.turn hr T y = entry h.turn hr T y'

/-- `AtStable.same` from the conclusion of `reading_of_words`. -/
theorem same_of_reading (P : ∀ T, 1 ≤ T → T ≤ g → Same (dvd_refl g) N (entry h.turn hr) T) :
    ∀ T, 1 ≤ T → T ≤ g → ∀ y y' : ℤ, 0 ≤ y → y + T ≤ N → 0 ≤ y' → y' + T ≤ N →
      (y : ZMod g) = (y' : ZMod g) → ((y : ZMod g) ≠ 0 ∨ (y : ZMod g) + T ≠ 0) →
      entry h.turn hr T y = entry h.turn hr T y' := by
  intro T h1 h2 y y' a b c d e off
  refine P T h1 h2 y y' ⟨a, b⟩ ⟨c, d⟩ e ?_
  simpa only [ZMod.castHom_self, RingHom.id_apply] using off

namespace AtStable

variable (S : AtStable g H q M h hr)
include S

theorem bounds : g ≤ q ∧ q + g < N := by
  have := S.site.lag.1
  have := Nat.le_of_dvd S.site.pos S.dvd
  omega

omit S in
/-- The entry as the kernel of `F`. -/
theorem entry_cM {a T : ℕ} (ha : a + T ≤ N) :
    entry h.turn hr T a = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - (a + T)) := by
  have v : Valid N T (a : ℤ) := by unfold Valid; omega
  rw [entry_eq v, Int.toNat_natCast, Nat.sub_sub]

/-- **An interval with an end off the grid which meets the translate of a site vanishes**: moved
so that the grid site `jg` goes to `q`, it meets the cut there. -/
theorem vanish {a T j : ℕ} (h1 : 1 ≤ T) (hT : T ≤ g) (haj : a ≤ j * g) (hbj : j * g ≤ a + T)
    (hb : a + T ≤ N) (off : ¬g ∣ a ∨ ¬g ∣ a + T) :
    SkewExistenceAyb.ent (cM h.left h.span_left) a (N - (a + T)) = 0 := by
  obtain ⟨gq, room⟩ := S.bounds
  set a' := a + q - j * g with ha'
  have c0 : ∀ k : ℕ, g ∣ k → (k : ZMod g) = 0 := fun k hk => (ZMod.natCast_eq_zero_iff _ _).2 hk
  have e : (a' : ZMod g) = a := by
    rw [ha', Nat.cast_sub (by omega), Nat.cast_add, c0 q S.dvd, c0 _ (dvd_mul_left g j),
      add_zero, sub_zero]
  have move : entry h.turn hr T a = entry h.turn hr T a' := by
    refine S.same T h1 hT a a' (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [Int.cast_natCast, Int.cast_natCast, e]
    · rcases off with o | o
      · exact Or.inl (by rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact o)
      · refine Or.inr ?_
        rw [Int.cast_natCast, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
        exact o
  rw [← entry_cM (h := h) (hr := hr) hb, move, entry_cM (h := h) (hr := hr) (by omega)]
  obtain ⟨-, -, -, -, cq', cq, -, -⟩ := S.site.lag
  rcases hbj.lt_or_eq with lt | eq
  · exact cM_eq_zero_of_cut h.left h.span_left cq (by omega) (by omega) (by omega)
  · exact cM_eq_zero_of_cut h.left h.span_left cq' (by omega) (by omega) (by omega)

/-- An item meeting a grid site is an aligned leaf of width `g`. -/
theorem aligned {a b j : ℕ} (I : IsPositiveItem (wordX F) (wordY F) a b)
      (hb : b < SkewGluing.span F)
    (haj : a ≤ j * g) (hbj : j * g ≤ b) : g ∣ a ∧ b = a + g := by
  have short := S.short a b I hb
  have lt := I.lt
  have hN : b < N := h.span_left ▸ hb
  by_contra c
  obtain ⟨D, hD⟩ := exists_itemOf h.left I hb
  have off : ¬g ∣ a ∨ ¬g ∣ a + (b - a) := by
    by_contra o
    push Not at o
    refine c ⟨o.1, ?_⟩
    have := (Nat.dvd_add_right o.1).1 o.2
    have := Nat.le_of_dvd (by omega) this
    omega
  have z := S.vanish (hr := hr) (a := a) (T := b - a) (j := j) (by omega) short haj (by omega)
    (by omega) off
  have row := hD.opening_row h.left h.span_left (y := 0) (Nat.zero_le _)
  rw [Nat.sub_zero, z, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (constantCoeff_nu hD h.left).2, one_mul, eq_comm, neg_eq_zero, inv_eq_zero] at row
  exact chi_ne_zero hD.connected row

/-- **Each cell is weak or an aligned leaf.** -/
theorem cell_cases {k : ℕ} (hk : k < M) :
    (Sep h.left h.span_left (k * g) ∧ Sep h.left h.span_left (k * g + (g - 1)))
      ∨ ∃ D, ItemOf F (k * g) g D := by
  have g2 := S.two
  have hF := h.span_left
  have room : k * g + g ≤ N := by
    rw [S.span, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hk
  by_cases leaf : ∃ D, ItemOf F (k * g) g D
  · exact Or.inr leaf
  refine Or.inl ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [zero_mul]
      exact sep_zero _ _
    have kg : g ≤ k * g := Nat.le_mul_of_pos_left g k0
    by_cases c : IsCut F (k * g)
    · exact sep_of_isCut _ _ c
    have : k * g + 1 < N := by
      have := S.bounds
      by_contra hc
      omega
    obtain ⟨a, b, au, vb, I, bs⟩ := exists_covering_item h.left (u := k * g) (v := k * g + 1)
      (by omega) (by omega) (by omega) fun c' h1 h2 => by
        rw [show c' = k * g by omega]
        exact c
    obtain ⟨da, eb⟩ := S.aligned I bs au (by omega)
    have ak : a = k * g := by
      have d := Nat.dvd_sub (dvd_mul_left g k) da
      have := Nat.eq_zero_of_dvd_of_lt d (by omega)
      omega
    obtain ⟨D, hD⟩ := exists_itemOf h.left I bs
    exact absurd ⟨D, by rwa [show b - a = g by omega, ak] at hD⟩ leaf
  · have e : k * g + (g - 1) = (k + 1) * g - 1 := by rw [Nat.succ_mul]; omega
    have kM : (k + 1) * g ≤ N := by rwa [Nat.succ_mul]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with last | more
    · rw [e, show (k + 1) * g = N by rw [S.span, ← last]]
      exact sep_pred _ _
    have room2 : (k + 1) * g + g ≤ N := by
      rw [S.span, ← Nat.succ_mul (k + 1)]
      exact Nat.mul_le_mul_right _ more
    rw [e]
    have p1 : g ≤ (k + 1) * g := Nat.le_mul_of_pos_left g (Nat.succ_pos k)
    by_cases c : IsCut F ((k + 1) * g - 1)
    · exact sep_of_isCut _ _ c
    obtain ⟨a, b, au, vb, I, bs⟩ := exists_covering_item h.left (u := (k + 1) * g - 1)
      (v := (k + 1) * g) (by omega) (by omega) (by omega) fun c' h1 h2 => by
        rw [show c' = (k + 1) * g - 1 by omega]
        exact c
    obtain ⟨da, eb⟩ := S.aligned I bs (show a ≤ (k + 1) * g by omega) vb
    have ak : a = k * g := by
      have s : (k + 1) * g = k * g + g := Nat.succ_mul _ _
      have d := Nat.dvd_sub da (dvd_mul_left g k)
      have le : k * g ≤ a := by omega
      have := Nat.eq_zero_of_dvd_of_lt d (by omega)
      omega
    obtain ⟨D, hD⟩ := exists_itemOf h.left I bs
    exact absurd ⟨D, by rwa [show b - a = g by omega, ak] at hD⟩ leaf

/-- **Both gauges of an aligned leaf are one through `g - 1`**, paid by the contacts at the two
grid ends. -/
theorem leaf_gauges {k : ℕ} {D : Diagram} (L : ItemOf F (k * g) g D) :
    (∀ y, 0 < y → y < g → PowerSeries.coeff y (L.mu h.left) = 0) ∧
      ∀ z, 0 < z → z < g → PowerSeries.coeff z (L.nu h.left) = 0 := by
  have hlt : k * g + g < N := h.span_left ▸ L.lt_span
  have χ0 := inv_ne_zero (chi_ne_zero L.connected)
  have kgdvd : g ∣ k * g := dvd_mul_left g k
  have short : ∀ s, 0 < s → s < g → ¬g ∣ k * g + s := fun s s0 sg c => by
    have := Nat.le_of_dvd s0 ((Nat.dvd_add_right kgdvd).1 c)
    omega
  have mu : ∀ y, 0 < y → y < g → PowerSeries.coeff y (L.mu h.left) = 0 := by
    intro y y0 yg
    have row := L.opening_row h.left h.span_left (y := y) (by omega)
    rw [show k * g + g - y = k * g + (g - y) by omega,
      S.vanish (hr := hr) (j := k) (by omega) (by omega) le_rfl (by omega) (by omega)
        (Or.inr (short _ (by omega) (by omega))), eq_comm, neg_eq_zero] at row
    exact (mul_eq_zero.1 row).resolve_right χ0
  have nu : ∀ z, 0 < z → z < g → PowerSeries.coeff z (L.nu h.left) = 0 := by
    intro z z0 zg
    have col := L.closing_col h.left h.span_left (x := z) (by omega)
    have v := S.vanish (hr := hr) (a := k * g + z) (T := g - z) (j := k + 1) (by omega) (by omega)
      (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) (by omega)
      (Or.inl (short z z0 zg))
    rw [show k * g + z + (g - z) = k * g + g by omega] at v
    rw [v, eq_comm, neg_eq_zero] at col
    exact (mul_eq_zero.1 col).resolve_right χ0
  exact ⟨mu, nu⟩

/-- **The squares of an aligned leaf are intrinsic**: both gauges are one through `g - 1`, paid
by the contacts at the two grid ends. -/
theorem leaf_entries {k : ℕ} {D : Diagram} (L : ItemOf F (k * g) g D) {x j : ℕ} (x0 : 0 < x)
    (xg : x < g) (j0 : 0 < j) (jg : j < g) :
    SkewExistenceAyb.ent (cM L.connected L.span_eq) x (g - j)
      = SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + x) (N - (k * g + j)) := by
  have hlt : k * g + g < N := h.span_left ▸ L.lt_span
  obtain ⟨mu, nu⟩ := S.leaf_gauges L
  have one := constantCoeff_nu L h.left
  have block := L.local_block h.left h.span_left (x := x) (y := g - j) (by omega) (by omega)
  rw [show k * g + g - (g - j) = k * g + j by omega] at block
  rw [block, Finset.sum_eq_single x, Finset.sum_eq_single (g - j)]
  · rw [Nat.sub_self, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, one.1, one.2,
      ite_eq_right (by omega), sub_zero, one_mul, one_mul]
  · intro p hp hne
    have := Finset.mem_range.1 hp
    rw [mu _ (by omega) (by omega), mul_zero, zero_mul]
  · simp
  · intro p hp hne
    have := Finset.mem_range.1 hp
    refine Finset.sum_eq_zero fun p' _ => ?_
    rw [nu _ (by omega) (by omega), zero_mul, zero_mul]
  · simp

/-- **Each cell is a window of some word** with the labels, the entries and the lower units of
`F`: of `F` itself for a weak cell, of the intrinsic word for a leaf. -/
theorem cell_data {k : ℕ} (hk : k < M) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E) (L : ℕ) (hL : SkewGluing.span E = L)
      (s : ℕ) (_ : Window hE hL s (g - 1)),
      (∀ a, 0 < a → a < g → s + a < L ∧ wordX E (s + a) = wordX F (k * g + a) ∧
        wordY E (s + a) = wordY F (k * g + a)) ∧
      (∀ a b, 0 < a → a < g → 0 < b → b < g →
        SkewExistenceAyb.ent (cM hE hL) (s + a) (L - (s + b))
          = SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + b))) ∧
      CommonUnits hE h.left (g - 1) ∧
      ∀ a b y, IsPositiveItem (wordX E) (wordY E) a b → b < SkewGluing.span E → 0 < y → y < g →
        a ≤ s + y → s + y ≤ b → s < a ∧ b < s + g := by
  have g2 := S.two
  have room : k * g + g ≤ N := by
    rw [S.span, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hk
  rcases S.cell_cases hk with ⟨l, r⟩ | ⟨D, hD⟩
  · refine ⟨F, h.left, N, h.span_left, k * g, ⟨by omega, l, r⟩,
      fun a _ ag => ⟨by omega, rfl, rfl⟩, fun _ _ _ _ _ _ => rfl,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun a b y I bs y0 yg ay yb => ?_⟩
    -- an item meeting a grid site would be a leaf, which leaves no separation there
    have noleaf : ∀ j, a ≤ j * g → j * g ≤ b → a = k * g ∨ a + g = k * g := by
      intro j h1 h2
      obtain ⟨da, eb⟩ := S.aligned I bs h1 h2
      have d : g ∣ k * g := dvd_mul_left g k
      have hN : b < N := h.span_left ▸ bs
      obtain ⟨u, hu⟩ := da
      have e1 : u * g < (k + 1) * g := by
        rw [Nat.add_mul, Nat.one_mul, mul_comm u]; omega
      have e2 : k * g < (u + 2) * g := by
        rw [Nat.add_mul, mul_comm u]; omega
      have c1 := Nat.lt_of_mul_lt_mul_right e1
      have c2 := Nat.lt_of_mul_lt_mul_right e2
      rcases (show u = k ∨ u + 1 = k by omega) with c | c
      · exact Or.inl (by rw [hu, c, mul_comm])
      · exact Or.inr (by rw [hu, ← c, Nat.add_mul, Nat.one_mul, mul_comm])
    have leafsep : ∀ j, a = j * g → ¬Sep h.left h.span_left (j * g) := by
      intro j e sep
      have da : g ∣ a := e ▸ dvd_mul_left g j
      obtain ⟨da', eb⟩ := S.aligned I bs (j := j) (by omega) (by have := I.lt; omega)
      obtain ⟨D, hD⟩ := exists_itemOf h.left I bs
      exact not_sep_of_item hD h.left h.span_left (e ▸ sep)
    have inner : ∀ j, a ≤ j * g → j * g ≤ b → False := by
      intro j h1 h2
      rcases noleaf j h1 h2 with c | c
      · exact leafsep k c l
      · have k0 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with e | e
          · subst e; rw [Nat.zero_mul] at c; omega
          · exact e
        have eb := (S.aligned I bs h1 h2).2
        omega
    constructor
    · by_contra c
      exact inner k (by omega) (by omega)
    · by_contra c
      exact inner (k + 1) (by rw [Nat.add_mul, Nat.one_mul]; omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega)
  · refine ⟨D, hD.connected, g, hD.span_eq, 0, ⟨by omega, sep_zero _ _, ?_⟩,
      fun a a0 ag => ?_, fun a b a0 ag b0 bg => ?_, ?_,
      fun a b y I bs _ _ _ _ => ⟨by have := I.one_le; omega, by
        rw [zero_add]; exact hD.span_eq ▸ bs⟩⟩
    · rw [zero_add]
      exact sep_pred _ _
    · rw [zero_add]
      exact ⟨ag, hD.wordX_eq a (by omega), hD.wordY_eq a (by omega)⟩
    · rw [zero_add, zero_add]
      exact S.leaf_entries hD a0 ag b0 bg
    obtain ⟨mu, nu⟩ := S.leaf_gauges hD
    have same : ∀ {E E' : Diagram} (hE : IsConnectedSkew E) (hE' : IsConnectedSkew E')
        (v : PowerSeries HField), v = uS hE * (uS hE')⁻¹ → PowerSeries.constantCoeff v = 1 →
        (∀ y, 0 < y → y < g → PowerSeries.coeff y v = 0) → ∀ m < g - 1, uA hE m = uA hE' m := by
      intro E E' hE hE' v ev v1 vz m hm
      have u0 : PowerSeries.constantCoeff (uS hE') ≠ 0 := constantCoeff_uS _
      have prod : uS hE = v * uS hE' := by
        rw [ev, mul_assoc, PowerSeries.inv_mul_cancel _ u0, mul_one]
      have c : PowerSeries.coeff m (uS hE) = PowerSeries.coeff m (uS hE') := by
        rw [prod, PowerSeries.coeff_mul, Finset.sum_eq_single (0, m)]
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, v1, one_mul]
        · intro p hp ne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have p0 : p.1 ≠ 0 := fun e => ne (Prod.ext e (by change p.2 = m; omega))
          rw [vz p.1 (Nat.pos_of_ne_zero p0) (by omega), zero_mul]
        · simp
      simpa only [uS, PowerSeries.coeff_mk] using c
    have one := constantCoeff_nu hD h.left
    exact ⟨same hD.connected h.left _ rfl one.1 nu,
      same (isConnectedSkew_rotate hD.connected) (isConnectedSkew_rotate h.left) _ rfl one.2 mu⟩

/-- **The diagonal entries are all that is left** (`subsec:full-read`): if they agree on the
cells, both labels at `kg + a` are independent of `k`. -/
theorem stationary_of_diag
    (diag : ∀ k < M, ∀ a, 0 < a → a < g →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + a))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - a)) :
    StationaryPrivate F g := by
  have g2 := S.two
  have hF := h.span_left
  have cell : ∀ k < M, k * g + g ≤ N := fun k hk => by
    rw [S.span, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hk
  -- the entries of the cells agree
  have cells : ∀ k < M, ∀ a b, 0 < a → a < g → 0 < b → b < g → a ≤ b →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + b))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - b) := by
    intro k hk a b a0 ag b0 bg ab
    rcases eq_or_lt_of_le ab with rfl | lt
    · exact diag k hk a a0 ag
    have room := cell k hk
    have gN := cell 0 (by omega)
    rw [zero_mul, zero_add] at gN
    have off : ((a : ℤ) : ZMod g) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun c => by
        have := Nat.le_of_dvd a0 c
        omega
    have cast : (((k * g + a : ℕ) : ℤ) : ZMod g) = ((a : ℤ) : ZMod g) := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    have same := S.same (b - a) (by omega) (by omega) (k * g + a : ℕ) (a : ℤ) (by omega)
      (by omega) (by omega) (by omega) cast (Or.inl (by rwa [cast]))
    rw [entry_cM (h := h) (hr := hr) (by omega), entry_cM (h := h) (hr := hr) (by omega),
      show k * g + a + (b - a) = k * g + b by omega, show a + (b - a) = b by omega] at same
    exact same
  have data := fun k (hk : k < M) => S.cell_data hk
  intro ℓ a k a0 ag hk
  have kM : k < M := by
    refine lt_of_mul_lt_mul_right (lt_of_lt_of_le (show k * g < k * g + a by omega) ?_)
      (Nat.zero_le g)
    rwa [hF, S.span] at hk
  have M0 : 0 < M := by omega
  obtain ⟨E, hE, L, hL, s, w, words, ker, -, -⟩ := data k kM
  obtain ⟨E₀, hE₀, L₀, hL₀, s₀, w₀, words₀, ker₀, -, -⟩ := data 0 M0
  have eq := masks_of_visible w w₀ fun i j hij => by
    change SkewExistenceAyb.ent (cM hE hL) (s + 1 + i.val) (L - (s + 1 + j.val))
      = SkewExistenceAyb.ent (cM hE₀ hL₀) (s₀ + 1 + i.val) (L₀ - (s₀ + 1 + j.val))
    have hi := i.isLt
    have hj := j.isLt
    have := Fin.le_def.1 hij
    have c := cells k kM (1 + i.val) (1 + j.val) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have r1 := ker (1 + i.val) (1 + j.val) (by omega) (by omega) (by omega) (by omega)
    have r0 := ker₀ (1 + i.val) (1 + j.val) (by omega) (by omega) (by omega) (by omega)
    rw [zero_mul, zero_add, zero_add] at r0
    simp only [add_assoc s, add_assoc s₀]
    rw [r1, r0, c]
  set i : Fin (g - 1) := ⟨a - 1, by omega⟩ with hi
  have p : (pos w i).val = s + a := by rw [pos_val]; change s + 1 + (a - 1) = _; omega
  have p0 : (pos w₀ i).val = s₀ + a := by rw [pos_val]; change s₀ + 1 + (a - 1) = _; omega
  obtain ⟨lt, wx, wy⟩ := words a a0 ag
  obtain ⟨lt₀, wx₀, wy₀⟩ := words₀ a a0 ag
  rw [zero_mul, zero_add] at wx₀ wy₀
  have mS : (wordY E (s + a) = 1 ↔ wordY E₀ (s₀ + a) = 1) := by
    have h1 : (i ∈ Slab.wS w) ↔ (i ∈ Slab.wS w₀) := by rw [eq.1]
    have m : ∀ (E : Diagram) (hE : IsConnectedSkew E) (L : ℕ) (hL : SkewGluing.span E = L) (t : ℕ)
        (v : Window hE hL t (g - 1)) (q : ℕ), (pos v i).val = q → q < L →
        (i ∈ Slab.wS v ↔ wordY E q = 1) := by
      intro E hE L hL t v q hq hqL
      unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, hq]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    rwa [m _ _ _ _ _ w _ p lt, m _ _ _ _ _ w₀ _ p0 lt₀] at h1
  have mP : (wordX E (s + a) = 1 ↔ wordX E₀ (s₀ + a) = 1) := by
    have h1 : (i ∈ Slab.wP w) ↔ (i ∈ Slab.wP w₀) := by rw [eq.2]
    have m : ∀ (E : Diagram) (hE : IsConnectedSkew E) (L : ℕ) (hL : SkewGluing.span E = L) (t : ℕ)
        (v : Window hE hL t (g - 1)) (q : ℕ), (pos v i).val = q → q < L →
        (i ∈ Slab.wP v ↔ wordX E q = 1) := by
      intro E hE L hL t v q hq hqL
      unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, hq]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
    rwa [m _ _ _ _ _ w _ p lt, m _ _ _ _ _ w₀ _ p0 lt₀] at h1
  rw [wx, wx₀] at mP
  rw [wy, wy₀] at mS
  have cw := closedWord_wordX_wordY h.left
  have room := cell k kM
  have gN := cell 0 M0
  rw [zero_mul, zero_add] at gN
  have bin := cw.binary (k * g + a) (by omega) (by omega)
  have bin0 := cw.binary a a0 (by omega)
  cases ℓ
  · change wordX F (k * g + a) = wordX F a
    rcases bin.1 with h | h <;> rcases bin0.1 with h' | h' <;> simp [h, h'] at mP ⊢
  · change wordY F (k * g + a) = wordY F a
    rcases bin.2 with h | h <;> rcases bin0.2 with h' | h' <;> simp [h, h'] at mS ⊢

end AtStable

end SkewExistenceAyb.Placements
