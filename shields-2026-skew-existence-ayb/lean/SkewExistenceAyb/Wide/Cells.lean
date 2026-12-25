/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Idem
import SkewExistenceAyb.Placements.CellWindows

/-!
# The cells at the stable step, items of any width

`shields-2026-skew-existence-ayb.tex`, `subsec:full-read`, last paragraph.  Each cell
`[kg, kg+g]` is read in the smallest domain containing it, where it is a weak window or an aligned
leaf.  With `P(g)` this gives stationary private labels once the diagonal entries of the cells, in
their domains, repeat.

* `Local`: what the cell analysis uses of a domain around one cell.
* `exists_cell_domain`: the smallest domain containing a cell, with its word.
* `CellDiagonal`: the diagonal entries of the cells repeat.  **Not proved here.**
* `wide_stationary`: stationary private labels from `CellDiagonal`.
-/

namespace SkewExistenceAyb.Wide

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset

variable {N g H q M k d L₀ L₁ : ℕ} {F B A : Diagram} {Φ : ℕ → ZMod g → HField}
  {B₀ : ZMod d → HField}

/-- What the cell analysis uses of a comparison around the cell `[kg, kg+g]`. -/
structure Local (g k M : ℕ) (h : Coequal F B N) : Prop where
  two : 2 ≤ g
  span : N = M * g
  lt : k < M
  /-- The items meeting the open cell are short. -/
  short : ∀ a b, IsPositiveItem (wordX F) (wordY F) a b → b < SkewGluing.span F →
    a < k * g + g → k * g < b → b ≤ a + g
  /-- An interval meeting the open cell and a site, with an end off the grid, has no entry. -/
  vanish : ∀ {a T j : ℕ}, 1 ≤ T → T ≤ g → a ≤ j * g → j * g ≤ a + T → a + T ≤ N →
    a < k * g + g → k * g < a + T → (¬g ∣ a ∨ ¬g ∣ a + T) →
    SkewExistenceAyb.ent (cM h.left h.span_left) a (N - (a + T)) = 0

namespace Local

variable {h : Coequal F B N} (S : Local g k M h)
include S

theorem room : k * g + g ≤ N := by
  rw [S.span, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ S.lt

/-- An item meeting the open cell and a site is an aligned leaf of width `g`. -/
theorem aligned {a b j : ℕ} (I : IsPositiveItem (wordX F) (wordY F) a b)
    (hb : b < SkewGluing.span F) (haj : a ≤ j * g) (hbj : j * g ≤ b) (o1 : a < k * g + g)
    (o2 : k * g < b) : g ∣ a ∧ b = a + g := by
  have short := S.short a b I hb o1 o2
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
  have z := S.vanish (a := a) (T := b - a) (j := j) (by omega) (by omega) haj (by omega)
    (by omega) o1 (by omega) off
  have row := hD.opening_row h.left h.span_left (y := 0) (Nat.zero_le _)
  rw [Nat.sub_zero, z,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu hD h.left).2, one_mul,
    eq_comm, neg_eq_zero, inv_eq_zero] at row
  exact chi_ne_zero hD.connected row

/-- **Each cell is weak or an aligned leaf.** -/
theorem cell_cases :
    (Sep h.left h.span_left (k * g) ∧ Sep h.left h.span_left (k * g + (g - 1)))
      ∨ ∃ D, ItemOf F (k * g) g D := by
  have g2 := S.two
  have hF := h.span_left
  have room := S.room
  have hk := S.lt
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
      have := S.room
      have := S.two
      omega
    obtain ⟨a, b, au, vb, I, bs⟩ := exists_covering_item h.left (u := k * g) (v := k * g + 1)
      (by omega) (by omega) (by omega) fun c' h1 h2 => by
        rw [show c' = k * g by omega]
        exact c
    obtain ⟨da, eb⟩ := S.aligned I bs au (show k * g ≤ b by omega) (by omega) (by omega)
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
    have s' : (k + 1) * g = k * g + g := Nat.succ_mul _ _
    obtain ⟨da, eb⟩ := S.aligned I bs (show a ≤ (k + 1) * g by omega) vb (by omega) (by omega)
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
theorem leaf_gauges {D : Diagram} (L : ItemOf F (k * g) g D) :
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
      S.vanish (a := k * g) (T := g - y) (j := k) (by omega) (by omega) le_rfl (by omega) (by omega)
        (by omega) (by omega) (Or.inr (short _ (by omega) (by omega))), eq_comm, neg_eq_zero] at row
    exact (mul_eq_zero.1 row).resolve_right χ0
  have nu : ∀ z, 0 < z → z < g → PowerSeries.coeff z (L.nu h.left) = 0 := by
    intro z z0 zg
    have col := L.closing_col h.left h.span_left (x := z) (by omega)
    have v := S.vanish (a := k * g + z) (T := g - z) (j := k + 1) (by omega) (by omega)
      (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) (by omega) (by omega) (by omega)
      (Or.inl (short z z0 zg))
    rw [show k * g + z + (g - z) = k * g + g by omega] at v
    rw [v, eq_comm, neg_eq_zero] at col
    exact (mul_eq_zero.1 col).resolve_right χ0
  exact ⟨mu, nu⟩

/-- **The squares of an aligned leaf are intrinsic**: both gauges are one through `g - 1`, paid
by the contacts at the two grid ends. -/
theorem leaf_entries {D : Diagram} (L : ItemOf F (k * g) g D) {x j : ℕ} (x0 : 0 < x)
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
theorem cell_data :
    ∃ (E : Diagram) (hE : IsConnectedSkew E) (L : ℕ) (hL : SkewGluing.span E = L)
      (s : ℕ) (_ : Slab.Window hE hL s (g - 1)),
      (∀ a, 0 < a → a < g → s + a < L ∧ wordX E (s + a) = wordX F (k * g + a) ∧
        wordY E (s + a) = wordY F (k * g + a)) ∧
      (∀ a b, 0 < a → a < g → 0 < b → b < g →
        SkewExistenceAyb.ent (cM hE hL) (s + a) (L - (s + b))
          = SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + b))) ∧
      CommonUnits hE h.left (g - 1) ∧
      ∀ a b y, IsPositiveItem (wordX E) (wordY E) a b → b < SkewGluing.span E → 0 < y → y < g →
        a ≤ s + y → s + y ≤ b → s < a ∧ b < s + g := by
  have g2 := S.two
  have room := S.room
  rcases S.cell_cases with ⟨l, r⟩ | ⟨D, hD⟩
  · refine ⟨F, h.left, N, h.span_left, k * g, ⟨by omega, l, r⟩,
      fun a _ ag => ⟨by omega, rfl, rfl⟩, fun _ _ _ _ _ _ => rfl,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun a b y I bs y0 yg ay yb => ?_⟩
    -- an item meeting a grid site would be a leaf, which leaves no separation there
    have ovr : a < k * g + g ∧ k * g < b := by omega
    have noleaf : ∀ j, a ≤ j * g → j * g ≤ b → a = k * g ∨ a + g = k * g := by
      intro j h1 h2
      obtain ⟨da, eb⟩ := S.aligned I bs h1 h2 ovr.1 ovr.2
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
        ovr.1 ovr.2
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
        have eb := (S.aligned I bs h1 h2 ovr.1 ovr.2).2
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

end Local

/-! ### The domain of a cell -/

/-- A wide item of a domain is a domain, on the intrinsic word of the item. -/
theorem child_words [NeZero g] {h : Coequal A B N} {a l a' l' : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') (C : Chain H d g B₀ Φ)
    (I : IsPositiveItem (wordX D) (wordY D) a' (a' + l')) (hb : a' + l' < span D) (gl : g < l') :
    ∃ E', Nonempty (Domain h H g Φ (a + a') l' (itemWord S.pair.left I hb) E') := by
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have hD := itemWord_spec S.pair.left I hb
  obtain ⟨da, dl, two, ν1, μ1, E', M, LE⟩ := S.lists.wide C lz hD I gl
  have al : a' + l' < l := S.pair.span_left ▸ hb
  have a1 := I.one_le
  have inside : ∀ x j, x < j → j ≤ l' → domEntry g A h.left (a + a' + x) (a + a' + j)
      = domEntry g (itemWord S.pair.left I hb) M.coequal.left x j := by
    intro x j xj jl
    have W : Wide D g (a' + x) (a' + j) a' l' := ⟨I, hb, gl, by omega, by omega⟩
    rw [Nat.add_assoc, Nat.add_assoc, S.inside _ _ (by omega) (by omega),
      domEntry_item S.pair.left (by omega) W, show a' + x - a' = x by omega,
      show a' + j - a' = j by omega]
  have one : ∀ {B : Diagram} (hB : IsConnectedSkew B),
      PowerSeries.constantCoeff (uS hB) = 1 := fun hB => by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  refine ⟨_, ⟨{ pair := M.coequal
                lists := LE
                dvd_span := dl
                two := two
                dvd_offset := Nat.dvd_add S.dvd_offset da
                fit := by have := S.fit; omega
                weights := fun m hm =>
                  (Offsets.coeff_wS_inv_item hD S.pair.left ν1 μ1 m hm).trans
                    (S.weights m hm)
                units := fun m hm => (coeff_of_gauge (one _) (one _) ν1 m hm).trans
                  (S.units m hm)
                turned := fun m hm => (coeff_of_gauge (one _) (one _) μ1 m hm).trans
                  (S.turned m hm)
                inside := inside
                cross := fun x j xj jN c => ?_ }⟩⟩
  by_cases c1 : x < a ∧ a < j
  · exact S.cross x j xj jN (Or.inl c1)
  by_cases c2 : x < a + l ∧ a + l < j
  · exact S.cross x j xj jN (Or.inr c2)
  obtain ⟨p, rfl⟩ : ∃ p, x = a + p := ⟨x - a, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = a + q := ⟨j - a, by omega⟩
  have ql : q ≤ l := by omega
  rw [S.inside p q (by omega) ql]
  rcases c with ⟨u, v⟩ | ⟨u, v⟩
  · exact domEntry_cut S.pair.left hD.cut_left (by omega) (by omega)
      (by rw [S.pair.span_left]; exact ql)
  · exact domEntry_cut S.pair.left hD.cut_right (by omega) (by omega)
      (by rw [S.pair.span_left]; exact ql)

/-- **The domain of a cell**: the smallest domain containing `[kg, kg+g]`, with its word. -/
theorem exists_cell_domain [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (hN : g ∣ N) (two : 2 * g ≤ N) {I J : ℕ} (JN : J ≤ N) (IJ : I ≤ J) :
    ∃ a l D D', ∃ _ : Domain h H g Φ a l D D', a ≤ I ∧ J ≤ a + l ∧
      (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
      ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
        ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
  have key : ∀ l a D D', Domain h H g Φ a l D D' →
      (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) → a ≤ I →
      J ≤ a + l →
      ∃ a l D D', ∃ _ : Domain h H g Φ a l D D', a ≤ I ∧ J ≤ a + l ∧
        (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
        ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
          ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro a D D' S words i1 j2
      by_cases s : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
          g < l' → ¬(a' ≤ I - a ∧ J - a ≤ a' + l')
      · exact ⟨a, l, D, D', S, i1, j2, words, s⟩
      push Not at s
      obtain ⟨a', l', It, lt, gl, hI, hJ⟩ := s
      have hb : a' + l' < span D := by rw [S.pair.span_left]; exact lt
      obtain ⟨E', ⟨T⟩⟩ := child_words S C It hb gl
      have := It.one_le
      have E := itemWord_spec S.pair.left It hb
      refine ih l' (by omega) (a + a') _ E' T (fun j hj => ?_) (by omega) (by omega)
      have w := words (a' + j) (by omega)
      rw [Nat.add_assoc]
      exact ⟨(E.wordX_eq j hj).trans w.1, (E.wordY_eq j hj).trans w.2⟩
  refine key N 0 A B (Domain.root L hN two) (fun j _ => ?_) (Nat.zero_le _) (by omega)
  rw [Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- **The diagonal entries of the cells repeat**: in the smallest domain containing a cell, the
diagonal individual entries are those of the first cell.  A statement, not proved here. -/
def CellDiagonal [NeZero g] (h : Coequal A B N) (H : ℕ) (Φ : ℕ → ZMod g → HField) : Prop :=
  ∀ k, k * g + g ≤ N → ∀ (a l : ℕ) (D D' : Diagram) (S : Domain h H g Φ a l D D'),
    a ≤ k * g → k * g + g ≤ a + l →
    (∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ k * g - a ∧ k * g + g - a ≤ a' + l')) →
    ∀ x, 0 < x → x < g →
      SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) (k * g - a + x)
          (l - (k * g - a + x))
        = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - x)

/-- **The cell analysis applies in any smallest domain of a cell**: its items meeting the open
cell are short, an interval meeting a grid site with an end off the grid has no entry, and the
entries around the cell are those of the whole word. -/
theorem local_cell [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (g2 : 2 ≤ g) (q0 : 0 < q) (gq : g ∣ q) (room : q + 4 * g ≤ N)
    (R : Repeats A N q g L₀) (R' : Repeats (rotate A) N q g L₁) (two : 2 * g ≤ N) (hN : g ∣ N)
    {k : ℕ} (kN : k * g + g ≤ N) {a l : ℕ} {D D' : Diagram} (S : Domain h H g Φ a l D D')
    (ak : a ≤ k * g) (kl : k * g + g ≤ a + l)
    (small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ k * g - a ∧ k * g + g - a ≤ a' + l')) :
    ∃ k' M', k' * g + a = k * g ∧ Local g k' M' S.pair ∧
      ∀ p r, p < r → r ≤ l → p < k' * g + g → k' * g < r →
        SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) p (l - r)
          = domC g N A h.left (r - p) (a + p : ℕ) := by
  have g0 : 0 < g := by omega
  have P := wide_reading L C hN g2 q0 gq room R R'
  obtain ⟨α, hα⟩ := S.dvd_offset
  obtain ⟨M', hM'⟩ := S.dvd_span
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by rw [mul_comm α, ← hα]; exact ak
    exact le_of_mul_le_mul_right this g0
  set k' := k - α with hk'
  have ek : k' * g + a = k * g := by
    rw [hα, mul_comm g α, ← add_mul, hk', Nat.sub_add_cancel αk]
  have kl' : k' * g + g ≤ l := by omega
  have lM : l = M' * g := by rw [hM', mul_comm]
  have k'M : k' < M' := by
    refine lt_of_mul_lt_mul_right (a := g) ?_ (Nat.zero_le _)
    omega
  have fit := S.fit
  have hspan := S.pair.span_left
  -- an entry of the domain around the cell is the individual entry
  have own : ∀ p r, p < r → r ≤ l → p < k' * g + g → k' * g < r →
      SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) p (l - r)
        = domC g N A h.left (r - p) (a + p : ℕ) := by
    intro p r pr rl o1 o2
    have e1 : domC g N A h.left (r - p) (a + p : ℕ) = domEntry g A h.left (a + p) (a + r) := by
      rw [domC, ite_eq_left (by omega), Int.toNat_natCast, show a + p + (r - p) = a + r by omega]
    rw [e1, S.inside p r pr rl, domEntry_root S.pair.left S.pair.span_left]
    intro a' l' W
    obtain ⟨It, hb, gl, h1, h2⟩ := W
    have lt : a' + l' < l := hspan ▸ hb
    have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, -⟩ :=
      S.lists.wide C lz (itemWord_spec S.pair.left It hb) It gl
    -- an aligned item meeting the open cell contains it
    have c1 : u < k' + 1 := by
      refine lt_of_mul_lt_mul_right (a := g) ?_ (Nat.zero_le _)
      rw [Nat.add_mul, Nat.one_mul, mul_comm u, ← hu]
      omega
    have c2 : k' < u + v := by
      refine lt_of_mul_lt_mul_right (a := g) ?_ (Nat.zero_le _)
      rw [Nat.add_mul, mul_comm u, mul_comm v, ← hu, ← hv]
      omega
    have d1 : a' ≤ k' * g := by
      rw [hu, mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    have d2 : k' * g + g ≤ a' + l' := by
      rw [hu, hv, mul_comm g u, mul_comm g v, ← add_mul, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ c2
    exact small a' l' It lt gl ⟨by omega, by omega⟩
  -- the local data of the cell
  have loc : Local g k' M' S.pair := by
    refine ⟨g2, lM, k'M, fun p r It hb o1 o2 => ?_, fun {p T j} T1 Tg pj jp pl o1 o2 off => ?_⟩
    · by_contra c
      have pr := It.lt
      have lt : r < l := hspan ▸ hb
      have It' : IsPositiveItem (wordX D) (wordY D) p (p + (r - p)) := by
        rwa [show p + (r - p) = r by omega]
      have hb' : p + (r - p) < span D := by omega
      have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, -⟩ :=
        S.lists.wide C lz (itemWord_spec S.pair.left It' hb') It' (by omega)
      have c1 : u < k' + 1 := by
        refine lt_of_mul_lt_mul_right (a := g) ?_ (Nat.zero_le _)
        rw [Nat.add_mul, Nat.one_mul, mul_comm u, ← hu]
        omega
      have c2 : k' < u + v := by
        refine lt_of_mul_lt_mul_right (a := g) ?_ (Nat.zero_le _)
        rw [Nat.add_mul, mul_comm u, mul_comm v, ← hu, ← hv]
        omega
      have d1 : p ≤ k' * g := by
        rw [hu, mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
      have d2 : k' * g + g ≤ p + (r - p) := by
        rw [hv]
        conv_rhs => rw [hu]
        rw [mul_comm g u, mul_comm g v, ← add_mul, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ c2
      exact small p (r - p) It' (by omega) (by omega) ⟨by omega, by omega⟩
    rw [own p (p + T) (by omega) pl o1 o2, show p + T - p = T by omega]
    -- move the site to the cut at `q`
    have gz : ∀ n : ℕ, g ∣ n → (n : ZMod g) = 0 := fun n hn =>
      (ZMod.natCast_eq_zero_iff _ _).2 hn
    have jq : j * g ≤ p + q := by
      have := Nat.le_of_dvd q0 gq
      omega
    set y := p + q - j * g with hy
    have ey : ((y : ℤ) : ZMod g) = (((a + p : ℕ)) : ℤ) := by
      rw [Int.cast_natCast, Int.cast_natCast, hy, Nat.cast_sub jq, Nat.cast_add, Nat.cast_add,
        gz q gq, gz _ (dvd_mul_left g j), gz a ⟨α, hα⟩, add_zero, sub_zero, zero_add]
    have gq' := Nat.le_of_dvd q0 gq
    have move : domC g N A h.left T (a + p : ℕ) = domC g N A h.left T y := by
      refine P T T1 Tg _ _ ?_ ?_ ey.symm ?_
      · unfold Cut.Valid; omega
      · unfold Cut.Valid; omega
      rw [ZMod.castHom_self, RingHom.id_apply]
      rcases off with o | o
      · refine Or.inl fun c => o ?_
        rw [Int.cast_natCast, Nat.cast_add, gz a ⟨α, hα⟩, zero_add] at c
        exact (ZMod.natCast_eq_zero_iff _ _).1 c
      · refine Or.inr fun c => o ?_
        rw [Int.cast_natCast, Nat.cast_add, gz a ⟨α, hα⟩, zero_add, ← Nat.cast_add] at c
        exact (ZMod.natCast_eq_zero_iff _ _).1 c
    rw [move, domC, ite_eq_left (by omega), Int.toNat_natCast]
    rcases jp.lt_or_eq with c | c
    · exact domEntry_cut h.left R.at_q (by omega) (by omega) (by rw [h.span_left]; omega)
    · exact domEntry_cut h.left R.before_q (by omega) (by omega) (by rw [h.span_left]; omega)
  exact ⟨k', M', ek, loc, own⟩

/-- What a cell offers: a window of some word with the labels and the lower units of `A`, its
squares being the individual entries. -/
private theorem cell_window [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (g2 : 2 ≤ g) (NM : N = M * g) (two : 2 * g ≤ N) (q0 : 0 < q)
    (gq : g ∣ q) (room : q + 4 * g ≤ N) (R : Repeats A N q g L₀)
    (R' : Repeats (rotate A) N q g L₁) (diag : CellDiagonal h H Φ) {k : ℕ} (hk : k < M) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E) (l : ℕ) (hl : SkewGluing.span E = l)
      (s : ℕ) (_ : Slab.Window hE hl s (g - 1)),
      (∀ x, 0 < x → x < g → s + x < l ∧ wordX E (s + x) = wordX A (k * g + x) ∧
        wordY E (s + x) = wordY A (k * g + x)) ∧
      (∀ x y, 0 < x → x < g → 0 < y → y < g → x < y →
        SkewExistenceAyb.ent (cM hE hl) (s + x) (l - (s + y))
          = domC g N A h.left (y - x) (k * g + x : ℕ)) ∧
      (∀ x, 0 < x → x < g → SkewExistenceAyb.ent (cM hE hl) (s + x) (l - (s + x))
          = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - x)) := by
  have g0 : 0 < g := by omega
  have hN : g ∣ N := ⟨M, by rw [NM, mul_comm]⟩
  have kN : k * g + g ≤ N := by
    rw [NM, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hk
  have P := wide_reading L C hN g2 q0 gq room R R'
  obtain ⟨a, l, D, D', S, ak, kl, words, small⟩ :=
    exists_cell_domain L C hN two (I := k * g) (J := k * g + g) kN (by omega)
  obtain ⟨k', M', ek, loc, own⟩ := local_cell L C g2 q0 gq room R R' two hN kN S ak kl small
  have kl' : k' * g + g ≤ l := by omega
  have fit := S.fit
  obtain ⟨E, hE, lE, hlE, s, w, wd, ker, -, -⟩ := loc.cell_data
  refine ⟨E, hE, lE, hlE, s, w, fun x x0 xg => ?_, fun x y x0 xg y0 yg xy => ?_,
    fun x x0 xg => ?_⟩
  · obtain ⟨c1, c2, c3⟩ := wd x x0 xg
    have v := words (k' * g + x) (by omega)
    rw [show a + (k' * g + x) = k * g + x by omega] at v
    exact ⟨c1, c2.trans v.1, c3.trans v.2⟩
  · rw [ker x y x0 xg y0 yg, own (k' * g + x) (k' * g + y) (by omega) (by omega) (by omega)
      (by omega)]
    rw [show k' * g + y - (k' * g + x) = y - x by omega,
      show a + (k' * g + x) = k * g + x by omega]
  · rw [ker x x x0 xg x0 xg]
    have e : k * g - a = k' * g := by omega
    have := diag k kN a l D D' S ak kl small x x0 xg
    rwa [e] at this

/-- **Stationary private labels, items of any width** (`subsec:full-read`), from the diagonal
entries of the cells. -/
theorem wide_stationary [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (g2 : 2 ≤ g) (M2 : 2 ≤ M) (NM : N = M * g) (q0 : 0 < q)
    (gq : g ∣ q) (room : q + 4 * g ≤ N) (R : Repeats A N q g L₀)
    (R' : Repeats (rotate A) N q g L₁) (diag : CellDiagonal h H Φ) : StationaryPrivate A g := by
  have hA := h.span_left
  have two : 2 * g ≤ N := by rw [NM]; exact Nat.mul_le_mul_right _ M2
  have hN : g ∣ N := ⟨M, by rw [NM, mul_comm]⟩
  have P := wide_reading L C hN g2 q0 gq room R R'
  have cell : ∀ k < M, k * g + g ≤ N := fun k hk => by
    rw [NM, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hk
  have data := fun k (hk : k < M) =>
    cell_window L C g2 NM two q0 gq room R R' diag hk
  intro ℓ a k a0 ag hk
  have kM : k < M := by
    refine lt_of_mul_lt_mul_right (lt_of_lt_of_le (show k * g < k * g + a by omega) ?_)
      (Nat.zero_le g)
    rwa [hA, NM] at hk
  have M0 : 0 < M := by omega
  obtain ⟨E, hE, lE, hlE, s, w, words, ker, dg⟩ := data k kM
  obtain ⟨E₀, hE₀, l₀, hl₀, s₀, w₀, words₀, ker₀, dg₀⟩ := data 0 M0
  -- the individual entries of the two cells agree
  have cells : ∀ x y, 0 < x → x < g → 0 < y → y < g → x < y →
      domC g N A h.left (y - x) (k * g + x : ℕ) = domC g N A h.left (y - x) (0 * g + x : ℕ) := by
    intro x y x0 xg y0 yg xy
    have r := cell k kM
    have r0 := cell 0 M0
    have cast : (((k * g + x : ℕ) : ℤ) : ZMod g) = (((0 * g + x : ℕ) : ℤ) : ZMod g) := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_mul]
    refine P (y - x) (by omega) (by omega) _ _ (by unfold Cut.Valid; omega)
      (by unfold Cut.Valid; omega) cast (Or.inl ?_)
    rw [ZMod.castHom_self, RingHom.id_apply, cast, zero_mul, zero_add, Int.cast_natCast, Ne,
      ZMod.natCast_eq_zero_iff]
    intro c
    have := Nat.le_of_dvd x0 c
    omega
  have eq := masks_of_visible w w₀ fun i j hij => by
    change SkewExistenceAyb.ent (cM hE hlE) (s + 1 + i.val) (lE - (s + 1 + j.val))
      = SkewExistenceAyb.ent (cM hE₀ hl₀) (s₀ + 1 + i.val) (l₀ - (s₀ + 1 + j.val))
    have hi := i.isLt
    have hj := j.isLt
    have := Fin.le_def.1 hij
    simp only [add_assoc s, add_assoc s₀]
    rcases eq_or_lt_of_le (show 1 + i.val ≤ 1 + j.val by omega) with c | c
    · rw [← c, dg _ (by omega) (by omega), dg₀ _ (by omega) (by omega)]
    rw [ker _ _ (by omega) (by omega) (by omega) (by omega) c,
      ker₀ _ _ (by omega) (by omega) (by omega) (by omega) c,
      cells _ _ (by omega) (by omega) (by omega) (by omega) c]
  set i : Fin (g - 1) := ⟨a - 1, by omega⟩ with hi
  have p : (pos w i).val = s + a := by rw [pos_val]; change s + 1 + (a - 1) = _; omega
  have p0 : (pos w₀ i).val = s₀ + a := by rw [pos_val]; change s₀ + 1 + (a - 1) = _; omega
  obtain ⟨lt, wx, wy⟩ := words a a0 ag
  obtain ⟨lt₀, wx₀, wy₀⟩ := words₀ a a0 ag
  rw [zero_mul, zero_add] at wx₀ wy₀
  have mS : (wordY E (s + a) = 1 ↔ wordY E₀ (s₀ + a) = 1) := by
    have h1 : (i ∈ Slab.wS w) ↔ (i ∈ Slab.wS w₀) := by rw [eq.1]
    have m : ∀ (E : Diagram) (hE : IsConnectedSkew E) (L : ℕ) (hL : SkewGluing.span E = L) (t : ℕ)
        (v : Slab.Window hE hL t (g - 1)) (q : ℕ), (pos v i).val = q → q < L →
        (i ∈ Slab.wS v ↔ wordY E q = 1) := by
      intro E hE L hL t v q hq hqL
      unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, hq]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    rwa [m _ _ _ _ _ w _ p lt, m _ _ _ _ _ w₀ _ p0 lt₀] at h1
  have mP : (wordX E (s + a) = 1 ↔ wordX E₀ (s₀ + a) = 1) := by
    have h1 : (i ∈ Slab.wP w) ↔ (i ∈ Slab.wP w₀) := by rw [eq.2]
    have m : ∀ (E : Diagram) (hE : IsConnectedSkew E) (L : ℕ) (hL : SkewGluing.span E = L) (t : ℕ)
        (v : Slab.Window hE hL t (g - 1)) (q : ℕ), (pos v i).val = q → q < L →
        (i ∈ Slab.wP v ↔ wordX E q = 1) := by
      intro E hE L hL t v q hq hqL
      unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, hq]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
    rwa [m _ _ _ _ _ w _ p lt, m _ _ _ _ _ w₀ _ p0 lt₀] at h1
  rw [wx, wx₀] at mP
  rw [wy, wy₀] at mS
  have cw := closedWord_wordX_wordY h.left
  have r := cell k kM
  have gN := cell 0 M0
  rw [zero_mul, zero_add] at gN
  have bin := cw.binary (k * g + a) (by omega) (by omega)
  have bin0 := cw.binary a a0 (by omega)
  cases ℓ
  · change wordX A (k * g + a) = wordX A a
    rcases bin.1 with h | h <;> rcases bin0.1 with h' | h' <;> simp [h, h'] at mP ⊢
  · change wordY A (k * g + a) = wordY A a
    rcases bin.2 with h | h <;> rcases bin0.2 with h' | h' <;> simp [h, h'] at mS ⊢


/-- `wide_stationary` with the repetition of the word supplied by the signal: an active first
site `q` of a pair on the same first word, with `R[q+s] = 0` below `g` on both headings. -/
theorem wide_stationary_of_signal [NeZero d] [NeZero g] {B' : Diagram} {h₀ : Coequal A B' N}
    {h : Coequal A B N} (L : Lists h H g Φ) (C : Chain H d g B₀ Φ) (g2 : 2 ≤ g) (M2 : 2 ≤ M)
    (NM : N = M * g) (gq : g ∣ q) (room : q + 4 * g ≤ N) (site : ActiveFirst h₀ q) {P : ℕ}
    (hPq : P ∣ q) (grid : ∀ i ≤ N, h₀.diagK i ≠ 0 → P ∣ i) (gP : g ≤ P)
    (sig : ∀ s, 0 < s → s < g → PowerSeries.coeff (q + s) h₀.ratio = 0 ∧
      PowerSeries.coeff (q + s) h₀.rot.ratio = 0)
    (diag : CellDiagonal h H Φ) : StationaryPrivate A g := by
  have g0 : 0 < g := by omega
  obtain ⟨L₀, gL, LN, cutL, words, cq, cq1⟩ :=
    Cut.exists_shift site hPq grid g0 gP fun s s0 sg => (sig s s0 sg).1
  obtain ⟨L₁, gL', LN', cutL', words', cq', cq1'⟩ :=
    Cut.exists_shift site.rot hPq
      (fun i hi c => grid i hi (by rwa [h₀.diagK_rot, neg_ne_zero] at c)) g0 gP
      fun s s0 sg => (sig s s0 sg).2
  exact wide_stationary L C g2 M2 NM site.pos gq room ⟨gL, LN, cutL, words, cq, cq1⟩
    ⟨gL', LN', cutL', words', cq', cq1'⟩ diag

end SkewExistenceAyb.Wide
