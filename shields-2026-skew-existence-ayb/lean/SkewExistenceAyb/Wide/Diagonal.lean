/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Cells
import SkewExistenceAyb.Placements.DelayWords

/-!
# `CellDiagonal` from the delayed row

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, for cells read in their smallest
domains.  Block triangularity and `eq:one-change` hold for these cells, so the minimization of
`eq:delay` applies to them.

* `block_of_windows`: block triangularity and `eq:one-change` for two windows with common units.
* `CellDomain`, `cellChange`: the smallest domains of the cells and the change of their squares.
* `cellDiagonal_of_rows`: `CellDiagonal` from the lists, `eq:delayed-row` and the step at delay
  `0`.  The row has the displacement `0` of `subsec:empty-colors`.
* `cellDiagonal_of_delayedRow`: at `H = 0` the lists and their growth come from `Lists` and
  `Chain`, leaving `eq:delayed-row` and the step at delay `0`.
-/

namespace SkewExistenceAyb.Wide

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset

variable {N g H q M d L₀ L₁ n : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField}
  {B₀ : ZMod d → HField}

/-- **Block triangularity and `eq:one-change`** for two windows with common units whose squares
differ by `Δ`, zero above the diagonal. -/
theorem block_of_windows {E E₀ : Diagram} {hE : IsConnectedSkew E} {hE₀ : IsConnectedSkew E₀}
    {l l₀ s s₀ : ℕ} {hl : SkewGluing.span E = l} {hl₀ : SkewGluing.span E₀ = l₀}
    (w : Slab.Window hE hl s (g - 1)) (w₀ : Slab.Window hE₀ hl₀ s₀ (g - 1))
    (common : CommonUnits hE hE₀ (g - 1)) (Δ : ℕ → ℕ → HField)
    (value : ∀ i j : Fin (g - 1), (wK w - wK w₀) i j = Δ (i.val + 1) (j.val + 1))
    (strict : ∀ r j, 0 < r → r < j → j < g → Δ r j = 0) :
    (∀ r j, 0 < j → j ≤ r → r < g → Δ r j ≠ 0 → ∃ z, j ≤ z ∧ z ≤ r ∧ Δ z z ≠ 0) ∧
    ∀ L r j, 0 < j → j ≤ r → r < g → r - j < L → Δ r j ≠ 0 →
      (∀ z, 0 < z → z < g → Δ z z ≠ 0 → L ∣ z) →
      ∀ z, j ≤ z → z ≤ r → Δ z z ≠ 0 → Δ r j * Δ z z = Δ r z * Δ z j := by
  have vis : ∀ D φ : ℕ, (∀ z, 0 < z → z < g → Δ z z ≠ 0 → D ∣ φ + (z - 1)) →
      CornersOnly w w₀ 0 D φ := by
    intro D φ on i j ij ne
    rw [value] at ne
    have hj := j.isLt
    have eq : i.val = j.val := by
      rcases (Fin.le_def.1 ij).lt_or_eq with lt | eq
      · exact absurd (strict _ _ (by omega) (by omega) (by omega)) ne
      · exact eq
    refine ⟨by omega, ?_⟩
    rw [← eq] at ne
    have := on (i.val + 1) (by omega) (by omega) ne
    rwa [Nat.add_sub_cancel] at this
  have idx : ∀ r, 0 < r → r < g → ∃ i : Fin (g - 1), i.val + 1 = r := fun r r0 rg =>
    ⟨⟨r - 1, by omega⟩, by change r - 1 + 1 = r; omega⟩
  constructor
  · intro r j j0 jr rg ne
    obtain ⟨i, hi⟩ := idx r (by omega) rg
    obtain ⟨i', hi'⟩ := idx j j0 (by omega)
    have ne' : (wK w - wK w₀) i i' ≠ 0 := by rwa [value, hi, hi']
    obtain ⟨x, y, hy, -, h1, h2, h3⟩ :=
      (slab_corner w w₀ common (vis 1 0 fun _ _ _ _ => one_dvd _) ne').1
    have hx := x.isLt
    have yx : y = x := Fin.ext (by omega)
    rw [yx, value] at h3
    exact ⟨x.val + 1, by omega, by omega, h3⟩
  · intro L r j j0 jr rg len hne on z jz zr zne
    obtain ⟨i, hi⟩ := idx r (by omega) rg
    obtain ⟨i', hi'⟩ := idx j j0 (by omega)
    have vis' : CornersOnly w w₀ 0 L 1 := vis L 1 fun z z0 zg hz => by
      rw [show 1 + (z - 1) = z by omega]
      exact on z z0 zg hz
    have ne' : (wK w - wK w₀) i i' ≠ 0 := by rwa [value, hi, hi']
    obtain ⟨x, y, hy, -, -, -, id, -, -, -, uniq⟩ :=
      (slab_corner w w₀ common vis' ne').2 (by omega) (by omega)
    obtain ⟨iz, hz⟩ := idx z (by omega) (by omega)
    have e : iz = x := uniq iz (by
      rw [show 1 + iz.val = z by omega]
      exact on z (by omega) (by omega) zne) (by omega) (by omega)
    have yx : y = x := Fin.ext (by omega)
    rw [yx, ← e, value, value, value, value, hi, hi', hz] at id
    exact id

/-- A smallest domain of a cell. -/
structure CellDomain {N g : ℕ} {A B : Diagram} (h : Coequal A B N) (H : ℕ)
    (Φ : ℕ → ZMod g → HField) where
  k : ℕ
  inside : k * g + g ≤ N
  a : ℕ
  l : ℕ
  D : Diagram
  D' : Diagram
  dom : Domain h H g Φ a l D D'
  low : a ≤ k * g
  high : k * g + g ≤ a + l
  small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
    ¬(a' ≤ k * g - a ∧ k * g + g - a ≤ a' + l')

/-- The square of the cell in its domain less the square of the first cell. -/
noncomputable def cellChange {h : Coequal A B N} (i : CellDomain h H Φ) (r j : ℕ) : HField :=
  SkewExistenceAyb.ent (cM i.dom.pair.left i.dom.pair.span_left) (i.k * g - i.a + r)
      (i.l - (i.k * g - i.a + j))
    - SkewExistenceAyb.ent (cM h.left h.span_left) r (N - j)

/-- The square of a cell is a window of a word with the units of `A`. -/
private theorem domain_window [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (g2 : 2 ≤ g) (q0 : 0 < q) (gq : g ∣ q) (room : q + 4 * g ≤ N)
    (R : Repeats A N q g L₀) (R' : Repeats (rotate A) N q g L₁) (two : 2 * g ≤ N) (hN : g ∣ N)
    (i : CellDomain h H Φ) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E) (l : ℕ) (hl : SkewGluing.span E = l)
      (s : ℕ) (_ : Slab.Window hE hl s (g - 1)),
      (∀ x y, 0 < x → x < g → 0 < y → y < g →
        SkewExistenceAyb.ent (cM hE hl) (s + x) (l - (s + y))
          = SkewExistenceAyb.ent (cM i.dom.pair.left i.dom.pair.span_left) (i.k * g - i.a + x)
              (i.l - (i.k * g - i.a + y))) ∧
      CommonUnits hE h.left (g - 1) ∧
      ∀ x y, 0 < x → x < y → y < g →
        SkewExistenceAyb.ent (cM i.dom.pair.left i.dom.pair.span_left) (i.k * g - i.a + x)
            (i.l - (i.k * g - i.a + y))
          = domC g N A h.left (y - x) (i.k * g + x : ℕ) := by
  obtain ⟨k', M', ek, loc, own⟩ := local_cell L C g2 q0 gq room R R' two hN i.inside i.dom
    i.low i.high i.small
  have low := i.low
  have high := i.high
  have e : i.k * g - i.a = k' * g := by omega
  obtain ⟨E, hE, l, hl, s, w, -, ker, units, -⟩ := loc.cell_data
  refine ⟨E, hE, l, hl, s, w, fun x y x0 xg y0 yg => by rw [e]; exact ker x y x0 xg y0 yg,
    ⟨fun m hm => ?_, fun m hm => ?_⟩, fun x y x0 xy yg => ?_⟩
  · refine (units.left m hm).trans ?_
    have := i.dom.units m (by omega)
    simpa only [uS, PowerSeries.coeff_mk] using this
  · refine (units.right m hm).trans ?_
    have := i.dom.turned m (by omega)
    simpa only [uS, PowerSeries.coeff_mk] using this
  · rw [e, own (k' * g + x) (k' * g + y) (by omega) (by omega) (by omega) (by omega),
      show k' * g + y - (k' * g + x) = y - x by omega,
      show i.a + (k' * g + x) = i.k * g + x by omega]

/-- **`CellDiagonal` from the delayed row** (`subsec:empty-colors`).  `Fl` are the lists on
`ℤ/g`: `skew`, `grow` and `full` are their reflections and growth; `row` is `eq:delayed-row` for
the smallest domains of the cells and `zero` the step at delay `0`.  These two are hypotheses
and are not proved here. -/
theorem cellDiagonal_of_rows [NeZero d] [NeZero g] {h : Coequal A B N} (L : Lists h H g Φ)
    (C : Chain H d g B₀ Φ) (g2 : 2 ≤ g) (M2 : 2 ≤ M) (NM : N = M * g) (q0 : 0 < q) (gq : g ∣ q)
    (room : q + 4 * g ≤ N) (R : Repeats A N q g L₀) (R' : Repeats (rotate A) N q g L₁)
    (Fl : ℕ → ZMod g → HField)
    (skew : ∀ v < g, ∀ t : ZMod g, Fl v (-v - t) = -Fl v t)
    (grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (Fl v) x) →
      n < x.val)
    (full : ∀ x : ZMod g, (∀ v < g, Function.Periodic (Fl v) x) → x = 0)
    (row : ∀ (o : Bool) (i : CellDomain h H Φ) (n : ℕ), 0 < n → n < g →
      (∀ (i' : CellDomain h H Φ) r j, 0 < j → j ≤ r → r < g → cellChange i' r j ≠ 0 →
        n ≤ r - j + min (delayAt Fl r) (delayAt Fl j)) →
      ∀ a, 0 < a → a + n < g → oriented g cellChange o i a a ≠ 0 →
        ∀ t : ℕ, 0 < t → t + n < g → ¬(∀ v < n, Function.Periodic (Fl v) ((t : ZMod g) + n)) →
          oriented g cellChange o i a a * (Fl n (t + a) - Fl n t)
            + ∑ v ∈ range n, oriented g cellChange o i (a + n - v) a
              * (Fl v (t + (n - v : ℕ)) - Fl v t) = 0)
    (zero : ∀ (i : CellDomain h H Φ) a, 0 < a → a < g → cellChange i a a ≠ 0 →
      Function.Periodic (Fl 0) (a : ZMod g)) :
    CellDiagonal h H Φ := by
  have two : 2 * g ≤ N := by rw [NM]; exact Nat.mul_le_mul_right _ M2
  have hN : g ∣ N := ⟨M, by rw [NM, mul_comm]⟩
  have g0 : 0 < g := by omega
  have P := wide_reading L C hN g2 q0 gq room R R'
  -- the first cell, in the root
  let root : CellDomain h H Φ :=
    { k := 0
      inside := by omega
      a := 0
      l := N
      D := A
      D' := B
      dom := Domain.root L hN two
      low := Nat.zero_le _
      high := by omega
      small := fun a' l' It _ _ c => by
        have := It.one_le
        omega }
  have rootEq : ∀ x y : ℕ,
      SkewExistenceAyb.ent (cM root.dom.pair.left root.dom.pair.span_left)
          (root.k * g - root.a + x) (root.l - (root.k * g - root.a + y))
        = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - y) := by
    intro x y
    change SkewExistenceAyb.ent (cM h.left h.span_left) (0 * g - 0 + x) (N - (0 * g - 0 + y)) = _
    rw [zero_mul, Nat.sub_zero, zero_add, zero_add]
  -- the change vanishes above the diagonal
  have strict : ∀ (i : CellDomain h H Φ) r j, 0 < r → r < j → j < g → cellChange i r j = 0 := by
    intro i r j r0 rj jg
    obtain ⟨_, _, _, _, _, _, -, -, e1⟩ := domain_window L C g2 q0 gq room R R' two hN i
    obtain ⟨_, _, _, _, _, _, -, -, e0⟩ := domain_window L C g2 q0 gq room R R' two hN root
    have a1 := e1 r j r0 rj jg
    have a0 := e0 r j r0 rj jg
    rw [rootEq] at a0
    rw [cellChange, a1, a0, sub_eq_zero, show root.k * g + r = r by
      change 0 * g + r = r
      rw [zero_mul, zero_add]]
    have inside := i.inside
    have cast : (((i.k * g + r : ℕ) : ℤ) : ZMod g) = ((r : ℤ) : ZMod g) := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    refine P (j - r) (by omega) (by omega) _ _ (by unfold Cut.Valid; omega)
      (by unfold Cut.Valid; omega) cast (Or.inl ?_)
    rw [ZMod.castHom_self, RingHom.id_apply, cast, Int.cast_natCast, Ne,
      ZMod.natCast_eq_zero_iff]
    intro c
    have := Nat.le_of_dvd r0 c
    omega
  have both : ∀ i : CellDomain h H Φ,
      (∀ r j, 0 < j → j ≤ r → r < g → cellChange i r j ≠ 0 →
        ∃ z, j ≤ z ∧ z ≤ r ∧ cellChange i z z ≠ 0) ∧
      ∀ L r j, 0 < j → j ≤ r → r < g → r - j < L → cellChange i r j ≠ 0 →
        (∀ z, 0 < z → z < g → cellChange i z z ≠ 0 → L ∣ z) →
        ∀ z, j ≤ z → z ≤ r → cellChange i z z ≠ 0 →
          cellChange i r j * cellChange i z z = cellChange i r z * cellChange i z j := by
    intro i
    obtain ⟨E, hE, l, hl, s, w, ker, units, -⟩ :=
      domain_window L C g2 q0 gq room R R' two hN i
    obtain ⟨E₀, hE₀, l₀, hl₀, s₀, w₀, ker₀, units₀, -⟩ :=
      domain_window L C g2 q0 gq room R R' two hN root
    have common : CommonUnits hE hE₀ (g - 1) :=
      ⟨fun m hm => (units.left m hm).trans (units₀.left m hm).symm,
        fun m hm => (units.right m hm).trans (units₀.right m hm).symm⟩
    refine block_of_windows w w₀ common (cellChange i) (fun x y => ?_) (strict i)
    have hx := x.isLt
    have hy := y.isLt
    change SkewExistenceAyb.ent (cM hE hl) (s + 1 + x.val) (l - (s + 1 + y.val))
      - SkewExistenceAyb.ent (cM hE₀ hl₀) (s₀ + 1 + x.val) (l₀ - (s₀ + 1 + y.val)) = _
    rw [show s + 1 + x.val = s + (x.val + 1) by omega,
      show s + 1 + y.val = s + (y.val + 1) by omega,
      show s₀ + 1 + x.val = s₀ + (x.val + 1) by omega,
      show s₀ + 1 + y.val = s₀ + (y.val + 1) by omega,
      ker _ _ (by omega) (by omega) (by omega) (by omega),
      ker₀ _ _ (by omega) (by omega) (by omega) (by omega), rootEq]
    rfl
  have vanish := delay_stationary Fl (cellChange (h := h) (H := H) (Φ := Φ)) skew grow full
    (fun i => (both i).1)
    (fun i L r j _ j0 jr rg len ne on => (both i).2 L r j j0 jr rg len ne on) row zero
  intro k kN a l D D' S low high small x x0 xg
  exact sub_eq_zero.1 (vanish ⟨k, kN, a, l, D, D', S, low, high, small⟩ x x0 xg)

/-- **The growth of the lists** `F_v(t) = Φ_v(t + v)` at `H = 0`: a translation preserving the
lists below a grade exceeds it, and one preserving all of them is zero. -/
theorem lists_grow [NeZero d] [NeZero g] (C : Chain 0 d g B₀ Φ) :
    (∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (fun s : ZMod g => Φ v (s + v)) x) → n < x.val) ∧
    ∀ x : ZMod g, (∀ v < g, Function.Periodic (fun s : ZMod g => Φ v (s + v)) x) → x = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have shift : ∀ v (x : ZMod g), Function.Periodic (fun s : ZMod g => Φ v (s + v)) x →
      Function.Periodic (Φ v) x := fun v x p z => by
    have := p (z - v)
    simp only at this
    rwa [show z - v + x + v = z + x by ring, sub_add_cancel] at this
  obtain ⟨m, D, G⟩ := C.growth
  have val : ∀ (e : ℕ) (he : e ∣ g) (x : ZMod g),
      ZMod.castHom he (ZMod e) x = (x.val : ZMod e) := fun e he x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  -- no translation below the grade preserves the lists below it
  have climb : ∀ (n : ℕ) (x : ZMod g), 0 < n → x ≠ 0 → x.val ≤ n →
      (∀ v < n, Function.Periodic (fun s : ZMod g => Φ v (s + v)) x) → False := by
    intro n x n0 x0 xn per
    have v0 : 0 < x.val := Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c)
    have all : ∀ i ≤ m, D i ∣ x.val := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [G.base, ← ZMod.natCast_eq_zero_iff, ← val d C.dvd x]
        refine C.least _ fun s => ?_
        obtain ⟨z, rfl⟩ := ZMod.castHom_surjective C.dvd s
        have p := shift 0 x (per 0 n0) z
        rwa [C.lead, C.lead, map_add] at p
      | succ i ih =>
        intro hi
        have dv := ih (by omega)
        have le : D i ≤ x.val := Nat.le_of_dvd v0 dv
        refine G.least i (by omega) x.val dv fun v _ vD y _ => ?_
        rw [ZMod.natCast_zmod_val]
        exact shift v x (per v (by omega)) y
    have := Nat.le_of_dvd v0 (G.top ▸ all m le_rfl)
    have := ZMod.val_lt x
    omega
  refine ⟨fun n n0 _ x x0 per => ?_, fun x per => ?_⟩
  · by_contra c
    exact climb n x n0 x0 (by omega) per
  · by_contra c
    exact climb g x g0 c (ZMod.val_lt x).le per

/-- **`CellDiagonal` at `H = 0`** from `eq:delayed-row` and the step at delay `0`: the lists are
`F_v(t) = Φ_v(t + v)`, and their reflections and growth come from `Lists` and `Chain`. -/
theorem cellDiagonal_of_delayedRow [NeZero d] [NeZero g] {h : Coequal A B N}
    (L : Lists h 0 g Φ) (C : Chain 0 d g B₀ Φ) (g2 : 2 ≤ g) (M2 : 2 ≤ M) (NM : N = M * g)
    (q0 : 0 < q) (gq : g ∣ q) (room : q + 4 * g ≤ N) (R : Repeats A N q g L₀)
    (R' : Repeats (rotate A) N q g L₁)
    (row : ∀ (o : Bool) (i : CellDomain h 0 Φ) (n : ℕ), 0 < n → n < g →
      (∀ (i' : CellDomain h 0 Φ) r j, 0 < j → j ≤ r → r < g → cellChange i' r j ≠ 0 →
        n ≤ r - j + min (delayAt (fun v (t : ZMod g) => Φ v (t + v)) r)
          (delayAt (fun v (t : ZMod g) => Φ v (t + v)) j)) →
      ∀ a, 0 < a → a + n < g → oriented g cellChange o i a a ≠ 0 →
        ∀ t : ℕ, 0 < t → t + n < g →
          ¬(∀ v < n, Function.Periodic (fun s : ZMod g => Φ v (s + v)) ((t : ZMod g) + n)) →
          oriented g cellChange o i a a * (Φ n (t + a + n) - Φ n (t + n))
            + ∑ v ∈ range n, oriented g cellChange o i (a + n - v) a
              * (Φ v (t + (n - v : ℕ) + v) - Φ v (t + v)) = 0)
    (zero : ∀ (i : CellDomain h 0 Φ) a, 0 < a → a < g → cellChange i a a ≠ 0 →
      Function.Periodic (Φ 0) (a : ZMod g)) :
    CellDiagonal h 0 Φ := by
  have g0 : 0 < g := by omega
  have two : 2 * g ≤ N := by rw [NM]; exact Nat.mul_le_mul_right _ M2
  have hN : g ∣ N := ⟨M, by rw [NM, mul_comm]⟩
  -- at `H = 0` the profiles are already reflected
  have refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - z) = -Φ u z := by
    obtain ⟨Ψ, off, -, CΨ, r⟩ := exists_reflected L C two hN
    have same : Ψ = Φ := by
      funext u z
      by_cases c : u = 0 ∧ z = 0
      · rw [c.1, c.2, CΨ.lead, C.lead]
      · exact off u z (not_and_or.1 c)
    intro u hu z
    have := r u hu z
    rwa [same, Nat.cast_zero, sub_zero] at this
  refine cellDiagonal_of_rows L C g2 M2 NM q0 gq room R R' (fun v (t : ZMod g) => Φ v (t + v))
    (fun v vg t => ?_) (lists_grow C).1 (lists_grow C).2
    (fun o i n n0 ng minimal a a0 ag change t t0 tg toff => ?_) (fun i a a0 ag ne t => ?_)
  · rw [show (-(v : ZMod g) - t + v) = (v : ZMod g) - (t + v) by ring]
    exact refl v vg _
  · exact row o i n n0 ng minimal a a0 ag change t t0 tg toff
  · change Φ 0 (t + a + (0 : ℕ)) = Φ 0 (t + (0 : ℕ))
    rw [Nat.cast_zero, add_zero, add_zero]
    exact zero i a a0 ag ne t

end SkewExistenceAyb.Wide
