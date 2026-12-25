/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Separation
import SkewExistenceAyb.WideCross.Cells

/-!
# `eq:hole-force` for cells in a domain at any displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, items of any width, at displacement
`H = N - n`.  The growth of the shifted lists is a hypothesis `gr`.

* `hsq_block`: block triangularity of the change of a cell square.
* `hexists_cut`: up to the first changing phase the squares agree and every cell is cut.
* `hcross_cells`: `eq:hole-force` across a grid site, at a minimal delay.
* `hsq_split`: the strict entries through a changing phase vanish.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d H n : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- A nonzero lower change of a cell square needs a diagonal change between its indices. -/
theorem hsq_block (E : Setting h H g q M d Φ B₀) {k x j : ℕ} (hk : k < M) (j0 : 0 < j)
    (jx : j ≤ x) (xg : x < g) (ne : hsq E k x j ≠ hsq E 0 x j) :
    ∃ y, j ≤ y ∧ y ≤ x ∧ hsq E k y y ≠ hsq E 0 y y := by
  have M0 : 0 < M := by omega
  set W := hwin E hk
  set W₀ := hwin E M0
  have common : CommonUnits W.hE W₀.hE (g - 1) :=
    ⟨fun m hm => (W.units.left m hm).trans (W₀.units.left m hm).symm,
      fun m hm => (W.units.right m hm).trans (W₀.units.right m hm).symm⟩
  have val : ∀ i j : Fin (g - 1), (wK W.w - wK W₀.w) i j
      = hsq E k (i.val + 1) (j.val + 1) - hsq E 0 (i.val + 1) (j.val + 1) := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [← hsq_of_win E hk W (by omega) (by omega) (by omega) (by omega),
      ← hsq_of_win E M0 W₀ (by omega) (by omega) (by omega) (by omega)]
    unfold CellWin.sq
    rw [show W.s + (i.val + 1) = W.s + 1 + i.val by omega,
      show W.s + (j.val + 1) = W.s + 1 + j.val by omega,
      show W₀.s + (i.val + 1) = W₀.s + 1 + i.val by omega,
      show W₀.s + (j.val + 1) = W₀.s + 1 + j.val by omega]
    rfl
  have strict : ∀ r j, 0 < r → r < j → j < g → hsq E k r j - hsq E 0 r j = 0 :=
    fun r j r0 rj jg => sub_eq_zero.2 (hsq_strict E hk M0 r0 rj jg)
  obtain ⟨y, y1, y2, yne⟩ := (block_of_windows W.w W₀.w common
    (fun a b => hsq E k a b - hsq E 0 a b) val strict).1 x j j0 jx xg (sub_ne_zero.2 ne)
  exact ⟨y, y1, y2, sub_ne_zero.1 yne⟩

/-- Cells whose squares agree up to a cut of both carry the same labels up to it. -/
theorem hlabels_of_sq (E : Setting h H g q M d Φ B₀) {k k' c : ℕ} (hk : k < M) (hk' : k' < M)
    (cg : c < g) (W : CellWin h g k) (W' : CellWin h g k')
    (cut : Sep W.hE W.hL (W.s + c)) (cut' : Sep W'.hE W'.hL (W'.s + c))
    (same : ∀ x y, 0 < x → x ≤ y → y ≤ c → hsq E k x y = hsq E k' x y) :
    ∀ σ, 0 < σ → σ ≤ c → (wordX A (k * g + σ) = 1 ↔ wordX A (k' * g + σ) = 1) ∧
      (wordY A (k * g + σ) = 1 ↔ wordY A (k' * g + σ) = 1) := by
  intro σ σ0 σc
  have w : Window W.hE W.hL W.s c := ⟨by have := W.w.le; omega, W.w.left, cut⟩
  have w' : Window W'.hE W'.hL W'.s c := ⟨by have := W'.w.le; omega, W'.w.left, cut'⟩
  have v : ∀ {k : ℕ} (hk : k < M) (W : CellWin h g k) (w : Window W.hE W.hL W.s c)
      (i j : Fin c), wK w i j = hsq E k (i.val + 1) (j.val + 1) := by
    intro k hk W w i j
    have hi := i.isLt
    have hj := j.isLt
    rw [← hsq_of_win E hk W (by omega) (by omega) (by omega) (by omega)]
    unfold CellWin.sq
    rw [show W.s + (i.val + 1) = W.s + 1 + i.val by omega,
      show W.s + (j.val + 1) = W.s + 1 + j.val by omega]
    rfl
  obtain ⟨mS, mP⟩ := masks_of_visible w w' fun i j ij => by
    have hj := j.isLt
    have := Fin.le_def.1 ij
    rw [v hk W w, v hk' W' w']
    exact same _ _ (by omega) (by omega) (by omega)
  set i : Fin c := ⟨σ - 1, by omega⟩ with hi
  have mem : ∀ {k : ℕ} (W : CellWin h g k) (w : Window W.hE W.hL W.s c),
      (i ∈ Slab.wS w ↔ wordY A (k * g + σ) = 1) ∧
      (i ∈ Slab.wP w ↔ wordX A (k * g + σ) = 1) := by
    intro k W w
    obtain ⟨lt, wx, wy⟩ := W.words σ σ0 (by omega)
    have p : (pos w i).val = W.s + σ := by
      rw [pos_val]
      change W.s + 1 + (σ - 1) = _
      omega
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, wy, W.hL]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, p, wx, W.hL]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have m := mem W w
  have m' := mem W' w'
  exact ⟨by rw [← m.2, ← m'.2, mP], by rw [← m.1, ← m'.1, mS]⟩

/-- **Up to the first changing phase** above `r`: the diagonal entries do not change, and every
cell is cut there. -/
theorem hexists_cut (E : Setting h H g q M d Φ B₀) {r : ℕ} (rn : r ≤ n) (ng : n < g)
    (away : ∀ k < M, ∀ z, 0 < z → z < g → hsq E k z z ≠ hsq E 0 z z → n < z ∧ z + n < g) :
    ∃ c, r ≤ c ∧ c < g ∧ (∀ k < M, ∀ z, 0 < z → z ≤ c → hsq E k z z = hsq E 0 z z) ∧
      ∀ k < M, ∀ W : CellWin h g k, Sep W.hE W.hL (W.s + c) := by
  classical
  have M0 : 0 < M := by have := E.cells; omega
  set P : ℕ → Prop := fun x => r < x ∧ x < g ∧ ∃ k < M, hsq E k x x ≠ hsq E 0 x x with hP
  by_cases ex : ∃ x, P x
  · obtain ⟨h1, h2, k', hk', ne⟩ := Nat.find_spec ex
    set a := Nat.find ex with ha
    refine ⟨a - 1, by omega, by omega, fun k hk z z0 zc => ?_, fun k hk W => ?_⟩
    · by_contra c
      have := away k hk z z0 (by omega) c
      exact Nat.find_min ex (show z < a by omega) ⟨by omega, by omega, k, hk, c⟩
    · exact (hsep_of_change E (by omega) h2 hk' M0 hk ne W).2
  · refine ⟨g - 1, by omega, by omega, fun k hk z z0 zc => ?_, fun k _ W => W.w.right⟩
    by_contra c
    have := away k hk z z0 (by omega) c
    exact ex ⟨z, by omega, by omega, k, hk, c⟩

/-- A change of a diagonal entry at delay at least `n` is away from the grid. -/
theorem haway_of_minimal (E : Setting h H g q M d Φ B₀) (_n0 : 0 < n) (_ng : n < g)
    (gr : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (hlist H Φ v) x) → n < x.val)
    (minimal : ∀ k < M, ∀ z, 0 < z → z < g → hsq E k z z ≠ hsq E 0 z z →
      ∀ v < n, Function.Periodic (hlist H Φ v) (z : ZMod g)) :
    ∀ k < M, ∀ z, 0 < z → z < g → hsq E k z z ≠ hsq E 0 z z → n < z ∧ z + n < g := by
  intro k hk z z0 zg ne
  have per := minimal k hk z z0 zg ne
  have zval : (z : ZMod g).val = z := ZMod.val_natCast_of_lt zg
  have z_ne : (z : ZMod g) ≠ 0 := fun e => by
    rw [e, ZMod.val_zero] at zval
    omega
  have h1 := gr _ z_ne per
  have h2 := gr _ (neg_ne_zero.2 z_ne) fun v hv => (per v hv).neg
  have : NeZero (z : ZMod g) := ⟨z_ne⟩
  rw [ZMod.val_neg_of_ne_zero, zval] at h2
  omega

/-- **`eq:hole-force` for cells in a domain**: at a minimal delay `n`, the lower entries of
adjusted length at most `n` across the next grid site agree at two cells of the domain. -/
theorem hcross_cells (E : Setting h H g q M d Φ B₀) {a l k k₀ κ κ₀ : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hk : k + 1 < M) (hk₀ : k₀ + 1 < M) (hκ : κ * g + a = k * g) (hκ₀ : κ₀ * g + a = k₀ * g)
    (P : ShiftedPairFacts g H (hlist H Φ) (domBoard S) κ (hsq E k) (hsq E (k + 1)))
    (P₀ : ShiftedPairFacts g H (hlist H Φ) (domBoard S) κ₀ (hsq E k₀) (hsq E (k₀ + 1)))
    (n0 : 0 < n) (ng : n < g)
    (gr : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (hlist H Φ v) x) → n < x.val)
    (minimal : ∀ m < M, ∀ z, 0 < z → z < g → hsq E m z z ≠ hsq E 0 z z →
      ∀ v < n, Function.Periodic (hlist H Φ v) (z : ZMod g)) :
    ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      (domBoard S).ent ((κ * g + I : ℕ) : ℤ) (κ * g + J : ℕ)
        = (domBoard S).ent ((κ₀ * g + I : ℕ) : ℤ) (κ₀ * g + J : ℕ) := by
  intro I J J0 Jg gI I2 len
  have g0 := E.g0
  have M0 : 0 < M := by omega
  set r := I - g with hr
  have r0 : 0 < r := by omega
  have rn : r ≤ n := by omega
  have away := haway_of_minimal E n0 ng gr minimal
  obtain ⟨c, rc, cg, still, cut⟩ := hexists_cut E rn ng away
  -- the cell of the word at which the domain starts
  obtain ⟨α, hα⟩ := S.dvd_offset
  have eα : a = α * g := by rw [hα, mul_comm]
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by omega
    exact le_of_mul_le_mul_right this g0
  have αM : α < M := by omega
  have labels : ∀ m < M, ∀ m' < M, ∀ σ, 0 < σ → σ ≤ c →
      (wordX A (m * g + σ) = 1 ↔ wordX A (m' * g + σ) = 1) ∧
        (wordY A (m * g + σ) = 1 ↔ wordY A (m' * g + σ) = 1) := by
    intro m hm m' hm'
    refine hlabels_of_sq E hm hm' cg (hwin E hm) (hwin E hm') (cut _ hm _) (cut _ hm' _)
      fun x y x0 xy yc => ?_
    rcases xy.lt_or_eq with lt | rfl
    · exact hsq_strict E hm hm' x0 lt (by omega)
    · rw [still m hm x x0 yc, still m' hm' x x0 yc]
  set W := hwin E hk with hW
  have mk : (k + 1) * g = k * g + g := by ring
  have mk₀ : (k₀ + 1) * g = k₀ * g + g := by ring
  have fit : κ * g + 2 * g ≤ l := P.fit
  have fit₀ : κ₀ * g + 2 * g ≤ l := P₀.fit
  have sL : W.s + c < W.L := (W.words c (by omega) cg).1
  have w : Window W.hE W.hL W.s c := ⟨sL.le, W.w.left, cut _ hk W⟩
  -- the labels of the domain after either grid
  have lab : ∀ (m μ : ℕ), m + 1 < M → μ * g + a = m * g → μ * g + 2 * g ≤ l →
      ∀ σ, 0 < σ → σ ≤ c → (wordX W.E (W.s + σ) = 1 ↔ wordX D (μ * g + g + σ) = 1) ∧
        (wordY W.E (W.s + σ) = 1 ↔ wordY D (μ * g + g + σ) = 1) := by
    intro m μ hm hμ fm σ σ0 σc
    obtain ⟨-, wx, wy⟩ := W.words σ σ0 (by omega)
    obtain ⟨dx, dy⟩ := words (μ * g + g + σ) (by omega)
    have mm : (m + 1) * g = m * g + g := by ring
    have e : a + (μ * g + g + σ) = (m + 1) * g + σ := by omega
    obtain ⟨lx, ly⟩ := labels (k + 1) hk (m + 1) hm σ σ0 σc
    exact ⟨by rw [wx, dx, e, lx], by rw [wy, dy, e, ly]⟩
  -- the initial inputs of the domain
  have start : ∀ σ, 0 < σ → σ ≤ c →
      (wordX D σ = 1 ↔ wordX D (κ * g + g + σ) = 1) ∧
        (wordY D σ = 1 ↔ wordY D (κ * g + g + σ) = 1) := by
    intro σ σ0 σc
    obtain ⟨dx, dy⟩ := words σ (by omega)
    obtain ⟨ex, ey⟩ := words (κ * g + g + σ) (by omega)
    have e : a + (κ * g + g + σ) = (k + 1) * g + σ := by omega
    obtain ⟨lx, ly⟩ := labels α αM (k + 1) hk σ σ0 σc
    exact ⟨by rw [dx, ex, e, eα, lx], by rw [dy, ey, e, eα, ly]⟩
  -- the column as entries of the board
  have col : ∀ (μ : ℕ), μ * g + 2 * g ≤ l → ∀ x : ℤ,
      gridCol S.pair.left S.pair.span_left (μ * g) J x
        = (domBoard S).ent ((μ * g : ℕ) + x) (μ * g + J : ℕ) := by
    intro μ fm x
    unfold gridCol
    split_ifs with c0
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le c0
      rw [hp, Int.toNat_natCast, domBoard_nat S (by omega)]
    · rw [domBoard_out S (by omega)]
  have inside : ∀ (m μ : ℕ) (c₀ c₁ : ℕ → ℕ → HField),
      ShiftedPairFacts g H (hlist H Φ) (domBoard S) μ c₀ c₁ → ∀ x : ℕ, 0 < x → x < g →
      gridCol S.pair.left S.pair.span_left (μ * g) J x = c₀ x J := by
    intro m μ c₀ c₁ Q x x0 xg
    rw [col μ Q.fit, ← Nat.cast_add, Q.sq x J x0 xg J0 Jg]
  have wall : ∀ (μ : ℕ) (c₀ c₁ : ℕ → ℕ → HField),
      ShiftedPairFacts g H (hlist H Φ) (domBoard S) μ c₀ c₁ → ∀ x : ℤ, x ≤ 0 →
      gridCol S.pair.left S.pair.span_left (μ * g) J x = 0 := by
    intro μ c₀ c₁ Q x x0
    rw [col μ Q.fit]
    exact Q.left _ _ (by omega) (by omega) (by omega)
  have kM : k < M := by omega
  have k₀M : k₀ < M := by omega
  have res := column_cross S.pair.left S.pair.left (p₁ := κ * g) (p₂ := κ₀ * g) (g := g)
    (J := J) S.pair.span_left S.pair.span_left w sL (by omega) (by omega) J0 Jg
    (lab k κ hk hκ fit) (lab k₀ κ₀ hk₀ hκ₀ fit₀) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ σ0 σc => (start σ σ0 σc).2.1) (fun σ σ0 σc => (start σ σ0 σc).1.2)
    (fun x x0 xg => by
      obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le x0.le
      have x0' : 0 < x' := by exact_mod_cast x0
      have xg' : x' < g := by exact_mod_cast xg
      rw [inside k κ _ _ P x' x0' xg', inside k₀ κ₀ _ _ P₀ x' x0' xg']
      rcases lt_or_ge x' J with lt | ge
      · exact hsq_strict E kM k₀M x0' lt Jg
      have same : ∀ m < M, hsq E m x' J = hsq E 0 x' J := by
        intro m hm
        by_contra ne
        obtain ⟨y, y1, y2, yne⟩ := hsq_block E hm J0 ge xg' ne
        have := away m hm y (by omega) (by omega) yne
        omega
      rw [same k kM, same k₀ k₀M])
    (wall κ _ _ P) (wall κ₀ _ _ P₀) r0 rc
  have gr : g + r = I := by omega
  rw [gr, col κ fit, col κ₀ fit₀] at res
  exact_mod_cast res

/-- **The strict entries through a changing phase vanish** in every cell. -/
theorem hsq_split (E : Setting h H g q M d Φ B₀) {a m m' k x y : ℕ} (hm : m < M) (hm' : m' < M)
    (hk : k < M) (change : hsq E m a a ≠ hsq E m' a a) (x0 : 0 < x) (xa : x < a) (ay : a < y)
    (yg : y < g) : hsq E k x y = 0 := by
  have sep := (hsep_of_change E (by omega) (by omega) hm hm' hk change (hwin E hk)).1
  rw [← hsq_of_win E hk (hwin E hk) x0 (by omega) (by omega) yg]
  set W := hwin E hk
  have sy := (W.words y (by omega) yg).1
  unfold CellWin.sq
  exact cM_eq_zero_of_sep W.hE W.hL sep (by omega) (by omega) (by omega) (by omega)

end SkewExistenceAyb.WideCross
