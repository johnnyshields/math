/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Cells
import SkewExistenceAyb.Boundary.NativeSupport

/-!
# The end cells of a domain

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, at `H = 0`.  The units of a domain
are those of the word below `g`, so they carry the labels of the initial cell; the turned units
carry those of the final cell.

* `sq_of_labels`: cells with the same labels have the same square.
* `labels_of_units`: two words with the same lower units have the same labels below `g`.
* `sq_first`, `sq_last`: the first and last cells of every domain have the squares of the first
  and last cells of the word.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- Cells with the same labels have the same square. -/
theorem sq_of_labels (E : Setting h 0 g q M d Φ B₀) {k k' : ℕ} (hk : k < M) (hk' : k' < M)
    (lab : ∀ σ, 0 < σ → σ < g → (wordX A (k * g + σ) = 1 ↔ wordX A (k' * g + σ) = 1) ∧
      (wordY A (k * g + σ) = 1 ↔ wordY A (k' * g + σ) = 1))
    {x y : ℕ} (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : sq E k x y = sq E k' x y := by
  set W := win E hk
  set W' := win E hk'
  have mem : ∀ {k : ℕ} (W : CellWin h g k) (i : Fin (g - 1)),
      (i ∈ Slab.wS W.w ↔ wordY A (k * g + (i.val + 1)) = 1) ∧
      (i ∈ Slab.wP W.w ↔ wordX A (k * g + (i.val + 1)) = 1) := by
    intro k W i
    have hi := i.isLt
    obtain ⟨lt, wx, wy⟩ := W.words (i.val + 1) (by omega) (by omega)
    have p : (pos W.w i).val = W.s + (i.val + 1) := by
      rw [pos_val]
      omega
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, wy, W.hL]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, p, wx, W.hL]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have mS : Slab.wS W.w = Slab.wS W'.w := by
    ext i
    have hi := i.isLt
    rw [(mem W i).1, (mem W' i).1]
    exact (lab _ (by omega) (by omega)).2
  have mP : Slab.wP W.w = Slab.wP W'.w := by
    ext i
    have hi := i.isLt
    rw [(mem W i).2, (mem W' i).2]
    exact (lab _ (by omega) (by omega)).1
  have common : CommonUnits W.hE W'.hE (g - 1) :=
    ⟨fun m hm => (W.units.left m hm).trans (W'.units.left m hm).symm,
      fun m hm => (W.units.right m hm).trans (W'.units.right m hm).symm⟩
  have ker := wK_congr W.w W'.w mS mP common
  have v : ∀ {k : ℕ} (hk : k < M) (W : CellWin h g k),
      wK W.w ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ = sq E k x y := by
    intro k hk W
    rw [← sq_of_win E hk W x0 xg y0 yg]
    unfold CellWin.sq
    have e1 : W.s + x = W.s + 1 + (x - 1) := by omega
    have e2 : W.s + y = W.s + 1 + (y - 1) := by omega
    rw [e1, e2]
    rfl
  rw [← v hk W, ← v hk' W', ker]

omit [NeZero g] in
/-- Two words whose units agree below `g` have the same labels below `g`. -/
theorem labels_of_units {A₁ A₂ : Diagram} (h₁ : IsConnectedSkew A₁) (h₂ : IsConnectedSkew A₂)
    (units : ∀ m < g, coeff m (uS h₁) = coeff m (uS h₂)) {σ : ℕ} (σg : σ < g)
    (l₁ : σ < SkewGluing.span A₁) (l₂ : σ < SkewGluing.span A₂) :
    (wordX A₁ σ = 1 ↔ wordX A₂ σ = 1) ∧ (wordY A₁ σ = 1 ↔ wordY A₂ σ = 1) := by
  constructor
  · have v : vA h₁ σ = vA h₂ σ := by
      rw [← coeff_hS_mul_uS, ← coeff_hS_mul_uS, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine sum_congr rfl fun ab hab => ?_
      have := mem_antidiagonal.1 hab
      rw [units ab.2 (by omega)]
    have mem : ∀ {X : Diagram}, σ < SkewGluing.span X → (σ ∈ boundaryX X ↔ wordX X σ = 1) := by
      intro X l
      rw [boundaryX, mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [← mem l₁, ← mem l₂, ← vA_eq_zero_iff h₁ l₁, ← vA_eq_zero_iff h₂ l₂, v]
  · have u : uA h₁ σ = uA h₂ σ := by
      have := units σ σg
      rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
    have mem : ∀ {X : Diagram}, σ < SkewGluing.span X → (σ ∈ boundaryY X ↔ wordY X σ = 1) := by
      intro X l
      rw [boundaryY, mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [← mem l₁, ← mem l₂, ← uA_ne_zero_iff h₁, ← uA_ne_zero_iff h₂, u]

/-- **The first cell of a domain** has the square of the first cell of the word. -/
theorem sq_first (E : Setting h 0 g q M d Φ B₀) {a l α x y : ℕ} {D D' : Diagram}
    (S : Domain h 0 g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (ea : α * g = a) (hα : α < M)
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : sq E α x y = sq E 0 x y := by
  refine sq_of_labels E hα (by omega) (fun σ σ0 σg => ?_) x0 xg y0 yg
  have two := S.two
  have fit := S.fit
  obtain ⟨dx, dy⟩ := words σ (by omega)
  have lab := labels_of_units S.pair.left h.left S.units σg
    (by rw [S.pair.span_left]; omega) (by rw [h.span_left]; omega)
  rw [ea, ← dx, ← dy, zero_mul, zero_add]
  exact lab

/-- **The last cell of a domain** has the square of the last cell of the word. -/
theorem sq_last (E : Setting h 0 g q M d Φ B₀) {a l β x y : ℕ} {D D' : Diagram}
    (S : Domain h 0 g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (eb : β * g + g = a + l) (hβ : β < M)
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) :
    sq E β x y = sq E (M - 1) x y := by
  refine sq_of_labels E hβ (by omega) (fun σ σ0 σg => ?_) x0 xg y0 yg
  have two := S.two
  have fit := S.fit
  have eN : (M - 1) * g + g = N := by
    rw [E.span, ← Nat.succ_mul]
    congr 1
    omega
  -- the turned words at the position `g - σ` before their closing
  have lab := labels_of_units (σ := g - σ) (isConnectedSkew_rotate S.pair.left)
    (isConnectedSkew_rotate h.left) S.turned (by omega)
    (by rw [span_rotate, S.pair.span_left]; omega)
    (by rw [span_rotate, h.span_left]; omega)
  have l1 : g - σ ≤ SkewGluing.span D := by rw [S.pair.span_left]; omega
  have l2 : g - σ ≤ SkewGluing.span A := by rw [h.span_left]; omega
  rw [wordX_rotate S.pair.left l1, wordX_rotate h.left l2, wordY_rotate S.pair.left l1,
    wordY_rotate h.left l2, S.pair.span_left, h.span_left] at lab
  obtain ⟨dx, dy⟩ := words (l - (g - σ)) (by omega)
  have e1 : a + (l - (g - σ)) = β * g + σ := by omega
  have e2 : N - (g - σ) = (M - 1) * g + σ := by omega
  rw [dx, dy, e1, e2] at lab
  exact ⟨lab.2, lab.1⟩

end SkewExistenceAyb.WideCross
