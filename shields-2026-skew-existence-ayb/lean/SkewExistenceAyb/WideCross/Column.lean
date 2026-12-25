/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Cross

/-!
# `eq:hole-force` across a grid site, for two words

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`.  A column of the individual kernel
is compared at two grid sites, possibly of two different words.  If the two columns agree before
the grid and the positions after the grid carry one common window, whose holes and tests are holes
and tests for the initial inputs, then the columns agree across the grid.

* `gridCol`: the column `J` of a cell, read at positions relative to the start of the cell.
* `column_cross`: the comparison.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

/-- The column `J` of the cell starting at `p`, at the position `p + x` of the word. -/
noncomputable def gridCol {F : Diagram} (hF : IsConnectedSkew F) {N : ℕ}
    (hN : SkewGluing.span F = N) (p J : ℕ) (x : ℤ) : HField :=
  if 0 ≤ (p : ℤ) + x then SkewExistenceAyb.ent (cM hF hN) ((p : ℤ) + x).toNat (N - (p + J)) else 0

/-- A convolution against the column, written at distances from the position `p + u`. -/
private theorem conv_gridCol {F : Diagram} (hF : IsConnectedSkew F) {N : ℕ}
    (hN : SkewGluing.span F = N) (p J u U : ℕ) (hU : p + u < U) (f : ℕ → HField) :
    ∑ t ∈ range (p + u + 1), f (p + u - t)
        * SkewExistenceAyb.ent (cM hF hN) t (N - (p + J))
      = ∑ e ∈ range U, f e * gridCol hF hN p J ((u : ℤ) - e) := by
  rw [← sum_range_reflect, ← sum_subset (range_mono (show p + u + 1 ≤ U by omega))]
  · refine sum_congr rfl fun e he => ?_
    have := mem_range.1 he
    rw [show p + u + 1 - 1 - e = p + u - e by omega, show p + u - (p + u - e) = e by omega,
      gridCol, ite_eq_left (by omega),
      show ((p : ℤ) + ((u : ℤ) - e)).toNat = p + u - e by omega]
  · intro e _ he
    have : p + u < e := by
      rw [mem_range] at he
      omega
    rw [gridCol, ite_eq_right (by omega), mul_zero]

/-- **`eq:hole-force` across a grid site.**  The two cells start at `p₁` and `p₂`, their grids are
at `g` further on, and the window of length `c` carries the labels of the `c` positions after
either grid.  `before` and `wall` are the agreement of the columns up to the grid; `inputs` and
`tests` say that the holes and tests of the window are holes and tests of the initial inputs of
the first word.  Then the columns agree at the first `c` positions after the grid. -/
theorem column_cross {F₁ F₂ E : Diagram} (hF₁ : IsConnectedSkew F₁) (hF₂ : IsConnectedSkew F₂)
    {hE : IsConnectedSkew E} {N₁ N₂ L s c g p₁ p₂ J : ℕ} (hN₁ : SkewGluing.span F₁ = N₁)
    (hN₂ : SkewGluing.span F₂ = N₂) {hL : SkewGluing.span E = L} (w : Window hE hL s c)
    (sL : s + c < L) (l₁ : p₁ + g + c < N₁) (l₂ : p₂ + g + c < N₂) (J0 : 0 < J) (Jg : J < g)
    (lab₁ : ∀ σ, 0 < σ → σ ≤ c → (wordX E (s + σ) = 1 ↔ wordX F₁ (p₁ + g + σ) = 1) ∧
      (wordY E (s + σ) = 1 ↔ wordY F₁ (p₁ + g + σ) = 1))
    (lab₂ : ∀ σ, 0 < σ → σ ≤ c → (wordX E (s + σ) = 1 ↔ wordX F₂ (p₂ + g + σ) = 1) ∧
      (wordY E (s + σ) = 1 ↔ wordY F₂ (p₂ + g + σ) = 1))
    (units : ∀ m < g + c, coeff m (uS hF₁) = coeff m (uS hF₂))
    (turned : ∀ m < g + c, coeff m (uS (isConnectedSkew_rotate hF₁))⁻¹
      = coeff m (uS (isConnectedSkew_rotate hF₂))⁻¹)
    (inputs : ∀ σ, 0 < σ → σ ≤ c → wordY F₁ σ = 1 → wordY F₁ (p₁ + g + σ) = 1)
    (tests : ∀ σ, 0 < σ → σ ≤ c → wordX F₁ (p₁ + g + σ) = 1 → wordX F₁ σ = 1)
    (before : ∀ x : ℤ, 0 < x → x < g → gridCol hF₁ hN₁ p₁ J x = gridCol hF₂ hN₂ p₂ J x)
    (wall₁ : ∀ x : ℤ, x ≤ 0 → gridCol hF₁ hN₁ p₁ J x = 0)
    (wall₂ : ∀ x : ℤ, x ≤ 0 → gridCol hF₂ hN₂ p₂ J x = 0)
    {r : ℕ} (r0 : 0 < r) (rc : r ≤ c) :
    gridCol hF₁ hN₁ p₁ J ((g + r : ℕ) : ℤ) = gridCol hF₂ hN₂ p₂ J ((g + r : ℕ) : ℤ) := by
  set z₁ := gridCol hF₁ hN₁ p₁ J with hz₁
  set z₂ := gridCol hF₂ hN₂ p₂ J with hz₂
  set δ : ℕ → HField := fun i => z₁ ((g : ℤ) + i) - z₂ ((g : ℤ) + i) with hδ
  -- an equation with coefficients `f₁`, `f₂` at the two cells
  have equation : ∀ (f₁ f₂ : ℕ → HField), (∀ m < g + c, f₁ m = f₂ m) → ∀ σ, σ ≤ c → f₁ σ = 0 →
      ∑ t ∈ range (p₁ + (g + σ) + 1), f₁ (p₁ + (g + σ) - t)
          * SkewExistenceAyb.ent (cM hF₁ hN₁) t (N₁ - (p₁ + J))
        = ∑ t ∈ range (p₂ + (g + σ) + 1), f₂ (p₂ + (g + σ) - t)
          * SkewExistenceAyb.ent (cM hF₂ hN₂) t (N₂ - (p₂ + J)) →
      ∑ e ∈ range σ, f₁ e * δ (σ - e) = 0 := by
    intro f₁ f₂ same σ σc fσ eq
    set U := p₁ + p₂ + g + σ + 1 with hU
    rw [conv_gridCol hF₁ hN₁ p₁ J (g + σ) U (by omega) f₁,
      conv_gridCol hF₂ hN₂ p₂ J (g + σ) U (by omega) f₂, ← hz₁, ← hz₂, ← sub_eq_zero,
      ← sum_sub_distrib] at eq
    rw [← sum_subset (range_mono (show σ + 1 ≤ U by omega))] at eq
    · rw [sum_range_succ, ← same σ (by omega), fσ, zero_mul, zero_mul, sub_self,
        add_zero] at eq
      refine Eq.trans (sum_congr rfl fun e he => ?_) eq
      have eσ := mem_range.1 he
      rw [← same e (by omega), ← mul_sub]
      simp only [hδ]
      rw [show ((g + σ : ℕ) : ℤ) - e = (g : ℤ) + ((σ - e : ℕ) : ℤ) by
        rw [Nat.cast_sub eσ.le, Nat.cast_add]; ring]
    · intro e _ he
      have : σ < e := by
        rw [mem_range] at he
        omega
      by_cases c' : ((g + σ : ℕ) : ℤ) - e ≤ 0
      · rw [wall₁ _ c', wall₂ _ c', mul_zero, mul_zero, sub_self]
      · rw [before _ (by omega) (by omega), ← same e (by omega), sub_self]
  set v : Fin c → HField := fun i => δ (i.val + 1) with hv
  set y := lower c (uS hF₁) *ᵥ v with hy
  have row : ∀ (f : PowerSeries HField) (i : Fin c),
      (lower c f *ᵥ v) i = ∑ e ∈ range (i.val + 1), coeff e f * δ (i.val + 1 - e) := by
    intro f i
    have hi := i.isLt
    have : (lower c f *ᵥ v) i
        = ∑ j ∈ range c, if j ≤ i.val then coeff (i.val - j) f * δ (j + 1) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then
        coeff (i.val - j) f * δ (j + 1) else 0)]
      change ∑ j, lower c f i j * v j = _
      refine sum_congr rfl fun j _ => ?_
      change (if j.val ≤ i.val then _ else 0) * _ = _
      rw [ite_mul, zero_mul]
    rw [this, ← sum_filter]
    have e : (range c).filter (· ≤ i.val) = range (i.val + 1) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [e, ← sum_range_reflect]
    refine sum_congr rfl fun e he => ?_
    have := mem_range.1 he
    rw [show i.val + 1 - 1 - e = i.val - e by omega, show i.val - (i.val - e) = e by omega,
      show i.val - e + 1 = i.val + 1 - e by omega]
  have col₁ := column_equations hF₁ hN₁ (J := p₁ + J) (by omega)
  have col₂ := column_equations hF₂ hN₂ (J := p₂ + J) (by omega)
  -- membership in the masks of the window
  have mem : ∀ i : Fin c, (i ∈ Slab.wS w ↔ wordY E (s + (i.val + 1)) = 1) ∧
      (i ∈ Slab.wP w ↔ wordX E (s + (i.val + 1)) = 1) := by
    intro i
    have hi := i.isLt
    have p : (pos w i).val = s + (i.val + 1) := by
      rw [pos_val]
      omega
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, hL]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, p, hL]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have supp : ∀ i : Fin c, i ∉ Slab.wS w → y i = 0 := by
    intro i hole
    have hi := i.isLt
    set σ := i.val + 1 with hσ
    have nE : wordY E (s + σ) ≠ 1 := fun c1 => hole ((mem i).1.2 c1)
    have nY₁ : wordY F₁ (p₁ + g + σ) ≠ 1 := fun c => nE ((lab₁ σ (by omega) (by omega)).2.2 c)
    have nY₂ : wordY F₂ (p₂ + g + σ) ≠ 1 := fun c => nE ((lab₂ σ (by omega) (by omega)).2.2 c)
    rw [hy, row]
    refine equation (fun e => coeff e (uS hF₁)) (fun e => coeff e (uS hF₂)) units σ (by omega)
      ?_ ?_
    · rw [uS, PowerSeries.coeff_mk]
      by_contra ne
      have h1 := (uA_ne_zero_iff hF₁).1 ne
      rw [boundaryY, mem_filter] at h1
      exact nY₁ (inputs σ (by omega) (by omega) h1.2)
    have holeAt : ∀ (F : Diagram) (p : ℕ), wordY F (p + g + σ) ≠ 1 →
        ¬(p + (g + σ) ∈ boundaryY F ∧ p + (g + σ) ≠ 0) := by
      intro F p n c1
      rw [boundaryY, mem_filter, ← Nat.add_assoc] at c1
      exact n c1.1.2
    rw [col₁.1 _ (by omega) (holeAt F₁ p₁ nY₁), col₂.1 _ (by omega) (holeAt F₂ p₂ nY₂)]
  have test : ∀ i : Fin c, i ∈ Slab.wP w → (lower c hS *ᵥ y) i = 0 := by
    intro i ti
    have hi := i.isLt
    set σ := i.val + 1 with hσ
    have xE : wordX E (s + σ) = 1 := (mem i).2.1 ti
    have X₁ : wordX F₁ (p₁ + g + σ) = 1 := (lab₁ σ (by omega) (by omega)).1.1 xE
    have X₂ : wordX F₂ (p₂ + g + σ) = 1 := (lab₂ σ (by omega) (by omega)).1.1 xE
    have prod : lower c hS *ᵥ y = lower c (hS * uS hF₁) *ᵥ v := by
      rw [hy, mulVec_mulVec]
      congr 1
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact toep_mul hS (uS hF₁)
    rw [prod, row]
    refine equation (fun e => coeff e (hS * uS hF₁)) (fun e => coeff e (hS * uS hF₂))
      (fun m mc => ?_) σ (by omega) ?_ ?_
    · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine sum_congr rfl fun ab hab => ?_
      have := mem_antidiagonal.1 hab
      rw [units ab.2 (by omega)]
    · rw [coeff_hS_mul_uS]
      refine vA_test hF₁ ?_ (by omega)
      rw [boundaryX, mem_filter, mem_range]
      exact ⟨by omega, tests σ (by omega) (by omega) X₁⟩
    have testAt : ∀ (F : Diagram) (N p : ℕ), SkewGluing.span F = N → p + g + c < N →
        wordX F (p + g + σ) = 1 → p + (g + σ) ∈ boundaryX F := by
      intro F N p hN l x
      rw [boundaryX, mem_filter, mem_range, hN, ← Nat.add_assoc]
      exact ⟨by omega, x⟩
    rw [col₁.2 _ (by omega) (testAt F₁ N₁ p₁ hN₁ l₁ X₁) (by omega),
      col₂.2 _ (by omega) (testAt F₂ N₂ p₂ hN₂ l₂ X₂) (by omega),
      ite_eq_left (by omega : p₁ + J ≤ p₁ + (g + σ)),
      ite_eq_left (by omega : p₂ + J ≤ p₂ + (g + σ)),
      show p₁ + (g + σ) - (p₁ + J) = g + σ - J by omega,
      show p₂ + (g + σ) - (p₂ + J) = g + σ - J by omega, turned _ (by omega)]
  -- the window square is invertible
  have y0 : y = 0 := by
    have inv := isPaddedInverse_window w
    have id : (wL w * lower c hS) *ᵥ y = y := by
      funext x
      change ∑ x', (wL w * lower c hS) x x' * y x' = y x
      by_cases hx : x ∈ Slab.wS w
      · rw [sum_eq_single x]
        · rw [inv.left x hx x hx, ite_eq_left rfl, one_mul]
        · intro x' _ ne
          by_cases hx' : x' ∈ Slab.wS w
          · rw [inv.left x hx x' hx', ite_eq_right ne.symm, zero_mul]
          · rw [supp x' hx', mul_zero]
        · simp
      · rw [supp x hx]
        refine sum_eq_zero fun x' _ => ?_
        have : (wL w * lower c hS) x x' = 0 := by
          rw [mul_apply]
          exact sum_eq_zero fun p _ => by
            rw [show wL w x p = 0 from by_contra fun d => hx (inv.support x p d).1, zero_mul]
        rw [this, zero_mul]
    rw [← id, ← mulVec_mulVec]
    funext x
    change ∑ p, wL w x p * (lower c hS *ᵥ y) p = 0
    refine sum_eq_zero fun p _ => ?_
    by_cases hp : p ∈ Slab.wP w
    · rw [test p hp, mul_zero]
    · rw [show wL w x p = 0 from by_contra fun d => hp (inv.support x p d).2, zero_mul]
  have v0 : v = 0 := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have inv : lower (c' + 1) (uS hF₁)⁻¹ * lower (c' + 1) (uS hF₁) = 1 := by
      change toep c' (uS hF₁)⁻¹ * toep c' (uS hF₁) = 1
      rw [toep_mul, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), toep_one]
    have := congrArg (lower (c' + 1) (uS hF₁)⁻¹ *ᵥ ·) y0
    simpa only [hy, mulVec_mulVec, inv, one_mulVec, mulVec_zero] using this
  have dr := congrFun v0 ⟨r - 1, by omega⟩
  simp only [hv, hδ, Pi.zero_apply] at dr
  rw [show r - 1 + 1 = r by omega, sub_eq_zero] at dr
  rw [Nat.cast_add]
  exact dr

end SkewExistenceAyb.WideCross
