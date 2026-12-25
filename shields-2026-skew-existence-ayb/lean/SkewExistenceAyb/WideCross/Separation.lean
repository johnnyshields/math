/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Shifted

/-!
# The singleton separation at any displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, items of any width, at displacement
`H = N - n`.

* `hitem_diag`: the diagonal inside a positive piece is the same in every cell.
* `hsep_of_change`: a changing phase is cut on both sides in every cell.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d H κ : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- The squares of a chosen window are those of its cell. -/
theorem hker_sq {k : ℕ} (C : CellWin h g k) (E : Setting h H g q M d Φ B₀) (hk : k < M)
    (a b : ℕ) (a0 : 0 < a) (ag : a < g) (b0 : 0 < b) (bg : b < g) :
    SkewExistenceAyb.ent (cM C.hE C.hL) (C.s + a) (C.L - (C.s + b)) = hsq E k a b :=
  hsq_of_win E hk C a0 ag b0 bg

/-- An item of one cell word is an item of every cell word, at the same cell coordinates. -/
theorem hitem_transfer (E : Setting h H g q M d Φ B₀) {k k' : ℕ} (hk : k < M) (hk' : k' < M)
    (C : CellWin h g k) (C' : CellWin h g k') {α β : ℕ} (α0 : 0 < α) (βg : β < g)
    (I : IsPositiveItem (wordX C.E) (wordY C.E) (C.s + α) (C.s + β))
    (bs : C.s + β < SkewGluing.span C.E) :
    IsPositiveItem (wordX C'.E) (wordY C'.E) (C'.s + α) (C'.s + β) ∧
      C'.s + β < SkewGluing.span C'.E := by
  have αβ : α < β := by have := I.lt; omega
  -- an item of `E₁` with a nonzero extreme gives an item of `E₂` containing it
  have cover : ∀ {k₁ k₂ : ℕ}, k₁ < M → k₂ < M → ∀ (C₁ : CellWin h g k₁)
      (C₂ : CellWin h g k₂) (x y : ℕ), 0 < x → y < g →
      IsPositiveItem (wordX C₁.E) (wordY C₁.E) (C₁.s + x) (C₁.s + y) →
      C₁.s + y < SkewGluing.span C₁.E →
      ∃ x' y', 0 < x' ∧ x' ≤ x ∧ y ≤ y' ∧ y' < g ∧
        IsPositiveItem (wordX C₂.E) (wordY C₂.E) (C₂.s + x') (C₂.s + y') ∧
        C₂.s + y' < SkewGluing.span C₂.E := by
    intro k₁ k₂ h1 h2 C₁ C₂ x y x0 yg J js
    have xy : x < y := by have := J.lt; omega
    obtain ⟨D, hD⟩ := exists_itemOf C₁.hE J js
    have row := hD.opening_row C₁.hE C₁.hL (y := 0) (Nat.zero_le _)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu hD C₁.hE).2, one_mul,
      Nat.sub_zero, show C₁.s + x + (C₁.s + y - (C₁.s + x)) = C₁.s + y by omega] at row
    have ne : hsq E k₁ x y ≠ 0 := by
      rw [← hker_sq C₁ E (by assumption) x y x0 (by omega) (by omega) yg, row, neg_ne_zero]
      exact inv_ne_zero (chi_ne_zero hD.connected)
    have ne' : SkewExistenceAyb.ent (cM C₂.hE C₂.hL) (C₂.s + x) (C₂.L - (C₂.s + y)) ≠ 0 := by
      rw [hker_sq C₂ E (by assumption) x y x0 (by omega) (by omega) yg]
      rwa [hsq_strict E h2 h1 x0 xy yg]
    have yL := (C₂.words y (by omega) yg).1
    obtain ⟨a, b, au, vb, J', bs'⟩ := exists_item_of_cM_ne_zero C₂.hE C₂.hL
      (u := C₂.s + x) (v := C₂.s + y) (by omega) (by omega) yL ne'
    have inn := C₂.inside a b x J' bs' x0 (by omega) au (by omega)
    refine ⟨a - C₂.s, b - C₂.s, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rwa [show C₂.s + (a - C₂.s) = a by omega, show C₂.s + (b - C₂.s) = b by omega]
    · omega
  obtain ⟨x', y', x0, xa, by', yg, J, js⟩ := cover hk hk' C C' α β α0 βg I bs
  obtain ⟨x'', y'', x0'', xa'', by'', yg'', J'', -⟩ := cover hk' hk C' C x' y' x0 yg J js
  -- items of one word which overlap are equal
  have xx : x'' = α := by
    by_contra c
    have h1 := J''.above (C.s + α - 1) (by omega) (by omega)
    have h2 := I.cut
    omega
  have yy : y'' = β := by
    rw [xx] at J''
    have := IsPositiveItem.end_unique J'' I
    omega
  have e1 : x' = α := by omega
  have e2 : y' = β := by omega
  rw [e1, e2] at J
  rw [e2] at js
  exact ⟨J, js⟩

/-- **The diagonal inside an item does not change** (`subsec:empty-colors`, the positive pieces
are literal). -/
theorem hitem_diag (E : Setting h H g q M d Φ B₀) {k m m' : ℕ} (hk : k < M) (hm : m < M)
    (hm' : m' < M) (C : CellWin h g k) {α β : ℕ} (α0 : 0 < α) (βg : β < g)
    (I : IsPositiveItem (wordX C.E) (wordY C.E) (C.s + α) (C.s + β))
    (bs : C.s + β < SkewGluing.span C.E) {y : ℕ} (αy : α ≤ y) (yβ : y ≤ β) :
    hsq E m y y = hsq E m' y y := by
  have αβ : α < β := by have := I.lt; omega
  obtain ⟨C₁⟩ := hwin_nonempty E hm
  obtain ⟨C₂⟩ := hwin_nonempty E hm'
  obtain ⟨I₁, bs₁⟩ := hitem_transfer E hk hm C C₁ α0 βg I bs
  obtain ⟨I₂, bs₂⟩ := hitem_transfer E hk hm' C C₂ α0 βg I bs
  set l := β - α with hl
  obtain ⟨D₁, hD₁⟩ : ∃ D, ItemOf C₁.E (C₁.s + α) l D := by
    have := exists_itemOf C₁.hE I₁ bs₁
    rwa [show C₁.s + β - (C₁.s + α) = l by omega] at this
  obtain ⟨D₂, hD₂⟩ : ∃ D, ItemOf C₂.E (C₂.s + α) l D := by
    have := exists_itemOf C₂.hE I₂ bs₂
    rwa [show C₂.s + β - (C₂.s + α) = l by omega] at this
  have l0 : 0 < l := by omega
  have lg : l + 2 ≤ g := by omega
  have l1 := (C₁.words β (by omega) βg).1
  have l2 := (C₂.words β (by omega) βg).1
  -- the entries of the two cells at the item
  have same : ∀ x z : ℕ, 0 < x → x < z → z < g → hsq E m x z = hsq E m' x z :=
    fun x z x0 xz zg => hsq_strict E hm hm' x0 xz zg
  have open₁ : ∀ z ≤ l, SkewExistenceAyb.ent (cM C₁.hE C₁.hL) (C₁.s + α)
      (C₁.L - (C₁.s + α + l - z)) = -(coeff z (hD₁.mu C₁.hE) * (chi hD₁.connected)⁻¹) :=
    fun z hz => hD₁.opening_row C₁.hE C₁.hL hz
  have open₂ : ∀ z ≤ l, SkewExistenceAyb.ent (cM C₂.hE C₂.hL) (C₂.s + α)
      (C₂.L - (C₂.s + α + l - z)) = -(coeff z (hD₂.mu C₂.hE) * (chi hD₂.connected)⁻¹) :=
    fun z hz => hD₂.opening_row C₂.hE C₂.hL hz
  have row : ∀ z < l, coeff z (hD₁.mu C₁.hE) * (chi hD₁.connected)⁻¹
      = coeff z (hD₂.mu C₂.hE) * (chi hD₂.connected)⁻¹ := by
    intro z hz
    have a := open₁ z hz.le
    have b := open₂ z hz.le
    rw [show C₁.s + α + l - z = C₁.s + (β - z) by omega,
      hker_sq C₁ E (by assumption) α (β - z) α0 (by omega) (by omega) (by omega)] at a
    rw [show C₂.s + α + l - z = C₂.s + (β - z) by omega,
      hker_sq C₂ E (by assumption) α (β - z) α0 (by omega) (by omega) (by omega)] at b
    have e := same α (β - z) α0 (by omega) (by omega)
    rw [a, b] at e
    exact neg_injective e
  have mu0 : ∀ {E D : Diagram} {a : ℕ} (hD : ItemOf E a l D) (hE : IsConnectedSkew E),
      coeff 0 (hD.mu hE) = 1 ∧ coeff 0 (hD.nu hE) = 1 := fun hD hE => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact ⟨(constantCoeff_nu hD hE).2, (constantCoeff_nu hD hE).1⟩
  have chiE : (chi hD₁.connected)⁻¹ = (chi hD₂.connected)⁻¹ := by
    have := row 0 l0
    rwa [(mu0 hD₁ C₁.hE).1, (mu0 hD₂ C₂.hE).1, one_mul, one_mul] at this
  have χ0 : (chi hD₂.connected)⁻¹ ≠ 0 := inv_ne_zero (chi_ne_zero hD₂.connected)
  have mu : ∀ z < l, coeff z (hD₁.mu C₁.hE) = coeff z (hD₂.mu C₂.hE) := fun z hz => by
    have := row z hz
    rw [chiE] at this
    exact mul_right_cancel₀ χ0 this
  have nu : ∀ x < l, coeff x (hD₁.nu C₁.hE) = coeff x (hD₂.nu C₂.hE) := fun x hx => by
    have a := hD₁.closing_col C₁.hE C₁.hL (x := x) hx.le
    have b := hD₂.closing_col C₂.hE C₂.hL (x := x) hx.le
    rw [show C₁.s + α + x = C₁.s + (α + x) by omega, show C₁.s + α + l = C₁.s + β by omega,
      hker_sq C₁ E (by assumption) (α + x) β (by omega) (by omega) (by omega) βg] at a
    rw [show C₂.s + α + x = C₂.s + (α + x) by omega, show C₂.s + α + l = C₂.s + β by omega,
      hker_sq C₂ E (by assumption) (α + x) β (by omega) (by omega) (by omega) βg] at b
    have e := same (α + x) β (by omega) (by omega) βg
    rw [a, b, chiE] at e
    exact mul_right_cancel₀ χ0 (neg_injective e)
  -- the lower units of the two intrinsic words
  have units : ∀ {D₁' D₂' E₁ E₂ : Diagram} (h₁ : IsConnectedSkew D₁')
      (h₂ : IsConnectedSkew D₂') (e₁ : IsConnectedSkew E₁) (e₂ : IsConnectedSkew E₂),
      SkewGluing.span D₁' = l → SkewGluing.span D₂' = l →
      (∀ j < g - 1, uA e₂ j = uA e₁ j) →
      ∀ v₁ v₂ : PowerSeries HField, v₁ = uS h₁ * (uS e₁)⁻¹ → v₂ = uS h₂ * (uS e₂)⁻¹ →
      (∀ z < l, coeff z v₁ = coeff z v₂) → ∀ j ≤ l, uA h₁ j = uA h₂ j := by
    intro D₁' D₂' E₁ E₂ h₁ h₂ e₁ e₂ s₁ s₂ eq v₁ v₂ d₁ d₂ agree j jl
    rcases jl.lt_or_eq with lt | rfl
    swap
    · have zero : ∀ {D : Diagram} (hD : IsConnectedSkew D), SkewGluing.span D = l →
          uA hD l = 0 := by
        intro D hD sD
        by_contra c
        have h1 := (uA_ne_zero_iff hD).1 c
        rw [boundaryY, mem_filter] at h1
        have := (closedWord_wordX_wordY hD).cap_span.1
        rw [sD] at this
        omega
      rw [zero h₁ s₁, zero h₂ s₂]
    have back : ∀ {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
        (v : PowerSeries HField), v = uS hD * (uS hE)⁻¹ → uS hD = v * uS hE := by
      intro D E hD hE v ev
      rw [ev, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), mul_one]
    have c : coeff j (uS h₁) = coeff j (uS h₂) := by
      rw [back h₁ e₁ v₁ d₁, back h₂ e₂ v₂ d₂, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [agree p.1 (by omega)]
      congr 1
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact (eq p.2 (by omega)).symm
    simpa only [uS, PowerSeries.coeff_mk] using c
  have uL : ∀ j ≤ l, uA hD₁.connected j = uA hD₂.connected j :=
    units hD₁.connected hD₂.connected C₁.hE C₂.hE hD₁.span_eq hD₂.span_eq
      (fun j hj => (C₂.units.left j hj).trans (C₁.units.left j hj).symm) _ _ rfl rfl nu
  have uR : ∀ j ≤ l, uA (isConnectedSkew_rotate hD₁.connected) j
      = uA (isConnectedSkew_rotate hD₂.connected) j := by
    refine units (isConnectedSkew_rotate hD₁.connected) (isConnectedSkew_rotate hD₂.connected)
      (isConnectedSkew_rotate C₁.hE) (isConnectedSkew_rotate C₂.hE)
      (span_rotate.trans hD₁.span_eq) (span_rotate.trans hD₂.span_eq)
      (fun j hj => (C₂.units.right j hj).trans (C₁.units.right j hj).symm) _ _ rfl rfl mu
  -- the two intrinsic words have the same squares
  have win : ∀ {D : Diagram} (hD : IsConnectedSkew D) (sD : SkewGluing.span D = l),
      Slab.Window hD sD 0 (l - 1) := fun hD sD =>
    ⟨by omega, sep_zero _ _, by rw [zero_add]; exact sep_pred _ _⟩
  set w₁ := win hD₁.connected hD₁.span_eq with hw₁
  set w₂ := win hD₂.connected hD₂.span_eq with hw₂
  have labels : ∀ i : Fin (l - 1),
      ((i.val + 1) ∈ boundaryY D₁ ↔ (i.val + 1) ∈ boundaryY D₂) ∧
      ((i.val + 1) ∈ boundaryX D₁ ↔ (i.val + 1) ∈ boundaryX D₂) := by
    intro i
    have hi := i.isLt
    refine ⟨by rw [← uA_ne_zero_iff hD₁.connected, ← uA_ne_zero_iff hD₂.connected,
      uL _ (by omega)], ?_⟩
    have v : vA hD₁.connected (i.val + 1) = vA hD₂.connected (i.val + 1) := by
      unfold vA heat
      exact Finset.sum_congr rfl fun j hj => by
        rw [mem_range] at hj
        rw [uL j (by omega)]
    rw [← vA_eq_zero_iff hD₁.connected (by rw [hD₁.span_eq]; omega),
      ← vA_eq_zero_iff hD₂.connected (by rw [hD₂.span_eq]; omega), v]
  have ker : wK w₁ = wK w₂ := by
    refine wK_congr w₁ w₂ ?_ ?_ ⟨fun j hj => uL j (by omega), fun j hj => uR j (by omega)⟩
    · ext i
      unfold Slab.wS
      rw [mem_filter, mem_filter, pos_val, pos_val, show 0 + 1 + i.val = i.val + 1 by omega,
        (labels i).1]
    · ext i
      have hi := i.isLt
      unfold Slab.wP
      rw [mem_filter, mem_filter, pos_val, pos_val, show 0 + 1 + i.val = i.val + 1 by omega,
        (labels i).2]
  have kerD : ∀ p z : ℕ, p ≤ z → z ≤ l →
      SkewExistenceAyb.ent (cM hD₁.connected hD₁.span_eq) p (l - z)
        = SkewExistenceAyb.ent (cM hD₂.connected hD₂.span_eq) p (l - z) := by
    intro p z pz zl
    rcases Nat.eq_zero_or_pos p with rfl | p0
    · rw [ent_cM_row_zero, ent_cM_row_zero]
    rcases zl.lt_or_eq with zlt | rfl
    swap
    · rw [Nat.sub_self, ent_cM_col_zero, ent_cM_col_zero]
    have z0 : 0 < z := by omega
    have := congrFun (congrFun ker ⟨p - 1, by omega⟩) ⟨z - 1, by omega⟩
    change SkewExistenceAyb.ent (cM _ _) (0 + 1 + (p - 1)) (l - (0 + 1 + (z - 1)))
      = SkewExistenceAyb.ent (cM _ _) (0 + 1 + (p - 1)) (l - (0 + 1 + (z - 1))) at this
    rwa [show 0 + 1 + (p - 1) = p by omega, show 0 + 1 + (z - 1) = z by omega] at this
  -- `eq:local-block` at the diagonal position
  set t := y - α with ht
  have tl : t ≤ l := by omega
  have b₁ := hD₁.local_block C₁.hE C₁.hL (x := t) (y := l - t) tl (by omega)
  have b₂ := hD₂.local_block C₂.hE C₂.hL (x := t) (y := l - t) tl (by omega)
  have y0 : 0 < y := by omega
  have yg : y < g := by omega
  rw [show C₁.s + α + t = C₁.s + y by omega,
    show C₁.s + α + l - (l - t) = C₁.s + y by omega, hker_sq C₁ E (by assumption) y y y0 yg y0 yg]
      at b₁
  rw [show C₂.s + α + t = C₂.s + y by omega,
    show C₂.s + α + l - (l - t) = C₂.s + y by omega, hker_sq C₂ E (by assumption) y y y0 yg y0 yg]
      at b₂
  have all : ∀ (v₁ v₂ : PowerSeries HField), (∀ z < l, coeff z v₁ = coeff z v₂) →
      coeff l v₁ = coeff l v₂ → ∀ z ≤ l, coeff z v₁ = coeff z v₂ := fun v₁ v₂ a b z hz => by
    rcases hz.lt_or_eq with lt | rfl
    exacts [a z lt, b]
  -- the top coefficients of the gauges
  have top : ∀ {D₁' D₂' E₁ E₂ : Diagram} (h₁ : IsConnectedSkew D₁')
      (h₂ : IsConnectedSkew D₂') (e₁ : IsConnectedSkew E₁) (e₂ : IsConnectedSkew E₂),
      (∀ j ≤ l, uA h₁ j = uA h₂ j) → (∀ j ≤ l, uA e₁ j = uA e₂ j) →
      coeff l (uS h₁ * (uS e₁)⁻¹) = coeff l (uS h₂ * (uS e₂)⁻¹) := by
    intro D₁' D₂' E₁ E₂ h₁ h₂ e₁ e₂ a b
    have A : Agree l (uS h₁) (uS h₂) := fun j hj => by
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact a j hj
    have B' : Agree l (uS e₁) (uS e₂) := fun j hj => by
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact b j hj
    exact (A.mul (B'.inv (constantCoeff_uS _) (constantCoeff_uS _))) l le_rfl
  have nuAll := all _ _ nu (top hD₁.connected hD₂.connected C₁.hE C₂.hE uL fun j hj =>
    (C₁.units.left j (by omega)).trans (C₂.units.left j (by omega)).symm)
  have muAll := all _ _ mu (top (isConnectedSkew_rotate hD₁.connected)
    (isConnectedSkew_rotate hD₂.connected) (isConnectedSkew_rotate C₁.hE)
    (isConnectedSkew_rotate C₂.hE) uR fun j hj =>
    (C₁.units.right j (by omega)).trans (C₂.units.right j (by omega)).symm)
  rw [b₁, b₂]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun z hz => ?_
  have := Finset.mem_range.1 hp
  have := Finset.mem_range.1 hz
  have k := kerD p (l - z) (by omega) (by omega)
  rw [show l - (l - z) = z by omega] at k
  rw [nuAll (t - p) (by omega), muAll (l - t - z) (by omega), k, chiE]

/-- **A changing phase is cut on both sides in every cell.** -/
theorem hsep_of_change (E : Setting h H g q M d Φ B₀) {a m m' k : ℕ} (a0 : 0 < a) (ag : a < g)
    (hm : m < M) (hm' : m' < M) (hk : k < M) (change : hsq E m a a ≠ hsq E m' a a)
    (C : CellWin h g k) :
    Sep C.hE C.hL (C.s + a) ∧ Sep C.hE C.hL (C.s + (a - 1)) := by
  have at_ : ∀ c, c < g → (a = c ∨ a = c + 1) → Sep C.hE C.hL (C.s + c) := by
    intro c cg ac
    rcases Nat.eq_zero_or_pos c with rfl | c0
    · rw [Nat.add_zero]
      exact C.w.left
    rcases eq_or_lt_of_le (show c ≤ g - 1 by omega) with e | lt
    · rw [e]
      exact C.w.right
    by_cases cut : IsCut C.E (C.s + c)
    · exact sep_of_isCut _ _ cut
    have next := (C.words (c + 1) (by omega) (by omega)).1
    obtain ⟨x, y, xu, vy, I, ys⟩ := exists_covering_item C.hE (u := C.s + c) (v := C.s + c + 1)
      (by omega) (by omega) (by rw [C.hL]; omega) fun c' h1 h2 => by
        rw [show c' = C.s + c by omega]
        exact cut
    have inn := C.inside x y c I ys c0 cg xu (by omega)
    refine absurd (hitem_diag E hk hm hm' C (α := x - C.s) (β := y - C.s) (by omega) (by omega)
      ?_ ?_ (y := a) (by omega) (by omega)) change
    · rwa [show C.s + (x - C.s) = x by omega, show C.s + (y - C.s) = y by omega]
    · rwa [show C.s + (y - C.s) = y by omega]
  exact ⟨at_ a ag (Or.inl rfl), at_ (a - 1) (by omega) (Or.inr (by omega))⟩

end SkewExistenceAyb.WideCross
