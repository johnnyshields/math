/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellFinal

/-!
# The clipped grades and `eq:hole-force` across a grid site

`subsec:empty-colors`.  A position inside or at the end of an item of a cell has the same diagonal
entry in every cell, so a changing phase is cut on both sides in every cell; hence the entries
through it vanish (`splitAt_of_words`).  Across a grid site the column equations of the individual
kernel have no term at the site on the holes and tests of a cell, and the cell square is
invertible up to the first changing phase (`crossAt_of_words`).
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewExistenceAyb.Slab SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

/-- **The square of a window is determined by its masks and the lower units.** -/
theorem wK_congr {A A' : Diagram} {hA : IsConnectedSkew A} {hA' : IsConnectedSkew A'}
    {L L' n s s' : ℕ} {hL : SkewGluing.span A = L} {hL' : SkewGluing.span A' = L'}
    (w : Window hA hL s n) (w' : Window hA' hL' s' n) (hS' : Slab.wS w = Slab.wS w')
    (hP' : Slab.wP w = Slab.wP w') (units : CommonUnits hA hA' n) : wK w = wK w' := by
  have L1 := isPaddedInverse_window w
  have L2 := isPaddedInverse_window w'
  rw [← hS', ← hP'] at L2
  have e : wL w = wL w' := by
    ext x y
    by_cases h : x ∈ Slab.wS w ∧ y ∈ Slab.wP w
    swap
    · rw [show wL w x y = 0 from by_contra fun c => h (L1.support x y c),
        show wL w' x y = 0 from by_contra fun c => h (L2.support x y c)]
    have left : (wL w * lower n hS * wL w') x y = wL w' x y := by
      rw [mul_apply, Finset.sum_eq_single x]
      · rw [L1.left x h.1 x h.1, ite_eq_left rfl, one_mul]
      · intro z _ hz
        by_cases hzS : z ∈ Slab.wS w
        · rw [L1.left x h.1 z hzS, ite_eq_right hz.symm, zero_mul]
        · rw [show wL w' z y = 0 from by_contra fun c => hzS (L2.support z y c).1, mul_zero]
      · simp
    have right : (wL w * lower n hS * wL w') x y = wL w x y := by
      rw [Matrix.mul_assoc, mul_apply, Finset.sum_eq_single y]
      · rw [L2.right y h.2 y h.2, ite_eq_left rfl, mul_one]
      · intro z _ hz
        by_cases hzP : z ∈ Slab.wP w
        · rw [L2.right z hzP y h.2, ite_eq_right hz, mul_zero]
        · rw [show wL w x z = 0 from by_contra fun c => hzP (L1.support x z c).2, zero_mul]
      · simp
    rw [← right, left]
  have low : ∀ {E E' : Diagram} (hE : IsConnectedSkew E) (hE' : IsConnectedSkew E'),
      (∀ k < n, uA hE k = uA hE' k) → lower n (uS hE)⁻¹ = lower n (uS hE')⁻¹ := by
    intro E E' hE hE' eq
    have c0 : ∀ {E₁ : Diagram} (h₁ : IsConnectedSkew E₁),
        PowerSeries.constantCoeff (uS h₁) ≠ 0 := fun h₁ => constantCoeff_uS _
    have ag : ∀ k < n, coeff k (uS hE)⁻¹ = coeff k (uS hE')⁻¹ := by
      intro k hk
      have a : Agree k (uS hE) (uS hE') := fun j hj => by
        rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        exact eq j (by omega)
      exact (a.inv (c0 hE) (c0 hE')) k le_rfl
    ext i j
    change (if j.val ≤ i.val then _ else 0) = if j.val ≤ i.val then _ else 0
    split_ifs
    · exact ag _ (by have := i.isLt; omega)
    · rfl
  rw [wK_eq, wK_eq, e, low hA hA' units.left,
    low (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hA') units.right]

/-- A separation makes the strict upper entries across it vanish. -/
theorem cM_eq_zero_of_sep {A : Diagram} (hA : IsConnectedSkew A) {L : ℕ}
    (hL : SkewGluing.span A = L) {c i j : ℕ} (sep : Sep hA hL c) (cL : c < L) (hi : i ≤ c)
    (hj : c < j) (hjL : j ≤ L) : SkewExistenceAyb.ent (cM hA hL) i (L - j) = 0 := by
  rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hL, Matrix.neg_apply, submatrix_apply, id_eq,
    neg_eq_zero, mul_apply]
  have hrev : (⟨L - j, by omega⟩ : Fin (L + 1)).rev = ⟨j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [hrev]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : j ≤ q.val
  swap
  · have : toep L (uS (isConnectedSkew_rotate hA))⁻¹ q ⟨j, by omega⟩ = 0 := by
      simp only [toep, of_apply]
      exact ite_eq_right fun h => hq h
    rw [this, mul_zero]
  rw [mul_apply, Finset.sum_eq_zero, zero_mul]
  intro p _
  by_cases hp : p.val ≤ i
  · rw [sep p q (by omega) (by omega), mul_zero]
  · have : toep L (uS hA)⁻¹ ⟨i, by omega⟩ p = 0 := by
      simp only [toep, of_apply]
      exact ite_eq_right fun h => hp h
    rw [this, zero_mul]

variable {N g H q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}

/-- A cell as a window of some word: what `AtStable.cell_data` returns. -/
structure CellWord (g k : ℕ) (h : Coequal F B N) where
  E : Diagram
  hE : IsConnectedSkew E
  L : ℕ
  hL : SkewGluing.span E = L
  s : ℕ
  w : Window hE hL s (g - 1)
  words : ∀ a, 0 < a → a < g → s + a < L ∧ wordX E (s + a) = wordX F (k * g + a) ∧
    wordY E (s + a) = wordY F (k * g + a)
  ker : ∀ a b, 0 < a → a < g → 0 < b → b < g →
    SkewExistenceAyb.ent (cM hE hL) (s + a) (L - (s + b))
      = SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + b))
  units : CommonUnits hE h.left (g - 1)
  inside : ∀ a b y, IsPositiveItem (wordX E) (wordY E) a b → b < SkewGluing.span E → 0 < y →
    y < g → a ≤ s + y → s + y ≤ b → s < a ∧ b < s + g

theorem cellWord_nonempty (S : AtStable g H q M h hr) {k : ℕ} (hk : k < M) :
    Nonempty (CellWord g k h) := by
  obtain ⟨E, hE, L, hL, s, w, words, ker, units, inside⟩ := S.cell_data hk
  exact ⟨⟨E, hE, L, hL, s, w, words, ker, units, inside⟩⟩

/-- The entry of `F` at cell coordinates. -/
noncomputable def cellEnt (g : ℕ) (h : Coequal F B N) (k a b : ℕ) : HField :=
  SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + b))

/-- Strict upper entries agree at the cells (`P(g)`). -/
theorem cellEnt_upper (S : AtStable g H q M h hr) {k k' a b : ℕ} (hk : k < M) (hk' : k' < M)
    (a0 : 0 < a) (ab : a < b) (bg : b < g) : cellEnt g h k a b = cellEnt g h k' a b := by
  have s1 := S.cellDiff_strict ⟨k, hk⟩ a0 ab bg
  have s2 := S.cellDiff_strict ⟨k', hk'⟩ a0 ab bg
  unfold cellDiff at s1 s2
  unfold cellEnt
  rw [sub_eq_zero.1 s1, sub_eq_zero.1 s2]

/-- An item of one cell word is an item of every cell word, at the same cell coordinates. -/
theorem item_transfer (S : AtStable g H q M h hr) {k k' : ℕ} (hk : k < M) (hk' : k' < M)
    (C : CellWord g k h) (C' : CellWord g k' h) {α β : ℕ} (α0 : 0 < α) (βg : β < g)
    (I : IsPositiveItem (wordX C.E) (wordY C.E) (C.s + α) (C.s + β))
    (bs : C.s + β < SkewGluing.span C.E) :
    IsPositiveItem (wordX C'.E) (wordY C'.E) (C'.s + α) (C'.s + β) ∧
      C'.s + β < SkewGluing.span C'.E := by
  have αβ : α < β := by have := I.lt; omega
  -- an item of `E₁` with a nonzero extreme gives an item of `E₂` containing it
  have cover : ∀ {k₁ k₂ : ℕ}, k₁ < M → k₂ < M → ∀ (C₁ : CellWord g k₁ h)
      (C₂ : CellWord g k₂ h) (x y : ℕ), 0 < x → y < g →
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
    have ne : cellEnt g h k₁ x y ≠ 0 := by
      unfold cellEnt
      rw [← C₁.ker x y x0 (by omega) (by omega) yg, row, neg_ne_zero]
      exact inv_ne_zero (chi_ne_zero hD.connected)
    have ne' : SkewExistenceAyb.ent (cM C₂.hE C₂.hL) (C₂.s + x) (C₂.L - (C₂.s + y)) ≠ 0 := by
      rw [C₂.ker x y x0 (by omega) (by omega) yg]
      change cellEnt g h k₂ x y ≠ 0
      rwa [cellEnt_upper S h2 h1 x0 xy yg]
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
theorem item_diag (S : AtStable g H q M h hr) {k m m' : ℕ} (hk : k < M) (hm : m < M)
    (hm' : m' < M) (C : CellWord g k h) {α β : ℕ} (α0 : 0 < α) (βg : β < g)
    (I : IsPositiveItem (wordX C.E) (wordY C.E) (C.s + α) (C.s + β))
    (bs : C.s + β < SkewGluing.span C.E) {y : ℕ} (αy : α ≤ y) (yβ : y ≤ β) :
    cellEnt g h m y y = cellEnt g h m' y y := by
  have αβ : α < β := by have := I.lt; omega
  obtain ⟨C₁⟩ := cellWord_nonempty S hm
  obtain ⟨C₂⟩ := cellWord_nonempty S hm'
  obtain ⟨I₁, bs₁⟩ := item_transfer S hk hm C C₁ α0 βg I bs
  obtain ⟨I₂, bs₂⟩ := item_transfer S hk hm' C C₂ α0 βg I bs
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
  have same : ∀ x z : ℕ, 0 < x → x < z → z < g → cellEnt g h m x z = cellEnt g h m' x z :=
    fun x z x0 xz zg => cellEnt_upper S hm hm' x0 xz zg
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
      C₁.ker α (β - z) α0 (by omega) (by omega) (by omega)] at a
    rw [show C₂.s + α + l - z = C₂.s + (β - z) by omega,
      C₂.ker α (β - z) α0 (by omega) (by omega) (by omega)] at b
    have e := same α (β - z) α0 (by omega) (by omega)
    unfold cellEnt at e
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
      C₁.ker (α + x) β (by omega) (by omega) (by omega) βg] at a
    rw [show C₂.s + α + x = C₂.s + (α + x) by omega, show C₂.s + α + l = C₂.s + β by omega,
      C₂.ker (α + x) β (by omega) (by omega) (by omega) βg] at b
    have e := same (α + x) β (by omega) (by omega) βg
    unfold cellEnt at e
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
      Window hD sD 0 (l - 1) := fun hD sD =>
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
    show C₁.s + α + l - (l - t) = C₁.s + y by omega, C₁.ker y y y0 yg y0 yg] at b₁
  rw [show C₂.s + α + t = C₂.s + y by omega,
    show C₂.s + α + l - (l - t) = C₂.s + y by omega, C₂.ker y y y0 yg y0 yg] at b₂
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
  unfold cellEnt
  rw [b₁, b₂]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun z hz => ?_
  have := Finset.mem_range.1 hp
  have := Finset.mem_range.1 hz
  have k := kerD p (l - z) (by omega) (by omega)
  rw [show l - (l - z) = z by omega] at k
  rw [nuAll (t - p) (by omega), muAll (l - t - z) (by omega), k, chiE]

end SkewExistenceAyb.Placements
