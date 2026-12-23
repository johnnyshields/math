-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/Rectangle.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/Rectangle.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.BoundaryApp.RectangleWords
import SkewRibbonRecognition.BoundaryApp.EmptyRootOuter
import SkewRibbonRecognition.Boundary.Defs
import SkewRibbonPeriod.Core.RootOuter
import SkewGluing.OrdinaryFold
import SkewGluing.FoldSupplied.Areas

/-!
# The finite closed-word rectangle construction

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A finite closed-word rectangle
construction" (`app:boundary`, `ge:rectangle`).

`Setup` records a connected diagram `F` of span `N = m g + a` whose closed words `X`, `Y` (given as
functions, with the four closed caps) differ under the shift `g` by unit errors at `s` and `t`, and
whose first `g` heights sum to one.  From the block height formula of
`SkewRibbonRecognition.RectangleWords`, positivity of the heights below `N`, and `H N = 0`:

* `Setup.key`: `τ, σ ≤ a`, `k_s + k_t + 1 = m` and `h(a) = 1`, where `s = k_s g + σ`,
  `t = k_t g + τ`; the last complete block has height one and positivity of the final partial block
  gives `h(z) ≥ 1_{z ≥ τ} + 1_{z ≥ σ}` for `z < a` (`Setup.partial_pos`);
* the contact pairs `(0,0)` and `(a,a)` are excluded at positive width (`Setup.not_zero_zero`,
  `Setup.not_a_a`).

These put the parent words in the slot form of `prop:gluing-ordinary-fold` (`Setup.slotWords`,
case `τ ≤ σ`) and in the form of the empty root (`Setup.emptyWords`, width zero).  The case
`σ < τ` is the same construction on the antitranspose (`Setup.anti`), transported back.  The outer
is read from the slots: its bits are `1_{j ≤ k_t}` and `1_{j > k_s}`, which is the rectangle of
width `k_s + 1` and height `k_t + 1` (`fromBits_rectangle`).  At `g = 1` the parent itself has these
bits.

`rectangle_statement` proves `RectangleStatement`.

**Differs from the paper's route.**  The paper builds the inner `K` from the first and last words
and checks the cell criterion on it; here the parent words are put in the slot form of
`prop:gluing-ordinary-fold`, whose realization builds the same inner, legal mark and outer.  The
contact pair `(0,0)` is excluded by positivity of the final partial block at `z = 0`, and `(a,a)` by
the last height `h(N-1) = 1`; the zero-width top equation needs no separate final-singleton
argument, since the general one already forces both contacts to zero.

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace RectangleWords

open SkewGluing SkewGluing.OrdinaryFold OrdinaryDrift

theorem H_eq_heightWord {X Y : ℕ → ℤ} (h0 : Y 0 - X 0 = 1) (k : ℕ) :
    H X Y k = heightWord Y X k := by
  unfold H heightWord
  rw [Finset.sum_range_succ', h0, add_comm]

theorem H_succ (X Y : ℕ → ℤ) (k : ℕ) : H X Y (k + 1) = H X Y k + (Y (k + 1) - X (k + 1)) := by
  unfold H
  rw [Finset.sum_range_succ]

/-- The closed words `X`, `Y` of a connected diagram `F` of span `N = m g + a`, with the closed
caps, the two unit errors under the shift `g`, and first-block sum one. -/
structure Setup (F : Diagram) (X Y : ℕ → ℤ) (N g m a s t : ℕ) : Prop where
  conn : IsConnectedSkew F
  span_eq : span F = N
  wA : ∀ k : ℕ, 1 ≤ k → k < N → wordA F k = Y k
  wB : ∀ k : ℕ, 1 ≤ k → k < N → wordB F k = X k
  X0 : X 0 = 0
  Y0 : Y 0 = 1
  XN : X N = 1
  YN : Y N = 0
  N_eq : N = m * g + a
  g_pos : 0 < g
  a_lt : a < g
  m_ge : 2 ≤ m
  shX : ∀ x, x + g ≤ N → X (x + g) = X x + if x = s then 1 else 0
  shY : ∀ x, x + g ≤ N → Y (x + g) = Y x - if x = t then 1 else 0
  first : ∑ z ∈ Finset.range g, (Y z - X z) = 1

namespace Setup

variable {F : Diagram} {X Y : ℕ → ℤ} {N g m a s t : ℕ}

theorem two_g_le (h : Setup F X Y N g m a s t) : 2 * g ≤ m * g :=
  Nat.mul_le_mul_right g h.m_ge

theorem wordData (h : Setup F X Y N g m a s t) : WordData Y X N := by
  have hw := ordFold_wordData_wA_wB h.conn
  rw [h.span_eq] at hw
  have hc : ∀ k, k < N → heightWord (ordFold_wA F) (ordFold_wB F) k = heightWord Y X k :=
    fun k hk => OrdinaryDrift.heightWord_congr fun x h1 h2 =>
      ⟨h.wA x h1 (by omega), h.wB x h1 (by omega)⟩
  have hN := h.N_eq
  have h2 := h.two_g_le
  have hg := h.g_pos
  refine ⟨fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
  · rw [← h.wA k h1 h2, ← h.wB k h1 h2]; exact hw.bits k h1 h2
  · rw [← hc k hk]; exact hw.pos k hk
  · rw [← hc (N - 1) (by omega)]; exact hw.last

theorem bitX (h : Setup F X Y N g m a s t) {k : ℕ} (hk : k ≤ N) : X k = 0 ∨ X k = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Or.inl h.X0
  rcases eq_or_lt_of_le hk with rfl | hkN
  · exact Or.inr h.XN
  exact (h.wordData.bits k hk0 hkN).2

theorem bitY (h : Setup F X Y N g m a s t) {k : ℕ} (hk : k ≤ N) : Y k = 0 ∨ Y k = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Or.inr h.Y0
  rcases eq_or_lt_of_le hk with rfl | hkN
  · exact Or.inl h.YN
  exact (h.wordData.bits k hk0 hkN).1

theorem H_eq (h : Setup F X Y N g m a s t) (k : ℕ) : H X Y k = heightWord Y X k :=
  H_eq_heightWord (by rw [h.X0, h.Y0]; norm_num) k

theorem pos (h : Setup F X Y N g m a s t) {k : ℕ} (hk : k < N) : 0 < H X Y k := by
  rw [h.H_eq]; exact h.wordData.pos k hk

theorem H_zero (h : Setup F X Y N g m a s t) : H X Y 0 = 1 := by
  simp [H, h.X0, h.Y0]

theorem H_first (h : Setup F X Y N g m a s t) : H X Y (g - 1) = 1 := by
  unfold H
  rw [Nat.sub_add_cancel h.g_pos]
  exact h.first

theorem H_last (h : Setup F X Y N g m a s t) : H X Y (N - 1) = 1 := by
  rw [h.H_eq]; exact h.wordData.last

theorem top (h : Setup F X Y N g m a s t) : H X Y N = 0 := by
  have hN := h.N_eq
  have h2 := h.two_g_le
  have hg := h.g_pos
  have e : N = (N - 1) + 1 := by omega
  have := H_succ X Y (N - 1)
  rw [← e, h.H_last, h.XN, h.YN] at this
  linarith

theorem hf (h : Setup F X Y N g m a s t) {k z : ℕ} (hz : z < g) (hkz : k * g + z ≤ N) :
    H X Y (k * g + z) = k - (((k - t / g - 1 : ℕ) : ℤ)) - (((k - s / g - 1 : ℕ) : ℤ)) + H X Y z
      - (if t % g ≤ z ∧ t / g < k then 1 else 0) - (if s % g ≤ z ∧ s / g < k then 1 else 0) := by
  rw [height_formula h.g_pos h.shX h.shY h.first hz hkz, cnt_eq, cnt_eq]

/-- `τ, σ ≤ a`, `k_t, k_s < m`, `k_s + k_t + 1 = m`, and `h(a) = 1`. -/
theorem key (h : Setup F X Y N g m a s t) :
    t % g ≤ a ∧ s % g ≤ a ∧ t / g < m ∧ s / g < m ∧ s / g + t / g + 1 = m ∧ H X Y a = 1 := by
  have hN := h.N_eq
  have hg := h.g_pos
  have ha := h.a_lt
  have hm := h.m_ge
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hmg : (m' + 1) * g = m' * g + g := by ring
  have h2 := h.two_g_le
  have e1 := h.hf (k := m' + 1) (z := a) ha (by omega)
  rw [← hN, h.top] at e1
  have e2 := h.hf (k := m') (z := g - 1) (by omega) (by omega)
  rw [h.H_first] at e2
  have p2 := h.pos (k := m' * g + (g - 1)) (by omega)
  have pa := h.pos (k := a) (by omega)
  have ht := Nat.mod_lt t hg
  have hs := Nat.mod_lt s hg
  split_ifs at e1 e2 <;> omega

theorem t_add (h : Setup F X Y N g m a s t) : t + g ≤ N := by
  obtain ⟨h1, -, h3, -, -, -⟩ := h.key
  have hN := h.N_eq
  have e := Nat.div_add_mod' t g
  have : t / g * g + g ≤ m * g := by
    have := Nat.mul_le_mul_right g (show t / g + 1 ≤ m by omega)
    rw [add_mul, one_mul] at this; exact this
  omega

theorem s_add (h : Setup F X Y N g m a s t) : s + g ≤ N := by
  obtain ⟨-, h1, -, h3, -, -⟩ := h.key
  have hN := h.N_eq
  have e := Nat.div_add_mod' s g
  have : s / g * g + g ≤ m * g := by
    have := Nat.mul_le_mul_right g (show s / g + 1 ≤ m by omega)
    rw [add_mul, one_mul] at this; exact this
  omega

theorem Y_mod (h : Setup F X Y N g m a s t) {x : ℕ} (hx : x ≤ N) :
    Y x = Y (x % g) - if x % g = t % g ∧ t / g < x / g then 1 else 0 := by
  have := Y_formula h.g_pos h.shY (k := x / g) (z := x % g) (Nat.mod_lt _ h.g_pos)
    (by rw [Nat.div_add_mod']; exact hx)
  rwa [Nat.div_add_mod'] at this

theorem X_mod (h : Setup F X Y N g m a s t) {x : ℕ} (hx : x ≤ N) :
    X x = X (x % g) + if x % g = s % g ∧ s / g < x / g then 1 else 0 := by
  have := X_formula h.g_pos h.shX (k := x / g) (z := x % g) (Nat.mod_lt _ h.g_pos)
    (by rw [Nat.div_add_mod']; exact hx)
  rwa [Nat.div_add_mod'] at this

theorem Y_tau (h : Setup F X Y N g m a s t) : Y (t % g) = 1 := by
  have ht := h.t_add
  have e := h.shY t ht
  simp only [ite_true] at e
  have b1 := h.bitY (k := t) (by omega)
  have b2 := h.bitY (k := t + g) ht
  have hm := h.Y_mod (x := t) (by omega)
  simp only [lt_irrefl, and_false, ite_false, sub_zero] at hm
  omega

theorem X_sigma (h : Setup F X Y N g m a s t) : X (s % g) = 0 := by
  have hs := h.s_add
  have e := h.shX s hs
  simp only [ite_true] at e
  have b1 := h.bitX (k := s) (by omega)
  have b2 := h.bitX (k := s + g) hs
  have hm := h.X_mod (x := s) (by omega)
  simp only [lt_irrefl, and_false, ite_false, add_zero] at hm
  omega

/-- Positivity of the final partial block. -/
theorem partial_pos (h : Setup F X Y N g m a s t) {z : ℕ} (hz : z < a) :
    (if t % g ≤ z then 1 else 0) + (if s % g ≤ z then 1 else 0) ≤ H X Y z := by
  obtain ⟨-, -, h3, h4, h5, -⟩ := h.key
  have hN := h.N_eq
  have ha := h.a_lt
  have e := h.hf (k := m) (z := z) (by omega) (by omega)
  have p := h.pos (k := m * g + z) (by omega)
  split_ifs at e ⊢ <;> omega

theorem not_zero_zero (h : Setup F X Y N g m a s t) (ha1 : 1 ≤ a) :
    ¬ (t % g = 0 ∧ s % g = 0) := by
  rintro ⟨h1, h2⟩
  have := h.partial_pos (z := 0) (by omega)
  rw [h.H_zero, h1, h2] at this
  simp at this

theorem not_a_a (h : Setup F X Y N g m a s t) (ha1 : 1 ≤ a) :
    ¬ (t % g = a ∧ s % g = a) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, h3, h4, h5, -⟩ := h.key
  have hN := h.N_eq
  have ha := h.a_lt
  have e := h.hf (k := m) (z := a - 1) (by omega) (by omega)
  have e' : m * g + (a - 1) = N - 1 := by omega
  rw [e', h.H_last, h1, h2] at e
  have p := h.pos (k := a - 1) (by omega)
  split_ifs at e <;> omega

theorem pinch_Ng (h : Setup F X Y N g m a s t) : H X Y (N - g) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.key
  have hN := h.N_eq
  have hg := h.g_pos
  have ha := h.a_lt
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hmg : (m' + 1) * g = m' * g + g := by ring
  have e := h.hf (k := m') (z := a) ha (by omega)
  rw [show m' * g + a = N - g by omega, h6] at e
  split_ifs at e <;> omega

theorem pinch_Nwg (h : Setup F X Y N g m a s t) : H X Y (N - 1 - a) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.key
  have hN := h.N_eq
  have hg := h.g_pos
  have ha := h.a_lt
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hmg : (m' + 1) * g = m' * g + g := by ring
  have e := h.hf (k := m') (z := g - 1) (by omega) (by omega)
  rw [show m' * g + (g - 1) = N - 1 - a by omega, h.H_first] at e
  have ht := Nat.mod_lt t hg
  have hs := Nat.mod_lt s hg
  split_ifs at e <;> omega

/-- The outer bits read at the slots: `Y(j g + τ) = 1_{j ≤ k_t}`. -/
theorem Y_slot (h : Setup F X Y N g m a s t) {j : ℕ} (hj : j < m) :
    Y (j * g + t % g) = if j ≤ t / g then 1 else 0 := by
  obtain ⟨h1, -, -, -, -, -⟩ := h.key
  have hN := h.N_eq
  have hg := h.g_pos
  have hτ := Nat.mod_lt t hg
  have := Y_formula h.g_pos h.shY (k := j) (z := t % g) hτ (by
    have := Nat.mul_le_mul_right g (show j + 1 ≤ m by omega)
    rw [add_mul, one_mul] at this; omega)
  rw [this, h.Y_tau]
  simp only [true_and]
  split_ifs <;> omega

/-- The outer bits read at the slots: `X(j g + σ) = 1_{j > k_s}`. -/
theorem X_slot (h : Setup F X Y N g m a s t) {j : ℕ} (hj : j < m) :
    X (j * g + s % g) = if s / g < j then 1 else 0 := by
  obtain ⟨-, h1, -, -, -, -⟩ := h.key
  have hN := h.N_eq
  have hg := h.g_pos
  have hσ := Nat.mod_lt s hg
  have := X_formula h.g_pos h.shX (k := j) (z := s % g) hσ (by
    have := Nat.mul_le_mul_right g (show j + 1 ≤ m by omega)
    rw [add_mul, one_mul] at this; omega)
  rw [this, h.X_sigma]
  simp only [true_and]
  split_ifs <;> omega

/-- The generic northwest bits: `Y` on the first block with the slot `τ` cleared. -/
def genY (Y : ℕ → ℤ) (g t : ℕ) (z : ℕ) : ℤ := Y z - if z = t % g then 1 else 0

theorem genY_bit (h : Setup F X Y N g m a s t) {j : ℕ} (hj : j < g) :
    genY Y g t j = 0 ∨ genY Y g t j = 1 := by
  unfold genY
  have hN := h.N_eq
  have h2 := h.two_g_le
  by_cases hjt : j = t % g
  · rw [ite_eq_left hjt, hjt, h.Y_tau]; left; ring
  · rw [ite_eq_right hjt, sub_zero]; exact h.bitY (by omega)

theorem genY_sum (h : Setup F X Y N g m a s t) :
    ∑ j ∈ Finset.range g, genY Y g t j = ∑ j ∈ Finset.range g, X j := by
  unfold genY
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range g) (t % g) (fun _ => (1 : ℤ)),
    ite_eq_left (Finset.mem_range.2 (Nat.mod_lt _ h.g_pos))]
  have := h.first
  rw [Finset.sum_sub_distrib] at this
  linarith

/-- The parent words in the slot form of `prop:gluing-ordinary-fold`, case (a): `τ ≤ σ`, positive
width. -/
theorem slotWords (h : Setup F X Y N g m a s t) (ha1 : 1 ≤ a) (hts : t % g ≤ s % g) :
    SlotWords Y X (genY Y g t) X N g m a (t % g) (s % g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.key
  have hN := h.N_eq
  have hg := h.g_pos
  have ha := h.a_lt
  have hm := h.m_ge
  have h2g := h.two_g_le
  have n00 := h.not_zero_zero ha1
  have naa := h.not_a_a ha1
  have hτa : t % g < a := by omega
  have hσ1 : 1 ≤ s % g := by omega
  have hwd := h.wordData
  refine
    { N_eq := hN, M_ge := hm, wg_pos := ha1, wg_lt := ha, τ_lt := hτa, σ_pos := hσ1, σ_le := h2,
      words := hwd, A0_bit := fun j hj => h.genY_bit hj,
      B0_bit := fun j hj => h.bitX (by omega), delta := h.genY_sum, rho := ?_, genA := ?_,
      genB := ?_, capA_init := fun _ => h.Y_tau, capB_init := h.X_sigma, capA_term := ?_,
      capB_term := ?_, pinch_wg := ?_, pinch_g := ?_, pinch_Ng := ?_, pinch_Nwg := ?_, pos := ?_,
      A_wg := ?_, B_zero := h.X0, A_zero := ?_ }
  · simp [genY, h.Y_tau, h.X_sigma]
  · intro x hx1 hxN hxt
    rw [h.Y_mod hxN.le]
    simp [genY, hxt]
  · intro x hx1 hxN hxs
    rw [h.X_mod hxN.le]
    simp [hxs]
  · rw [show N - a + t % g = m * g + t % g by omega]
    have := Y_formula h.g_pos h.shY (k := m) (z := t % g) (Nat.mod_lt _ hg) (by omega)
    rw [this, h.Y_tau]; simp [h3]
  · intro _
    rw [show N - a + s % g = m * g + s % g by omega]
    have := X_formula h.g_pos h.shX (k := m) (z := s % g) (Nat.mod_lt _ hg) (by omega)
    rw [this, h.X_sigma]; simp [h4]
  · rw [← h.H_eq]; exact h6
  · rw [← h.H_eq]; exact h.H_first
  · rw [← h.H_eq]; exact h.pinch_Ng
  · rw [← h.H_eq]; exact h.pinch_Nwg
  · intro r hr
    rw [← h.H_eq]
    have p := h.partial_pos hr
    have q := h.pos (k := r) (by omega)
    split_ifs at p ⊢ <;> omega
  · -- `Y a = 0`
    unfold genY
    rw [ite_eq_right (by omega), sub_zero]
    have hs := H_succ X Y (a - 1)
    rw [Nat.sub_add_cancel ha1, h6] at hs
    have p := h.partial_pos (z := a - 1) (by omega)
    have bY := h.bitY (k := a) (by omega)
    have bX := h.bitX (k := a) (by omega)
    by_cases hσa : s % g = a
    · have := h.X_sigma
      rw [hσa] at this
      split_ifs at p <;> omega
    · split_ifs at p <;> omega
  · intro hτ1
    simp [genY, h.Y0, show (0 : ℕ) ≠ t % g by omega]

/-- The parent words in the form of the empty root of `prop:gluing-ordinary-fold`: width zero. -/
theorem emptyWords (h : Setup F X Y N g m a s t) (ha0 : a = 0) (hg2 : 2 ≤ g) :
    EmptyWords Y X (genY Y g t) X N g m := by
  obtain ⟨h1, h2, -, -, -, -⟩ := h.key
  have hτ : t % g = 0 := by omega
  have hσ : s % g = 0 := by omega
  refine
    { N_eq := by rw [h.N_eq, ha0, add_zero], M_ge := h.m_ge, g_ge := hg2, words := h.wordData,
      genA := ?_, genB := ?_, delta := h.genY_sum, rho := ?_, pinch_g := ?_, pinch_Ng := ?_ }
  · intro x hx1 hxN hx0
    rw [h.Y_mod hxN.le]
    simp [genY, hτ, hx0]
  · intro x hx1 hxN hx0
    rw [h.X_mod hxN.le]
    simp [hσ, hx0]
  · simp [genY, hτ, h.Y0, h.X0]
  · rw [← h.H_eq]; exact h.H_first
  · rw [← h.H_eq]; exact h.pinch_Ng

end Setup

theorem bitsLo_rect_lo {A' : ℕ → ℤ} {m kt : ℕ}
    (hA : ∀ j, 1 ≤ j → j < m → A' j = if j ≤ kt then 1 else 0) :
    ∀ k, k < m → bitsLo A' k = -(k : ℤ) + ((k - kt : ℕ) : ℤ) := by
  intro k
  induction k with
  | zero => intro _; simp [bitsLo]
  | succ k ih =>
    intro hk
    rw [bitsLo_succ, ih (by omega), hA (k + 1) (by omega) hk]
    split_ifs <;> omega

theorem bitsLo_rect_hi {B' : ℕ → ℤ} {m ks : ℕ}
    (hB : ∀ j, 1 ≤ j → j < m → B' j = if ks < j then 1 else 0) :
    ∀ k, k < m → bitsLo B' k = -((k - ks : ℕ) : ℤ) := by
  intro k
  induction k with
  | zero => intro _; simp [bitsLo]
  | succ k ih =>
    intro hk
    rw [bitsLo_succ, ih (by omega), hB (k + 1) (by omega) hk]
    split_ifs <;> omega

/-- The diagram with bits `A_j = 1_{j ≤ k_t}` and `B_j = 1_{j > k_s}`, `1 ≤ j < m`, where
`k_s + k_t + 1 = m`, is the rectangle of width `k_s + 1` and height `k_t + 1`. -/
theorem fromBits_rectangle {A' B' : ℕ → ℤ} {m ks kt : ℕ} (hm : ks + kt + 1 = m)
    (hA : ∀ j, 1 ≤ j → j < m → A' j = if j ≤ kt then 1 else 0)
    (hB : ∀ j, 1 ≤ j → j < m → B' j = if ks < j then 1 else 0) :
    fromBits m A' B' = Finset.product (Finset.Icc (-(kt : ℤ)) 0) (Finset.Icc 0 (ks : ℤ)) := by
  ext ⟨i, j⟩
  change _ ↔ (i, j) ∈ Finset.Icc (-(kt : ℤ)) 0 ×ˢ Finset.Icc 0 (ks : ℤ)
  rw [mem_fromBits, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl, h1, h2⟩
    rw [bitsLo_add_heightWord, bitsLo_rect_hi hB k hk] at h2
    rw [bitsLo_rect_lo hA k hk] at h1
    simp only
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4
    refine ⟨(j - i).toNat, by omega, by omega, ?_, ?_⟩
    · rw [bitsLo_rect_lo hA _ (by omega)]; omega
    · rw [bitsLo_add_heightWord, bitsLo_rect_hi hB _ (by omega)]; omega

theorem isRectangleDiagram_product {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsRectangleDiagram (Finset.product (Finset.Icc a b) (Finset.Icc c d)) :=
  ⟨a, b, c, d, hab, hcd, rfl⟩

theorem isRectangleDiagram_translate {P : Diagram} (hP : IsRectangleDiagram P) (v : ℤ × ℤ) :
    IsRectangleDiagram (translate v P) := by
  obtain ⟨a, b, c, d, hab, hcd, rfl⟩ := hP
  refine ⟨a + v.1, b + v.1, c + v.2, d + v.2, by omega, by omega, ?_⟩
  ext ⟨i, j⟩
  change (i, j) ∈ (Finset.Icc a b ×ˢ Finset.Icc c d).image (· + v) ↔
    (i, j) ∈ Finset.Icc (a + v.1) (b + v.1) ×ˢ Finset.Icc (c + v.2) (d + v.2)
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  constructor
  · rintro ⟨x, y, ⟨⟨h1, h2⟩, h3, h4⟩, he1, he2⟩
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨i - v.1, j - v.2, ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by simp, by simp⟩

namespace Setup

variable {F : Diagram} {X Y : ℕ → ℤ} {N g m a s t : ℕ}

theorem outer_rect (h : Setup F X Y N g m a s t) :
    fromBits m (outerWord Y g (t % g)) (outerWord X g (s % g)) =
      Finset.product (Finset.Icc (-((t / g : ℕ) : ℤ)) 0) (Finset.Icc 0 ((s / g : ℕ) : ℤ)) :=
  fromBits_rectangle h.key.2.2.2.2.1 (fun _ _ hj => h.Y_slot hj) (fun _ _ hj => h.X_slot hj)

/-- Case (a), positive width: a proper legal chart of period `g`, width `a`, with a rectangle
outer. -/
theorem chart_a (h : Setup F X Y N g m a s t) (ha1 : 1 ≤ a) (hts : t % g ≤ s % g) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = g ∧ χ.ω.case = .a ∧
      χ.ω.W.Nonempty ∧ χ.ω.width = a ∧ IsRectangleDiagram χ.D := by
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (h.slotWords ha1 hts).exists_root_outer h.conn h.span_eq h.wA h.wB
  refine ⟨χ, h1, h2, h3, h4, h5, h6, ?_⟩
  rw [h7, h.outer_rect]
  exact isRectangleDiagram_product (neg_nonpos.2 (Int.natCast_nonneg _)) (Int.natCast_nonneg _)

/-- The antitransposed diagram, with closed words `1 - Y` and `1 - X`, and the roles of `s`, `t`
exchanged. -/
theorem anti (h : Setup F X Y N g m a s t) :
    Setup (antitranspose F) (fun k => 1 - Y k) (fun k => 1 - X k) N g m a t s where
  conn := isConnectedSkew_antitranspose h.conn
  span_eq := by rw [span_antitranspose, h.span_eq]
  wA k h1 h2 := by
    rw [ordFold_wordA_antitranspose h.conn (by exact_mod_cast h1)
      (by rw [h.span_eq]; exact_mod_cast h2), h.wB k h1 h2]
  wB k h1 h2 := by
    rw [ordFold_wordB_antitranspose h.conn (by exact_mod_cast h1)
      (by rw [h.span_eq]; exact_mod_cast h2), h.wA k h1 h2]
  X0 := by simp [h.Y0]
  Y0 := by simp [h.X0]
  XN := by simp [h.YN]
  YN := by simp [h.XN]
  N_eq := h.N_eq
  g_pos := h.g_pos
  a_lt := h.a_lt
  m_ge := h.m_ge
  shX x hx := by
    have := h.shY x hx
    change 1 - Y (x + g) = (1 - Y x) + _
    linarith
  shY x hx := by
    have := h.shX x hx
    change 1 - X (x + g) = (1 - X x) - _
    linarith
  first := by
    rw [← h.first]
    exact Finset.sum_congr rfl fun z _ => by ring

/-- `ge:rectangle`, `g ≥ 2`: a proper legal ordinary or empty chart of period `g` and width `a`
whose outer is a rectangle. -/
theorem exists_chart (h : Setup F X Y N g m a s t) (hg2 : 2 ≤ g) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = g ∧ ¬ χ.ω.case.IsMixed ∧
      χ.ω.width = a ∧ IsRectangleDiagram χ.D := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha1
  · obtain ⟨h1, h2, -, -, -, -⟩ := h.key
    have hτ : t % g = 0 := by omega
    have hσ : s % g = 0 := by omega
    obtain ⟨χ, k1, k2, k3, -, k5, k6, k7⟩ :=
      emptyWords_exists_root_outer (h.emptyWords ha0 hg2) h.conn h.span_eq h.wA h.wB
    refine ⟨χ, k1, k2, k3, k5, by rw [k6, ha0], ?_⟩
    have := h.outer_rect
    rw [hτ, hσ] at this
    rw [k7, this]
    exact isRectangleDiagram_product (neg_nonpos.2 (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  · by_cases hts : t % g ≤ s % g
    · obtain ⟨χ, h1, h2, h3, h4, -, h6, h7⟩ := h.chart_a ha1 hts
      exact ⟨χ, h1, h2, h3, by simp [h4, AttachCase.IsMixed], h6, h7⟩
    · obtain ⟨χ', h1, h2, h3, h4, h5, h6, h7⟩ := h.anti.chart_a ha1 (by omega)
      have hord : ¬ χ'.ω.case.IsMixed := by simp [h4, AttachCase.IsMixed]
      refine ⟨χ'.at, h1.at h5, ?_, ?_, ?_, ?_, h7⟩
      · have := Chart.IsChartOf.at h1 hord h2
        rwa [antitranspose_antitranspose] at this
      · rw [Chart.at_period]; exact h3
      · change ¬ χ'.ω.case.anti.IsMixed
        simp [h4, AttachCase.IsMixed, AttachCase.anti]
      · change χ'.ω.anti.width = a
        rw [MarkedInner.width_anti]; exact h6

/-- `ge:rectangle`, `g = 1`: the diagram is itself a rectangle. -/
theorem isRectangle_of_g_one (h : Setup F X Y N g m a s t) (hg1 : g = 1) :
    IsRectangleDiagram F := by
  subst hg1
  have ha0 : a = 0 := by have := h.a_lt; omega
  have hN : N = m := by rw [h.N_eq, ha0]; ring
  have hwd := h.wordData
  have hbd : IsBitData N Y X := ⟨by have := h.m_ge; omega, hwd.bits, hwd.pos, hwd.last⟩
  have hR := fromBits_rectangle (m := N) (A' := Y) (B' := X) (ks := s) (kt := t)
    (by have := h.key.2.2.2.2.1; simp only [Nat.div_one] at this; omega)
    (fun j _ hj => by have := h.Y_slot (j := j) (by omega); simpa [Nat.mod_one] using this)
    (fun j _ hj => by have := h.X_slot (j := j) (by omega); simpa [Nat.mod_one] using this)
  have hspR := span_fromBits hbd
  obtain ⟨v, hv⟩ := eq_translate_of_bits (isConnectedSkew_fromBits hbd) h.conn
    (by rw [hspR, h.span_eq])
    (fun k hk1 hk2 => by
      rw [hspR] at hk2
      rw [bitA_fromBits hbd hk1 hk2]
      exact (h.wA k hk1 hk2).symm)
    (fun k hk1 hk2 => by
      rw [hspR] at hk2
      rw [bitB_fromBits hbd hk1 hk2]
      exact (h.wB k hk1 hk2).symm)
  rw [hv, hR]
  exact isRectangleDiagram_translate (isRectangleDiagram_product (by omega) (by omega)) v

end Setup

end RectangleWords

open SkewGluing RectangleWords

/-- **`ge:rectangle`.** -/
theorem rectangle_statement : RectangleStatement := by
  intro P g m a s t hP hg1 hgN hN hm ha hH hX hY
  have hS : Setup P (closedX P) (closedY P) (span P) g m a s t :=
    { conn := hP
      span_eq := rfl
      wA := fun k h1 h2 => by
        simp [closedY, show k ≠ 0 by omega, show k ≠ span P by omega]
      wB := fun k h1 h2 => by
        simp [closedX, show k ≠ 0 by omega, show k ≠ span P by omega]
      X0 := by simp [closedX]
      Y0 := by simp [closedY]
      XN := by simp [closedX, show span P ≠ 0 by omega]
      YN := by simp [closedY, show span P ≠ 0 by omega]
      N_eq := hN
      g_pos := hg1
      a_lt := ha
      m_ge := hm
      shX := fun x hx => by have := hX x hx; linarith
      shY := fun x hx => by have := hY x hx; split_ifs at this ⊢ <;> linarith
      first := by
        have := hH
        unfold closedHeight at this
        rwa [Nat.sub_add_cancel hg1] at this }
  refine ⟨fun hg2 => ?_, fun hg => hS.isRectangle_of_g_one hg⟩
  obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ := hS.exists_chart hg2
  exact ⟨χ, h1, h2, h3, h4, h5, h6, h1.inner_card_lt_of_chartOf h2,
    h1.outer_card_lt_of_chartOf h2⟩

end SkewRibbonRecognition
