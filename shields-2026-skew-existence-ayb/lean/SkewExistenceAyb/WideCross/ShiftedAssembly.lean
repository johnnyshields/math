/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.ShiftedChanges

/-!
# Delay stationarity at any displacement, from `eq:simultaneous-change`

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, `subsec:reverse-masks`, items of any
width, at displacement `H = N - n`.

* `CellSimultaneous`: `eq:simultaneous-change` for the cell squares.  A statement, not proved here.
* `zero_shifted`: the step at delay zero.
* `turned_rows`: the rows of a cell on the turned board, against the last pair of its domain.
* `hsq_stationary`: all cell squares are equal.
* `stationaryPrivate_shifted`: the private labels are stationary.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d H n : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- **`eq:simultaneous-change`** for the cell squares: a changed diagonal entry is a zero of the
diagonal list and of the leading list, at the phase and at its translate.  Not proved here. -/
def CellSimultaneous (E : Setting h H g q M d Φ B₀) : Prop :=
  ∀ k < M, ∀ a, 0 < a → a < g → hsq E k a a ≠ hsq E 0 a a →
    hlist H Φ H a = 0 ∧ hlist H Φ 0 a = 0 ∧ hlist H Φ 0 ((a : ZMod g) + H) = 0

omit [NeZero d] in
/-- The leading list: its value, period and blanks. -/
theorem hlist_leading (E : Setting h H g q M d Φ B₀) :
    (∀ s : ZMod g, hlist H Φ 0 s = B₀ (ZMod.castHom E.chain.dvd (ZMod d) s - H)) ∧
    (∀ x : ZMod g, Function.Periodic (hlist H Φ 0) x → d ∣ x.val) ∧
    Function.Periodic (hlist H Φ 0) (d : ZMod g) ∧ ∀ j ≤ H, hlist H Φ 0 (j : ZMod g) = 0 := by
  have Hd := E.chain.lt
  have val : ∀ s : ZMod g, hlist H Φ 0 s = B₀ (ZMod.castHom E.chain.dvd (ZMod d) s - H) := by
    intro s
    unfold hlist
    split_ifs with c
    · rw [c.2, map_zero, zero_sub, E.chain.blank H le_rfl]
    · rw [Nat.cast_zero, add_zero, E.chain.lead, map_sub, map_natCast]
  refine ⟨val, fun x p => ?_, fun s => ?_, fun j jH => ?_⟩
  · have z : ZMod.castHom E.chain.dvd (ZMod d) x = 0 := by
      refine E.chain.least _ fun i => ?_
      obtain ⟨s, hs⟩ := ZMod.castHom_surjective E.chain.dvd (i + H)
      have := p s
      rwa [val, val, map_add, hs, add_sub_cancel_right,
        show i + H + ZMod.castHom E.chain.dvd (ZMod d) x - H
          = i + ZMod.castHom E.chain.dvd (ZMod d) x by ring] at this
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom E.chain.dvd (ZMod d)),
      ZMod.natCast_zmod_val]
    exact z
  · rw [val, val, map_add, map_natCast, ZMod.natCast_self, add_zero]
  · rw [val, map_natCast]
    have b := E.chain.blank (H - j) (Nat.sub_le _ _)
    rwa [Nat.cast_sub jH, neg_sub] at b

/-- A compared pair and the reference pair at the opening of a domain. -/
theorem shifted_board (E : Setting h H g q M d Φ B₀) {k : ℕ} (hk : k + 1 < M) :
    ∃ a l D D', ∃ S : Domain h H g Φ a l D D', ∃ κ α : ℕ,
      (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
      α * g = a ∧ κ * g + a = k * g ∧ α + 1 < M ∧
      ShiftedPairFacts g H (hlist H Φ) (domBoard S) κ (hsq E k) (hsq E (k + 1)) ∧
      ShiftedPairFacts g H (hlist H Φ) (domBoard S) 0 (hsq E α) (hsq E (α + 1)) := by
  have g0 := E.g0
  have mk : (k + 2) * g = k * g + 2 * g := by ring
  have kN : k * g + 2 * g ≤ N := by
    rw [E.span, ← mk]
    exact Nat.mul_le_mul_right _ hk
  obtain ⟨a, l, D, D', S, ak, kl, words, small⟩ :=
    exists_cell_domain E.lists E.chain E.dvdN E.two_le (I := k * g) (J := k * g + 2 * g) kN
      (by omega)
  obtain ⟨α, hα⟩ := S.dvd_offset
  have ea : α * g = a := by rw [hα, mul_comm]
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by omega
    exact le_of_mul_le_mul_right this g0
  have e : (k - α) * g + a = k * g := by
    rw [← ea, ← add_mul, Nat.sub_add_cancel αk]
  have two := S.two
  refine ⟨a, l, D, D', S, k - α, α, words, ea, e, by omega, ?_, ?_⟩
  · exact shiftedPairFacts E hk S words e (by omega)
      fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
  · exact shiftedPairFacts E (by omega) S words (κ := 0) (by rw [zero_mul, zero_add, ea])
      (by omega) fun a' l' It _ _ c => by
        have := It.one_le
        omega

/-- Entries through a changed phase vanish. -/
theorem split_change (E : Setting h H g q M d Φ B₀) {k₁ k₂ m x y a : ℕ} (hk₁ : k₁ < M)
    (hk₂ : k₂ < M) (hm : m < M) (ne : hsq E k₁ a a ≠ hsq E k₂ a a) (x0 : 0 < x) (xa : x < a)
    (ay : a < y) (yg : y < g) : hsq E m x y = 0 :=
  hsq_split E hk₁ hk₂ hm ne x0 xa ay yg

/-- A nonzero difference of two diagonal entries is a zero of the lists. -/
theorem zero_of_differ (E : Setting h H g q M d Φ B₀) (sim : CellSimultaneous E)
    {k₁ k₂ x : ℕ} (hk₁ : k₁ < M) (hk₂ : k₂ < M) (x0 : 0 < x) (xg : x < g)
    (ne : hsq E k₁ x x ≠ hsq E k₂ x x) :
    hlist H Φ H x = 0 ∧ hlist H Φ 0 x = 0 ∧ hlist H Φ 0 ((x : ZMod g) + H) = 0 := by
  by_cases c : hsq E k₁ x x = hsq E 0 x x
  · exact sim k₂ hk₂ x x0 xg fun c' => ne (by rw [c, c'])
  · exact sim k₁ hk₁ x x0 xg c

/-- **The step at delay zero**: a changed diagonal entry is a period of the leading list. -/
theorem zero_shifted (E : Setting h H g q M d Φ B₀) (sim : CellSimultaneous E) {k a : ℕ}
    (hk : k + 1 < M) (a0 : 0 < a) (ag : a < g) (change : hsq E k a a ≠ hsq E 0 a a) :
    Function.Periodic (hlist H Φ 0) (a : ZMod g) := by
  have g0 := E.g0
  have M0 : 0 < M := by omega
  have Hg : H < g := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd g0 E.chain.dvd)
  have gc : (g : ZMod g) = 0 := ZMod.natCast_self g
  obtain ⟨-, -, -, blank⟩ := hlist_leading E
  obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, hα, P, P₀⟩ := shifted_board E hk
  have αM : α < M := by omega
  have sq0 : ∀ x y, 0 < x → x < g → 0 < y → y < g → hsq E α x y = hsq E 0 x y :=
    fun x y x0 xg y0 yg => hsq_first E S words ea αM x0 xg y0 yg
  have change' : hsq E k a a ≠ hsq E α a a := by rwa [sq0 a a a0 ag a0 ag]
  set F₀ := hlist H Φ 0 with hF
  have Fa : F₀ a = 0 := (sim k (by omega) a a0 ag change).2.1
  refine periodic_of_backward F₀ _ fun s ne => ?_
  have cast : ((s.val : ℕ) : ZMod g) = s := ZMod.natCast_zmod_val s
  have sg := ZMod.val_lt s
  set t := s.val with ht
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun c => ne ?_
    rw [← cast, c, Nat.cast_zero, zero_add, Fa]
  have far : H < a + t := by
    by_contra c
    refine ne ?_
    rw [← cast, ← Nat.cast_add, add_comm]
    exact blank _ (by omega)
  obtain ⟨x, hx⟩ : ∃ x, x + H = a + t := ⟨a + t - H, by omega⟩
  have cx : (x : ZMod g) + H = s + a := by
    have := congrArg (Nat.cast : ℕ → ZMod g) hx
    push_cast at this
    rw [cast] at this
    linear_combination this
  have off : ¬g ∣ x := fun c => by
    refine ne ?_
    rw [← cx, (ZMod.natCast_eq_zero_iff _ _).2 c, zero_add]
    exact blank _ le_rfl
  have row := shifted_row_ent P P₀ (n := 0) (a := a) (t := t) a0 far (by omega) (by omega) t0
    (by omega) (by
      rw [show a + 0 + t - H = x by omega]
      exact off)
    (fun x y x0 xy yg => ⟨hsq_strict E (by omega) αM x0 xy yg, hsq_strict E hk hα x0 xy yg⟩)
    (fun x y x0 xa ay yg => ⟨split_change E (by omega) αM hk change' x0 xa ay yg,
      split_change E (by omega) αM hα change' x0 xa ay yg⟩)
  have e1 : ∀ j : ℕ, j * g + a + 0 - 0 = j * g + a := fun _ => by omega
  have e2 : ∀ j : ℕ, j * g + a + 0 + t - H = j * g + x := fun _ => by omega
  have e3 : ∀ j : ℕ, j * g + a + t + 0 - H = j * g + x := fun _ => by omega
  simp only [zero_add, sum_range_one, e1, e2, e3, Nat.cast_zero, sub_zero, ← hF, Fa] at row
  set V := (domBoard S).ent ((κ * g + x : ℕ) : ℤ) (κ * g + x : ℕ)
      - (domBoard S).ent ((0 * g + x : ℕ) : ℤ) (0 * g + x : ℕ) with hV
  -- a nonzero destination has no diagonal change
  have V0 : V = 0 := by
    by_contra c
    have key : ∀ (k₁ k₂ y : ℕ), k₁ < M → k₂ < M → 0 < y → y < g → (y : ZMod g) = x →
        hsq E k₁ y y - hsq E k₂ y y ≠ 0 → False := by
      intro k₁ k₂ y m1 m2 y0 yg cy c'
      have := (zero_of_differ E sim m1 m2 y0 yg (sub_ne_zero.1 c')).2.2
      exact ne (by rwa [cy, cx] at this)
    have x2 : x < 2 * g := by omega
    rcases lt_trichotomy x g with lo | on | hi
    · rw [hV, P.sq x x (by omega) lo (by omega) lo, P₀.sq x x (by omega) lo (by omega) lo] at c
      exact key k α x (by omega) αM (by omega) lo rfl c
    · exact off (on ▸ dvd_refl g)
    have up : ∀ j : ℕ, j * g + x = (j + 1) * g + (x - g) := fun j => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hV, up, up, P.sq' _ _ (by omega) (by omega) (by omega) (by omega),
      P₀.sq' _ _ (by omega) (by omega) (by omega) (by omega)] at c
    refine key _ _ (x - g) hk hα (by omega) (by omega) ?_ c
    rw [Nat.cast_sub hi.le, gc, sub_zero]
  rw [V0, mul_zero, add_zero, P.sq a a a0 ag a0 ag, P₀.sq a a a0 ag a0 ag] at row
  have z := (mul_eq_zero.1 row).resolve_right (sub_ne_zero.2 change')
  rw [sub_eq_zero, add_zero] at z
  rw [add_comm s, ← cast]
  exact z.symm

/-- The square of the cell `j` less that of the last cell, at turned coordinates. -/
noncomputable def lastDiff (E : Setting h H g q M d Φ B₀) (j r s : ℕ) : HField :=
  hsq E j (g - s) (g - r) - hsq E (M - 1) (g - s) (g - r)

/-- **The rows of a cell on the turned board**, against the last pair of the smallest domain
containing the cell and its predecessor.  `witness` is a changed diagonal entry at `g - a`. -/
theorem turned_rows (E : Setting h H g q M d Φ B₀) (sim : CellSimultaneous E) (n0 : 0 < n)
    (ng : n < g)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → hchange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (hlist H Φ) r) (delayAt (hlist H Φ) j))
    {p a m₁ : ℕ} (hp : p + 1 < M) (hm₁ : m₁ < M) (a0 : 0 < a) (ag : a + n < g) (Ha : H < a)
    (nHg : n + H < g) (witness : hsq E m₁ (g - a) (g - a) ≠ hsq E 0 (g - a) (g - a))
    (aP : ∀ v < n, Function.Periodic (hlist H Φ v) (a : ZMod g)) :
    (∀ t, 0 < t → t + n < g →
        (¬∀ v < n, Function.Periodic (hlist H Φ v) ((t : ZMod g) + n - H)) →
        lastDiff E (p + 1) a a * (-hlist H Φ n (t + a) - -hlist H Φ n t)
          + ∑ v ∈ range n, lastDiff E (p + 1) (a + n - v) a
              * (-hlist H Φ v (t + (n - v : ℕ)) - -hlist H Φ v t) = 0) ∧
    (n = H → ∀ t, 0 < t → t + n < g → (∀ v < n, Function.Periodic (hlist H Φ v) (t : ZMod g)) →
      (t : ZMod g) + a ≠ 0 →
      ∃ V : HField, (V ≠ 0 → hlist H Φ H ((t : ZMod g) + a) = 0) ∧
        lastDiff E (p + 1) a a * (-hlist H Φ n (t + a) - -hlist H Φ n t)
          + ∑ v ∈ range n, lastDiff E (p + 1) (a + n - v) a
              * (-hlist H Φ v (t + (n - v : ℕ)) - -hlist H Φ v t)
          + -hlist H Φ n t * V = 0) := by
  have g0 := E.g0
  have M0 : 0 < M := by omega
  have gc : (g : ZMod g) = 0 := ZMod.natCast_self g
  obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, -, P, -⟩ := shifted_board E hp
  obtain ⟨lam, hlam⟩ := S.dvd_span
  have two := S.two
  have fit := S.fit
  have lam2 : 2 ≤ lam := by
    by_contra c
    have : g * lam ≤ g * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, lam = κ₁ + 2 := ⟨lam - 2, by omega⟩
  have el : l = κ₁ * g + 2 * g := by rw [hlam, hκ₁]; ring
  set β := α + κ₁ + 1 with hβ
  have eβ : β * g + g = a₀ + l := by
    rw [hβ, el, ← ea]
    ring
  have βM : β < M := by
    have h1 : (β + 1) * g ≤ M * g := by
      rw [← E.span, Nat.succ_mul, eβ]
      exact fit
    have := le_of_mul_le_mul_right h1 g0
    omega
  set γ := α + κ₁ with hγ
  have γM : γ + 1 < M := hβ ▸ βM
  have hγ' : κ₁ * g + a₀ = γ * g := by rw [hγ, ← ea]; ring
  have Q : ShiftedPairFacts g H (hlist H Φ) (domBoard S) κ₁ (hsq E γ) (hsq E (γ + 1)) :=
    shiftedPairFacts E γM S words hγ' (by omega) fun a' l' It lt gl c => by omega
  have sqβ : ∀ x y, 0 < x → x < g → 0 < y → y < g → hsq E (γ + 1) x y = hsq E (M - 1) x y :=
    fun x y x0 xg y0 yg => hsq_last E S words (β := γ + 1) eβ βM x0 xg y0 yg
  -- the turned board
  set Bt := S.pair.rot.board H (Placements.reach_rot S.lists.reach) with hBt
  have hderiv : ∀ a b a' b' k, Bt.X a b = Bt.X a' b' → Bt.deriv a b k = Bt.deriv a' b' k :=
    fun a b a' b' k hX => S.pair.rot.board_deriv_congr (Placements.reach_rot S.lists.reach)
      (show SkewExistenceAyb.ent S.pair.rot.xM a b = SkewExistenceAyb.ent S.pair.rot.xM a' b'
        from hX)
  have fitκ : κ * g + 2 * g ≤ l := P.fit
  have lm : κ + 2 ≤ lam := by
    have h1 : (κ + 2) * g ≤ lam * g := by
      rw [mul_comm lam, ← hlam, add_mul]
      exact fitκ
    exact le_of_mul_le_mul_right h1 g0
  set m' := lam - 2 - κ with hm'
  have Bl : (domBoard S).l = l := Placements.board_l _ _
  have ee : Bt.e = (domBoard S).e :=
    (Placements.board_e _ _).trans (Placements.board_e _ _).symm
  have el' : Bt.l = (domBoard S).l :=
    (Placements.board_l _ _).trans (Placements.board_l _ _).symm
  have place : m' * g + κ * g + 2 * g = (domBoard S).l := by
    rw [Bl, hlam, ← add_mul, ← add_mul, mul_comm g]
    congr 1
    omega
  have place₀ : 0 * g + κ₁ * g + 2 * g = (domBoard S).l := by
    rw [Bl, zero_mul, zero_add, el]
  have T := P.turned (Bt := Bt) (m' := m') place ee el'
    (fun x j => ent_board_rot (h := S.pair) (hreach := S.lists.reach) x j)
    (board_arm_rot S.pair S.lists.reach) hderiv
  have T₀ := Q.turned (Bt := Bt) (m' := 0) place₀ ee el'
    (fun x j => ent_board_rot (h := S.pair) (hreach := S.lists.reach) x j)
    (board_arm_rot S.pair S.lists.reach) hderiv
  set Δ : Fin M → ℕ → ℕ → HField := fun i r j => hsq E i r j - hsq E (M - 1) r j with hΔ
  have per : ∀ (v : ℕ) (x : ZMod g), Function.Periodic (fun s => -hlist H Φ v s) x
      ↔ Function.Periodic (hlist H Φ v) x := fun v x =>
    ⟨fun p s => neg_injective (p s), fun p s => by simp only [p s]⟩
  have dA : delayAt (fun v s => -hlist H Φ v s) = delayAt (hlist H Φ) := by
    funext x
    have le : ∀ F : ℕ → ZMod g → HField, delayAt F x ≤ g := fun F => by
      classical
      unfold delayAt
      split_ifs with c
      · exact (Nat.find_spec c).1.le
      · exact le_rfl
    refine le_antisymm ?_ ?_
    · exact (le_delayAt (le _)).2 fun v hv =>
        (per v x).1 ((le_delayAt (le _)).1 le_rfl v hv)
    · exact (le_delayAt (le _)).2 fun v hv =>
        (per v x).2 ((le_delayAt (le _)).1 le_rfl v hv)
  have ch : ∀ i, Changes (fun v s => -hlist H Φ v s) n (oriented g Δ true i) := by
    intro i
    have c : Changes (hlist H Φ) n (oriented g Δ true i) :=
      hchanges_of_minimal E ⟨M - 1, by omega⟩ minimal true i
    exact ⟨c.block, c.one, fun r j j0 jr rg ne => by rw [dA]; exact c.minimal r j j0 jr rg ne⟩
  have dmin : ∀ m < M, ∀ z, 0 < z → z < g → hsq E m z z ≠ hsq E 0 z z →
      ∀ v < n, Function.Periodic (hlist H Φ v) (z : ZMod g) := by
    intro m hm z z0 zg ne
    have := minimal ⟨m, hm⟩ z z z0 le_rfl zg (sub_ne_zero.2 ne)
    rw [Nat.sub_self, zero_add, min_self] at this
    exact (le_delayAt ng.le).1 this
  have cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      Bt.ent ((m' * g + I : ℕ) : ℤ) (m' * g + J : ℕ)
        = Bt.ent ((0 * g + I : ℕ) : ℤ) (0 * g + J : ℕ) := by
    intro I J J0 Jg gI I2 len
    have key := cross_at_delay E S words hp γM hκ hγ' P Q n0 ng dmin (2 * g - J) (2 * g - I)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have back : ∀ (m m₂ : ℕ), m * g + m₂ * g + 2 * g = l →
        Bt.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
          = (domBoard S).ent ((m₂ * g + (2 * g - J) : ℕ) : ℤ) (m₂ * g + (2 * g - I) : ℕ) := by
      intro m m₂ e
      have rot := ent_board_rot (h := S.pair) (hreach := S.lists.reach)
        ((m * g + I : ℕ) : ℤ) ((m * g + J : ℕ) : ℤ)
      have e1 : (l : ℤ) - ((m * g + J : ℕ) : ℤ) = ((m₂ * g + (2 * g - J) : ℕ) : ℤ) := by omega
      have e2 : (l : ℤ) - ((m * g + I : ℕ) : ℤ) = ((m₂ * g + (2 * g - I) : ℕ) : ℤ) := by omega
      rw [e1, e2] at rot
      exact rot
    rw [back m' κ (place.trans Bl), back 0 κ₁ (place₀.trans Bl)]
    exact key
  have grow' : ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (fun s => -hlist H Φ v s) x) → n < x.val :=
    fun x x0 q => (hlists_grow E).1 n n0 ng x x0 fun v vn => (per v x).1 (q v vn)
  have here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      Bt.ent ((m' * g + x : ℕ) : ℤ) (m' * g + j : ℕ)
          - Bt.ent ((0 * g + x : ℕ) : ℤ) (0 * g + j : ℕ)
        = oriented g Δ true ⟨p + 1, hp⟩ x j := by
    intro x j x0 xg j0 jg
    rw [T.sq x j x0 xg j0 jg, T₀.sq x j x0 xg j0 jg,
      sqβ (g - j) (g - x) (by omega) (by omega) (by omega) (by omega)]
    rfl
  have next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      Bt.ent (((m' + 1) * g + x : ℕ) : ℤ) ((m' + 1) * g + j : ℕ)
          - Bt.ent (((0 + 1) * g + x : ℕ) : ℤ) ((0 + 1) * g + j : ℕ)
        = oriented g Δ true ⟨p, by omega⟩ x j - oriented g Δ true ⟨γ, by omega⟩ x j := by
    intro x j x0 xg j0 jg
    rw [T.sq' x j x0 xg j0 jg, T₀.sq' x j x0 xg j0 jg]
    change _ = (hsq E p (g - j) (g - x) - hsq E (M - 1) (g - j) (g - x))
      - (hsq E γ (g - j) (g - x) - hsq E (M - 1) (g - j) (g - x))
    ring
  have strict : ∀ x y, 0 < x → x < y → y < g →
      hsq E (p + 1) (g - y) (g - x) = hsq E (γ + 1) (g - y) (g - x) ∧
        hsq E p (g - y) (g - x) = hsq E γ (g - y) (g - x) := fun x y x0 xy yg =>
    ⟨hsq_strict E hp γM (by omega) (by omega) (by omega),
      hsq_strict E (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hs : ∀ x y, 0 < x → x < a → a < y → y < g →
      hsq E p (g - y) (g - x) = 0 ∧ hsq E γ (g - y) (g - x) = 0 := fun x y x0 xa ay yg =>
    ⟨split_change E hm₁ M0 (by omega) witness (by omega) (by omega) (by omega) (by omega),
      split_change E hm₁ M0 (by omega) witness (by omega) (by omega) (by omega) (by omega)⟩
  have aP' : ∀ v < n, Function.Periodic (fun s => -hlist H Φ v s) (a : ZMod g) :=
    fun v vn => (per v _).2 (aP v vn)
  constructor
  · intro t t0 tg toff
    have row := shifted_delayed_row T T₀ (oriented g Δ true) ng grow' ch ⟨p + 1, hp⟩
      ⟨p, by omega⟩ ⟨γ, by omega⟩ here next cross Ha nHg ag t0 tg strict hs aP'
      (fun c => toff fun v vn => (per v _).1 (c v vn))
    exact row
  · intro nH t t0 tg tP ta
    subst nH
    obtain ⟨-, low, -, blank⟩ := hlist_leading E
    have row := shifted_delayed_row_diag (d := d) T T₀ (oriented g Δ true) n0 E.chain.lt
      (fun x q => low x fun s => neg_injective (q s)) (by
        have b := blank 0 (Nat.zero_le _)
        rw [Nat.cast_zero] at b
        rw [b, neg_zero]) ch ⟨p + 1, hp⟩ ⟨p, by omega⟩ ⟨γ, by omega⟩ here next cross a0 ag t0
      tg strict hs aP' (fun v vn => (per v _).2 (tP v vn)) ta (by
        have z := (zero_of_differ E sim hm₁ M0 (by omega : 0 < g - a) (by omega) witness).1
        have sk := hlist_skew E (v := n) ng ((g - a : ℕ) : ZMod g)
        rw [z, neg_zero, Nat.cast_sub (by omega), gc, zero_sub,
          show (n : ZMod g) - n - -(a : ZMod g) = a by ring] at sk
        rw [sk, neg_zero])
    refine ⟨_, fun ne => ?_, row⟩
    have Hg : n < g := by omega
    -- a nonzero difference of diagonal entries of the turned board
    have flip : ∀ (j₁ j₂ y : ℕ), j₁ < M → j₂ < M → 0 < y → y < g →
        (y : ZMod g) = -((t : ZMod g) + a) → hsq E j₁ y y ≠ hsq E j₂ y y →
        hlist n Φ n ((t : ZMod g) + a) = 0 := by
      intro j₁ j₂ y m1 m2 y0 yg cy c
      have z := (zero_of_differ E sim m1 m2 y0 yg c).1
      have sk := hlist_skew E (v := n) Hg (y : ZMod g)
      rw [z, neg_zero, show (n : ZMod g) - n - y = (t : ZMod g) + a by rw [cy]; ring] at sk
      exact sk
    have off : (t : ZMod g) + a ≠ 0 := ta
    have ne_g : a + t ≠ g := fun c => off (by rw [add_comm, ← Nat.cast_add, c, gc])
    rcases lt_or_gt_of_ne ne_g with lo | hi
    · rw [show m' * g + a + t = m' * g + (a + t) by ring,
        show 0 * g + a + t = 0 * g + (a + t) by ring, T.sq _ _ (by omega) lo (by omega) lo,
        T₀.sq _ _ (by omega) lo (by omega) lo] at ne
      refine flip (p + 1) (γ + 1) (g - (a + t)) hp γM (by omega) (by omega) ?_
        (sub_ne_zero.1 ne)
      rw [Nat.cast_sub lo.le, gc, Nat.cast_add]
      ring
    have up : ∀ j : ℕ, j * g + a + t = (j + 1) * g + (a + t - g) := fun j => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [up m', up 0, T.sq' _ _ (by omega) (by omega) (by omega) (by omega),
      T₀.sq' _ _ (by omega) (by omega) (by omega) (by omega)] at ne
    refine flip p γ (g - (a + t - g)) (by omega) (by omega) (by omega) (by omega) ?_
      (sub_ne_zero.1 ne)
    rw [Nat.cast_sub (by omega), gc, Nat.cast_sub hi.le, gc, Nat.cast_add]
    ring

end SkewExistenceAyb.WideCross
