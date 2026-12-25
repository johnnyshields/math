/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.ShiftedClass
import SkewExistenceAyb.WideCross.Growth
import SkewExistenceAyb.WideCross.Rows

/-!
# The changes of the squares and the turned facts at any displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, items of any width, at displacement
`H = N - n`.

* `hchanges_of_minimal`: block triangularity and `eq:one-change` from any reference cell.
* `ShiftedPairFacts.turned`: the facts at two cells on the turned board.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d H n : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- The change of the square of the cell `k` from the first cell. -/
noncomputable def hchange (E : Setting h H g q M d Φ B₀) (k : Fin M) (r j : ℕ) : HField :=
  hsq E k r j - hsq E 0 r j

/-- Block triangularity and `eq:one-change` for the changes of the squares from any cell. -/
theorem hchanges_of_minimal (E : Setting h H g q M d Φ B₀) (ρ : Fin M)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → hchange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (hlist H Φ) r) (delayAt (hlist H Φ) j))
    (o : Bool) (k : Fin M) : Changes (hlist H Φ) n
      (oriented g (fun (i : Fin M) r j => hsq E i r j - hsq E ρ r j) o k) := by
  have g0 := E.g0
  set Δ : Fin M → ℕ → ℕ → HField := fun i r j => hsq E i r j - hsq E ρ r j with hΔ
  -- a change from `ρ` is a change from the first cell, of this cell or of `ρ`
  have min' : ∀ r j, 0 < j → j ≤ r → r < g → Δ k r j ≠ 0 →
      n ≤ r - j + min (delayAt (hlist H Φ) r) (delayAt (hlist H Φ) j) := by
    intro r j j0 jr rg ne
    by_cases c : hchange E k r j = 0
    · refine minimal ρ r j j0 jr rg fun c' => ne ?_
      change hsq E k r j - hsq E ρ r j = 0
      unfold hchange at c c'
      linear_combination c - c'
    · exact minimal k r j j0 jr rg c
  -- the two statements in the forward orientation
  have fwd : (∀ r j, 0 < j → j ≤ r → r < g → Δ k r j ≠ 0 →
        ∃ z, j ≤ z ∧ z ≤ r ∧ Δ k z z ≠ 0) ∧
      ∀ L r j, 0 < j → j ≤ r → r < g → r - j < L → Δ k r j ≠ 0 →
        (∀ z, 0 < z → z < g → Δ k z z ≠ 0 → L ∣ z) →
        ∀ z, j ≤ z → z ≤ r → Δ k z z ≠ 0 →
          Δ k r j * Δ k z z = Δ k r z * Δ k z j := by
    set W := hwin E k.isLt
    set W₀ := hwin E ρ.isLt
    have common : CommonUnits W.hE W₀.hE (g - 1) :=
      ⟨fun m hm => (W.units.left m hm).trans (W₀.units.left m hm).symm,
        fun m hm => (W.units.right m hm).trans (W₀.units.right m hm).symm⟩
    refine block_of_windows W.w W₀.w common (Δ k) (fun i j => ?_)
      (fun r j r0 rj jg => sub_eq_zero.2 (hsq_strict E k.isLt ρ.isLt r0 rj jg))
    have hi := i.isLt
    have hj := j.isLt
    change _ = hsq E k (i.val + 1) (j.val + 1) - hsq E ρ (i.val + 1) (j.val + 1)
    rw [← hsq_of_win E k.isLt W (by omega) (by omega) (by omega) (by omega),
      ← hsq_of_win E ρ.isLt W₀ (by omega) (by omega) (by omega) (by omega)]
    unfold CellWin.sq
    rw [show W.s + (i.val + 1) = W.s + 1 + i.val by omega,
      show W.s + (j.val + 1) = W.s + 1 + j.val by omega,
      show W₀.s + (i.val + 1) = W₀.s + 1 + i.val by omega,
      show W₀.s + (j.val + 1) = W₀.s + 1 + j.val by omega]
    rfl
  have refl : ∀ x, x ≤ g → delayAt (hlist H Φ) ((g - x : ℕ) : ZMod g)
      = delayAt (hlist H Φ) (x : ZMod g) := fun x hx => by
    rw [Nat.cast_sub hx, ZMod.natCast_self, zero_sub, delayAt_neg]
  cases o
  · exact ⟨fwd.1, fun L r j _ j0 jr rg len ne on => fwd.2 L r j j0 jr rg len ne on,
      min'⟩
  constructor
  · intro r j j0 jr rg ne
    obtain ⟨z, h1, h2, h3⟩ := fwd.1 (g - j) (g - r) (by omega) (by omega) (by omega) ne
    refine ⟨g - z, by omega, by omega, ?_⟩
    change Δ k (g - (g - z)) (g - (g - z)) ≠ 0
    rwa [show g - (g - z) = z by omega]
  · intro L r j Lg j0 jr rg len ne on z jz zr zne
    have id := fwd.2 L (g - j) (g - r) (by omega) (by omega) (by omega) (by omega) ne
      (fun y y0 yg hy => by
        have h1 : L ∣ g - y := on (g - y) (by omega) (by omega) (by
          change Δ k (g - (g - y)) (g - (g - y)) ≠ 0
          rwa [show g - (g - y) = y by omega])
        have := Nat.dvd_sub Lg h1
        rwa [show g - (g - y) = y by omega] at this)
      (g - z) (by omega) (by omega) zne
    change Δ k (g - j) (g - r) * Δ k (g - z) (g - z)
      = Δ k (g - z) (g - r) * Δ k (g - j) (g - z)
    rw [id, mul_comm]
  · intro r j j0 jr rg ne
    have := min' (g - j) (g - r) (by omega) (by omega) (by omega) ne
    rw [refl j (by omega), refl r rg.le, min_comm] at this
    omega

omit [NeZero g] in
/-- **The turned facts**: the turned board has the same facts, the two cells exchanged and their
squares transposed. -/
theorem ShiftedPairFacts.turned {Fp : ℕ → ZMod g → HField} {Bd Bt : Board HField}
    {m m' : ℕ} {c c' : ℕ → ℕ → HField} (P : ShiftedPairFacts g H Fp Bd m c c') (place : m' * g + m
      * g + 2 * g = Bd.l)
    (e' : Bt.e = Bd.e) (l' : Bt.l = Bd.l)
    (ent' : ∀ x j : ℤ, Bt.ent x j = Bd.ent (Bd.l - j) (Bd.l - x))
    (arm' : ∀ u i, Bt.arm u i = -Bd.arm u i)
    (deriv' : ∀ a b a' b' k, Bt.X a b = Bt.X a' b' → Bt.deriv a b k = Bt.deriv a' b' k) :
    ShiftedPairFacts g H (fun v s => -Fp v s) Bt m' (fun x y => c' (g - y) (g - x))
      (fun x y => c (g - y) (g - x)) := by
  have eZ : ((Bd.l : ℕ) : ℤ) = (m' * g : ℕ) + (m * g : ℕ) + 2 * g := by
    rw [← place]
    push_cast
    ring
  have mm : (m + 1) * g = m * g + g := by ring
  have mm' : (m' + 1) * g = m' * g + g := by ring
  have off : ∀ x y : ℕ, x < g → y < g → 0 < x → 0 < y →
      Bt.ent (m' * g + x : ℕ) (m' * g + y : ℕ)
        = Bd.ent ((m + 1) * g + (g - y) : ℕ) ((m + 1) * g + (g - x) : ℕ) := by
    intro x y xg yg _ _
    rw [ent']
    congr 1 <;> omega
  have off' : ∀ x y : ℕ, x < g → y < g → 0 < x → 0 < y →
      Bt.ent ((m' + 1) * g + x : ℕ) ((m' + 1) * g + y : ℕ)
        = Bd.ent (m * g + (g - y) : ℕ) (m * g + (g - x) : ℕ) := by
    intro x y xg yg _ _
    rw [ent']
    congr 1 <;> omega
  exact
    { reach := e'.trans P.reach
      lt := P.lt
      deriv := deriv'
      fit := by rw [l']; omega
      span := l' ▸ P.span
      arms := fun u hu i il ui o => by
        rw [arm', P.arms u hu i (l' ▸ il) ui o]
      skew := fun v vg s => by rw [P.skew v vg]
      sq := fun x y x0 xg y0 yg => by
        rw [off x y xg yg x0 y0, P.sq' _ _ (by omega) (by omega) (by omega) (by omega)]
      sq' := fun x y x0 xg y0 yg => by
        rw [off' x y xg yg x0 y0, P.sq _ _ (by omega) (by omega) (by omega) (by omega)]
      left := fun p r pk kr rk => by
        rw [ent']
        exact P.right' _ _ (by omega) (by omega) (by omega)
      right := fun p r kp pk kr => by
        rw [ent']
        exact P.left' _ _ (by omega) (by omega) (by omega)
      left' := fun p r pk kr rk => by
        rw [ent']
        exact P.right _ _ (by omega) (by omega) (by omega)
      right' := fun p r kp pk kr => by
        rw [ent']
        exact P.left _ _ (by omega) (by omega) (by omega) }

end SkewExistenceAyb.WideCross
