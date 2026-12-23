/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedGrid2.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedGrid1

/-!
# `lem:signed`, the gridded class: the equation on one fiber

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "Next fix `i ≡ w (mod q)` and `d, e ≠ 0`.  The only dependence on lifts
still to be determined is `f(i)(β(d) + β(e)) + g(i)(α(d) + α(e)) + θ_{i-h}(g(j) - g(j+i-h))`."

`grid_fiber`: for a gridded `i` and a fiber `j₀ + k q` of nongridded `j` with nongridded
`l = s - i - j`, the triple identity with a constant right side gives
`θ_{i-h} (g j - g (j + i - h)) = 0` on the whole fiber, and
`f(i)(β j + β l) + g(i)(α j + α l) + Φ = R` with `Φ` the (fiber-constant) remainder.  The facts
used about the nongridded classes are the outputs of `signed_generic`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- The part of the triple identity at a gridded `i` that depends on the lifts of `j` through the
nongridded classes. -/
def gridPsi (f g A β : ℤ → K) (i j l : ℤ) : K :=
  f j * (β i + β l) + f l * (β i + β j) + A j * g l + A l * g j

theorem psi_step {p q : ℕ} {f g A β : ℤ → K}
    (hA : ∀ x, A (x + q) = A x) (hβ : ∀ x, β (x + q) = β x)
    {w s lam : ℤ} (hA0 : A w = 0)
    (hf : ∀ x, ¬ x ≡ w [ZMOD q] → f (x + q) = f x ∨ s - x ≡ lam [ZMOD q])
    (hβskew : ∀ y, β (lam - y) = -β y)
    (hgx : ∀ x, ¬ x ≡ w [ZMOD q] → g (x + q) = g x ∨ ∀ y, A (y + (s - x - 2 * w)) = A y)
    {i j l : ℤ} (hi : i ≡ w [ZMOD q]) (hjl : j + l = s - i)
    (hj : ¬ j ≡ w [ZMOD q]) (hl : ¬ l ≡ w [ZMOD q]) :
    gridPsi f g A β i (j + q) (l - q) = gridPsi f g A β i j l := by
  have hmq : ∀ a : ℤ, a - q ≡ a [ZMOD q] := fun a => Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  have hlq : ¬ l - q ≡ w [ZMOD q] := fun h => hl ((hmq l).symm.trans h)
  have hβj : β (j + q) = β j := hβ j
  have hβl : β (l - q) = β l := by have := hβ (l - q); simpa using this.symm
  have hAj : A (j + q) = A j := hA j
  have hAl : A (l - q) = A l := by have := hA (l - q); simpa using this.symm
  have hwi : (q : ℤ) ∣ w - i := Int.modEq_iff_dvd.mp hi
  have t1 : f (j + q) * (β i + β l) = f j * (β i + β l) := by
    rcases hf j hj with h | h
    · rw [h]
    · have hc : l ≡ lam - i [ZMOD q] := by
        have : l = (s - j) - i := by omega
        rw [this]; exact h.sub_right i
      have : β l = -β i := by rw [per_eq_of_modEq hβ hc]; exact hβskew i
      rw [this]; ring
  have t2 : f (l - q) * (β i + β j) = f l * (β i + β j) := by
    rcases hf (l - q) hlq with h | h
    · have h' : f l = f (l - q) := by simpa using h
      rw [h']
    · have h2 : s - l ≡ lam [ZMOD q] := by
        have e : s - (l - q) = (s - l) + q := by ring
        rw [e] at h
        exact (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩ : s - l ≡ s - l + q [ZMOD q]).trans h
      have hc : j ≡ lam - i [ZMOD q] := by
        have : j = (s - l) - i := by omega
        rw [this]; exact h2.sub_right i
      have : β j = -β i := by rw [per_eq_of_modEq hβ hc]; exact hβskew i
      rw [this]; ring
  have t3 : A j * g (l - q) = A j * g l := by
    rcases hgx (l - q) hlq with h | h
    · have h' : g l = g (l - q) := by simpa using h
      rw [h']
    · have hAj0 : A j = 0 := by
        have h1 := h w
        rw [hA0] at h1
        have e : w + (s - (l - q) - 2 * w) = (j + q) + (i - w) := by omega
        rw [e] at h1
        have hc : (j + q) + (i - w) ≡ j [ZMOD q] := by
          refine Int.modEq_iff_dvd.mpr ?_
          have : j - ((j + q) + (i - w)) = -(q : ℤ) + (w - i) := by ring
          rw [this]
          exact dvd_add (dvd_neg.mpr dvd_rfl) hwi
        rw [per_eq_of_modEq hA hc] at h1
        exact h1
      rw [hAj0]; ring
  have t4 : A l * g (j + q) = A l * g j := by
    rcases hgx j hj with h | h
    · rw [h]
    · have hAl0 : A l = 0 := by
        have h1 := h w
        rw [hA0] at h1
        have e : w + (s - j - 2 * w) = l + (i - w) := by omega
        rw [e] at h1
        have hc : l + (i - w) ≡ l [ZMOD q] := by
          refine Int.modEq_iff_dvd.mpr ?_
          have : l - (l + (i - w)) = w - i := by ring
          rw [this]; exact hwi
        rw [per_eq_of_modEq hA hc] at h1
        exact h1
      rw [hAl0]; ring
  unfold gridPsi
  rw [hβj, hβl, hAj, hAl]
  linear_combination t1 + t2 + t3 + t4


theorem grid_fiber [CharZero K] {p q : ℕ} (hp : 0 < p) (hqp : q ∣ p)
    {f g A β Θ : ℤ → K} (hgp : ∀ x, g (x + p) = g x)
    (hA : ∀ x, A (x + q) = A x) (hβ : ∀ x, β (x + q) = β x)
    {w s hh lam : ℤ} (hhh : hh ≡ w [ZMOD q])
    (hΘ : ∀ x, ¬ x ≡ w [ZMOD q] → Θ x = A x) (hA0 : A w = 0)
    (hf : ∀ x, ¬ x ≡ w [ZMOD q] → f (x + q) = f x ∨ s - x ≡ lam [ZMOD q])
    (hβskew : ∀ y, β (lam - y) = -β y)
    (hgx : ∀ x, ¬ x ≡ w [ZMOD q] → g (x + q) = g x ∨ ∀ y, A (y + (s - x - 2 * w)) = A y)
    (hgref : ∀ y, g (s - hh - y) = -g y)
    {i j₀ : ℤ} {Rc : K} (hi : i ≡ w [ZMOD q]) (hj₀ : ¬ j₀ ≡ w [ZMOD q])
    (hl₀ : ¬ s - i - j₀ ≡ w [ZMOD q])
    (hE : ∀ k : ℤ, tripleE f g Θ β i (j₀ + k * q) (s - i - (j₀ + k * q)) = Rc) :
    (∀ k : ℤ, Θ i * (g (j₀ + k * q) - g (j₀ + k * q + (i - hh))) = 0) ∧
      f i * (β j₀ + β (s - i - j₀)) + g i * (A j₀ + A (s - i - j₀)) +
        gridPsi f g A β i j₀ (s - i - j₀) = Rc := by
  have hmod : ∀ (a : ℤ) (k : ℤ), a + k * q ≡ a [ZMOD q] := fun a k =>
    Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  have hjk : ∀ k : ℤ, ¬ j₀ + k * q ≡ w [ZMOD q] := fun k h => hj₀ ((hmod j₀ k).symm.trans h)
  have hlk : ∀ k : ℤ, ¬ s - i - (j₀ + k * q) ≡ w [ZMOD q] := by
    intro k h
    apply hl₀
    have : s - i - (j₀ + k * q) ≡ s - i - j₀ [ZMOD q] := (Int.ModEq.refl _).sub (hmod j₀ k)
    exact this.symm.trans h
  have hΨ : ∀ k : ℤ, gridPsi f g A β i (j₀ + k * q) (s - i - (j₀ + k * q)) =
      gridPsi f g A β i j₀ (s - i - j₀) := by
    have hstep : ∀ k : ℤ, gridPsi f g A β i (j₀ + (k + 1) * q) (s - i - (j₀ + (k + 1) * q)) =
        gridPsi f g A β i (j₀ + k * q) (s - i - (j₀ + k * q)) := by
      intro k
      have := psi_step (p := p) hA hβ hA0 hf hβskew hgx hi (j := j₀ + k * q)
        (l := s - i - (j₀ + k * q)) (by ring) (hjk k) (hlk k)
      have e1 : j₀ + (k + 1) * q = j₀ + k * q + q := by ring
      have e2 : s - i - (j₀ + (k + 1) * q) = s - i - (j₀ + k * q) - q := by ring
      rw [e2, e1]; exact this
    intro k
    have := per_add_mul (F := fun k : ℤ => gridPsi f g A β i (j₀ + k * q)
      (s - i - (j₀ + k * q))) (c := 1) hstep 0 k
    simpa using this
  have hβk : ∀ k : ℤ, β (j₀ + k * q) = β j₀ := fun k => per_add_mul hβ j₀ k
  have hAk : ∀ k : ℤ, A (j₀ + k * q) = A j₀ := fun k => per_add_mul hA j₀ k
  have hβl : ∀ k : ℤ, β (s - i - (j₀ + k * q)) = β (s - i - j₀) := fun k =>
    per_eq_of_modEq hβ ((Int.ModEq.refl _).sub (hmod j₀ k))
  have hAl : ∀ k : ℤ, A (s - i - (j₀ + k * q)) = A (s - i - j₀) := fun k =>
    per_eq_of_modEq hA ((Int.ModEq.refl _).sub (hmod j₀ k))
  have hexp : ∀ k : ℤ, tripleE f g Θ β i (j₀ + k * q) (s - i - (j₀ + k * q)) =
      f i * (β j₀ + β (s - i - j₀)) + g i * (A j₀ + A (s - i - j₀)) +
        gridPsi f g A β i j₀ (s - i - j₀) +
        Θ i * (g (j₀ + k * q) - g (j₀ + k * q + (i - hh))) := by
    intro k
    have hgl : g (s - i - (j₀ + k * q)) = -g (j₀ + k * q + (i - hh)) := by
      have := hgref (i + (j₀ + k * q) - hh)
      rw [show s - hh - (i + (j₀ + k * q) - hh) = s - i - (j₀ + k * q) by ring] at this
      rw [this]; congr 2; ring
    unfold tripleE
    rw [hΘ _ (hjk k), hΘ _ (hlk k), ← hΨ k]
    unfold gridPsi
    rw [hβk, hAk, hβl, hAl, hgl]
    ring
  have hconst : ∀ k : ℤ, Θ i * (g (j₀ + k * q) - g (j₀ + k * q + (i - hh))) =
      Rc - (f i * (β j₀ + β (s - i - j₀)) + g i * (A j₀ + A (s - i - j₀)) +
        gridPsi f g A β i j₀ (s - i - j₀)) := by
    intro k
    have := hE k
    rw [hexp k] at this
    linear_combination this
  have hm : (q : ℤ) ∣ i - hh := by
    have h1 := Int.modEq_iff_dvd.mp hi
    have h2 := Int.modEq_iff_dvd.mp hhh
    have : i - hh = (w - hh) - (w - i) := by ring
    rw [this]; exact dvd_sub h2 h1
  have hall := fiber_incr_zero hp hqp hgp hm (Θ i) _ j₀ hconst
  refine ⟨hall, ?_⟩
  have h0 := hconst 0
  have h1 := hall 0
  simp only [zero_mul, add_zero] at h0 h1
  linear_combination h0 - h1

/-- The remainder is invariant under translation of `l` by `q` (the same facts as `psi_step`,
with `j + l ≡ s - i` only modulo `q`). -/
theorem psi_shift_l {q : ℕ} {f g A β : ℤ → K}
    (hA : ∀ x, A (x + q) = A x) (hβ : ∀ x, β (x + q) = β x)
    {w s lam : ℤ} (hA0 : A w = 0)
    (hf : ∀ x, ¬ x ≡ w [ZMOD q] → f (x + q) = f x ∨ s - x ≡ lam [ZMOD q])
    (hβskew : ∀ y, β (lam - y) = -β y)
    (hgx : ∀ x, ¬ x ≡ w [ZMOD q] → g (x + q) = g x ∨ ∀ y, A (y + (s - x - 2 * w)) = A y)
    {i j l : ℤ} (hi : i ≡ w [ZMOD q]) (hjl : j + l ≡ s - i [ZMOD q])
    (hj : ¬ j ≡ w [ZMOD q]) (hl : ¬ l ≡ w [ZMOD q]) :
    gridPsi f g A β i j (l - q) = gridPsi f g A β i j l := by
  have hmq : ∀ a : ℤ, a - q ≡ a [ZMOD q] := fun a => Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  have hlq : ¬ l - q ≡ w [ZMOD q] := fun h => hl ((hmq l).symm.trans h)
  have hβl : β (l - q) = β l := by have := hβ (l - q); simpa using this.symm
  have hAl : A (l - q) = A l := by have := hA (l - q); simpa using this.symm
  have hwi : (q : ℤ) ∣ w - i := Int.modEq_iff_dvd.mp hi
  have hjl' : j ≡ (s - l) - i [ZMOD q] := by
    have h1 : j + l - l ≡ s - i - l [ZMOD q] := hjl.sub_right l
    have e1 : j + l - l = j := by ring
    have e2 : s - i - l = (s - l) - i := by ring
    rw [e1, e2] at h1; exact h1
  have t2 : f (l - q) * (β i + β j) = f l * (β i + β j) := by
    rcases hf (l - q) hlq with h | h
    · have h' : f l = f (l - q) := by simpa using h
      rw [h']
    · have h2 : s - l ≡ lam [ZMOD q] := by
        have e : s - (l - q) = (s - l) + q := by ring
        rw [e] at h
        exact (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩ : s - l ≡ s - l + q [ZMOD q]).trans h
      have hc : j ≡ lam - i [ZMOD q] := hjl'.trans (h2.sub_right i)
      have : β j = -β i := by rw [per_eq_of_modEq hβ hc]; exact hβskew i
      rw [this]; ring
  have t3 : A j * g (l - q) = A j * g l := by
    rcases hgx (l - q) hlq with h | h
    · have h' : g l = g (l - q) := by simpa using h
      rw [h']
    · have hAj0 : A j = 0 := by
        have h1 := h w
        rw [hA0] at h1
        have e : w + (s - (l - q) - 2 * w) = ((s - l) - i) + q + (i - w) := by ring
        rw [e] at h1
        have hc : ((s - l) - i) + q + (i - w) ≡ j [ZMOD q] := by
          refine Int.modEq_iff_dvd.mpr ?_
          have h3 : (q : ℤ) ∣ ((s - l) - i) - j := Int.modEq_iff_dvd.mp hjl'
          have : j - (((s - l) - i) + q + (i - w)) = -(((s - l) - i) - j) - q + (w - i) := by ring
          rw [this]
          exact dvd_add (dvd_sub (dvd_neg.mpr h3) dvd_rfl) hwi
        rw [per_eq_of_modEq hA hc] at h1
        exact h1
      rw [hAj0]; ring
  unfold gridPsi
  rw [hβl, hAl]
  linear_combination t2 + t3

end SkewRestorationClock.Domino
