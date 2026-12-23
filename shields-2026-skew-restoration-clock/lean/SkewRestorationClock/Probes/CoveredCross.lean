/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CoveredWindowTrace
import SkewRestorationClock.Probes.MotionStrip

/-!
# The cross-window zeros of the trial from the row bound of the strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`: a nongrid row has no entry in a later band) and «Private return» (tex l. 780-781:
"a cross-band upper entry of reach below `p` cannot run from a grid opening to a phase-`w` close").

`hcross_of_stripRows`: a matrix with the row bound `StripRows T p M` has no entry from a private
window of a band to a private window of a later band (the hypothesis `hcross` of
`covered_window_block_eq`), for windows `[(w + 1) + i p, (w + 1) + i p + ℓ)` with `w + 1 + ℓ ≤ p`
inside the rows below `M p`.  The rows of such a window are nongrid since their residue is `w + 1 +
u ∈ [1, p - 1]`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ}

theorem hcross_of_stripRows (T : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {a p w Wd M ℓ : ℕ}
    (hp : 0 < p) (hal : (w + 1) + ℓ ≤ p) (hB : a * p + Wd < M * p) (H : StripRows T p M) :
    ∀ i' i'' x y, i' < i'' → x ≤ Wd → y ≤ Wd → InWindow (w + 1) ℓ p i' x →
      InWindow (w + 1) ℓ p i'' y → ext T (a * p + x) (a * p + y) = 0 := by
  intro i' i'' x y hlt hx hy ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
  obtain ⟨u, hu⟩ : ∃ u, x = (w + 1) + i' * p + u ∧ u < ℓ := ⟨x - ((w + 1) + i' * p), by omega, by omega⟩
  have hX : a * p + x = (w + 1 + u) + (a + i') * p := by
    have : (a + i') * p = a * p + i' * p := by ring
    omega
  have hmod : (a * p + x) % p = w + 1 + u := by
    rw [hX, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
  have hdiv : (a * p + x) / p = a + i' := by
    rw [hX, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  have hnd : ¬ p ∣ a * p + x := by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hlt' : a * p + x < M * p := by omega
  refine H _ _ hlt' hnd ?_
  rw [hdiv]
  have e1 : (a + i' + 1) * p = a * p + i' * p + p := by ring
  have e2 : (a + i'') * p = a * p + i'' * p := by ring
  have e3 : (i' + 1) * p ≤ i'' * p := Nat.mul_le_mul_right p hlt
  have e4 : (i' + 1) * p = i' * p + p := by ring
  omega

end SkewRestorationClock.Probes
