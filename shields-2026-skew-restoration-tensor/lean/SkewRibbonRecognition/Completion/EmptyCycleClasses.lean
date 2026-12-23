-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/EmptyCycleClasses.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/EmptyCycleClasses.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/EmptyCycleClasses.lean (dependency closure of the cell admission)
import Mathlib

/-!
# Residue cycles of a shift modulo the span

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section `sec:completion`
(`rt:empty-cycles`), the cycle structure used in the proof.

For `0 < w < r` and `g = gcd r w`, the shift `k ↦ k + w` is transitive on each residue class
modulo `g` in `ℤ / r` (`orbit_exists`).  A predicate on the positions `1, …, r - 1` that is
preserved by the shift off the returned zero is therefore constant on each nonzero class
(`constant_on_class`).

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace EmptyCycles

/-- Two positions in one class modulo `gcd r w` differ by a multiple of `w` modulo `r`. -/
theorem orbit_exists {r w : ℕ} (hw0 : 0 < w) (hwr : w < r) {k k' : ℕ} (hk' : k' < r)
    (h : k % Nat.gcd r w = k' % Nat.gcd r w) : ∃ j : ℕ, (k + j * w) % r = k' := by
  set g := Nat.gcd r w with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hw0
  obtain ⟨R, hR⟩ : g ∣ r := Nat.gcd_dvd_left r w
  obtain ⟨w', hw'⟩ : g ∣ w := Nat.gcd_dvd_right r w
  have hcop : Nat.Coprime R w' := by
    have := Nat.coprime_div_gcd_div_gcd (m := r) (n := w) hgpos
    rw [← hg] at this
    have e1 : r / g = R := by rw [hR]; exact Nat.mul_div_cancel_left _ hgpos
    have e2 : w / g = w' := by rw [hw']; exact Nat.mul_div_cancel_left _ hgpos
    rwa [e1, e2] at this
  have hR2 : 1 < R := by
    by_contra hcon
    have hR1 : R ≤ 1 := by omega
    have : g ≤ w := Nat.le_of_dvd hw0 (Nat.gcd_dvd_right r w)
    have hRpos : 0 < R := by
      rcases Nat.eq_zero_or_pos R with h0 | h0
      · rw [h0] at hR; omega
      · exact h0
    have : R = 1 := by omega
    rw [this] at hR
    omega
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (k := R) (n := w') hcop.symm hR2
  -- `k' - k = g * t`
  have hdvd : (g : ℤ) ∣ (k' : ℤ) - k := by
    have h2 : (k : ℤ) ≡ k' [ZMOD g] := by
      have : (k : ℤ) % g = (k' : ℤ) % g := by exact_mod_cast h
      exact this
    exact Int.ModEq.dvd h2
  obtain ⟨t, ht⟩ := hdvd
  let j : ℕ := ((t * m) % (R : ℤ)).toNat
  have hjnn : 0 ≤ (t * m) % (R : ℤ) := Int.emod_nonneg _ (by omega)
  have hj : (j : ℤ) = (t * m) % (R : ℤ) := Int.toNat_of_nonneg hjnn
  refine ⟨j, ?_⟩
  have hjw : (R : ℤ) ∣ (j : ℤ) * w' - t := by
    have h1 : (j : ℤ) ≡ t * m [ZMOD R] := by rw [hj]; exact Int.mod_modEq _ _
    have h2 : (w' : ℤ) * m ≡ 1 [ZMOD R] := by
      have := hm
      have h3 : ((w' * m : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD R] := by
        rw [Int.natCast_modEq_iff]; unfold Nat.ModEq
        rw [hm, Nat.mod_eq_of_lt hR2]
      simpa using h3
    have h4 : (j : ℤ) * w' ≡ t * m * w' [ZMOD R] := h1.mul_right _
    have h5 : t * m * w' ≡ t * 1 [ZMOD R] := by
      have := h2.mul_left t
      calc t * m * w' = t * (w' * m) := by ring
        _ ≡ t * 1 [ZMOD R] := this
    exact (Int.modEq_iff_dvd.1 (h4.trans h5).symm) |> fun x => by simpa using x
  obtain ⟨c, hc⟩ := hjw
  have key : ((k + j * w : ℕ) : ℤ) = (k' : ℤ) + (r : ℤ) * c := by
    push_cast
    have e1 : (r : ℤ) = g * R := by exact_mod_cast hR
    have e2 : (w : ℤ) = g * w' := by exact_mod_cast hw'
    have e3 : (j : ℤ) * w' = t + R * c := by linarith
    calc (k : ℤ) + j * w = k + g * (j * w') := by rw [e2]; ring
      _ = k + g * (t + R * c) := by rw [e3]
      _ = k + g * t + g * R * c := by ring
      _ = k' + r * c := by rw [e1]; linarith
  have : ((k + j * w) : ℤ) % r = (k' : ℤ) % r := by
    have := key
    push_cast at this
    rw [this]; simp
  have h2 : ((k + j * w) % r : ℕ) = k' % r := by exact_mod_cast this
  rw [h2]; exact Nat.mod_eq_of_lt hk'

/-- A predicate preserved by the shift `k ↦ k + u` modulo `r` on the nonzero classes modulo
`gcd r u` is constant on each such class. -/
theorem constant_on_class {r u : ℕ} (hu0 : 0 < u) (hur : u < r) {P : ℕ → Prop}
    (hstep : ∀ k, 0 < k → k < r → k % Nat.gcd r u ≠ 0 → P k → P ((k + u) % r))
    {k k' : ℕ} (hk0 : 0 < k) (hk : k < r) (hk' : k' < r)
    (hcls : k % Nat.gcd r u = k' % Nat.gcd r u) (hnz : k % Nat.gcd r u ≠ 0) (hP : P k) : P k' := by
  obtain ⟨j, hj⟩ := orbit_exists hu0 hur hk' hcls
  have hgr : Nat.gcd r u ∣ r := Nat.gcd_dvd_left r u
  have hgu : Nat.gcd r u ∣ u := Nat.gcd_dvd_right r u
  have key : ∀ j : ℕ, 0 < (k + j * u) % r ∧ (k + j * u) % r < r ∧
      (k + j * u) % r % Nat.gcd r u = k % Nat.gcd r u ∧ P ((k + j * u) % r) := by
    intro j
    induction j with
    | zero =>
      simp only [zero_mul, add_zero, Nat.mod_eq_of_lt hk]
      exact ⟨hk0, hk, trivial, hP⟩
    | succ j ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have hP' := hstep _ h0 h1 (by rw [h2]; exact hnz) h3
      have e : (k + (j + 1) * u) % r = ((k + j * u) % r + u) % r := by
        rw [Nat.mod_add_mod, show k + (j + 1) * u = k + j * u + u by ring]
      rw [e]
      have hlt : ((k + j * u) % r + u) % r < r := Nat.mod_lt _ (by omega)
      have hcl : ((k + j * u) % r + u) % r % Nat.gcd r u = k % Nat.gcd r u := by
        rw [Nat.mod_mod_of_dvd _ hgr, Nat.add_mod, h2, Nat.mod_eq_zero_of_dvd hgu, add_zero,
          Nat.mod_mod]
      refine ⟨?_, hlt, hcl, hP'⟩
      rcases Nat.eq_zero_or_pos (((k + j * u) % r + u) % r) with h | h
      · exfalso; apply hnz; rw [← hcl, h]; simp
      · exact h
  have := (key j).2.2.2
  rwa [hj] at this

end EmptyCycles

end SkewRibbonRecognition
