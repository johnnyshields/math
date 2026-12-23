/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleBandNodes
import SkewRestorationBash.NativeSpectatorShift

/-!
# The tested spectator family of a run end

At a run whose end neighbor is a regular high, the reference side of the stencil needs, for each
non-pivot column `j` of the band, a family `δ q` of derivations of the original residue.  The
auxiliary family member supplies, for every driver `start + j + q` with `p ∣ q`, a derivation
fixing the tested coarse images, equal to `1` at the driver, `0` before it and `0` at every other
off-pivot letter.  Two inputs remain as named hypotheses:

* `hpiv`: the letter values of a derivation fixing the tested coarse images satisfy the native pivot
  equations of the window (the tangent vectors of the native row);
* `hact`: such a derivation sees the native reference action equal to the probe action.

With them, the first variation is the unit vector at `j` (the pivot equations determine the vector
from its off-pivot entries), and `SpectatorTests` holds.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

/-- **The tested spectator family at a regular-high end.**  The grid support `hμg` of the pivot
series and the hypothesis `hpiv` (pivot equations with that series) are not satisfiable in general:
the Jacobian series is `μ = γ₋γ₊` times a grid series, with off-grid coefficients unless the prefix
coframes are trivial through the window, and then the first variation carries pivot compensations
and is not the unit vector.  Correct but not usable for the generic case; it is replaced by the
compensated-spectator family. -/
theorem spectator_tests_of_family
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {ω : CornerGluing.MarkedInner} (hω : ω.IsLegal)
    (hhigh : ω.period ≤ (c.top : ℤ))
    {D : CornerGluing.Diagram} (hD : CornerGluing.IsConnectedSkew D)
    (u : ℤ × ℤ) (hChart : ω.compose D = CornerGluing.translate u X)
    (tests : Finset ℕ+) {M d start : ℕ} (hfits : start + (d + 1) ≤ M)
    (hpstart : start % ω.period.toNat = 0) (hstart : 0 < start)
    (μ : ℕ → OtherField c.top) (hμ : μ 0 = 1) (hμg : NativeGridSupported ω.period.toNat μ)
    (R Qprobe : Matrix (Fin M) (Fin M) (OtherField c.top))
    (hpiv : ∀ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
      (∀ m ∈ tests, δ (c.residueMap (ω.modifiedGenerator hω m)) = 0) →
      ∀ i : Fin (d + 1), i.val % ω.period.toNat = ω.width →
        (Shields.toeplitzLower μ (d + 1) *ᵥ
          (fun i : Fin (d + 1) => δ (residuePhysicalLetters c (start + i.val)))) i = 0)
    (hact : ∀ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
      (∀ m ∈ tests, δ (c.residueMap (ω.modifiedGenerator hω m)) = 0) →
        R *ᵥ (fun i : Fin M => δ (residuePhysicalLetters c i.val)) =
          Qprobe *ᵥ (fun i : Fin M => δ (residuePhysicalLetters c i.val)))
    (j : Fin (d + 1)) (hjw : j.val % ω.period.toNat ≠ ω.width) :
    ∃ δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top),
      SpectatorTests (p := ω.period.toNat) (w := ω.width) (driver := j.val) (start := start)
        (fun q (i : Fin M) => δ q (residuePhysicalLetters c i.val)) μ (Pi.single j 1) hfits
        R Qprobe := by
  classical
  set p := ω.period.toNat with hp
  have hex : ∀ q : ℕ, p ∣ q → ∃ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
      (∀ m ∈ tests, δ (c.residueMap (ω.modifiedGenerator hω m)) = 0) ∧
      δ (residuePhysicalLetters c (start + j.val + q)) = 1 ∧
      (∀ k < start + j.val + q, δ (residuePhysicalLetters c k) = 0) ∧
      ∀ k : ℕ, k % p ≠ ω.width →
        δ (residuePhysicalLetters c k) = if k = start + j.val + q then 1 else 0 := by
    intro q hq
    have hpos : 0 < start + j.val + q := by omega
    have hdr : (start + j.val + q) % p ≠ ω.width := by
      have h : (start + j.val + q) % p = j.val % p := by
        obtain ⟨a, ha'⟩ := Nat.dvd_of_mod_eq_zero hpstart
        obtain ⟨b, hb'⟩ := hq
        rw [ha', hb', Nat.add_assoc, Nat.add_comm j.val, ← Nat.add_assoc, ← Nat.mul_add]
        simp [Nat.add_mod]
      rw [h]; exact hjw
    have := native_auxiliary_spectator_family_member c hω hhigh hD u hChart
      ⟨start + j.val + q, hpos⟩ tests hdr
    obtain ⟨δ, h1, h2, h3, h4⟩ := this
    exact ⟨δ, h1, h2, fun k hk => h3 k hk, fun k hk => h4 k hk⟩
  let δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top) := fun q =>
    if h : p ∣ q then Classical.choose (hex q h) else 0
  have hδ : ∀ q, p ∣ q →
      (∀ m ∈ tests, δ q (c.residueMap (ω.modifiedGenerator hω m)) = 0) ∧
      δ q (residuePhysicalLetters c (start + j.val + q)) = 1 ∧
      (∀ k < start + j.val + q, δ q (residuePhysicalLetters c k) = 0) ∧
      ∀ k : ℕ, k % p ≠ ω.width →
        δ q (residuePhysicalLetters c k) = if k = start + j.val + q then 1 else 0 := by
    intro q hq
    have := Classical.choose_spec (hex q hq)
    simpa only [δ, dite_eq_left hq] using this
  have hmod : ∀ q : ℕ, p ∣ q → ∀ i : Fin (d + 1),
      (start + i.val) % p = i.val % p := by
    intro q _ i
    obtain ⟨a, ha'⟩ := Nat.dvd_of_mod_eq_zero hpstart
    rw [ha']
    simp [Nat.add_mod]
  have hoffq : ∀ q, p ∣ q → ∀ i : Fin (d + 1), i.val % p ≠ ω.width →
      δ q (residuePhysicalLetters c (start + i.val)) = if i.val = j.val + q then 1 else 0 := by
    intro q hq i hi
    rw [(hδ q hq).2.2.2 _ (by rw [hmod q hq i]; exact hi)]
    have : start + i.val = start + j.val + q ↔ i.val = j.val + q := by omega
    by_cases h : i.val = j.val + q
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]
  have hpivq : ∀ q, p ∣ q → ∀ i : Fin (d + 1), i.val % p = ω.width →
      (Shields.toeplitzLower μ (d + 1) *ᵥ
        (fun i : Fin (d + 1) => δ q (residuePhysicalLetters c (start + i.val)))) i = 0 := by
    intro q hq
    have h := hpiv (δ q) (hδ q hq).1
    exact h
  have hfix : ∀ q, p ∣ q → ∀ m ∈ tests, δ q (c.residueMap (ω.modifiedGenerator hω m)) = 0 :=
    fun q hq => (hδ q hq).1
  have hzero : ∀ q, p ∣ q → ∀ k : Fin M, k.val < start →
      δ q (residuePhysicalLetters c k.val) = 0 := by
    intro q hq k hk
    exact (hδ q hq).2.2.1 _ (by omega)
  refine ⟨δ, ?_⟩
  unfold SpectatorTests
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- first variation is the unit vector at j
    have hx := hpivq 0 (dvd_zero p)
    have hxo := hoffq 0 (dvd_zero p)
    have hy : ∀ i' : Fin (d + 1), i'.val % p = ω.width →
        (Shields.toeplitzLower μ (d + 1) *ᵥ (Pi.single j (1 : OtherField c.top) :
          Fin (d + 1) → OtherField c.top)) i' = 0 := by
      intro i' hi'
      rw [Matrix.mulVec_single_one]
      change (if j.val ≤ i'.val then μ (i'.val - j.val) else 0) = 0
      split_ifs with hle
      · apply hμg
        intro hdvd
        obtain ⟨k, hk⟩ := hdvd
        apply hjw
        have h1 : i'.val = j.val + p * k := by omega
        have : i'.val % p = j.val % p := by rw [h1]; simp [Nat.add_mul_mod_self_left]
        omega
      · rfl
    refine native_pivot_tangent_unique (p := p) (w := ω.width) μ hμ _ _ ?_ hy ?_
    · intro i hi
      exact hx i hi
    · intro i hi
      change δ 0 (residuePhysicalLetters c (start + i.val)) = _
      rw [hxo i hi]
      by_cases h : i = j
      · subst h; simp
      · have : i.val ≠ j.val + 0 := fun e => h (Fin.ext (by omega))
        rw [ite_eq_right this, Pi.single_apply, ite_eq_right h]
  · intro q _ hq' j' hj'; exact hzero q hq' j' hj'
  · intro j' hj'; exact hzero 0 (dvd_zero p) j' hj'
  · intro q _ hq' i hi; exact hpivq q hq' i hi
  · intro q _ hq' i hi; exact hoffq q hq' i hi
  · exact hact (δ 0) (hfix 0 (dvd_zero p))
  · intro q _ hq'; exact hact (δ q) (hfix q hq')

end SkewRestorationBash
