/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ComposeWindowWords
import SkewRestorationBash.StartsWindowShift
import SkewRestorationBash.BalancedBirthTarget

/-!
# The tails of the cap window and of a head window carry the same native birth starts

For a composite `F = ω.compose D`, the closed words of the cap window and of the head window `[p,
p + w]` agree at every position above the larger phase `h ≥ max (s, t)` (the variable residues lie
at the phases), and both windows end at a square cut.  So a native birth start `a` of the cap
window above `h` is a start exactly when `a + p` is.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

theorem holes_not_mem_of_gt {x : AttachCase} {s t r : ℤ} {h : ℤ} (hs : s ≤ h) (ht : t ≤ h)
    (hr : h < r) : r ∉ holesA x s t ∧ r ∉ holesB x s t := by
  cases x <;> simp [holesA, holesB] <;> omega

/-- **The starts of the cap window and of the first head window agree above the phases.** -/
theorem cap_head_starts_eq {N : ℕ} {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hF : IsConnectedSkew (ω.compose D)) (g : OrdinarySourceGrid (N := N) ω D)
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    {h : ℕ} (hs : s ≤ h) (ht : t ≤ h) {a : ℤ} (hlo : (h : ℤ) < a) (hhi : a ≤ ω.width) :
    a ∈ selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) ↔
      a + ω.period.toNat ∈ selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwp := g.hp
  have hM := g.hM
  let R := oneTailOriginalRead (ω.compose D) hF g.hNF false
  have hRd : R.diagram = ω.compose D := rfl
  have cutW : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1) := by
    simpa using g.cF.2 0 (by omega)
  have cutQ : HasPhysicalSquareCutBefore (ω.compose D) (ω.period.toNat + ω.width + 1) := by
    simpa [Nat.add_assoc] using g.cF.2 1 (by omega)
  have hhw : h < ω.width := by omega
  have hMp : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hM
  have hNN := g.hN
  have key := start_window_shift_iff (hD := hP) R hF (a₀ := h + 1)
    (b₀ := ω.period.toNat + (h + 1)) (d := ω.width - h) (by omega) (by omega)
    (fun x hx => by
      have hr0 : 1 ≤ h + 1 + x := by omega
      have hrp : h + 1 + x < ω.period.toNat := by omega
      have hnh : ((h + 1 + x : ℕ) : ℤ) ∉ holesB ω.case s t ∧
          ((h + 1 + x : ℕ) : ℤ) ∉ holesA ω.case s t := by
        have := holes_not_mem_of_gt (x := ω.case) (s := s) (t := t) (r := ((h + 1 + x : ℕ) : ℤ))
          (h := h) hs ht (by push_cast; omega)
        exact ⟨this.2, this.1⟩
      have hh := compose_head_words_eq_cap (k := 1) hω hp2 hph hD (by omega) hr0 hrp
      have e : ω.period.toNat + (h + 1) + x = 1 * ω.period.toNat + (h + 1 + x) := by ring
      rw [e]
      exact ⟨((hh.1 hnh.1).symm), ((hh.2 hnh.2).symm)⟩)
    (by rw [show h + 1 + (ω.width - h) = ω.width + 1 by omega]; exact cutW)
    (by rw [show ω.period.toNat + (h + 1) + (ω.width - h) = ω.period.toNat + ω.width + 1 by omega]
        exact cutQ)
    (by omega) (by omega) (by omega) (a := a) (by omega) (by omega)
  have e : a + ((ω.period.toNat + (h + 1) : ℕ) : ℤ) - ((h + 1 : ℕ) : ℤ) =
      a + ω.period.toNat := by push_cast; ring
  rw [e] at key
  exact key

end SkewRestorationBash
