/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ComposeWindowWords

/-!
# The heights of the end window against the head window

The head window `[p, p + w]` of a composite `F = ω.compose D` reads the words of the inner `E` at
`r`, and the end window `[M p, M p + w]` those of `E` at `p + r`, away from the variable residues.
The heights therefore differ by the junction offset `h(M p) - h(p)` plus the change of the period
difference `T(a) = h_E(p + a) - h_E(a)` of the inner, and `T(a) = dHi a - dLo a`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner

/-- **The junction height with a cut before it.**  If the height just before `p` is one, then
`h(p) = 1 + Y(p) - X(p)`. -/
theorem hwd_after_cut (D : Diagram) {p : ℕ} (hp : 0 < p) (hcut : hwd D ((p : ℤ) - 1) = 1) :
    hwd D (p : ℤ) = 1 + (Yw D (p : ℤ) - Xw D (p : ℤ)) := by
  have := hwd_succ D (k := (p : ℤ) - 1) (by omega)
  rw [show (p : ℤ) - 1 + 1 = p by ring] at this
  rw [this, hcut]

/-- **The period difference of the inner heights** is the difference of the two diagonal offsets. -/
theorem hwd_E_period_diff {ω : MarkedInner} (hω : ω.IsLegalNonempty) {a : ℕ}
    (ha : (a : ℤ) < ω.widthZ) :
    hwd ω.E (ω.period + a) - hwd ω.E a = ω.dHi a - ω.dLo a := by
  have hE := hω.isConnectedSkew_E
  have hsp := hω.span_eq
  have hp := hω.1.period_pos
  have h1 := hwd_eq_height hE (k := (a : ℤ)) (by positivity) (by omega)
  have h2 := hwd_eq_height hE (k := ω.period + a) (by omega) (by omega)
  rw [h1, h2]
  unfold height MarkedInner.dHi MarkedInner.dLo MarkedInner.lo MarkedInner.hi
  have e : minContent ω.E + (a + ω.period) = minContent ω.E + (ω.period + a) := by ring
  rw [e]
  ring

/-- **The heights of the end window against the head window.**  With no variable residue in
`[1, y]`, `y < w`, the difference `h(M p + y) - h(p + y)` is the junction difference
`h(M p) - h(p)` plus the change of `dHi - dLo` from `0` to `y`. -/
theorem compose_end_head_height_offset {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D) :
    ∀ y : ℕ, (y : ℤ) < ω.widthZ →
    (∀ r : ℕ, 1 ≤ r → r ≤ y →
      (r : ℤ) ∉ holesB ω.case s t ∧ (r : ℤ) ∉ holesA ω.case s t) →
    hwd (ω.compose D) ((span D * ω.period.toNat + y : ℕ) : ℤ) -
        hwd (ω.compose D) ((ω.period.toNat + y : ℕ) : ℤ) =
      (hwd (ω.compose D) ((span D * ω.period.toNat : ℕ) : ℤ) -
          hwd (ω.compose D) (ω.period.toNat : ℤ)) +
        ((ω.dHi y - ω.dLo y) - (ω.dHi 0 - ω.dLo 0)) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwp : ω.widthZ < ω.period := hω.width_lt_period
  have hMD0 : 0 < span D := by omega
  intro y
  induction y with
  | zero =>
    intro _ _
    simp
  | succ y ih =>
    intro hy hnh
    have ih' := ih (by omega) (fun r h1 h2 => hnh r h1 (by omega))
    have hn1 := hnh (y + 1) (by omega) le_rfl
    have hw1 : y + 1 ≤ ω.width := by
      have : ((y + 1 : ℕ) : ℤ) < ω.widthZ := by exact_mod_cast hy
      unfold MarkedInner.widthZ at this
      omega
    have hp1 : y + 1 < ω.period.toNat := by
      have : ((y + 1 : ℕ) : ℤ) < ω.period := by omega
      omega
    have hwe := compose_words_end (D := D) hω hp2 hph hD (r := y + 1) (by omega) hw1
    have hwb := compose_words_block (D := D) hω hp2 hph hD (k := 1) (r := y + 1)
      (by omega) (by omega) hp1
    have eM : ((span D * ω.period.toNat + (y + 1) : ℕ) : ℤ) =
        ((span D * ω.period.toNat + y : ℕ) : ℤ) + 1 := by push_cast; ring
    have eH : ((ω.period.toNat + (y + 1) : ℕ) : ℤ) = ((ω.period.toNat + y : ℕ) : ℤ) + 1 := by
      push_cast; ring
    rw [eM, eH, hwd_succ _ (by positivity), hwd_succ _ (by positivity)]
    have e1 : ((span D * ω.period.toNat + y : ℕ) : ℤ) + 1 =
        ((span D * ω.period.toNat + (y + 1) : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((ω.period.toNat + y : ℕ) : ℤ) + 1 = ((1 * ω.period.toNat + (y + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [e1, e2, (hwe.1 hn1.1), (hwe.2 hn1.2), (hwb.1 hn1.1), (hwb.2 hn1.2)]
    -- the increments of the inner
    have hEs1 := hwd_succ ω.E (k := (ω.period : ℤ) + y) (by omega)
    have hEs2 := hwd_succ ω.E (k := (y : ℤ)) (by omega)
    have hd1 := hwd_E_period_diff hω (a := y) (by omega)
    have hd2 := hwd_E_period_diff hω (a := y + 1) (by omega)
    have f1 : (ω.period : ℤ) + y + 1 = ω.period + ((y + 1 : ℕ) : ℤ) := by push_cast; ring
    have f2 : (y : ℤ) + 1 = ((y + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [f1] at hEs1
    rw [f2] at hEs2
    push_cast at ih' hd1 hd2 hEs1 hEs2 ⊢
    linarith

/-- **The junction heights agree when the residue zero is not variable.**  With grid cuts before
`p` and before `M p`, `h(M p) = h(p)`. -/
theorem compose_junction_height_eq {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hcp : hwd (ω.compose D) ((ω.period.toNat : ℤ) - 1) = 1)
    (hcM : hwd (ω.compose D) (((span D * ω.period.toNat : ℕ) : ℤ) - 1) = 1)
    (h0 : (0 : ℤ) ∉ holesB ω.case s t ∧ (0 : ℤ) ∉ holesA ω.case s t) :
    hwd (ω.compose D) ((span D * ω.period.toNat : ℕ) : ℤ) =
      hwd (ω.compose D) (ω.period.toNat : ℤ) := by
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp0
  have j1 := compose_words_junction (D := D) hω hp2 hph hD (k := 1) le_rfl (by omega)
  have jM := compose_words_junction (D := D) hω hp2 hph hD (k := span D) (by omega) le_rfl
  rw [one_mul] at j1
  rw [hwd_after_cut _ hp0 hcp, hwd_after_cut _ hMp (by exact_mod_cast hcM),
    jM.1 h0.1, jM.2 h0.2, j1.1 h0.1, j1.2 h0.2]

/-- **The offset of the end window against the head window with a nonvariable junction.** -/
theorem compose_end_head_height_offset_zero {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hcp : hwd (ω.compose D) ((ω.period.toNat : ℤ) - 1) = 1)
    (hcM : hwd (ω.compose D) (((span D * ω.period.toNat : ℕ) : ℤ) - 1) = 1)
    (h0 : (0 : ℤ) ∉ holesB ω.case s t ∧ (0 : ℤ) ∉ holesA ω.case s t) {y : ℕ}
    (hy : (y : ℤ) < ω.widthZ)
    (hnh : ∀ r : ℕ, 1 ≤ r → r ≤ y →
      (r : ℤ) ∉ holesB ω.case s t ∧ (r : ℤ) ∉ holesA ω.case s t) :
    hwd (ω.compose D) ((span D * ω.period.toNat + y : ℕ) : ℤ) -
        hwd (ω.compose D) ((ω.period.toNat + y : ℕ) : ℤ) =
      (ω.dHi y - ω.dLo y) - (ω.dHi 0 - ω.dLo 0) := by
  have := compose_end_head_height_offset hω hp2 hph hD hMD y hy hnh
  rw [compose_junction_height_eq hω hp2 hph hD hMD hcp hcM h0] at this
  linarith

end SkewRestorationBash
