/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.HeadEndStartsProof

/-!
# The cap window and the first head window of an all-east source carry the same starts

For `F = ω.compose D` with phases `(s, 0)` and attachment (a), the closed words of the cap window
`[1, w]` and of the head window `[p + 1, p + w]` agree: off the variable residue `s` they are the
words of the inner at the same residue (`compose_head_words_eq_cap`), and at `s` they are the outer
words `X_D(0) = 0` and `X_D(1)`, which agree when the first interior step of `D` is east.  Both
windows end at a grid cut, so the starts of the two windows correspond by the shift `p`
(`start_window_shift_iff`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The words of the cap and head windows of an all-east source agree.** -/
theorem all_east_cap_head_words {ω : MarkedInner} {D : Diagram} {s : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s 0)
    (hcase : ω.case = .a) (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hX1 : Xw D 1 = 0) {r : ℕ} (hr1 : 1 ≤ r) (hrw : r ≤ ω.width) :
    Xw (ω.compose D) ((1 * ω.period.toNat + r : ℕ) : ℤ) = Xw (ω.compose D) (r : ℤ) ∧
      Yw (ω.compose D) ((1 * ω.period.toNat + r : ℕ) : ℤ) = Yw (ω.compose D) (r : ℤ) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hrp : r < ω.period.toNat := by
    have : (r : ℤ) < ω.period := by
      have : (r : ℤ) ≤ ω.widthZ := by unfold MarkedInner.widthZ; exact_mod_cast hrw
      omega
    omega
  have hh := compose_head_words_eq_cap (k := 1) hω hp2 hph hD (by omega) hr1 hrp
  have hphs : ω.HasPhases s 0 := Or.inr ⟨hω.2, hph⟩
  have hports := hω.1.compose_ports hphs hD
  have p0 := hports 0 le_rfl (by positivity)
  have p1 := hports 1 (by norm_num) (by exact_mod_cast (by omega : 1 ≤ span D))
  rw [hcase] at p0 p1
  simp only [portDecode, Prod.mk.injEq] at p0 p1
  have hs0 : Xw D 0 = 0 := Xw_zero D
  constructor
  · by_cases hB : (r : ℤ) ∈ holesB ω.case s 0
    · rw [hcase] at hB
      simp only [holesB, Finset.mem_singleton] at hB
      have e1 : ((1 * ω.period.toNat + r : ℕ) : ℤ) = (1 : ℤ) * ω.period + s := by
        push_cast; rw [hpZ, hB]
      rw [e1, show (r : ℤ) = (0 : ℤ) * ω.period + s by rw [hB]; ring, p1.1, p0.1, hX1, hs0]
    · exact hh.1 hB
  · have hA : (r : ℤ) ∉ holesA ω.case s 0 := by
      rw [hcase]
      simp only [holesA, Finset.mem_singleton]
      omega
    exact hh.2 hA

/-- **The starts of the cap window and of the head window of an all-east source agree.** -/
theorem all_east_cap_head_starts {N : ℕ} {ω : MarkedInner} {D : Diagram} {s : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s 0)
    (hcase : ω.case = .a) (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hX1 : Xw D 1 = 0) (hF : IsConnectedSkew (ω.compose D)) {B : CornerGluing.Diagram}
    {hB : CornerGluing.IsConnectedSkew B} (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cW : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (cH : HasPhysicalSquareCutBefore (ω.compose D) (ω.period.toNat + ω.width + 1))
    {a : ℤ} (ha1 : 1 ≤ a) (haw : a ≤ ω.width) :
    a ∈ selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) ↔
      a + ω.period.toNat ∈ selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hwpos := hω.width_pos
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp2 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hwle : ω.width + 1 ≤ ω.period.toNat := by
    have : (ω.width : ℤ) + 1 ≤ ω.period := by unfold MarkedInner.widthZ at hwlt; omega
    omega
  let R := oneTailOriginalRead (ω.compose D) hF hNF false
  have hF' : IsConnectedSkew R.diagram := hF
  have key := start_window_shift_iff R hF' (hD := hB) (a₀ := 1) (b₀ := ω.period.toNat + 1)
    (d := ω.width) (by omega) (by omega)
    (fun x hx => by
      have := all_east_cap_head_words hω hp2 hph hcase hD hMD hX1 (r := 1 + x) (by omega)
        (by omega)
      have e : ω.period.toNat + 1 + x = 1 * ω.period.toNat + (1 + x) := by ring
      rw [e]
      exact ⟨this.1.symm, this.2.symm⟩)
    (by rw [show 1 + ω.width = ω.width + 1 by ring]; exact cW)
    (by rw [show ω.period.toNat + 1 + ω.width = ω.period.toNat + ω.width + 1 by ring]; exact cH)
    (by omega) (by omega) (by omega) (a := a) (by exact_mod_cast ha1) (by push_cast; omega)
  have e : a + ((ω.period.toNat + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = a + ω.period.toNat := by
    push_cast; ring
  rw [e] at key
  exact key

end SkewRestorationBash
