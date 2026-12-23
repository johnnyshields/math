/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateHeadsLive

/-!
# The live interior board of the half-turn of the mixed (c) source

Turned counterpart of `mixed_c_interior_flags_live`: at an interior pin whose coarse bit (read at the
turned site) is live, the half-turned source board has the reflected flags of the mark, rows
\(\mathrm{rev}\,\beta^Y(W)\) and columns \(\mathrm{rev}\,\beta^X(W)\).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The interior live board of the half-turn of the mixed (c) source: reflected lists. -/
theorem mixed_c_interior_flags_turned_live {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true)
    (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
    (hB : ∀ x : Fin (χ.ω.width + 1),
      (x ∈ B.rows ↔ Xw (rotate (χ.ω.compose χ.D))
        ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ B.cols ↔ Yw (rotate (χ.ω.compose χ.D))
        ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) :
    (B.rows.image fun i => (i.val : ℤ)) =
        mixedReflectFlags (χ.ω.width : ℤ) (betaY χ.ω.W) ∧
      (B.cols.image fun i => (i.val : ℤ)) =
        mixedReflectFlags (χ.ω.width : ℤ) (betaX χ.ω.W) := by
  classical
  revert B
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro B hB
  have hD := hχ.1.1
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hpZ : (p : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hspan : (span F₀ : ℤ) = (span χ.D : ℤ) * χ.ω.period + χ.ω.widthZ :=
    MarkedInner.span_compose_Z hω.1 hD
  have hsF : (span F₀ : ℤ) = ((M * p + w : ℕ) : ℤ) := by
    rw [hspan]; push_cast; rw [hpZ]; rfl
  have hwz : (w : ℤ) = (span χ.ω.W : ℤ) := rfl
  have hph1 := hph.1
  have hph2 : s ≤ (w : ℤ) := hph.2.1
  have hph3 := hph.2.2.1
  have hph4 : t < (w : ℤ) := hph.2.2.2.1
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hXm := fun x => mem_betaX_iff_Xw hWc x
  have hYm := fun y => mem_betaY_iff_Yw hWc y
  have hj' : 0 < M - j := by omega
  have hjM' : M - j < M := by omega
  have hXD : Xw χ.D ((M - j : ℕ) : ℤ) = 1 := by
    unfold ordinarySourceLiveBit at hbit
    have h := Xw_bit hD (by positivity : (0 : ℤ) ≤ ((M - j : ℕ) : ℤ)) (by exact_mod_cast hjM'.le)
    rcases h with h | h
    · simp [h] at hbit
    · exact h
  have hYD : Yw χ.D ((M - j : ℕ) : ℤ) = 1 := by rw [ribbon_Yw_eq_Xw hD hI hj' hjM']; exact hXD
  have hpin : ∀ k : ℕ, k ≤ w →
      Xw F₀ (((M - j) * p + k : ℕ) : ℤ) =
        (if (k : ℤ) = s then 1 else if (k : ℤ) = t then 0 else Xw χ.ω.W k) ∧
      Yw F₀ (((M - j) * p + k : ℕ) : ℤ) = Yw χ.ω.W k := by
    intro k hk
    have h := mixed_c_source_pin_words hχ hW hc hph (j := M - j) hjM'.le (k := k) hk
    rw [h.1, hXD, hYD, h.2]
    exact ⟨by simp, rfl⟩
  have hst : s ≠ t := fun e => by rw [e] at hXs; omega
  have htX : t ∉ betaX χ.ω.W := fun h => by have := ((hXm t).mp h).2.2; omega
  have hsX : s ∈ betaX χ.ω.W := (hXm s).mpr ⟨hph1, by omega, hXs⟩
  have finOf : ∀ x : ℤ, 0 ≤ x → x ≤ w → ∃ i : Fin (w + 1), (i.val : ℤ) = x := fun x h1 h2 =>
    ⟨⟨x.toNat, by omega⟩, by simp; omega⟩
  have hcast : ∀ (S : Finset (Fin (w + 1))) (x : ℤ),
      x ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔ ∃ i ∈ S, (i.val : ℤ) = x := by
    intro S x; simp only [Finset.mem_image]
  -- the position of the turned window in the forward whole
  have hpos : ∀ i : Fin (w + 1), (span F₀ : ℤ) - ((j * p + i.val : ℕ) : ℤ) =
      (((M - j) * p + (w - i.val) : ℕ) : ℤ) := by
    intro i
    have hi := i.isLt
    rw [hsF, Nat.sub_mul]
    have h1 : j * p ≤ M * p := Nat.mul_le_mul_right p hjM.le
    push_cast [Nat.cast_sub h1, Nat.cast_sub (by omega : i.val ≤ w)]
    ring
  have hle : ∀ i : Fin (w + 1), ((j * p + i.val : ℕ) : ℤ) ≤ (span F₀ : ℤ) := by
    intro i
    have hi := i.isLt
    rw [hsF]
    have h1 : j * p + p ≤ M * p := by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at this; exact this
    have hwp : w < p := by
      have := hω.width_lt_period
      have h2 := hω.1.period_toNat_cast
      have : (w : ℤ) < (p : ℤ) := by rw [hpZ]; exact this
      exact_mod_cast this
    exact_mod_cast (by omega : j * p + i.val ≤ M * p + w)
  refine ⟨?_, ?_⟩
  · ext x
    rw [hcast, mem_mixedReflectFlags, hYm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := (hB i).1.mp hi
      have hi' := i.isLt
      rw [Xw_rotate_eq_one_iff hF (by positivity) (hle i), hpos i, (hpin _ (by omega)).2] at h2
      have e : (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := by
        push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [e] at h2
      have hlt : (w : ℤ) - i.val < (span χ.ω.W : ℤ) := by
        by_contra hge
        have h0 : (w : ℤ) - i.val = (span χ.ω.W : ℤ) := by omega
        rw [h0, Yw_span (span_pos hWc)] at h2
        omega
      exact ⟨by omega, hlt, h2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hix⟩ := finOf x (by omega) (by omega)
      have hi' := i.isLt
      refine ⟨i, (hB i).1.mpr ?_, hix⟩
      rw [Xw_rotate_eq_one_iff hF (by positivity) (hle i), hpos i, (hpin _ (by omega)).2]
      have e : (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := by
        push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [e, hix]; exact h3
  · ext x
    rw [hcast, mem_mixedReflectFlags]
    have e : ∀ i : Fin (w + 1), (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := fun i => by
      have := i.isLt
      push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := (hB i).2.mp hi
      have hi' := i.isLt
      rw [Yw_rotate_eq_one_iff hF (by positivity) (hle i), hpos i, (hpin _ (by omega)).1, e i] at h2
      split_ifs at h2 with e1 e2
      · rw [e1]; exact hsX
      · omega
      · refine (hXm _).mpr ⟨?_, by omega, h2⟩
        by_contra hlt
        have h0 : (w : ℤ) - i.val = 0 := by omega
        rw [h0, Xw_zero] at h2
        omega
    · intro hm
      obtain ⟨h1, h2, h3⟩ := (hXm _).mp hm
      obtain ⟨i, hix⟩ := finOf x (by omega) (by omega)
      have hi' := i.isLt
      refine ⟨i, (hB i).2.mpr ?_, hix⟩
      rw [Yw_rotate_eq_one_iff hF (by positivity) (hle i), hpos i, (hpin _ (by omega)).1, e i, hix]
      by_cases e1 : (w : ℤ) - x = s
      · rw [ite_eq_left e1]
      · have e2 : (w : ℤ) - x ≠ t := fun e2 => by rw [e2] at hm; exact htX hm
        rw [ite_eq_right e1, ite_eq_right e2]
        exact h3

end SkewRestorationBash
