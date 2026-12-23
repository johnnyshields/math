/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateHeads

/-!
# The live interior board of the mixed (c) source

At an interior pin whose coarse bit is live, the source board has the flags of the mark itself:
rows \(\beta^X(W)\) and columns \(\beta^Y(W)\).  The non-live pin has the zero board
\((R\setminus\{s\})\cup\{t\}, C\) (`mixed_c_interior_flags`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The interior live board of the mixed (c) source, forward: the flags of the mark. -/
theorem mixed_c_interior_flags_live {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = true)
    (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
    (hB : ∀ x : Fin (χ.ω.width + 1),
      (x ∈ B.rows ↔ Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ B.cols ↔ Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) :
    (B.rows.image fun i => (i.val : ℤ)) = betaX χ.ω.W ∧
      (B.cols.image fun i => (i.val : ℤ)) = betaY χ.ω.W := by
  classical
  revert B
  set w := χ.ω.width with hw'
  intro B hB
  have hD := hχ.1.1
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hwz : (w : ℤ) = (span χ.ω.W : ℤ) := rfl
  have hph1 := hph.1
  have hph2 : s ≤ (w : ℤ) := hph.2.1
  have hph3 := hph.2.2.1
  have hph4 : t < (w : ℤ) := hph.2.2.2.1
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hXm := fun x => mem_betaX_iff_Xw hWc x
  have hYm := fun y => mem_betaY_iff_Yw hWc y
  have hXD : Xw χ.D (j : ℤ) = 1 := by
    unfold ordinarySourceLiveBit at hbit
    have h := Xw_bit hD (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    rcases h with h | h
    · simp [h] at hbit
    · exact h
  have hYD : Yw χ.D (j : ℤ) = 1 := by rw [ribbon_Yw_eq_Xw hD hI hj hjM]; exact hXD
  have hpin : ∀ k : ℕ, k ≤ w →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        (if (k : ℤ) = s then 1 else if (k : ℤ) = t then 0 else Xw χ.ω.W k) ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k := by
    intro k hk
    have h := mixed_c_source_pin_words hχ hW hc hph (j := j) hjM.le (k := k) hk
    rw [h.1, hXD, hYD, h.2]
    exact ⟨by simp, rfl⟩
  have hst : s ≠ t := fun e => by rw [e] at hXs; omega
  have finOf : ∀ x : ℤ, 0 ≤ x → x ≤ w → ∃ i : Fin (w + 1), (i.val : ℤ) = x := fun x h1 h2 =>
    ⟨⟨x.toNat, by omega⟩, by simp; omega⟩
  have hcast : ∀ (S : Finset (Fin (w + 1))) (x : ℤ),
      x ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔ ∃ i ∈ S, (i.val : ℤ) = x := by
    intro S x; simp only [Finset.mem_image]
  have htX : t ∉ betaX χ.ω.W := fun h => by have := ((hXm t).mp h).2.2; omega
  have hrows : B.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) = betaX χ.ω.W := by
    ext x
    rw [hcast]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := ((hB i).1.mp hi)
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).1] at h2
      split_ifs at h2 with e1 e2
      · rw [e1]; exact (hXm s).mpr ⟨by omega, by omega, hXs⟩
      · omega
      · exact (hXm _).mpr (by
          have h1i : 1 ≤ (i.val : ℤ) := by
            by_contra hlt
            have h0 : (i.val : ℤ) = 0 := by omega
            rw [h0, Xw_zero] at h2
            omega
          exact ⟨h1i, by omega, h2⟩)
    · intro hx
      obtain ⟨h1, h2, h3⟩ := (hXm x).mp hx
      obtain ⟨i, hix⟩ := finOf x (by omega) (by omega)
      refine ⟨i, (hB i).1.mpr ?_, hix⟩
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).1]
      by_cases hxs : (i.val : ℤ) = s
      · rw [ite_eq_left hxs]
      · have hit : (i.val : ℤ) ≠ t := fun e => by rw [hix] at e; rw [e] at hx; exact htX hx
        rw [ite_eq_right hxs, ite_eq_right hit, hix]
        exact h3
  have hcols : B.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) = betaY χ.ω.W := by
    ext y
    rw [hcast, hYm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := ((hB i).2.mp hi)
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).2] at h2
      have hlt : (i.val : ℤ) < (span χ.ω.W : ℤ) := by
        by_contra hge
        have h0 : (i.val : ℤ) = (span χ.ω.W : ℤ) := by omega
        rw [h0, Yw_span (span_pos hWc)] at h2
        omega
      exact ⟨by omega, hlt, h2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hix⟩ := finOf y h1 (by omega)
      refine ⟨i, (hB i).2.mpr ?_, hix⟩
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).2, hix]
      exact h3
  exact ⟨hrows, hcols⟩

end SkewRestorationBash
