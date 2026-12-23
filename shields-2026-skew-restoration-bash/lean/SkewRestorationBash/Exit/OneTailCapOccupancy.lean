/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailCapBits

/-!
# The end occupancies orient the occupancy sequences of the mate

The terminal prime is carried at the cap by exactly one of the two readings of the mate, and at the
terminal grid site by neither, since the true row `w` is absent there.  With the monotonicity of
`mate_occupancy_monotone`, the reading that carries the prime at the cap is the one whose
occupancy is nonincreasing along the grid, the first-row corner indicator of that reading
vanishes at every grid site, and the other reading is nondecreasing.

From `subsec:private-suffix-e30`: "At terminal grid \(M\), the actual \(c\)-th occupancy is zero in
either direction because true row \(w\) is absent in both terminal proper physical boards.  At
the minus cap \(0\) this \(c\)-th occupancy is one by the orientation already established."  And:
"The true \(c\)-th minus occupancy goes from one at cap \(0\) to zero at cap \(M\); hence
\(u_1=0\) and all actual minus sequences are nonincreasing.  In particular \(u_j=0\) at every
internal grid, since the \(0\)-th occupancy starts zero."  The orientation is not a choice here: it
is the reading that carries the prime at the cap.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The oriented occupancy sequences of the mate.**  Write `d = w - c` and `π` for the terminal
prime of the source.  One of the two readings of the mate is the minus reading: it carries `π` at
the cap corner `(c, w)`, its occupancy is nonincreasing along the grid at every position, and its
first-row corner indicator vanishes at every grid site; the other reading carries `π` at no cap
corner, and its occupancy is nondecreasing. -/
theorem mate_occupancy_oriented {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      ∃ σ : Bool,
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) 0 χ.ω.width = 1 ∧
        occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) 0 χ.ω.width = 0 ∧
        (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) (j + 1) i.val ≤
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) j i.val) ∧
        (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
          occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) j i.val ≤
            occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) (j + 1) i.val) ∧
        (∀ j ≤ span χ.D,
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) j (χ.ω.width - c.val) = 0) := by
  classical
  obtain ⟨c, U, hU, hspec, hmon⟩ :=
    mate_occupancy_monotone hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, U, hU, hspec, ?_⟩
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hspec' := hspec
  obtain ⟨-, -, hc0, hcw, -⟩ := hspec'
  have hmp : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hcN : c.val < N + 1 := by omega
  have hwN : χ.ω.width < N + 1 := by omega
  have hsum := mate_cap_bit_sum hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec hcN hwN
  -- the end occupancies
  have hcap : ∀ R : NoTailRead N, occBit R χ.ω.period.toNat (χ.ω.width - c.val)
      (cellSchur U) 0 χ.ω.width = placedBit R ⟨c.val, hcN⟩ ⟨χ.ω.width, hwN⟩
        (CornerGluing.cellSchur U hU.1) := by
    intro R
    unfold occBit seatBit
    have hd : χ.ω.width - c.val ≤ χ.ω.width := Nat.sub_le _ _
    have hne : ¬ (χ.ω.width = χ.ω.width - c.val) := by omega
    have hx : χ.ω.width - (χ.ω.width - c.val) = c.val := by omega
    simp only [hd, ↓reduceIte, hne]
    rw [hx]
    have hh : c.val < N + 1 ∧ χ.ω.width < N + 1 := ⟨hcN, hwN⟩
    simp only [hh, and_self, ↓reduceDIte]
    have : (cellSchur U) = CornerGluing.cellSchur U hU.1 := (cellSchur_eq_corner hU)
    rw [this]
  have hterm : ∀ R : NoTailRead N, occBit R χ.ω.period.toNat (χ.ω.width - c.val)
      (cellSchur U) (span χ.D) χ.ω.width = 0 := by
    intro R
    unfold occBit seatBit
    have hd : χ.ω.width - c.val ≤ χ.ω.width := Nat.sub_le _ _
    have hj : span χ.D ≠ 0 := by omega
    have hn : ¬ (span χ.D * χ.ω.period.toNat + (χ.ω.width - (χ.ω.width - c.val)) < N + 1 ∧
        span χ.D * χ.ω.period.toNat + χ.ω.width < N + 1) := by omega
    simp only [hd, ↓reduceIte, hj, hn, dif_neg, not_false_eq_true]
  have hcapF := hcap (oneTailOriginalRead H hH hNH false)
  have hcapT := hcap (oneTailOriginalRead H hH hNH true)
  have hsumO : occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) 0 χ.ω.width +
      occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) 0 χ.ω.width = 1 := by
    rw [hcapF, hcapT]; exact hsum
  have hbinF := occBit_bin (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
    (χ.ω.width - c.val) (cellSchur U) 0 χ.ω.width
  have hbinT := occBit_bin (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
    (χ.ω.width - c.val) (cellSchur U) 0 χ.ω.width
  have hdcorner : ∀ R : NoTailRead N, occBit R χ.ω.period.toNat (χ.ω.width - c.val)
      (cellSchur U) 0 (χ.ω.width - c.val) = 0 := by
    intro R
    unfold occBit
    simp
  rcases hmon with ⟨hu, hf, ht⟩ | ⟨hu, hf, ht⟩
  · -- forward nonincreasing, true nondecreasing: the forward reading carries the prime
    have hT0 : occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) 0 χ.ω.width = 0 := by
      have h1 : ∀ j ≤ span χ.D, occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
          (χ.ω.width - c.val) (cellSchur U) 0 χ.ω.width ≤
          occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) j χ.ω.width := by
        intro j hj
        induction j with
        | zero => exact le_rfl
        | succ k ih =>
          exact (ih (by omega)).trans
            (ht k (by omega) ⟨χ.ω.width, Nat.lt_succ_self _⟩)
      have := h1 (span χ.D) le_rfl
      rw [hterm] at this
      omega
    refine ⟨false, by omega, by simpa using hT0, hf, by simpa using ht, ?_⟩
    intro j hj
    have h1 : ∀ k ≤ span χ.D, occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        (χ.ω.width - c.val) (cellSchur U) k (χ.ω.width - c.val) ≤ 0 := by
      intro k hk
      induction k with
      | zero => rw [hdcorner]
      | succ k ih =>
        have := hf k (by omega) ⟨χ.ω.width - c.val, by omega⟩
        exact this.trans (ih (by omega))
    have h2 := h1 j hj
    have h3 := occBit_bin (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      (χ.ω.width - c.val) (cellSchur U) j (χ.ω.width - c.val)
    omega
  · -- forward nondecreasing, true nonincreasing: the true reading carries the prime
    have hF0 : occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) 0 χ.ω.width = 0 := by
      have h1 : ∀ j ≤ span χ.D, occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
          (χ.ω.width - c.val) (cellSchur U) 0 χ.ω.width ≤
          occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) j χ.ω.width := by
        intro j hj
        induction j with
        | zero => exact le_rfl
        | succ k ih =>
          exact (ih (by omega)).trans
            (hf k (by omega) ⟨χ.ω.width, Nat.lt_succ_self _⟩)
      have := h1 (span χ.D) le_rfl
      rw [hterm] at this
      omega
    refine ⟨true, by omega, by simpa using hF0, ht, by simpa using hf, ?_⟩
    intro j hj
    have h1 : ∀ k ≤ span χ.D, occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
        (χ.ω.width - c.val) (cellSchur U) k (χ.ω.width - c.val) ≤ 0 := by
      intro k hk
      induction k with
      | zero => rw [hdcorner]
      | succ k ih =>
        have := ht k (by omega) ⟨χ.ω.width - c.val, by omega⟩
        exact this.trans (ih (by omega))
    have h2 := h1 j hj
    have h3 := occBit_bin (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      (χ.ω.width - c.val) (cellSchur U) j (χ.ω.width - c.val)
    omega

end SkewRestorationBash
