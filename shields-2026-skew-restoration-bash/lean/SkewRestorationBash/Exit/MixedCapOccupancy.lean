/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedOccupancySigns
import SkewRestorationBash.Exit.OneTailCapOccupancy

/-!
# The end occupancies orient the occupancy sequences of the mixed mate

The terminal prime is carried at the cap corner by exactly one of the two readings of the mate
(the hypothesis `hsum`, the cap-level owner data of `subsec:two-mixed-tails-e51`), and at the
terminal grid site by neither, since the true row \(w\) is absent there.  With
`mixed_occupancy_monotone`, the reading that carries the prime at the cap is the one whose
occupancy is nonincreasing along the grid and the other is nondecreasing.  From the paper:
"The true \(c\)-th minus occupancy goes from one at cap \(0\) to zero at cap \(M\); hence
\(u_1=0\) and all actual minus sequences are nonincreasing."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The oriented occupancy sequences of the mixed mate.** -/
theorem mixed_occupancy_oriented {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (d : ℕ) (hd0 : 0 < d) (hdw : d < χ.ω.width)
    (hstat : ∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1), a.val + d < b.val →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
        padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
          χ.ω.width a b)
    (hXint : ∀ j, 0 < j → j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (j * χ.ω.period.toNat)
          χ.ω.width =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width)
    (hYint : ∀ j, 0 < j → j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (j * χ.ω.period.toNat)
          χ.ω.width =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width) :
    ∀ (r y : Fin (χ.ω.width + 1) → CohField),
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) →
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → r b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → y b = 0) →
      ∀ (U : Diagram) (hU : IsConnectedSkew U),
        MixedOwnerSpec (χ := χ) hNH hH hHTop d U hU (r ⟨d, by omega⟩) (y ⟨d, by omega⟩) →
        (∀ (hcN : χ.ω.width - d < N + 1) (hwN : χ.ω.width < N + 1),
          placedBit (oneTailOriginalRead H hH hNH false) ⟨χ.ω.width - d, hcN⟩ ⟨χ.ω.width, hwN⟩
              (CornerGluing.cellSchur U hU.1) +
            placedBit (oneTailOriginalRead H hH hNH true) ⟨χ.ω.width - d, hcN⟩ ⟨χ.ω.width, hwN⟩
              (CornerGluing.cellSchur U hU.1) = 1) →
        ∃ σ : Bool,
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
              (cellSchur U) 0 χ.ω.width = 1 ∧
          occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d
              (cellSchur U) 0 χ.ω.width = 0 ∧
          (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
                (cellSchur U) (j + 1) i.val ≤
              occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
                (cellSchur U) j i.val) ∧
          (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
            occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d
                (cellSchur U) j i.val ≤
              occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d
                (cellSchur U) (j + 1) i.val) ∧
          (∀ j ≤ span χ.D,
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
              (cellSchur U) j d = 0) := by
  classical
  intro r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec hsum
  have hmon := mixed_occupancy_monotone hχ hW hI hF hNF hFTop hH hs hNH hHTop d hd0 hdw hstat hXint
    hYint r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hmp : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hcN : χ.ω.width - d < N + 1 := by omega
  have hwN : χ.ω.width < N + 1 := by omega
  have hsum := hsum hcN hwN
  -- the end occupancies
  have hcap : ∀ R : NoTailRead N, occBit R χ.ω.period.toNat d
      (cellSchur U) 0 χ.ω.width = placedBit R ⟨(χ.ω.width - d), hcN⟩ ⟨χ.ω.width, hwN⟩
        (CornerGluing.cellSchur U hU.1) := by
    intro R
    unfold occBit seatBit
    have hd : d ≤ χ.ω.width := hdw.le
    have hne : ¬ (χ.ω.width = d) := by omega
    simp only [hd, ↓reduceIte, hne]
    have hh : (χ.ω.width - d) < N + 1 ∧ χ.ω.width < N + 1 := ⟨hcN, hwN⟩
    simp only [hh, and_self, ↓reduceDIte]
    have : (cellSchur U) = CornerGluing.cellSchur U hU.1 := (cellSchur_eq_corner hU)
    rw [this]
  have hterm : ∀ R : NoTailRead N, occBit R χ.ω.period.toNat d
      (cellSchur U) (span χ.D) χ.ω.width = 0 := by
    intro R
    unfold occBit seatBit
    have hd : d ≤ χ.ω.width := hdw.le
    have hj : span χ.D ≠ 0 := by omega
    have hn : ¬ (span χ.D * χ.ω.period.toNat + (χ.ω.width - d) < N + 1 ∧
        span χ.D * χ.ω.period.toNat + χ.ω.width < N + 1) := by omega
    simp only [hd, ↓reduceIte, hj, hn, dif_neg, not_false_eq_true]
  have hcapF := hcap (oneTailOriginalRead H hH hNH false)
  have hcapT := hcap (oneTailOriginalRead H hH hNH true)
  have hsumO : occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
        (cellSchur U) 0 χ.ω.width +
      occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat d
        (cellSchur U) 0 χ.ω.width = 1 := by
    rw [hcapF, hcapT]; exact hsum
  have hbinF := occBit_bin (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
    d (cellSchur U) 0 χ.ω.width
  have hbinT := occBit_bin (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
    d (cellSchur U) 0 χ.ω.width
  have hdcorner : ∀ R : NoTailRead N, occBit R χ.ω.period.toNat d
      (cellSchur U) 0 d = 0 := by
    intro R
    unfold occBit
    simp
  rcases hmon with ⟨hu, hf, ht⟩ | ⟨hu, hf, ht⟩
  · -- forward nonincreasing, true nondecreasing: the forward reading carries the prime
    have hT0 : occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat d
        (cellSchur U) 0 χ.ω.width = 0 := by
      have h1 : ∀ j ≤ span χ.D, occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
          d (cellSchur U) 0 χ.ω.width ≤
          occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat d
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
        d (cellSchur U) k d ≤ 0 := by
      intro k hk
      induction k with
      | zero => rw [hdcorner]
      | succ k ih =>
        have := hf k (by omega) ⟨d, by omega⟩
        exact this.trans (ih (by omega))
    have h2 := h1 j hj
    have h3 := occBit_bin (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
      d (cellSchur U) j d
    omega
  · -- forward nondecreasing, true nonincreasing: the true reading carries the prime
    have hF0 : occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
        (cellSchur U) 0 χ.ω.width = 0 := by
      have h1 : ∀ j ≤ span χ.D, occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
          d (cellSchur U) 0 χ.ω.width ≤
          occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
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
        d (cellSchur U) k d ≤ 0 := by
      intro k hk
      induction k with
      | zero => rw [hdcorner]
      | succ k ih =>
        have := ht k (by omega) ⟨d, by omega⟩
        exact this.trans (ih (by omega))
    have h2 := h1 j hj
    have h3 := occBit_bin (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
      d (cellSchur U) j d
    omega

end SkewRestorationBash
