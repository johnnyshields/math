-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairAssemble.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairTarget

/-!
# `OrdinaryPairRat` from an active pair, with the coface equalities as the remaining input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`, `ph:ordinary-pair`.

`ordinaryPairRat_of_active` assembles every conjunct of `OrdinaryPairRat` except two, which enter as
hypotheses: the G-side target `g - δ ∉ Y_J` with the private bound `g - δ < r`, and the coface
equalities with a rational constant.  All the position conjuncts, the weight relation and the
rotated column are derived from the active entry (`OrdinaryPairIndex`, `OrdinaryPairLine`,
`OrdinaryPairTarget`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData} {s t : ℕ}

theorem rotate_xi_zero_eq {n : ℕ} (P : Profile n) : P.rotate.xi 0 = P.xi 0 := by
  rw [Profile.xi_rotate]
  simp [Profile.zeta_last]

theorem rotate_xi_ne {n : ℕ} (P : Profile n) {y : ℤ}
    (hy : ∀ m, P.zeta m ≠ P.xi 0 - y) (m : Fin (n + 1)) :
    P.rotate.xi m ≠ y := by
  rw [Profile.xi_rotate]
  have := hy m.rev
  omega

/-- The conjuncts of `OrdinaryPairRat`, over an arbitrary profile `Q` standing for the profile of
the half-turn. -/
def OrdinaryPairRatQ (μ : MarkedInner) (s t δ : ℤ) (Q : AnyProfile)
    (jk : Fin (cellProfile μ.E).1) (jk' : Fin Q.1) (i : ℤ) : Prop :=
  properCols Q.2 jk' = properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t) ∧
    0 < i ∧ (∀ x, (cellProfile μ.E).2.xi x ≠ i) ∧ i < (cellProfile μ.E).2.xi 0 ∧
    (∀ x, Q.2.xi x ≠ i + ((μ.width : ℤ) - s - t)) ∧
    i + ((μ.width : ℤ) - s - t) < Q.2.xi 0 ∧
    (∃ σ : ℚ,
      cofaceG Q.2 jk' = (σ : FractionRing Lambda) * cofaceG (cellProfile μ.E).2 jk ∧
      cofaceP Q.2 (i + ((μ.width : ℤ) - s - t)) =
        (σ : FractionRing Lambda) * cofaceP (cellProfile μ.E).2 i) ∧
    (μ.width : ℤ) < i + ((μ.width : ℤ) - s - t) ∧
    (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t) ∧
    (μ.width : ℤ) < i ∧ (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk ∧
    i + properCols (cellProfile μ.E).2 jk = (μ.period + μ.width) + δ - ((μ.width : ℤ) - s - t)

theorem ordinaryPairRat_of_Q {μ : MarkedInner} {s t δ : ℤ} {jk : Fin (cellProfile μ.E).1}
    {jk' : Fin (cellProfile μ.rotate.E).1} {i : ℤ}
    (h : OrdinaryPairRatQ μ s t δ (cellProfile μ.rotate.E) jk jk' i) :
    OrdinaryPairRat μ s t δ jk jk' i := h

theorem ordinaryPairRat_of_active (hW : L.μ.W.Nonempty)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb2 : p.val - L.δ < L.μ.period)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t)
    (hX : p.val - L.δ ∈ betaX L.μ.E)
    (hgY : g.val - L.δ ∉ betaY L.μ.E) (hgr : g.val - L.δ < L.μ.period)
    (hcof : ∀ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1),
      properCols (cellProfile L.μ.E).2 jk = g.val →
      properCols (cellProfile L.μ.rotate.E).2 jk' = g.val + ((L.μ.width : ℤ) - s - t) →
      ∃ σ : ℚ,
        cofaceG (cellProfile L.μ.rotate.E).2 jk' = (σ : FractionRing Lambda) *
          cofaceG (cellProfile L.μ.E).2 jk ∧
        cofaceP (cellProfile L.μ.rotate.E).2 (p.val + ((L.μ.width : ℤ) - s - t)) =
          (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 p.val) :
    ∃ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1),
      OrdinaryPairRat L.μ s t L.δ jk jk' p.val := by
  have hJ : IsConnectedSkew L.μ.E := (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).isConnectedSkew_E
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hN : (span L.μ.E : ℤ) = (cellProfile L.μ.E).2.xi 0 := span_eq_xi_zero hJ
  obtain ⟨hp0, hpX, hpN, hvp, jk, hjk, hvg⟩ := ordinary_active_index L hW p g
  obtain ⟨jk', hjk'⟩ := ordinary_active_rotated_column hW p g hb2 hline hX
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hδ : L.δ ≤ (L.μ.width : ℤ) := by
    unfold LandingData.δ
    have : (0 : ℤ) ≤ L.w := by positivity
    omega
  have hline' : p.val + g.val = s + L.μ.period + L.δ + t := by
    rw [hrz, hpz, hgz] at hline; omega
  have hrot : cellProfile (SkewGluing.rotate L.μ.E) = ⟨(cellProfile L.μ.E).1,
      (cellProfile L.μ.E).2.rotate⟩ := cellProfile_rotate hJ
  have key : ∀ Q : AnyProfile, Q = ⟨(cellProfile L.μ.E).1, (cellProfile L.μ.E).2.rotate⟩ →
      ∀ jk' : Fin Q.1, properCols Q.2 jk' = g.val + ((L.μ.width : ℤ) - s - t) →
      (∃ σ : ℚ, cofaceG Q.2 jk' = (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
        cofaceP Q.2 (p.val + ((L.μ.width : ℤ) - s - t)) =
          (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 p.val) →
      OrdinaryPairRatQ L.μ s t L.δ Q jk jk' p.val := by
    rintro _ rfl jk' hj hσ
    refine ⟨by rw [hj, hjk], hp0, hpX, hpN, ?_, ?_, hσ, ?_, ?_, hvp, by rw [hjk]; exact hvg, ?_⟩
    · apply rotate_xi_ne
      intro m hm
      apply hgY
      refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩
      rw [hm]
      omega
    · rw [rotate_xi_zero_eq]
      omega
    · omega
    · omega
    · omega
  exact ⟨jk, jk', ordinaryPairRat_of_Q (key _ hrot jk' hjk' (hcof jk jk' hjk hjk'))⟩

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing

/-- **A terminal ordinary pair occurs only at `δ > 0`** (`ph:ordinary-pair`): from the weight line
`i + j = r + v + δ - ε`, `ε = v - s - t`, and `v < i, j`. -/
theorem terminal_delta_pos {μ : MarkedInner} {s t δ : ℤ} {jk : Fin (cellProfile μ.E).1} {i : ℤ}
    (hrel : i + properCols (cellProfile μ.E).2 jk =
      (μ.period + μ.width) + δ - ((μ.width : ℤ) - s - t))
    (hvi : (μ.width : ℤ) < i) (hvg : (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk)
    (h : TerminalPair μ s t jk i) : 0 < δ := by
  unfold TerminalPair at h
  omega

end SkewRibbonRecognition
