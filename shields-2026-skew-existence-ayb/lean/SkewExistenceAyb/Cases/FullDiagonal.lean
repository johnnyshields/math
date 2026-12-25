/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Consequences
import SkewExistenceAyb.FullDiagonal.Matrices
import SkewExistenceAyb.FullDiagonal.Stationary

/-!
# The two cases of a full first total

`sec:consequences` at `m = N` (`n = N` and `n < N`), reduced to one statement,
`FullReadingStatement`: the part of `sec:top` after the stable step (`subsec:full-domains`,
`subsec:full-ordered`, `subsec:full-read`), which is not proved.  Everything before it is used
here: the two-loss exit, the regular induction, the full period and the stable step on the
matrices of the pair; and after it the chart from stationary private labels.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewExistenceAyb.Top
  SkewExistenceAyb.FullDiagonal Finset
open PowerSeries (coeff)

/-- Both labels of `A` at every position `k g + a`, `0 < a < g`, are independent of `k`. -/
def StationaryPrivate (A : Diagram) (g : ℕ) : Prop :=
  ∀ (ℓ : Label) (a k : ℕ), 0 < a → a < g → k * g + a ≤ span A →
    word (wordX A) (wordY A) ℓ (k * g + a) = word (wordX A) (wordY A) ℓ a

/-- `subsec:full-domains`, `subsec:full-ordered`, `subsec:full-read`: at a full first total, after
the stable step `g` of `subsec:physical-growth`, one of the two words has stationary private
labels at some step dividing the span at least twice.  The step is existential in the conclusion,
since the listed properties of `g` do not single out the stable one.  `TopLists` carries the data
of `eq:full-lists`: `d` is the least period of the leading profile `G₀`.  Not proved here. -/
def FullReadingStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (n q t D q₀ : ℕ),
      TwoReadingsLose F B → Entry h N n q t D q₀ →
      (∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) →
      ∀ (φ : PowerSeries HField) (p d g : ℕ),
        PowerSeries.constantCoeff φ = 0 → coeff 1 φ = 1 →
        0 < g → d ∣ g → g ∣ p → p ∣ q → (2 * g ≤ q ∨ g = p ∧ q = p) →
        (∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = N - n → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
          i + g ≤ N + (N - n : ℕ) - v →
          yList h φ (N - n) v (i + g) = yList h φ (N - n) v i) →
        (∀ k ≤ g, coeff k φ = coeff k PowerSeries.X) →
        (∀ a b, a ≤ N → b ≤ N → a + b < N + g → substXY φ (ent h.xM) a b = ent h.xM a b) →
        (∀ a b, a ≤ N → b ≤ N → a + b < n + g →
          substXY φ (ent h.turn.xM) a b = ent h.turn.xM a b) →
        (q = p → g < p → ∀ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
          span P = q → span Z = q → (∀ i < q, uA hP i = uA h.left i) →
          (∀ i < q, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i) →
          (PowerSeries.X : PowerSeries HField) ^ g ∣ uS hZ * (uS hP)⁻¹ - 1) →
        ∀ G₀ : ℤ → HField,
        TopLists N p d ((N - n : ℕ) : ℤ) q G₀ (xList h φ) (yList h φ (N - n)) →
        ∃ A, (A = F ∨ A = B) ∧ ∃ g' M : ℕ, 2 ≤ g' ∧ 2 ≤ M ∧ N = M * g' ∧ StationaryPrivate A g'

/-- **The cases `m = N` of `sec:consequences`** from `FullReadingStatement`. -/
theorem full_of_reading (hR : FullReadingStatement) :
    CaseStatement fun N m _ _ _ _ => m = N := by
  intro N FM EB F B pair h m n Q t D q₀ hm lose data
  subst hm
  have hint := exists_interior_of_full lose data
  have hmin : ∀ i < Q, diagList (ent h.xM) m i = 0 := fun i hi => by
    unfold diagList
    split_ifs
    exacts [data.minX i hi, rfl]
  have hdiag : ∀ (X : ℕ → ℕ → HField) (k i : ℕ), i ≤ k → X i (k - i) ≠ 0 →
      diagList X k i ≠ 0 := fun X k i hi hx => by
    rw [diagList, ite_eq_left hi]
    exact hx
  have hQ : Q ≤ m := by have := data.double; omega
  have htn : t ≤ n := by
    by_contra c
    have zero : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) HField), (∀ i, M i 0 = 0) →
        ∀ i, ent M i 0 = 0 := fun M hM i => by
      unfold ent
      split_ifs
      exacts [hM _, rfl]
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    exact zero _ h.turn.xM_zero_col t
  obtain ⟨φ, p, d, g, h0, h1, hg, hdg, hgp, hpq, h2g, hper, hφ, hX, hY, hZ, G₀, T⟩ :=
    h.stable_data (n := n) (q := Q) data.nN data.vX data.vY
      (hdiag _ _ _ hQ data.activeX) hmin
      ⟨t, data.order, hdiag _ _ _ htn data.activeY⟩ hint
  obtain ⟨A, hA, g', M, hg', hM, hN, hstat⟩ := hR m FM EB F B pair h n Q t D q₀ lose data hint
    φ p d g h0 h1 hg hdg hgp hpq h2g hper hφ hX hY hZ G₀ T
  have hAc : IsConnectedSkew A ∧ span A = m := by
    rcases hA with rfl | rfl
    exacts [⟨h.left, h.span_left⟩, ⟨h.right, h.span_right⟩]
  obtain ⟨χ, hχ, hc, -⟩ := exists_chart_of_stationary hAc.1 hg' hM (hAc.2.trans hN) hstat
  refine ⟨χ, hχ, ?_⟩
  rcases hA with rfl | rfl
  exacts [Or.inl hc, Or.inr hc]

/-- `FullBothStatement` from `FullReadingStatement`. -/
theorem fullBoth_of (hR : FullReadingStatement) : FullBothStatement :=
  fun N FM EB F B pair h m n Q t D q₀ hc lose data =>
    full_of_reading hR N FM EB F B pair h m n Q t D q₀ hc.1 lose data

/-- `FullShortStatement` from `FullReadingStatement`. -/
theorem fullShort_of (hR : FullReadingStatement) : FullShortStatement :=
  fun N FM EB F B pair h m n Q t D q₀ hc lose data =>
    full_of_reading hR N FM EB F B pair h m n Q t D q₀ hc.1 lose data

end SkewExistenceAyb.Induction
