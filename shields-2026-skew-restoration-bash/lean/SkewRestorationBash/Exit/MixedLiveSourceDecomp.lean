/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceLiveDiffEq
import SkewRestorationBash.Exit.MixedAllLiveSourceDecomp
import SkewRestorationBash.Exit.MixedSourceTurned
import SkewRestorationBash.Exit.MixedLiveDecomp

/-!
# The band decomposition of the source with live and non-live steps

The source taken as its own mate realizes every clause of `MixedLiveDecomposition` with the
correction `X = 0`, for a source whose interior bits are symmetric and not all false
(`mixed_live_source_decomposition`): the interior bands depend only on the live bit, the difference
`U` of a non-live and a live band is a first-row matrix, and it is the same in the two readings
(`mixed_c_source_live_diff_eq`).  This is the witness that the statement of the decomposition is
satisfiable by real data.  It is **not** evidence about the mate: for the source the private windows
repeat, so the unit exclusion holds trivially and the witness does not exercise it.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

theorem vecMulVec_single_apply_ne {w : ℕ} (v : Fin (w + 1) → CohField) {a : Fin (w + 1)}
    (ha : a ≠ 0) (b : Fin (w + 1)) :
    Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) v a b = 0 := by
  simp [Matrix.vecMulVec_apply, Pi.single_apply, ha]

/-- **The source with live and non-live steps realizes the band decomposition.** -/
theorem mixed_live_source_decomposition {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hlive : ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hsym : ∀ v : ℕ, 0 < v → v < span χ.D →
      ordinarySourceLiveBit χ.D (v : ℤ) = ordinarySourceLiveBit χ.D ((span χ.D - v : ℕ) : ℤ))
    (hM3 : 3 ≤ span χ.D) :
    ∃ (Z Z' A A' U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width 0 = Z - A ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
        χ.ω.width 0 = Z' - A' ∧
      (∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
            χ.ω.width k =
          Z - (if ordinarySourceLiveBit χ.D (k : ℤ) = true then (1 : CohField) else 0) • U
            + X k ∧
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
            χ.ω.width k =
          Z' - (if ordinarySourceLiveBit χ.D (k : ℤ) = true then (1 : CohField) else 0) • U
            - X k) ∧
      (∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) := by
  classical
  by_cases hall : ∀ k : ℕ, 0 < k → k < span χ.D → ordinarySourceLiveBit χ.D (k : ℤ) = true
  · obtain ⟨Z, Z', A, A', hA, hA', h0f, h0t, hband⟩ :=
      mixed_all_live_source_decomposition hχ hW hc hI hph hF hNF hall hM3
    refine ⟨Z, Z', A, A', 0, fun _ => 0, fun a b _ => rfl, hA, hA', h0f, h0t, fun k hk hkM => ?_,
      fun _ _ _ _ _ => rfl⟩
    rw [if_pos (hall k hk hkM)]
    simp [(hband k hk hkM).1, (hband k hk hkM).2]
  · push Not at hall
    obtain ⟨kN, hkN, hkNM, hnl⟩ := hall
    have hbN : ordinarySourceLiveBit χ.D (kN : ℤ) = false := by simpa using hnl
    obtain ⟨kL, hkL, hkLM, hbL⟩ := hlive
    have hbL' : ordinarySourceLiveBit χ.D ((span χ.D - kL : ℕ) : ℤ) = true := by
      rw [← hsym kL hkL hkLM]; exact hbL
    have hbN' : ordinarySourceLiveBit χ.D ((span χ.D - kN : ℕ) : ℤ) = false := by
      rw [← hsym kN hkN hkNM]; exact hbN
    have hFTop := cells_top_of_span hF hNF
    have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
    obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
      ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
    have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
    have hM0 : 0 < span χ.D := by omega
    set p := χ.ω.period.toNat with hp
    set w := χ.ω.width with hww
    let bf : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := fun k =>
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) p w k
    let bt : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := fun k =>
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) p w k
    -- first-row differences from the first bands
    have sf : ∀ k, 0 < k → k < span χ.D → ∀ a b : Fin (w + 1), a ≠ 0 → (bf k - bf 0) a b = 0 := by
      intro k hk hkM a b ha
      obtain ⟨B, g, -, hd⟩ := mixed_c_source_interior_surgery_any hχ hW hc hI hph hF hFTop hN hwp
        hM0 cF (j := k) hk hkM
      have : bf k - bf 0 = _ := hd
      rw [this]
      exact vecMulVec_single_apply_ne _ ha b
    have st : ∀ k, 0 < k → k < span χ.D → ∀ a b : Fin (w + 1), a ≠ 0 → (bt k - bt 0) a b = 0 := by
      intro k hk hkM a b ha
      by_cases hb : ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) = true
      · obtain ⟨B, g, -, hd⟩ := mixed_c_source_turned_surgery_live hχ hW hc hI hph hF hGr hN hwp
          hM0 cFr hk hkM hb
        have : bt k - bt 0 = _ := hd
        rw [this]
        exact vecMulVec_single_apply_ne _ ha b
      · obtain ⟨B, g, -, hd⟩ := mixed_c_source_turned_surgery hχ hW hc hI hph hF hGr hN hwp
          hM0 cFr hk hkM (by simpa using hb)
        have : bt k - bt 0 = _ := hd
        rw [this]
        exact vecMulVec_single_apply_ne _ ha b
    -- the classes
    have cf : ∀ k k', 0 < k → k < span χ.D → 0 < k' → k' < span χ.D →
        ordinarySourceLiveBit χ.D (k : ℤ) = ordinarySourceLiveBit χ.D (k' : ℤ) → bf k = bf k' :=
      fun k k' hk hkM hk' hk'M hb =>
        mixed_c_source_band_eq_of_bits hχ hW hc hI hph hF hNF hN cF hk hkM hk' hk'M hb
    have ct : ∀ k k', 0 < k → k < span χ.D → 0 < k' → k' < span χ.D →
        ordinarySourceLiveBit χ.D ((span χ.D - k : ℕ) : ℤ) =
          ordinarySourceLiveBit χ.D ((span χ.D - k' : ℕ) : ℤ) → bt k = bt k' := by
      intro k k' hk hkM hk' hk'M hb
      have h := mixed_c_source_marked_class_eq_turned hχ hW hc hI hph hF hNF
        (j := k - 1) (j' := k' - 1) (by omega) (by omega)
        (by rw [show k - 1 + 1 = k by omega, show k' - 1 + 1 = k' by omega]; exact hb)
      have e1 : ∀ m : ℕ, 0 < m → p + (m - 1) * p = m * p := by
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, one_mul, add_comm]
      rw [e1 k hk, e1 k' hk'] at h
      exact h
    have hD := mixed_c_source_live_diff_eq hχ hW hc hI hph hF hNF hFTop hGr hkL hkLM hkN hkNM hbL
      hbN hbL' hbN'
    have hD' : bf kN - bf kL = bt kN - bt kL := hD
    refine ⟨bf kN, bt kN, bf kN - bf 0, bt kN - bt 0, bf kN - bf kL, fun _ => 0,
      ?_, ?_, ?_, ?_, ?_, fun k hk hkM => ?_, fun _ _ _ _ _ => rfl⟩
    · intro a b ha
      have h1 := sf kN hkN hkNM a b ha
      have h2 := sf kL hkL hkLM a b ha
      rw [Matrix.sub_apply] at h1 h2 ⊢
      linear_combination h1 - h2
    · intro a b ha
      exact sf kN hkN hkNM a b ha
    · intro a b ha
      exact st kN hkN hkNM a b ha
    · show bf 0 = bf kN - (bf kN - bf 0)
      abel
    · show bt 0 = bt kN - (bt kN - bt 0)
      abel
    · by_cases hb : ordinarySourceLiveBit χ.D (k : ℤ) = true
      · rw [if_pos hb]
        have e1 : bf k = bf kL := cf k kL hk hkM hkL hkLM (by rw [hb, hbL])
        have e2 : bt k = bt kL := ct k kL hk hkM hkL hkLM (by
          rw [← hsym k hk hkM, ← hsym kL hkL hkLM, hb, hbL])
        refine ⟨?_, ?_⟩
        · show bf k = bf kN - (1 : CohField) • (bf kN - bf kL) + 0
          rw [e1]; simp
        · show bt k = bt kN - (1 : CohField) • (bf kN - bf kL) - 0
          rw [e2, hD']; simp
      · have hbk : ordinarySourceLiveBit χ.D (k : ℤ) = false := by simpa using hb
        rw [if_neg hb]
        have e1 : bf k = bf kN := cf k kN hk hkM hkN hkNM (by rw [hbk, hbN])
        have e2 : bt k = bt kN := ct k kN hk hkM hkN hkNM (by
          rw [← hsym k hk hkM, ← hsym kN hkN hkNM, hbk, hbN])
        refine ⟨?_, ?_⟩
        · show bf k = bf kN - (0 : CohField) • (bf kN - bf kL) + 0
          rw [e1]; simp
        · show bt k = bt kN - (0 : CohField) • (bf kN - bf kL) - 0
          rw [e2]; simp

end SkewRestorationBash
