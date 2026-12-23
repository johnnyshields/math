/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.Source
import SkewRibbonPeriod.Alternative.Mix10Scalar

/-!
# The source of a diagram as the data of the mixed state `10`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `eq:modified-cap-table`, row `mixed 10`): the full beta lists of a
connected diagram `S` of span `N = M + c`, with its cap profile (`eq:cap-height-pole`), the
`q`-periodic boundary words of the open middle, the mixed one limit (`σ` a return column that is
not a cap column), the Boolean state of the lower end and the end-pole filter on the row windows of
state `10`, are the data `AltMix10` of the set-level theorem `AltMix10.mixed`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response Finset

section Bridge

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

/-- **The source of a diagram carries the data `AltMix10`.**  `S` is connected of span `M + c`, with
the cap profile at `q`, `q`-periodic boundary increments on `c < k`, `k + q < M`, the mixed one
limit (`σ ∈ C_R` and `σ ∉ C_+`), the Boolean state of the lower end (`τ` a lower return row only if a
cap row) and the end-pole filter on the row windows of state `10`. -/
theorem altMix10_of_source {q : ℕ} {M c σ τ : ℤ} (hspan : (span S : ℤ) = M + c) (hq : 0 < q)
    (hc : 0 ≤ c) (hcq : c + q < M) (hσ0 : 0 ≤ σ) (hσc : σ ≤ c) (hτ0 : 0 ≤ τ) (hτc : τ ≤ c)
    (hpr : CapProfile (cellProfile S).2 q c M σ τ)
    (hper : ∀ k : ℕ, c < k → (k : ℤ) + q < M →
      wordA S (k : ℤ) - wordB S (k : ℤ) =
        wordA S ((k + q : ℕ) : ℤ) - wordB S ((k + q : ℕ) : ℤ))
    (hb1 : σ ∈ refColsOf S (q : ℤ) c ∧ σ ∉ Cplus S c)
    (hb2 : τ ∈ lowRowsOf S (q : ℤ) c → τ ∈ Iminus S c)
    (hw : RowWindows S q c σ τ) :
    Alt.AltMix10 (univ.image (cellProfile S).2.xi) (univ.image (cellProfile S).2.zeta)
      ((cellProfile S).2.xi 0) (q : ℤ) c σ τ := by
  set P := (cellProfile S).2 with hP
  have hN : (span S : ℤ) = P.xi 0 := span_eq_xi_zero hS
  have hNM : P.xi 0 = M + c := by rw [← hN]; exact hspan
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have base : Alt.AltBase (univ.image P.xi) (univ.image P.zeta) (P.xi 0) (q : ℤ) c σ τ := by
    refine ⟨heights_profile P, mem_image_of_mem _ (mem_univ _), ?_, hq', hc, ?_, hσ0, hσc, hτ0,
      hτc, ?_, ?_, ?_⟩
    · rw [← P.zeta_last]; exact mem_image_of_mem _ (mem_univ _)
    · omega
    · intro u h1 h2
      rw [ht_image_eq, ht_image_eq, show P.xi 0 - c + u = M + u by omega,
        show P.xi 0 - q - c + u = M - q + u by omega]
      exact hpr.1 u h1 h2
    · intro u h1 h2
      rw [ht_image_eq, ht_image_eq]
      exact hpr.2 u h1 h2
    · intro p hp1 hp2
      have := hper p.toNat (by omega) (by omega)
      have e : ((p.toNat : ℕ) : ℤ) = p := by omega
      rw [e] at this
      rw [show ((p.toNat + q : ℕ) : ℤ) = p + q by push_cast; omega] at this
      rw [bit_xi hS (by omega) (by omega), bit_zeta hS (by omega) (by omega),
        bit_xi hS (by omega) (by omega), bit_zeta hS (by omega) (by omega)]
      linarith
  refine ⟨base, ?_, ?_, ?_, ?_, ?_⟩
  · -- the mixed one limit: `a + σ` is a column of the returns
    have := hb1.1
    unfold refColsOf at this
    rw [mem_window] at this
    obtain ⟨h1, h2, h3⟩ := this
    rw [show (span S : ℤ) - q - c + σ = P.xi 0 - q - c + σ by rw [hN]] at h1
    obtain ⟨i, hi⟩ := exists_zeta_of_flagC hS h1
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  · -- `σ` is not a cap column
    intro hy
    by_cases hσe : σ = c
    · have := base.N_not_Y
      rw [show P.xi 0 - c + σ = P.xi 0 by rw [hσe]; ring] at hy
      exact this hy
    · have hs1 : 1 ≤ P.xi 0 - c + σ := by omega
      have hs2 : P.xi 0 - c + σ < span S := by omega
      apply hb1.2
      unfold Cplus
      rw [mem_window]
      refine ⟨?_, by omega, by omega⟩
      rw [show (span S : ℤ) - c + σ = P.xi 0 - c + σ by rw [hN]]
      exact (flagC_iff hS hs1 hs2).mpr hy
  · -- the lower Boolean state
    intro hx
    have hs1 : 1 ≤ (q : ℤ) + τ := by omega
    have hs2 : (q : ℤ) + τ < span S := by omega
    have hmem : τ ∈ lowRowsOf S (q : ℤ) c := by
      unfold lowRowsOf
      rw [mem_window]
      exact ⟨(flagI_iff hS hs1 hs2).mpr hx, by omega, by omega⟩
    have := hb2 hmem
    unfold Iminus at this
    rw [mem_window] at this
    obtain ⟨h1, h2, -⟩ := this
    rw [zero_add] at h1 h2
    exact ⟨h2, (flagI_iff hS h2 (by omega)).mp h1⟩
  · -- the lower filter
    intro v hv0 hvc hvx hvn
    have hs1 : 1 ≤ v + q := by omega
    have hs2 : v + (q : ℤ) < span S := by omega
    have hmem : v ∈ lowRowsOf S (q : ℤ) c := by
      unfold lowRowsOf
      rw [mem_window]
      refine ⟨?_, by omega, by omega⟩
      rw [add_comm]
      exact (flagI_iff hS (by omega) (by omega)).mpr hvx
    have hnm : v ∉ Iminus S c := by
      intro hm
      unfold Iminus at hm
      rw [mem_window] at hm
      obtain ⟨h1, h2, -⟩ := hm
      rw [zero_add] at h1 h2
      exact hvn ((flagI_iff hS h2 (by omega)).mp h1)
    exact hw.1 v hmem hnm
  · -- the upper filter: a missing upper cap row lies at or below `σ`
    intro v hv0 hvc hvx hvn
    have hUc : v ∈ Ucap S c := by
      by_cases hvc' : v = c
      · rw [hvc']; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (mem_window.mpr ⟨?_, by omega, by omega⟩)
        rw [show (span S : ℤ) - c + v = P.xi 0 - c + v by rw [hN]]
        exact (flagI_iff hS (by omega) (by omega)).mpr hvx
    have hnr : v ∉ refRowsOf S (q : ℤ) c := by
      intro hm
      unfold refRowsOf at hm
      rw [mem_window] at hm
      obtain ⟨h1, -, -⟩ := hm
      rw [show (span S : ℤ) - q - c + v = P.xi 0 - q - c + v by rw [hN]] at h1
      exact hvn ((flagI_iff hS (by omega) (by omega)).mp h1)
    exact hw.2 v hUc hnr

end Bridge

end SkewRibbonPeriod
