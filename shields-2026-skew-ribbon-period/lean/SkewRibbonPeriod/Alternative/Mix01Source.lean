/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.Mix01Hall
import SkewRibbonPeriod.Alternative.Source

/-!
# The source of a diagram as the data of the modified cap table, mixed state `01`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `eq:modified-cap-table`, row `mixed 01`): the full beta lists of a
connected diagram `S` of span `M + c`, with its cap profile (`eq:cap-height-pole`), the
`q`-periodic boundary words of the open middle, the upper Boolean state, the mixed one limit of the
lower end (`τ` a lower return row that is not a cap row) and the end-pole filter on the column
windows, are the data `AltMix01` of the set-level theorem `AltMix01.hall`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response Finset

section Bridge

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

/-- **The source of a diagram carries the data `AltMix01`.** -/
theorem altMix01_of_source {q : ℕ} {M c σ τ : ℤ} (hspan : (span S : ℤ) = M + c) (hq : 0 < q)
    (hc : 0 ≤ c) (hcq : c + q < M) (hσ0 : 0 ≤ σ) (hσc : σ ≤ c) (hτ0 : 0 ≤ τ) (hτc : τ ≤ c)
    (hpr : CapProfile (cellProfile S).2 q c M σ τ)
    (hper : ∀ k : ℕ, c < k → (k : ℤ) + q < M →
      wordA S (k : ℤ) - wordB S (k : ℤ) =
        wordA S ((k + q : ℕ) : ℤ) - wordB S ((k + q : ℕ) : ℤ))
    (hb1 : σ ∈ refColsOf S (q : ℤ) c → σ ∈ Cplus S c)
    (hτl : τ ∈ lowRowsOf S (q : ℤ) c) (hτI : τ ∉ Iminus S c)
    (hw : ColWindows S q c σ τ) :
    Alt.AltMix01 (univ.image (cellProfile S).2.xi) (univ.image (cellProfile S).2.zeta)
      ((cellProfile S).2.xi 0) (q : ℤ) c σ τ := by
  set P := (cellProfile S).2 with hP
  have hN : (span S : ℤ) = P.xi 0 := span_eq_xi_zero hS
  have hNM : P.xi 0 = M + c := by rw [← hN]; exact hspan
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hbase : Alt.AltBase (univ.image P.xi) (univ.image P.zeta) (P.xi 0) (q : ℤ) c σ τ := by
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
  have hτq : (q : ℤ) + τ ∈ univ.image P.xi := by
    unfold lowRowsOf at hτl
    rw [mem_window] at hτl
    exact (flagI_iff hS (by omega) (by omega)).mp hτl.1
  refine ⟨hbase, ?_, hτq, ?_, ?_, ?_⟩
  · -- the upper Boolean state
    intro hy
    have hs1 : 1 ≤ P.xi 0 - q - c + σ := by omega
    have hs2 : P.xi 0 - q - c + σ < span S := by omega
    have hmem : σ ∈ refColsOf S (q : ℤ) c := by
      unfold refColsOf
      rw [mem_window]
      refine ⟨?_, by omega, by omega⟩
      rw [show (span S : ℤ) - q - c + σ = P.xi 0 - q - c + σ by rw [hN]]
      exact (flagC_iff hS hs1 hs2).mpr hy
    have := hb1 hmem
    unfold Cplus at this
    rw [mem_window] at this
    obtain ⟨h1, -, -⟩ := this
    rw [show (span S : ℤ) - c + σ = P.xi 0 - c + σ by rw [hN]] at h1
    obtain ⟨i, hi⟩ := exists_zeta_of_flagC hS h1
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  · -- `τ` is not a cap row
    intro hx
    apply hτI
    unfold Iminus
    rw [mem_window]
    have h1 : 1 ≤ τ := by
      by_contra hlt
      have h0 : τ = 0 := by omega
      rw [h0] at hx
      have := (hbase.X_range hx).1
      omega
    refine ⟨?_, by omega, by omega⟩
    rw [zero_add]
    exact (flagI_iff hS h1 (by omega)).mpr hx
  · -- the lower filter
    intro v hv0 hvc hvy hvn
    have hmem : v ∈ Vcap S c := by
      unfold Vcap Cminus
      by_cases hv : v = 0
      · rw [hv]; exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_window.mpr ⟨?_, by omega, by omega⟩)
        rw [zero_add]
        exact (flagC_iff hS (by omega) (by omega)).mpr hvy
    have hnm : v ∉ lowColsOf S (q : ℤ) c := by
      intro hm
      unfold lowColsOf at hm
      rw [mem_window] at hm
      obtain ⟨h1, -, -⟩ := hm
      exact hvn ((flagC_iff hS (by omega) (by omega)).mp h1)
    exact hw.1 v hmem hnm
  · -- the upper filter
    intro v hv0 hvc hvy hvn
    have hs1 : 1 ≤ P.xi 0 - q - c + v := by omega
    have hs2 : P.xi 0 - q - c + v < span S := by omega
    have hmem : v ∈ refColsOf S (q : ℤ) c := by
      unfold refColsOf
      rw [mem_window]
      refine ⟨?_, by omega, by omega⟩
      rw [show (span S : ℤ) - q - c + v = P.xi 0 - q - c + v by rw [hN]]
      exact (flagC_iff hS hs1 hs2).mpr hvy
    have hnm : v ∉ Cplus S c := by
      intro hm
      unfold Cplus at hm
      rw [mem_window] at hm
      obtain ⟨h1, -, -⟩ := hm
      rw [show (span S : ℤ) - c + v = P.xi 0 - c + v by rw [hN]] at h1
      obtain ⟨i, hi⟩ := exists_zeta_of_flagC hS h1
      exact hvn (mem_image.mpr ⟨i, mem_univ _, hi⟩)
    exact hw.2 v hmem hnm

end Bridge

end SkewRibbonPeriod
