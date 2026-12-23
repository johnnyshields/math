/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.SpliceDir
import SkewRibbonPeriod.Coincident.Clock.PrivateNormalized
import SkewRibbonPeriod.Main.CapFilter
import SkewRibbonPeriod.Main.ScalarProfile

/-!
# The source of a diagram as the data of the modified cap table

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `eq:modified-cap-table`): the full beta lists of a connected
diagram `S` of span `N = M + c`, with its cap profile (`eq:cap-height-pole`), the `q`-periodic
boundary words of the open middle, the Boolean state and the end-pole filter on the windows, are
the data `AltOrd` of the set-level theorem `AltOrd.ordinary`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response Finset

section Bridge

variable {S : Diagram}

theorem ht_image_eq (u : ℤ) :
    Alt.ht (univ.image (cellProfile S).2.xi) (univ.image (cellProfile S).2.zeta) u =
      srcHeight (cellProfile S).2.xi (cellProfile S).2.zeta u := by
  set P := (cellProfile S).2
  unfold Alt.ht srcHeight
  rw [Contacts.cnt, Contacts.cnt, Finset.filter_image, Finset.filter_image,
    card_image_of_injective _ P.xi_strictAnti.injective,
    card_image_of_injective _ P.zeta_strictAnti.injective]
  congr 2 <;> (ext i; simp only [mem_filter, mem_univ, true_and]; omega)

variable (hS : IsConnectedSkew S)

include hS

theorem bit_xi {k : ℤ} (h1 : 1 ≤ k) (h2 : k < span S) :
    Alt.bit (univ.image (cellProfile S).2.xi) k = wordB S k := by
  rw [wordB_eq_ind hS h1 h2]
  unfold Alt.bit
  simp [mem_image]

theorem bit_zeta {k : ℤ} (h1 : 1 ≤ k) (h2 : k < span S) :
    Alt.bit (univ.image (cellProfile S).2.zeta) k = wordA S k := by
  rw [wordA_eq_ind hS h1 h2]
  unfold Alt.bit
  simp [mem_image]

theorem flagI_iff {k : ℤ} (h1 : 1 ≤ k) (h2 : k < span S) :
    k ∈ flagI S ↔ k ∈ univ.image (cellProfile S).2.xi := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_xi_of_flagI hS h
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  · intro h
    obtain ⟨i, -, hi⟩ := mem_image.mp h
    rw [← hi] at h1 h2 ⊢
    exact mem_flagI_of_xi hS i h1 h2

theorem flagC_iff {k : ℤ} (h1 : 1 ≤ k) (h2 : k < span S) :
    k ∈ flagC S ↔ k ∈ univ.image (cellProfile S).2.zeta := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_zeta_of_flagC hS h
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  · intro h
    obtain ⟨i, -, hi⟩ := mem_image.mp h
    rw [← hi] at h1 h2 ⊢
    exact mem_flagC_of_zeta hS i h1 h2

/-- **The source of a diagram carries the data `AltOrd`.**  `S` is connected of span `M + c`, with
the cap profile at `q`, `q`-periodic boundary increments on `c < k`, `k + q < M`, the Boolean state
of `lem:boolean` (`σ` not an added upper column, `τ` not an added lower row of the `q`-returns) and
the end-pole filter on the windows. -/
theorem altOrd_of_source {q : ℕ} {M c σ τ : ℤ} (hspan : (span S : ℤ) = M + c) (hq : 0 < q)
    (hc : 0 ≤ c) (hcq : c + q < M) (hσ0 : 0 ≤ σ) (hσc : σ ≤ c) (hτ0 : 0 ≤ τ) (hτc : τ ≤ c)
    (hpr : CapProfile (cellProfile S).2 q c M σ τ)
    (hper : ∀ k : ℕ, c < k → (k : ℤ) + q < M →
      wordA S (k : ℤ) - wordB S (k : ℤ) =
        wordA S ((k + q : ℕ) : ℤ) - wordB S ((k + q : ℕ) : ℤ))
    (hb1 : σ ∈ refColsOf S (q : ℤ) c → σ ∈ Cplus S c)
    (hb2 : τ ∈ lowRowsOf S (q : ℤ) c → τ ∈ Iminus S c)
    (hw : OrdWindows S q c σ τ) :
    Alt.AltOrd (univ.image (cellProfile S).2.xi) (univ.image (cellProfile S).2.zeta)
      ((cellProfile S).2.xi 0) (q : ℤ) c σ τ := by
  set P := (cellProfile S).2 with hP
  have hN : (span S : ℤ) = P.xi 0 := span_eq_xi_zero hS
  have hNM : P.xi 0 = M + c := by rw [← hN]; exact hspan
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  refine ⟨⟨heights_profile P, mem_image_of_mem _ (mem_univ _), ?_, hq', hc, ?_, hσ0, hσc, hτ0,
    hτc, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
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
