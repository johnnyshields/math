/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Spectrum
import SkewRibbonFourier.Counting

/-!
# Fourier separation of the cut differences

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:marked-gaps`
(`prop:spectral-support`).

For ribbons with equal two-part inventories, the cut differences `a = c - f` (`vFun`) and
`b = c - f*` (`uFun`) are odd, and their sine amplitudes `A, B` have supports that are unions of
packets (`spectral_support_packets`).  The supports are disjoint exactly when the folded three-part
gap counts agree (`spectral_support_iff`): the transform of the polarized correlation at `u` is
`2 N A_u B_u`, so the correlation vanishes exactly when `A_u B_u = 0` for all `u`
(`sineAmp_mul_eq_zero_iff_corr`), and `corr_iff_gapCount3` identifies that with the gap counts.
With equal three-part inventories and `β ∉ {α, α*}` both supports are nonempty and disjoint
(`spectral_support_nonempty_disjoint`).  `spectral_support` collects the statements.  Sorry-free.

**Differs from the paper's route.** The converse of the correlation step, from `A_u B_u = 0` to the
vanishing of the correlation, is Fourier inversion of the correlation (`ftr_inversion`); the
paper states it as an "if and only if" of the same transform.
-/

namespace SkewRibbonFourier

open SkewRibbonCoarsenings Finset

section Converse

variable {N : ℕ} [NeZero N]

/-- The transform of the polarized correlation of two odd integer functions is `2` times the
product of their sine transforms. -/
theorem ftr_polarized {a b : ZMod N → ℤ} (ha : IsOdd a) (hb : IsOdd b) (u : ZMod N) :
    ftr (fun t : ZMod N => (((∑ i, (a i * b (i + t) + b i * a (i + t)) : ℤ) : ℂ))) u =
      2 * ((sinTr a u * sinTr b u : ℝ) : ℂ) := by
  have h1 : ftr (fun t : ZMod N => (((∑ i, (a i * b (i + t) + b i * a (i + t)) : ℤ) : ℂ))) u =
      ftr (fun j : ZMod N => ((a j : ℝ) : ℂ)) (-u) * ftr (fun j : ZMod N => ((b j : ℝ) : ℂ)) u +
      ftr (fun j : ZMod N => ((b j : ℝ) : ℂ)) (-u) * ftr (fun j : ZMod N => ((a j : ℝ) : ℂ)) u := by
    rw [← ftr_corr, ← ftr_corr, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    push_cast
    rw [← add_mul, ← sum_add_distrib]
  rw [h1]
  change itr a (-u) * itr b u + itr b (-u) * itr a u = _
  rw [itr_neg_of_odd ha, itr_neg_of_odd hb, neg_mul, neg_mul, itr_mul_itr ha hb,
    itr_mul_itr hb ha]
  push_cast; ring

/-- Fourier inversion of the polarized correlation: if the sine transforms of two odd integer
functions have disjoint supports, the polarized correlation vanishes. -/
theorem corr_of_sinTr_mul_eq_zero {a b : ZMod N → ℤ} (ha : IsOdd a) (hb : IsOdd b)
    (h : ∀ u, sinTr a u * sinTr b u = 0) (t : ZMod N) :
    ∑ i, (a i * b (i + t) + b i * a (i + t)) = 0 := by
  have hz : ∀ u, ftr (fun t : ZMod N => (((∑ i, (a i * b (i + t) + b i * a (i + t)) : ℤ) : ℂ)))
      u = 0 := fun u => by rw [ftr_polarized ha hb, h u]; simp
  have hinv := ftr_inversion (N := N)
    (fun t : ZMod N => (((∑ i, (a i * b (i + t) + b i * a (i + t)) : ℤ) : ℂ))) t
  simp only [hz, zero_mul, sum_const_zero] at hinv
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have := (mul_eq_zero.1 hinv.symm).resolve_left hN
  exact_mod_cast this

/-- The disjointness of the sine amplitudes of two odd integer functions is equivalent to the
vanishing of their polarized correlation. -/
theorem sineAmp_mul_eq_zero_iff_corr {a b : ZMod N → ℤ} (ha : IsOdd a) (hb : IsOdd b) :
    (∀ u, sineAmp N a u * sineAmp N b u = 0) ↔
      ∀ t : ZMod N, ∑ i, (a i * b (i + t) + b i * a (i + t)) = 0 := by
  have hk : ((N : ℝ) ^ (-(1 : ℝ) / 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _).ne'
  have key : ∀ u, sineAmp N a u * sineAmp N b u = 0 ↔ sinTr a u * sinTr b u = 0 := by
    intro u
    rw [sineAmp_eq', sineAmp_eq']
    have : ((N : ℝ) ^ (-(1 : ℝ) / 2)) * sinTr a u * (((N : ℝ) ^ (-(1 : ℝ) / 2)) * sinTr b u) =
        ((N : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * (sinTr a u * sinTr b u) := by ring
    rw [this]
    simp [hk]
  constructor
  · intro h t
    exact corr_of_sinTr_mul_eq_zero ha hb (fun u => (key u).1 (h u)) t
  · intro h u
    exact (key u).2 (sinTr_mul_eq_zero ha hb h u)

end Converse

section Support

variable {N : ℕ} [NeZero N] {F H : Finset ℕ}

/-- `eq:pairs` in the form `c_i + c_{-i} = f_i + f_{-i}` on `ℤ/N`. -/
theorem tau_of_twoBlockEq (hF : IsCutSet N F) (hH : IsCutSet N H) (h2 : TwoBlockEq N F H) :
    ∀ x : ZMod N, cutInd N F x + cutInd N F (-x) = cutInd N H x + cutInd N H (-x) :=
  tau_eq_of_twoBlockEq (Nat.pos_of_ne_zero (NeZero.ne N)) hF hH h2

/-- `prop:spectral-support`, packets: for equal two-part inventories the supports of the sine
amplitudes of `a = c - f` and `b = c - f*` are unions of packets, the sets of frequencies of one
additive order. -/
theorem spectral_support_packets (hF : IsCutSet N F) (hH : IsCutSet N H)
    (h2 : TwoBlockEq N F H) :
    (∀ u u' : ZMod N, addOrderOf u = addOrderOf u' →
      (sineAmp N (vFun N F H) u ≠ 0 ↔ sineAmp N (vFun N F H) u' ≠ 0)) ∧
    (∀ u u' : ZMod N, addOrderOf u = addOrderOf u' →
      (sineAmp N (uFun N F H) u ≠ 0 ↔ sineAmp N (uFun N F H) u' ≠ 0)) := by
  have htau := tau_of_twoBlockEq hF hH h2
  have hk : ((N : ℝ) ^ (-(1 : ℝ) / 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _).ne'
  have hne : ∀ (f : ZMod N → ℤ) (u : ZMod N), sineAmp N f u ≠ 0 ↔ sinTr f u ≠ 0 := fun f u => by
    rw [sineAmp_eq']; simp [hk]
  refine ⟨fun u u' h => ?_, fun u u' h => ?_⟩
  · rw [hne, hne]; exact sinTr_ne_zero_iff_of_addOrderOf_eq (vFun_odd htau) h
  · rw [hne, hne]; exact sinTr_ne_zero_iff_of_addOrderOf_eq (uFun_odd htau) h

/-- `prop:spectral-support`, equivalence: for equal two-part inventories the sine amplitudes of
`a = c - f` and `b = c - f*` have disjoint supports exactly when the folded three-part gap counts
`L_c(t) + L_c(N - t)` and `L_f(t) + L_f(N - t)` agree for `0 < t < N`. -/
theorem spectral_support_iff (hF : IsCutSet N F) (hH : IsCutSet N H) (h2 : TwoBlockEq N F H) :
    (∀ u, sineAmp N (vFun N F H) u * sineAmp N (uFun N F H) u = 0) ↔
      ∀ t : ℕ, 0 < t → t < N →
        gapCount3 N F t + gapCount3 N F (N - t) = gapCount3 N H t + gapCount3 N H (N - t) := by
  have htau := tau_of_twoBlockEq hF hH h2
  exact (sineAmp_mul_eq_zero_iff_corr (vFun_odd htau) (uFun_odd htau)).trans
    (corr_iff_gapCount3 hF hH h2)

/-- `prop:spectral-support`, last assertion: agreement through three parts and `β ∉ {α, α*}`
give nonempty disjoint supports of the sine amplitudes of `a = c - f` and `b = c - f*`. -/
theorem spectral_support_nonempty_disjoint (hF : IsCutSet N F) (hH : IsCutSet N H)
    (h3 : EqThroughThree N F H) (hHF : H ≠ F) (hHR : H ≠ revCuts N F) :
    (∃ u, sineAmp N (vFun N F H) u ≠ 0) ∧ (∃ v, sineAmp N (uFun N F H) v ≠ 0) ∧
      ∀ w, sineAmp N (vFun N F H) w * sineAmp N (uFun N F H) w = 0 := by
  have hs := spectralData_of_eqThroughThree hF hH h3
  refine ⟨sineAmp_ne_zero_of_ne_zero N _ hs.odd_a ((vFun_ne_zero_iff hF hH).2 hHF),
    sineAmp_ne_zero_of_ne_zero N _ hs.odd_b ((uFun_ne_zero_iff hF hH).2 hHR), ?_⟩
  exact (sineAmp_mul_eq_zero_iff_corr hs.odd_a hs.odd_b).2 hs.corr

/-- `prop:spectral-support` in one statement: for equal two-part inventories the supports of `A`
and `B` are unions of packets and are disjoint exactly when the folded three-part gap counts
agree. -/
theorem spectral_support (hF : IsCutSet N F) (hH : IsCutSet N H) (h2 : TwoBlockEq N F H) :
    ((∀ u u' : ZMod N, addOrderOf u = addOrderOf u' →
      (sineAmp N (vFun N F H) u ≠ 0 ↔ sineAmp N (vFun N F H) u' ≠ 0)) ∧
    (∀ u u' : ZMod N, addOrderOf u = addOrderOf u' →
      (sineAmp N (uFun N F H) u ≠ 0 ↔ sineAmp N (uFun N F H) u' ≠ 0))) ∧
    ((∀ u, sineAmp N (vFun N F H) u * sineAmp N (uFun N F H) u = 0) ↔
      ∀ t : ℕ, 0 < t → t < N →
        gapCount3 N F t + gapCount3 N F (N - t) = gapCount3 N H t + gapCount3 N H (N - t)) :=
  ⟨spectral_support_packets hF hH h2, spectral_support_iff hF hH h2⟩

end Support

end SkewRibbonFourier
