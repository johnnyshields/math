/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleJTCofactor
import SkewRestorationBash.Exit.MultipleLinkGapCuts
import SkewRestorationBash.GridNarrow
import SkewRestorationBash.RegularNativeStencil

/-!
# The gradient of the row-probe generator near its top has only low letters

For the native row probe of `m ≥ 2` periods of a legal mark of period `p` and width `w`, the
modified generator's Schur function `rowSchur m` is the Jacobi--Trudi determinant of the probe's
profile, whose proper flags have a square cut at every `j p` and every `j p + w + 1` below the top.
For every letter `u` above `m p + w - p` the partial derivative `∂_u rowSchur m` lies in
`lowKernel p`, the polynomials in letters of index below `p`.  This is the paper's "low quantity":
the coefficient `-[z^{A-u}] g c` of the pivot `A = m p + w` on a preceding input `u`.
-/

open MvPolynomial Finset

namespace SkewRestorationBash

open SkewGluing

section Count

variable {m : ℕ}

/-- Matched flags before a cut give one more row than column at or above it. -/
theorem count_of_flags (ξ ζ : Fin (m + 1) → ℤ) (hz : ζ (Fin.last m) = 0) (g : ℤ) (hg0 : 0 < g)
    (hg : g ≤ ξ 0) (h : ∀ i : Fin m, (ξ i.succ < g ↔ ζ i.castSucc < g)) :
    (univ.filter fun k => g ≤ ξ k).card = (univ.filter fun k => g ≤ ζ k).card + 1 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [hz, if_pos hg, if_neg (by omega)]
  have : ∀ i : Fin m, (if g ≤ ξ i.succ then 1 else 0) = (if g ≤ ζ i.castSucc then 1 else 0) := by
    intro i
    have h' : (g ≤ ξ i.succ ↔ g ≤ ζ i.castSucc) := by
      rw [← not_lt, ← not_lt]; exact not_congr (h i)
    simp only [h']
  simp only [this]
  ring

end Count

section Probe

open SkewRibbonPeriod SkewGluing

/-- The cut set of a row probe: the positions `j p` and `j p + w + 1`. -/
def probeCuts (m p w : ℕ) : Finset ℤ :=
  (Finset.Icc 1 m).image (fun j : ℕ => (j : ℤ) * p) ∪
    (Finset.range m).image (fun j : ℕ => (j : ℤ) * p + w + 1)

/-- Every window of width `p` below the top contains a multiple of `p` that is a cut. -/
theorem probeCuts_space {m p w : ℕ} (hp : 0 < p) (hw : w < p) :
    ∀ y : ℤ, 0 ≤ y → y + p ≤ (m * p + w : ℕ) → ∃ g ∈ probeCuts m p w, y < g ∧ g ≤ y + p := by
  intro y hy hyN
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  set q := y / p with hq
  set r := y % p with hr
  have h1 : (p : ℤ) * q + r = y := Int.mul_ediv_add_emod y p
  have h2 : 0 ≤ r := Int.emod_nonneg _ hp'.ne'
  have h3 : r < p := Int.emod_lt_of_pos _ hp'
  have hq0 : 0 ≤ q := Int.ediv_nonneg hy hp'.le
  have hqm : q + 1 ≤ m := by
    by_contra hn
    have : (m : ℤ) + 1 ≤ q + 1 := by omega
    have h4 : ((m : ℤ) + 1) * p ≤ (q + 1) * p := by nlinarith
    push_cast at hyN
    nlinarith
  refine ⟨((q + 1).toNat : ℤ) * p, ?_, ?_, ?_⟩
  · apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨(q + 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  · rw [Int.toNat_of_nonneg (by omega)]; nlinarith
  · rw [Int.toNat_of_nonneg (by omega)]; nlinarith

set_option maxHeartbeats 1600000 in
/-- **The gradient of the row-probe generator near its top has only low letters.** -/
theorem rowSchur_pderiv_mem_lowKernel {ω : MarkedInner} (hω : ω.IsLegal) (hp2 : 2 ≤ ω.period)
    {m : ℕ} (hm : 2 ≤ m) (u : ℕ+)
    (hu : ((m * ω.period.toNat + ω.width : ℕ) : ℤ) - ω.period.toNat < (u : ℤ)) :
    pderiv u ((toCornerMark ω).rowSchur (toCornerMark_isLegal hω) ⟨m, by omega⟩) ∈
      lowKernel ω.period.toNat := by
  have hωc := toCornerMark_isLegal hω
  have hm0 : 0 < m := by omega
  have hpz : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hp : 2 ≤ ω.period.toNat := by omega
  have hw : ω.width < ω.period.toNat := by
    have h := hω.2.2.1.2
    rw [← hpz] at h
    exact_mod_cast h
  set p := ω.period.toNat with hpdef
  set w := ω.width with hwdef
  let D := nativeRowProbe ω m
  have hD : IsConnectedSkew D := hω.isConnectedSkew_compose (isConnectedSkew_rowCells
    (by exact_mod_cast hm0))
  obtain ⟨hspan, hcuts⟩ := native_row_probe_physical_cuts hω hp2 hm0
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  set n := (cellProfile D).1 with hn
  set P := (cellProfile D).2 with hPdef
  -- the schur function of the probe
  have key : ∀ (Q : Diagram) (P' : Profile n) (v' : ℤ × ℤ), Q = translate v' P'.cells →
      P'.cells = translate (-v') Q := by
    intro Q P' v' h
    rw [h, translate_translate, neg_add_cancel, translate_zero]
  have hPc : ∃ u', (toCornerProfile P).cells = CornerGluing.translate u' (nativeRowProbe ω m) :=
    ⟨-v, key D P v hv⟩
  obtain ⟨hschur, -⟩ := Rational.native_probe_schur_top hω hm0 (toCornerProfile P) hPc
  rw [← hschur]
  change pderiv u (Matrix.of fun i j : Fin (n + 1) => CornerGluing.hh (P.xi i - P.zeta j)).det ∈ _
  -- the data of the profile
  have hN : P.xi 0 = ((m * p + w : ℕ) : ℤ) := by
    have key2 : ∀ (Q : Diagram) (P' : Profile n) (v' : ℤ × ℤ), Q = translate v' P'.cells →
        span Q = ((toCornerProfile P').topVar : ℕ) := by
      intro Q P' v' h
      have hc : CornerGluing.span (CornerGluing.translate v' (toCornerProfile P').cells) =
          ((toCornerProfile P').topVar : ℕ) := by
        rw [CornerGluing.span_translate, (toCornerProfile P').span_cells_eq_topVar]
      rw [h]
      exact hc
    have h1 : span D = ((toCornerProfile P).topVar : ℕ) := key2 D P v hv
    have h2 := CornerGluing.Profile.topVar_coe (toCornerProfile P)
    rw [← h1] at h2
    have h3 : (span D : ℤ) = ((m * p + w : ℕ) : ℤ) := by exact_mod_cast hspan
    rw [h3] at h2
    exact h2.symm
  have hcut : ∀ L : ℕ, HasPhysicalSquareCutBefore D L → ∀ i : Fin n,
      (P.xi i.succ < (L : ℤ) ↔ P.zeta i.castSucc < (L : ℤ)) := by
    intro L hL i
    exact physical_cut_flags P hL i
  refine pderiv_jt_det_mem_lowKernel p u (((m * p + w : ℕ)) : ℤ) P.xi P.zeta
    P.xi_strictAnti.antitone P.zeta_strictAnti.antitone ?_ P.zeta_nonneg hu (probeCuts m p w) ?_ ?_
    ?_ (probeCuts_space (by omega) hw) ?_
  · intro k; rw [← hN]; exact P.xi_strictAnti.antitone (Fin.zero_le k)
  · apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    ring
  · push_cast
    have : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  · intro g hg
    have hzl := P.zeta_last
    have hg0 : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
    rcases Finset.mem_union.mp hg with hg | hg
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      have hc := hcut (j * p) (hcuts.1 j (by omega) hj2)
      have hcast : ((j * p : ℕ) : ℤ) = (j : ℤ) * p := by push_cast; ring
      rw [hcast] at hc
      refine count_of_flags P.xi P.zeta hzl _ ?_ ?_ hc
      · have : (1 : ℤ) ≤ j := by exact_mod_cast hj1
        nlinarith
      · rw [hN]
        have : (j : ℤ) ≤ m := by exact_mod_cast hj2
        push_cast
        nlinarith [show (0 : ℤ) ≤ w from by positivity]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
      have hj' := Finset.mem_range.mp hj
      have hc := hcut (j * p + w + 1) (hcuts.2 j hj')
      have hcast : ((j * p + w + 1 : ℕ) : ℤ) = (j : ℤ) * p + w + 1 := by push_cast; ring
      rw [hcast] at hc
      refine count_of_flags P.xi P.zeta hzl _ ?_ ?_ hc
      · have : (0 : ℤ) ≤ j := by positivity
        nlinarith [show (0 : ℤ) ≤ w from by positivity]
      · rw [hN]
        have : (j : ℤ) + 1 ≤ m := by exact_mod_cast hj'
        push_cast
        nlinarith [show (0 : ℤ) ≤ w from by positivity]

end Probe

end SkewRestorationBash
