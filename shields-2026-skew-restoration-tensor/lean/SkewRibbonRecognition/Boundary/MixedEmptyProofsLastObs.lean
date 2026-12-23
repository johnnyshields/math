-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastObs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastObs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastObs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastTerms
import SkewRibbonRecognition.Boundary.MixedEmptyReader

/-!
# The equality of the observables of `E` and `U`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the passage from the pencil to the observable
`O = ∑_{b ∈ I} κ_b Q_b`: with `α` cancelled in `Λ` before any substitution, equal row-domino
parents of `E = V ∘_μ J` and `U = V' ∘_μ J` give a relation `∑_{b ∈ I} c_b (Q^E_b - Q^U_b) = 0`
among polynomials `c_b` in `h_0, …, h_{r-1}`.

* `obs_identity`: that relation, with `c_b ≠ 0` and `c_b` fixed by every specialization of the
  letters agreeing below `r`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Matrix

theorem jtMatrix_zero_eq_jtA {n : ℕ} (P : Profile n) : Comparison.jtMatrix P 0 = jtA P := by
  ext i j; simp [Comparison.jtMatrix, jtA, SkewGluing.jtMatrix]

theorem winEll_zero_eq {n m : ℕ} (P : Profile n) (hm : m ≤ n) : winEll P hm 0 = topCof P 0 := by
  unfold winEll
  rw [jtMatrix_zero_eq_jtA]
  have h1 : (Fin.castLE (by omega : m + 1 ≤ n + 1) (0 : Fin (m + 1))) = (0 : Fin (n + 1)) :=
    Fin.ext (by simp)
  rw [h1, ← topCof_zeta P (Fin.last n), P.zeta_last]

theorem ellAt_xi {n : ℕ} (P : Profile n) (i : Fin (n + 1)) :
    ellAt P (P.xi i) = adjugate (jtMatrix P 0) (Fin.last n) i := by
  unfold ellAt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg (fun h => hj (P.xi_strictAnti.injective h))]
  · simp

theorem winMinor_agree {n m : ℕ} (P : Profile n) (hm : m ≤ n) {T r : ℤ} (hr : P.xi 0 ≤ T + r - 1 + 1)
    (hcol : ∀ j : Fin (n + 1), j.val < m → T < P.zeta j) (i : Fin (m + 1))
    (f g : Lambda →+* FractionRing Lambda) (hfg : ∀ m, m < r → f (hh m) = g (hh m)) :
    f (winMinor P hm i) = g (winMinor P hm i) := by
  unfold winMinor
  have hM : f.mapMatrix ((winMat P hm).submatrix i.succAbove id) =
      g.mapMatrix ((winMat P hm).submatrix i.succAbove id) := by
    ext a c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, winMat,
      Matrix.of_apply, id_eq]
    apply hfg
    have h1 : P.xi (Fin.castLE (by omega) (Fin.succAbove i a)) ≤ P.xi 0 :=
      P.xi_strictAnti.antitone (Fin.zero_le _)
    have h2 := hcol (Fin.castLE (by omega) c) (by simp only [Fin.coe_castLE]; exact c.isLt)
    omega
  have e1 := RingHom.map_det f ((winMat P hm).submatrix i.succAbove id)
  have e2 := RingHom.map_det g ((winMat P hm).submatrix i.succAbove id)
  simp only [map_mul, map_pow, map_neg, map_one, e1, e2, hM]

section Obs

variable {μ : MarkedInner} (hl0 : μ.IsLegal) (hd : μ.case = .d)
  {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
  (hsp3 : 3 ≤ span V) (hspan : span V = span V')
include hl0 hd hV hV' hsp3 hspan

set_option maxHeartbeats 1600000 in
theorem obs_identity {n : ℕ} {P P' : Profile n} (hP : cellProfile (μ.compose V) = ⟨n, P⟩)
    (hP' : cellProfile (μ.compose V') = ⟨n, P'⟩)
    (hrowS : cellSchur (emptyRow (μ.compose V)) = cellSchur (emptyRow (μ.compose V')))
    (hS : cellSchur (μ.compose V) = cellSchur (μ.compose V')) :
    ∃ W : ℤ → Lambda,
      (∀ b ∈ obsI μ, W b ≠ 0 ∧ ∀ f g : Lambda →+* FractionRing Lambda,
          (∀ m, m < μ.period → f (hh m) = g (hh m)) → f (W b) = g (W b)) ∧
      ∑ b ∈ obsI μ, W b * (rowRep P ((span (μ.compose V) : ℤ) + b - μ.period) -
          rowRep P' ((span (μ.compose V) : ℤ) + b - μ.period)) = 0 := by
  classical
  have hsp3' : 3 ≤ span V' := hspan ▸ hsp3
  have hl := legalNonempty_of_d hl0 hd
  have hE := hl0.isConnectedSkew_compose hV
  have hE' := hl0.isConnectedSkew_compose hV'
  have hNE := span_E_eq hl0 hd hV hV' hsp3 hspan
  have hNEz : (span (μ.compose V) : ℤ) = span (μ.compose V') := by exact_mod_cast hNE
  have hN : P.xi 0 = (span (μ.compose V) : ℤ) := (xi_zero_profile hE hP).symm
  have hN' : P'.xi 0 = (span (μ.compose V) : ℤ) := by
    rw [hNEz]; exact (xi_zero_profile hE' hP').symm
  have hrN : ((μ.period.toNat : ℕ) : ℤ) = μ.period := period_toNat hl0
  set k := obsK μ (span V) with hkdef
  have hk' : obsK μ (span V') = k := by rw [← hspan]
  -- the window of `E`
  obtain ⟨m, hm, hrow, hcol, hcard⟩ := mixedG_window_wire hl0 hV hsp3 hd hP
  set T : ℤ := (span (μ.compose V) : ℤ) - μ.period with hT
  obtain ⟨agX, agZ⟩ := window_agree hl0 hd hV hV' hsp3 hspan hP hP'
  obtain ⟨agX', agZ'⟩ := window_agree hl0 hd hV' hV hsp3' hspan.symm hP' hP
  rw [← hNEz] at agX' agZ'
  have hbX : betaX (μ.compose V) = Finset.univ.image P.xi := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaX_profile hP x
  have hlt : ∀ i : Fin (n + 1), T < P.xi i ↔ i.val < m + 1 := fun i => by
    rw [lt_iff_val_lt_card P.xi_strictAnti T i, ← hbX, hcard]
  have hrow' : ∀ i : Fin (n + 1), m + 1 ≤ i.val → P'.xi i ≤ T := fun i hi => by
    by_contra hn
    have h1 := agX' i (not_le.mp hn)
    have h2 := (hlt i).mp (by rw [← h1]; exact not_le.mp hn)
    omega
  have hcol' : ∀ j : Fin (n + 1), j.val < m → T < P'.zeta j := fun j hj => by
    rw [← agZ j (hcol j hj)]; exact hcol j hj
  have hmat : winMat P hm = winMat P' hm := by
    ext a b
    simp only [winMat, Matrix.of_apply]
    have h1 := agX (Fin.castLE (by omega) a) ((hlt _).mpr (by simp only [Fin.coe_castLE]; exact a.isLt))
    have h2 := agZ (Fin.castLE (by omega) b) (hcol _ (by simp only [Fin.coe_castLE]; exact b.isLt))
    rw [h1, h2]
  have hmin : ∀ i, winMinor P hm i = winMinor P' hm i := fun i => by
    unfold winMinor; rw [hmat]
  -- the corner cofactor
  have hsch : P.schur = P'.schur := by
    have := hS
    rw [cellSchur_of_isConnectedSkew hE, cellSchur_of_isConnectedSkew hE', hP, hP'] at this
    exact this
  have hα : winEll P hm 0 = winEll P' hm 0 := by
    rw [winEll_zero_eq, winEll_zero_eq]
    exact topCof_zero_eq (by rw [hN, hN']) hsch
  have hα0 : winEll P hm 0 ≠ 0 := by
    rw [winEll_zero_eq]
    exact (topCof_ne_zero_iff P 0).mpr ⟨Fin.last n, P.zeta_last⟩
  -- the window cofactors
  have hcof := window_cofactor P hm T hrow hcol
  have hcof' := window_cofactor P' hm T hrow' hcol'
  -- the rows of the observable
  have hex : ∀ b ∈ obsI μ, ∃ i : Fin (m + 1),
      P.xi (Fin.castLE (by omega) i) = b + (k : ℤ) * μ.period := by
    intro b hb
    obtain ⟨hx1, hx2⟩ := obs_mem_window hl0 hd hV hsp3 hb
    obtain ⟨i, hi⟩ := (mem_betaX_profile hP _).mp hx1
    have : i.val < m + 1 := (hlt i).mp (by rw [hi]; exact hx2)
    exact ⟨⟨i.val, this⟩, by rw [← hi]; rfl⟩
  choose! idx hidx using hex
  refine ⟨fun b => winMinor P hm (idx b), fun b hb => ⟨?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (window_det_ne_zero P hm _)
  · intro f g hfg
    refine winMinor_agree P hm (by rw [hN]; omega) hcol _ f g hfg
  · -- the sum
    set Q : Profile n → ℤ → Lambda := fun Pr b =>
      rowRep Pr ((span (μ.compose V) : ℤ) + b - μ.period) with hQ
    have hinner : ∀ (Pr : Profile n) (b : ℤ),
        ∑ y, hh ((span (μ.compose V) : ℤ) + b - μ.period - Pr.zeta y) *
          adjugate (jtMatrix Pr 0) y 0 = Q Pr b := fun Pr b => by
      rw [hQ]; simp only
      rw [rowRep_eq_adj, jtMatrix_zero_eq_jtA]
    have hpen := mixedG_pencil hl0 hV hsp3 hd hP k
    have hpen' := mixedG_pencil hl0 hV' hsp3' hd hP' k
    rw [hrN] at hpen hpen'
    rw [← hNEz] at hpen'
    simp only [hinner] at hpen hpen'
    rw [hrowS] at hpen
    have hG : ∑ b ∈ Finset.Icc (1 : ℤ) μ.period, ellAt P (b + (k : ℤ) * μ.period) * Q P b =
        ∑ b ∈ Finset.Icc (1 : ℤ) μ.period, ellAt P' (b + (k : ℤ) * μ.period) * Q P' b := by
      have := hpen.symm.trans hpen'
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) this
    set w0 := winMinor P hm 0 with hw0
    -- the term identity
    have hterm : ∀ Pr : Profile n, ∀ (hrw : ∀ i : Fin (n + 1), m + 1 ≤ i.val → Pr.xi i ≤ T)
        (hcl : ∀ j : Fin (n + 1), j.val < m → T < Pr.zeta j)
        (hag : ∀ i : Fin (m + 1), Pr.xi (Fin.castLE (by omega) i) =
          P.xi (Fin.castLE (by omega) i))
        (hm0 : winMinor Pr hm 0 = w0) (hmi : ∀ i, winMinor Pr hm i = winMinor P hm i)
        (hαa : winEll Pr hm 0 = winEll P hm 0)
        (hz : ∀ b ∈ Finset.Icc (1 : ℤ) μ.period, b ∉ obsI μ →
          ellAt Pr (b + (k : ℤ) * μ.period) * Q Pr b = 0),
        w0 * ∑ b ∈ Finset.Icc (1 : ℤ) μ.period, ellAt Pr (b + (k : ℤ) * μ.period) * Q Pr b =
          winEll P hm 0 * ∑ b ∈ obsI μ, winMinor P hm (idx b) * Q Pr b := by
      intro Pr hrw hcl hag hm0 hmi hαa hz
      have hcf := window_cofactor Pr hm T hrw hcl
      rw [Finset.mul_sum]
      have hsub : obsI μ ⊆ Finset.Icc (1 : ℤ) μ.period := fun b hb => by
        obtain ⟨h1, h2, -⟩ := obsI_props hl0 hb
        exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
      have : ∀ b ∈ Finset.Icc (1 : ℤ) μ.period,
          w0 * (ellAt Pr (b + (k : ℤ) * μ.period) * Q Pr b) =
            if b ∈ obsI μ then winEll P hm 0 * (winMinor P hm (idx b) * Q Pr b) else 0 := by
        intro b hb
        by_cases hbI : b ∈ obsI μ
        · rw [if_pos hbI]
          have h1 : ellAt Pr (b + (k : ℤ) * μ.period) = winEll Pr hm (idx b) := by
            rw [← hidx b hbI, ← hag (idx b), ellAt_xi]
            rfl
          have h2 := hcf (idx b)
          rw [hm0, hmi, hαa] at h2
          rw [h1, ← mul_assoc, mul_comm w0, h2]
          ring
        · rw [if_neg hbI, hz b hb hbI, mul_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      exact (Finset.mul_sum _ _ _).symm
    have hzP : ∀ b ∈ Finset.Icc (1 : ℤ) μ.period, b ∉ obsI μ →
        ellAt P (b + (k : ℤ) * μ.period) * Q P b = 0 := fun b hb hbI => by
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      exact obs_term_zero hl0 hd hV hsp3 hP hb1 hb2 hbI
    have hzP' : ∀ b ∈ Finset.Icc (1 : ℤ) μ.period, b ∉ obsI μ →
        ellAt P' (b + (k : ℤ) * μ.period) * Q P' b = 0 := fun b hb hbI => by
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      have := obs_term_zero hl0 hd hV' hsp3' hP' hb1 hb2 hbI
      rw [hk', ← hNEz] at this
      exact this
    have e1 := hterm P hrow hcol (fun i => rfl) rfl (fun i => rfl) rfl hzP
    have e2 := hterm P' hrow' hcol' (fun i => (agX _ ((hlt _).mpr (by simp only [Fin.coe_castLE]; exact i.isLt))).symm) (hmin 0).symm
      (fun i => (hmin i).symm) hα.symm hzP'
    rw [← hG, e1] at e2
    have e3 : winEll P hm 0 * ∑ b ∈ obsI μ, winMinor P hm (idx b) *
        (Q P b - Q P' b) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [e2, sub_self]
    rcases mul_eq_zero.mp e3 with h | h
    · exact absurd h hα0
    · simpa only [hQ] using h

end Obs

end SkewRibbonRecognition
