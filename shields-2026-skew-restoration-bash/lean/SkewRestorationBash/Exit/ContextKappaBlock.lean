/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulPsi
import SkewRestorationBash.Exit.SingleFaithfulKappa
import SkewRestorationBash.Exit.SingleCondensationBoards
import SkewRestorationBash.Exit.ContextKappa

/-!
# The whole of a block is prime to its interior corner

For a block of a board `K` with whole `g = DD (k + u) (k + u + 1) (q + 1)`, the interior corner
`κ_Y = DD (k + u) (k + u + 2) q` is the signed derivative of `g` at its top subscript
\(h_{\rho_{u+q} - \gamma_{u+1}}\), and involves only subscripts below it.  Hence `g ∤ κ_Y` as soon
as `κ_Y ≠ 0`, and `κ_Y ≠ 0` from the connectivity of the board of the block.  No relation between
the span `d` and the positions of the block is assumed: the span is the top subscript.
-/

open scoped Matrix

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod.Response MvPolynomial

/-- **The derivative of a Jacobi–Trudi determinant at its top subscript**, for arbitrary strictly
decreasing lists: it is \((-1)^n\) times the complementary minor of the entry `(0, n)`. -/
theorem pderiv_betaDet_top {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictAnti r) (hc : StrictAnti c)
    (N : ℕ+) (hN : ((N : ℕ) : ℤ) = r 0 - c (Fin.last n)) :
    pderiv N (betaDet r c) =
      (-1) ^ n * betaDet (fun i : Fin n => r i.succ) (fun i : Fin n => c i.castSucc) := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i j : Fin (n + 1) => hh (r i - c j) with hA
  have hcl : ∀ j : Fin (n + 1), c (Fin.last n) ≤ c j := fun j => hc.antitone (Fin.le_last j)
  have hminor : ∀ j : Fin (n + 1),
      pderiv N (A.submatrix Fin.succ j.succAbove).det = 0 := by
    intro j
    apply pderiv_det_eq_zero
    intro i j'
    have h1 : r i.succ < r 0 := hr (Fin.succ_pos i)
    have h2 := hcl (j.succAbove j')
    exact pderiv_hh_of_ne (k := N) (x := r i.succ - c (j.succAbove j')) (by omega)
  have hrow : ∀ j : Fin (n + 1), j ≠ Fin.last n → pderiv N (A 0 j) = 0 := by
    intro j hj
    apply pderiv_hh_of_ne
    have hj' : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) hj
    have := hc hj'
    omega
  have hlast : A 0 (Fin.last n) = X N := by
    simp only [hA, Matrix.of_apply]
    rw [← hN, hh_pnat]
  have hsub : A.submatrix Fin.succ (Fin.last n).succAbove =
      Matrix.of fun i j : Fin n => hh (r i.succ - c j.castSucc) := by
    ext i j
    simp [hA, Fin.succAbove_last]
  change pderiv N A.det = _
  rw [Matrix.det_succ_row_zero, map_sum, Finset.sum_eq_single (Fin.last n)]
  · rw [hlast, Derivation.leibniz, Derivation.leibniz, hminor, hsub]
    simp only [pderiv_X, Pi.single_eq_same, Fin.val_last, smul_eq_mul]
    simp only [betaDet, mul_comm]
    simp
  · intro j _ hj
    rw [Derivation.leibniz, Derivation.leibniz, hminor, hrow j hj]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The complementary minor involves only subscripts below the top one. -/
theorem vars_betaDet_corner {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictAnti r)
    (hc : StrictAnti c) (N : ℕ+) (hN : ((N : ℕ) : ℤ) = r 0 - c (Fin.last n)) :
    (betaDet (fun i : Fin n => r i.succ) (fun i : Fin n => c i.castSucc)).vars ⊆
      rawsBelow (N : ℕ) := by
  refine Gamma.vars_det_subset _ _ (fun i j => ?_)
  refine hh_vars_rawsBelow _ _ ?_
  have h1 : r i.succ < r 0 := hr (Fin.succ_pos i)
  have h2 : c (Fin.last n) ≤ c j.castSucc := hc.antitone (Fin.le_last _)
  change r i.succ - c j.castSucc < ((N : ℕ) : ℤ)
  omega

/-- **The whole of a block is prime to its corner**, on decreasing lists: a nonzero complementary
minor of the top entry is not divisible by the determinant. -/
theorem not_dvd_betaDet_corner {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictAnti r)
    (hc : StrictAnti c) (N : ℕ+) (hN : ((N : ℕ) : ℤ) = r 0 - c (Fin.last n))
    (hne : betaDet (fun i : Fin n => r i.succ) (fun i : Fin n => c i.castSucc) ≠ 0) :
    ¬ betaDet r c ∣ betaDet (fun i : Fin n => r i.succ) (fun i : Fin n => c i.castSucc) := by
  intro hdvd
  have hd : pderiv N (betaDet r c) ≠ 0 := by
    rw [pderiv_betaDet_top r c hr hc N hN]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne
  have hgd : 1 ≤ (betaDet r c).degreeOf N := Faithful.one_le_degreeOf_of_pderiv_ne_zero N hd
  have hdeg : (betaDet (fun i : Fin n => r i.succ) (fun i : Fin n => c i.castSucc)).degreeOf N
      = 0 :=
    Faithful.degreeOf_eq_zero_of_notMem_vars fun hm =>
      notMem_rawsBelow N (N : ℕ) le_rfl (vars_betaDet_corner r c hr hc N hN hm)
  exact hne (Faithful.eq_zero_of_dvd_of_degreeOf N hgd hdeg hdvd)

/-- A connected board, read on its increasing lists: each column lies at most at the row just
below its partner. -/
theorem colSeq_le_rowSeq_pred {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) : colSeq D p ≤ rowSeq D (p - 1) := by
  have h := hD.2 ⟨n - p, by omega⟩ (by change n - p + 1 < n + 1; omega)
  rw [colSeq_apply D p (by omega), rowSeq_apply D (p - 1) (by omega)]
  exact h.trans_eq (congrArg D.row (Fin.ext (by change n - p + 1 = n - (p - 1); omega)))

theorem betaDet_rev {n : ℕ} (X Y : Fin n → ℤ) :
    betaDet (fun i => X (Fin.rev i)) (fun i => Y (Fin.rev i)) = betaDet X Y := by
  unfold betaDet
  have : (Matrix.of fun i j : Fin n => hh (X (Fin.rev i) - Y (Fin.rev j))) =
      (Matrix.of fun i j : Fin n => hh (X i - Y j)).submatrix Fin.revPerm Fin.revPerm := by
    ext i j; simp
  rw [this, Matrix.det_submatrix_equiv_self]

variable {u q wK : ℕ}

/-- **The whole of a block is prime to its interior corner.**  For a board `K` whose block board
`Q` is connected, the whole `g` of the block (a prime) does not divide the corner
`DD (k + u) (k + u + 2) q`: that corner is nonzero, and it is the complementary minor of the top
subscript of `g`. -/
theorem not_dvd_kappa_block (K : BetaDiagram (u + q + wK + 1 + 1))
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hQc : (qBoard K hrc).Connected) {g : Lambda} (hg : Prime g)
    (hgf : g = DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 1)) (q + 1)) :
    ¬ g ∣ DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) 0 = 1 := by
      rw [DD_eq_betaDet]; unfold betaDet; simp
    rw [this]; exact hg.not_dvd_one
  set ρ := rowSeq K with hρ
  set γ := colSeq K with hγ
  have hρlt : ∀ a b, a < b → b < u + q + wK + 2 → ρ a < ρ b := fun a b hab hb => rowSeq_lt K hab hb
  have hγlt : ∀ a b, a < b → b < u + q + wK + 2 → γ a < γ b := fun a b hab hb => colSeq_lt K hab hb
  -- the decreasing lists of the block
  let r : Fin (q + 1) → ℤ := fun i => ρ ((Fin.rev i : Fin (q + 1)).val + u)
  let c : Fin (q + 1) → ℤ := fun i => γ ((Fin.rev i : Fin (q + 1)).val + (u + 1))
  have hr : StrictAnti r := fun i j hij => hρlt _ _ (by
    have := Fin.rev_lt_rev.mpr hij
    have := Fin.lt_def.mp this
    omega) (by have := (Fin.rev i : Fin (q + 1)).isLt; omega)
  have hc : StrictAnti c := fun i j hij => hγlt _ _ (by
    have := Fin.rev_lt_rev.mpr hij
    have := Fin.lt_def.mp this
    omega) (by have := (Fin.rev i : Fin (q + 1)).isLt; omega)
  have hgb : g = betaDet r c := by
    rw [hgf, DD_eq_betaDet]
    exact (betaDet_rev (fun k : Fin (q + 1) => ρ (k.val + u))
      (fun k : Fin (q + 1) => γ (k.val + (u + 1)))).symm
  have hκb : DD hh ρ γ (fun k => k + u) (fun k => k + (u + 2)) q =
      betaDet (fun i : Fin q => r i.succ) (fun i : Fin q => c i.castSucc) := by
    rw [DD_eq_betaDet, ← betaDet_rev]
    congr 1
    · funext i
      simp only [r, Fin.val_rev, Fin.val_succ]
      congr 1; omega
    · funext i
      simp only [c, Fin.val_rev, Fin.val_castSucc]
      congr 1; omega
  -- nonvanishing of the corner, from the connectivity of the block board
  have hne : DD hh ρ γ (fun k => k + u) (fun k => k + (u + 2)) q ≠ 0 := by
    refine Faithful.DD_ne_zero_of_board ρ γ u (u + 2) q (fun i : Fin (q + 1) => ρ (i.val + u))
      (fun j : Fin (q + 1) => γ (j.val + (u + 1))) ?_ ?_ ?_ ?_ ?_
    · intro a b hab
      exact hρlt _ _ (by have := Fin.lt_def.mp hab; omega) (by have := b.isLt; omega)
    · intro a b hab
      exact hγlt _ _ (by have := Fin.lt_def.mp hab; omega) (by have := b.isLt; omega)
    · refine ⟨by omega, fun p hp => ?_⟩
      have hpq : p.val ≤ q := Nat.lt_succ_iff.mp p.isLt
      have h1 := colSeq_le_rowSeq_pred (qBoard K hrc) hQc hp (by omega)
      rw [qBoard_colSeq K hrc p.val (by omega), qBoard_rowSeq K hrc (p.val - 1) (by omega)] at h1
      have hs : selS u q (p.val - 1) = p.val - 1 + u := by unfold selS; split_ifs <;> omega
      rw [hs] at h1
      change colSeq K (p.val + (u + 1)) ≤ rowSeq K (p.val - 1 + u)
      have e : p.val + u + 1 = p.val + (u + 1) := by omega
      rw [e] at h1
      omega
    · intro i; rfl
    · intro j
      congr 1; simp only [Fin.val_succ]; omega
  rw [hκb] at hne ⊢
  rw [hgb]
  have hpos : 0 < r 0 - c (Fin.last q) := by
    have h1 : γ (u + q) < ρ (u + q) := colSeq_lt_rowSeq K (k := u + q) (by omega)
    have h2 : γ (u + 1) ≤ γ (u + q) := by
      rcases Nat.eq_or_lt_of_le (show u + 1 ≤ u + q by omega) with h | h
      · rw [h]
      · exact (hγlt _ _ h (by omega)).le
    simp only [r, c, Fin.rev_zero, Fin.rev_last, Fin.val_last, Fin.val_zero]
    rw [show q + u = u + q by omega, show 0 + (u + 1) = u + 1 by omega]
    omega
  exact not_dvd_betaDet_corner r c hr hc ⟨(r 0 - c (Fin.last q)).toNat, by omega⟩
    (by simp only [PNat.mk_coe]; omega) hne

/-- The interior corner `κ_Y` of the selected block is nonzero. -/
theorem kappaY_ne_zero (K : BetaDiagram (u + q + wK + 1 + 1))
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hQc : (qBoard K hrc).Connected) :
    DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q ≠ 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [DD_eq_betaDet]; unfold betaDet; simp
  have hρlt : ∀ a b, a < b → b < u + q + wK + 2 → rowSeq K a < rowSeq K b :=
    fun a b hab hb => rowSeq_lt K hab hb
  have hγlt : ∀ a b, a < b → b < u + q + wK + 2 → colSeq K a < colSeq K b :=
    fun a b hab hb => colSeq_lt K hab hb
  refine Faithful.DD_ne_zero_of_board (rowSeq K) (colSeq K) u (u + 2) q
    (fun i : Fin (q + 1) => rowSeq K (i.val + u)) (fun j : Fin (q + 1) => colSeq K (j.val + (u + 1)))
    ?_ ?_ ?_ ?_ ?_
  · intro a b hab
    exact hρlt _ _ (by have := Fin.lt_def.mp hab; omega) (by have := b.isLt; omega)
  · intro a b hab
    exact hγlt _ _ (by have := Fin.lt_def.mp hab; omega) (by have := b.isLt; omega)
  · refine ⟨by omega, fun p hp => ?_⟩
    have hpq : p.val ≤ q := Nat.lt_succ_iff.mp p.isLt
    have h1 := colSeq_le_rowSeq_pred (qBoard K hrc) hQc hp (by omega)
    rw [qBoard_colSeq K hrc p.val (by omega), qBoard_rowSeq K hrc (p.val - 1) (by omega)] at h1
    have hs : selS u q (p.val - 1) = p.val - 1 + u := by unfold selS; split_ifs <;> omega
    rw [hs] at h1
    change colSeq K (p.val + (u + 1)) ≤ rowSeq K (p.val - 1 + u)
    have e : p.val + u + 1 = p.val + (u + 1) := by omega
    rw [e] at h1
    omega
  · intro i; rfl
  · intro j
    congr 1; simp only [Fin.val_succ]; omega

end Bridge

end SkewRestorationBash
