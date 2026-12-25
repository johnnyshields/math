/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/RowCap/Inverse.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.RowCap.Prefix
import SkewCofactorIndependence.Base.GeneratorMonomials

/-!
# Inversion of a positive row-cap ratio

The first row is read from the squared-index valuation. The residual initial form
then recovers one flag pair at a time, and a zero residual detects the exact end.
This formalizes `sc:row-cap-inverse`.
-/

namespace SkewCoframeRigidity.RowCap

open SkewCofactorIndependence

/-- The negative Laurent exponent identifies the middle index, and the largest
positive exponent identifies the last. The zero index contributes no exponent. -/
theorem decode_laurent {e a f e' a' f' : ℤ}
    (he : 0 ≤ e) (hea : e < a) (haf : a < f)
    (he' : 0 ≤ e') (hea' : e' < a') (haf' : a' < f')
    (h : toFrac (complete e) * toFrac (complete f) / toFrac (complete a) =
      toFrac (complete e') * toFrac (complete f') / toFrac (complete a')) :
    a = a' ∧ e = e' ∧ f = f' := by
  have hn (b : ℤ) (hb : 0 ≤ b) : toFrac (complete b) ≠ 0 :=
    toFrac_ne_zero.mpr ((complete_ne_zero_iff b).2 hb)
  have hpoly : (complete e * complete f) * complete a' =
      (complete e' * complete f') * complete a := by
    apply toFrac_injective
    simpa only [map_mul] using (div_eq_div_iff (hn a (by omega)) (hn a' (by omega))).mp h
  have hbase : (Base.complete e * Base.complete f) * Base.complete a' =
      (Base.complete e' * Base.complete f') * Base.complete a := by
    apply integerLift_injective
    simpa only [map_mul, complete] using hpoly
  have hnat (b : ℤ) (hb : 0 ≤ b) : Base.complete b = Base.complete (b.toNat : ℤ) :=
    congrArg Base.complete (Int.toNat_of_nonneg hb).symm
  rw [hnat e he, hnat f (by omega), hnat a' (by omega),
    hnat e' he', hnat f' (by omega), hnat a (by omega)] at hbase
  simp only [Base.complete_eq_monomial_index, MvPolynomial.monomial_mul_monomial, one_mul]
    at hbase
  have hexp := (MvPolynomial.monomial_left_injective (show (1 : ℤ) ≠ 0 by decide)) hbase
  have hsigned : Base.exchangeExponent f.toNat a.toNat e.toNat =
      Base.exchangeExponent f'.toNat a'.toNat e'.toNat := by
    ext i
    by_cases hi : i = 0
    · subst i
      have hzero (b : ℕ) : Base.laurentIndexExponent b 0 = 0 := by
        by_cases hb : b = 0 <;> simp [Base.laurentIndexExponent_apply, hb]
      simp only [Base.exchangeExponent, Finsupp.add_apply, Finsupp.sub_apply,
        hzero, add_zero, sub_zero]
    · let p : ℕ+ := ⟨i, Nat.pos_of_ne_zero hi⟩
      have hbridge (b : ℕ) : (Base.completeIndexExponent b p : ℤ) =
          Base.laurentIndexExponent b i := by
        simp only [Base.completeIndexExponent_apply, Base.laurentIndexExponent_apply,
          show p.val = i from rfl]
        by_cases hbi : b = i
        · subst b
          simp [hi]
        · by_cases hb : b = 0 <;> simp [hb, hbi, Ne.symm hi]
      have hpoint := congrArg (fun s : ℕ+ →₀ ℕ => (s p : ℤ)) hexp
      simp only [Finsupp.add_apply, Nat.cast_add] at hpoint
      simp only [Base.exchangeExponent, Finsupp.add_apply, Finsupp.sub_apply, ← hbridge]
      omega
  obtain ⟨ha, heq, hf⟩ := Base.exchangeExponent_injective
    (by omega : a.toNat < f.toNat) (by omega : e.toNat < a.toNat)
    (by omega : a'.toNat < f'.toNat) (by omega : e'.toNat < a'.toNat) hsigned
  exact ⟨by omega, by omega, by omega⟩

namespace Flags

private theorem first_row_eq {n m : ℕ} (J : Flags n) (L : Flags m) {c : ℤ}
    (hc : 0 < c) (h : J.ratio c = L.ratio c) : J.x 0 = L.x 0 := by
  have hv := congrArg fracVal h
  rw [J.fracVal_ratio hc, L.fracVal_ratio hc] at hv
  have hr : (c : ℝ) ^ 2 + 2 * (c : ℝ) * (J.x 0 : ℝ) =
      (c : ℝ) ^ 2 + 2 * (c : ℝ) * (L.x 0 : ℝ) := WithTop.coe_injective hv
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hscale : 2 * (c : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hcR.ne'
  have hxR : (J.x 0 : ℝ) = (L.x 0 : ℝ) :=
    mul_left_cancel₀ hscale (add_left_cancel hr)
  exact_mod_cast hxR

/-- Equal initial forms of two prefix residuals extend a common prefix by the same pair. -/
theorem prefix_succ_of_initial_eq {n m k : ℕ} (J : Flags n) (L : Flags m) {c : ℤ}
    (hc : 0 < c) (hn : k < n) (hm : k < m)
    (hp : J.prefix k hn.le = L.prefix k hm.le)
    (hinit : fracInitial (J.ratio c - (J.prefix k hn.le).ratio c) =
      fracInitial (L.ratio c - (L.prefix k hm.le).ratio c)) :
    J.prefix (k + 1) (Nat.succ_le_of_lt hn) = L.prefix (k + 1) (Nat.succ_le_of_lt hm) := by
  have hfactor : J.prefixFactor c k hn.le = L.prefixFactor c k hm.le := by
    change (J.prefix k hn.le).factor c = (L.prefix k hm.le).factor c
    rw [hp]
  have hlead := (J.prefix_residual hc hn).2
  rw [hinit, (L.prefix_residual hc hm).2, ← hfactor] at hlead
  have hmon := mul_left_cancel₀ (J.prefixFactor_ne_zero c hc k hn.le) hlead.symm
  let iJ : Fin (n + 1) := ⟨k, by omega⟩
  let jJ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let iL : Fin (m + 1) := ⟨k, by omega⟩
  let jL : Fin (m + 1) := ⟨k + 1, by omega⟩
  change toFrac (complete (J.x iJ - J.y jJ)) * toFrac (complete (J.x jJ - J.y iJ)) /
      toFrac (complete (J.x jJ - J.y jJ)) =
    toFrac (complete (L.x iL - L.y jL)) * toFrac (complete (L.x jL - L.y iL)) /
      toFrac (complete (L.x jL - L.y jL)) at hmon
  have heJ : J.y jJ ≤ J.x iJ := J.adjacent ⟨k, hn⟩
  have heL : L.y jL ≤ L.x iL := L.adjacent ⟨k, hm⟩
  have hxJ : J.x iJ < J.x jJ := J.x_strictMono (show iJ < jJ from Nat.lt_succ_self k)
  have hxL : L.x iL < L.x jL := L.x_strictMono (show iL < jL from Nat.lt_succ_self k)
  have hyJ : J.y iJ < J.y jJ := J.y_strictMono (show iJ < jJ from Nat.lt_succ_self k)
  have hyL : L.y iL < L.y jL := L.y_strictMono (show iL < jL from Nat.lt_succ_self k)
  obtain ⟨ha, _, hf⟩ := decode_laurent (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hmon
  have hy : J.y iJ = L.y iL := congrArg (fun P : Flags k => P.y (Fin.last k)) hp
  have hxnext : J.x jJ = L.x jL := by omega
  have hynext : J.y jJ = L.y jL := by omega
  apply ext_xy
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hxnext
    · exact congrArg (fun P : Flags k => P.x j) hp
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hynext
    · exact congrArg (fun P : Flags k => P.y j) hp

private theorem prefix_eq_succ {n m k : ℕ} (J : Flags n) (L : Flags m) {c : ℤ}
    (hc : 0 < c) (h : J.ratio c = L.ratio c) (hn : k < n) (hm : k < m)
    (hp : J.prefix k hn.le = L.prefix k hm.le) :
    J.prefix (k + 1) (Nat.succ_le_of_lt hn) = L.prefix (k + 1) (Nat.succ_le_of_lt hm) :=
  J.prefix_succ_of_initial_eq L hc hn hm hp (by rw [h, hp])

/-- A fixed positive row-cap ratio determines both normalized flag lists, including
where the lists end (`sc:row-cap-inverse`). -/
theorem ratio_injective {n m : ℕ} (J : Flags n) (L : Flags m) {c : ℤ} (hc : 0 < c)
    (h : J.ratio c = L.ratio c) : J.SameFlags L := by
  have hp (k : ℕ) (hn : k ≤ n) (hm : k ≤ m) : J.prefix k hn = L.prefix k hm := by
    induction k with
    | zero =>
        apply ext_xy
        · intro i
          have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
          subst i
          exact first_row_eq J L hc h
        · intro i
          have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
          subst i
          exact J.y_zero.trans L.y_zero.symm
    | succ k ih =>
        have hn' : k < n := by omega
        have hm' : k < m := by omega
        exact prefix_eq_succ J L hc h hn' hm' (ih hn'.le hm'.le)
  have hlength : n = m := by
    rcases lt_trichotomy n m with hnm | hnm | hmn
    · exfalso
      have hp' : J = L.prefix n hnm.le := J.prefix_self.symm.trans (hp n le_rfl hnm.le)
      apply (L.prefix_residual hc hnm).1
      rw [← hp', h, sub_self]
    · exact hnm
    · exfalso
      have hp' : J.prefix m hmn.le = L := (hp m hmn.le le_rfl).trans L.prefix_self
      apply (J.prefix_residual hc hmn).1
      rw [hp', h, sub_self]
  subst m
  have hJL : J = L := by simpa only [prefix_self] using hp n le_rfl le_rfl
  subst L
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

private theorem y_nonneg {n : ℕ} (J : Flags n) (j : Fin (n + 1)) : 0 ≤ J.y j := by
  simpa only [J.y_zero] using J.y_strictMono.monotone (Fin.zero_le j)

private theorem board_vars_bound {n : ℕ} (J : Flags n) {y : Fin (n + 1) → ℤ} {b : ℤ}
    (hy : ∀ j, b ≤ y j) {v : ℕ+} (hv : v ∈ (board J.x y).det.vars) :
    (v.val : ℤ) ≤ J.x (Fin.last n) - b := by
  by_contra! htop
  refine not_mem_vars_det (board J.x y) v (fun i j => ?_) hv
  change v ∉ (complete (J.x i - y j)).vars
  rw [mem_vars_complete_iff]
  have hi := J.x_strictMono.monotone (Fin.le_last i)
  have hj := hy j
  omega

private theorem top_add_pos {n : ℕ} (J : Flags n) {c : ℤ} (hc : 0 < c) :
    0 < J.x (Fin.last n) + c :=
  add_pos (J.x_zero_pos.trans_le (J.x_strictMono.monotone (Fin.zero_le _))) hc

/-- The index of the forced entry in the last row. -/
def capTopIndex {n : ℕ} (J : Flags n) (c : ℤ) (hc : 0 < c) : ℕ+ :=
  ⟨(J.x (Fin.last n) + c).toNat, by have := J.top_add_pos hc; omega⟩

theorem capTopIndex_val {n : ℕ} (J : Flags n) (c : ℤ) (hc : 0 < c) :
    ((J.capTopIndex c hc).val : ℤ) = J.x (Fin.last n) + c :=
  Int.toNat_of_nonneg (J.top_add_pos hc).le

private theorem cap_top_derivative_ne_zero {n : ℕ} (J : Flags n) {c : ℤ} (hc : 0 < c) :
    MvPolynomial.pderiv (J.capTopIndex c hc) (J.cap c) ≠ 0 := by
  let v := J.capTopIndex c hc
  let M := board J.x (capCols J.y c)
  have hv : (v.val : ℤ) = J.x (Fin.last n) + c := J.capTopIndex_val c hc
  have hminor (i : Fin (n + 1)) :
      MvPolynomial.pderiv v (M.submatrix i.succAbove Fin.succ).det = 0 := by
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    apply not_mem_vars_det
    intro a b
    change v ∉ (complete (J.x (i.succAbove a) - capCols J.y c b.succ)).vars
    rw [mem_vars_complete_iff]
    have ha := J.x_strictMono.monotone (Fin.le_last (i.succAbove a))
    have hb := J.y_nonneg b.succ
    simp only [capCols, Fin.succ_ne_zero, ite_false]
    omega
  have hterm (i : Fin (n + 1)) :
      MvPolynomial.pderiv v ((-1 : CompleteRing) ^ (i : ℕ) * M i 0 *
        (M.submatrix i.succAbove Fin.succ).det) =
      (-1 : CompleteRing) ^ (i : ℕ) * MvPolynomial.pderiv v (M i 0) *
        (M.submatrix i.succAbove Fin.succ).det := by
    simp only [MvPolynomial.pderiv_mul, hminor, MvPolynomial.pderiv_pow, map_neg,
      MvPolynomial.pderiv_one, neg_zero, mul_zero, zero_mul, add_zero, zero_add]
  have hbelow (i : Fin n) : MvPolynomial.pderiv v (M i.castSucc 0) = 0 := by
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    change v ∉ (complete (J.x i.castSucc - capCols J.y c 0)).vars
    rw [mem_vars_complete_iff]
    have hi := J.x_strictMono (show i.castSucc < Fin.last n from i.isLt)
    simp [capCols, J.y_zero]
    omega
  have htop : MvPolynomial.pderiv v (M (Fin.last n) 0) = 1 := by
    have hentry : M (Fin.last n) 0 = complete (J.x (Fin.last n) + c) := by
      change complete (J.x (Fin.last n) - capCols J.y c 0) = _
      simp [capCols, J.y_zero, sub_neg_eq_add]
    rw [hentry, complete_of_pos (J.top_add_pos hc)]
    exact MvPolynomial.pderiv_X_self v
  have hdet :
      MvPolynomial.pderiv v M.det =
        (-1 : CompleteRing) ^ n * (board (J.x ∘ Fin.castSucc) (J.y ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_column_zero, map_sum, Fin.sum_univ_castSucc]
    have hboard : M.submatrix (Fin.last n).succAbove Fin.succ =
        board (J.x ∘ Fin.castSucc) (J.y ∘ Fin.succ) := by
      apply Matrix.ext
      intro i j
      change complete (J.x ((Fin.last n).succAbove i) - capCols J.y c j.succ) =
        complete (J.x i.castSucc - J.y j.succ)
      simp only [Fin.succAbove_last, capCols, Fin.succ_ne_zero, ite_false]
    simp_rw [hterm]
    simp only [hbelow, htop, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, Fin.val_last, hboard]
  have hcorner : (board (J.x ∘ Fin.castSucc) (J.y ∘ Fin.succ)).det ≠ 0 := by
    apply board_det_ne_zero
    · exact fun _ _ h => J.x_strictMono h
    · exact fun i j h => J.y_strictMono (show i.succ < j.succ from Nat.succ_lt_succ h)
    · exact J.adjacent
  change MvPolynomial.pderiv v M.det ≠ 0
  rw [hdet]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcorner

/-- The largest dependent generator really occurs in every fraction presentation;
the cap numerator and native denominator exhibit one with no larger generator. -/
theorem ratio_largest_dependent_index {n : ℕ} (J : Flags n) {c : ℤ} (hc : 0 < c) :
    IsGreatest {v : ℕ+ | ∀ p d : CompleteRing, d ≠ 0 →
      toFrac p / toFrac d = J.ratio c → v ∈ p.vars ∪ d.vars} (J.capTopIndex c hc) := by
  let v := J.capTopIndex c hc
  have hv : (v.val : ℤ) = J.x (Fin.last n) + c := J.capTopIndex_val c hc
  have hwhole {w : ℕ+} (hw : w ∈ J.whole.vars) : (w.val : ℤ) ≤ J.x (Fin.last n) := by
    simpa only [sub_zero] using J.board_vars_bound J.y_nonneg hw
  constructor
  · change ∀ p d : CompleteRing, d ≠ 0 →
      toFrac p / toFrac d = J.ratio c → v ∈ p.vars ∪ d.vars
    intro p d hd hratio
    by_contra habsent
    have hp0 : v ∉ p.vars := fun h => habsent (Finset.mem_union.mpr (Or.inl h))
    have hd0 : v ∉ d.vars := fun h => habsent (Finset.mem_union.mpr (Or.inr h))
    have hw0 : v ∉ J.whole.vars := by intro h; have := hwhole h; omega
    have hcross : p * J.whole = J.cap c * d := by
      apply toFrac_injective
      simpa only [map_mul] using
        (div_eq_div_iff (toFrac_ne_zero.mpr hd) (toFrac_ne_zero.mpr J.whole_ne_zero)).mp hratio
    have hderiv := congrArg (fun z : CompleteRing => MvPolynomial.pderiv v z) hcross
    change MvPolynomial.pderiv v (p * J.whole) =
      MvPolynomial.pderiv v (J.cap c * d) at hderiv
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hp0,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hd0,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hw0, zero_mul, mul_zero, add_zero] at hderiv
    exact mul_ne_zero (J.cap_top_derivative_ne_zero hc) hd hderiv.symm
  · intro w hw
    rcases Finset.mem_union.mp (hw (J.cap c) J.whole J.whole_ne_zero rfl) with hcap | hwh
    · have hmin (j : Fin (n + 1)) : -c ≤ capCols J.y c j := by
        have hj := J.y_nonneg j
        by_cases h0 : j = 0
        · subst j
          simp [capCols, J.y_zero]
        · rw [capCols, ite_eq_right h0]
          omega
      have hb := J.board_vars_bound hmin hcap
      change w.val ≤ v.val
      omega
    · have hb := hwhole hwh
      change w.val ≤ v.val
      omega

private theorem row_count_le_top {n : ℕ} (J : Flags n) :
    (n : ℤ) + 1 ≤ J.x (Fin.last n) := by
  have hrow (k : ℕ) (hk : k < n + 1) : (k : ℤ) + 1 ≤ J.x ⟨k, hk⟩ := by
    induction k with
    | zero =>
        have h := J.x_zero_pos
        change (0 : ℤ) + 1 ≤ J.x 0
        omega
    | succ k ih =>
        have hk' : k < n + 1 := by omega
        have hi := ih hk'
        have hindices : (⟨k, hk'⟩ : Fin (n + 1)) < ⟨k + 1, hk⟩ :=
          Nat.lt_succ_self k
        have hlt := J.x_strictMono hindices
        omega
  exact hrow n (Nat.lt_succ_self n)

/-- Any upper bound on the generator indices in an input presentation bounds the
number of reconstruction steps. The sharp index to use is `capTopIndex`. -/
theorem ratio_steps_le {n : ℕ} (J : Flags n) {c B : ℤ} (hc : 0 < c)
    {p d : CompleteRing} (hd : d ≠ 0) (h : toFrac p / toFrac d = J.ratio c)
    (hB : ∀ v ∈ p.vars ∪ d.vars, (v.val : ℤ) ≤ B) : (n : ℤ) + 1 ≤ B - c := by
  have hv := hB _ ((J.ratio_largest_dependent_index hc).1 p d hd h)
  rw [J.capTopIndex_val c hc] at hv
  have := J.row_count_le_top
  omega

end Flags
end SkewCoframeRigidity.RowCap
