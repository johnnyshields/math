/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TailThreeCoeff

/-!
# `hi:tail-endpoints` at `a = C + 3`: the shifted unit is impossible

Under the tail-block form at `a = C + 3`, the two prefix forests agree below `s = C + 1`.  If one
parent carries a unit at `s` and the other a unit at `s + 1`, the first lower defect is `χ` of the
common prefix at `s`, the first upper defect is `-χ` of the reflected fixed tail at `s`, and the
original product forces them equal.  The cross-multiplied identity contradicts the hypotheses on a
prime `g` dividing the tail determinant but neither prefix determinant.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial

/-- **A parent whose prefix has a unit on top.**  The prefix lower coframe is that of the rest of
the prefix with the unit's creation term subtracted, and the prefix determinant is that of the
rest. -/
theorem prefix_unit_decomp {r m : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ} {s : ℤ}
    (h : TailBlock N a I C m) (hm : m < r) (hI0 : I ⟨m, hm⟩ = s) (hC0 : C ⟨m, hm⟩ = s) :
    ∃ (n : ℕ) (Pi Pc : Fin n → ℤ), StrictAnti Pi ∧ StrictAnti Pc ∧ (∀ i, Pc i ≤ Pi i) ∧
      (∀ j, 0 < Pc j) ∧ (∀ i, Pi i < s) ∧ (∀ i, Pc i < s) ∧
      srcR (I ∘ tailIdx r m h.m_le) (C ∘ tailIdx r m h.m_le) =
        srcR Pi Pc - Polynomial.C (srcF Pi Pc s) * Polynomial.X ^ s.toNat ∧
      (jtMatrix (I ∘ tailIdx r m h.m_le) (C ∘ tailIdx r m h.m_le)).det = (jtMatrix Pi Pc).det := by
  obtain ⟨n, hn⟩ : ∃ n, r - m = n + 1 := ⟨r - m - 1, by omega⟩
  let Pi : Fin n → ℤ := fun i => I ⟨m + 1 + i, by omega⟩
  let Pc : Fin n → ℤ := fun i => C ⟨m + 1 + i, by omega⟩
  have hPi : StrictAnti Pi := fun a b hab =>
    h.anti_I (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))
  have hPc : StrictAnti Pc := fun a b hab =>
    h.anti_C (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))
  have hlt : ∀ i : Fin n, Pi i < s := fun i => by
    rw [← hI0]; exact h.anti_I (Fin.mk_lt_mk.mpr (by omega))
  have hltc : ∀ i : Fin n, Pc i < s := fun i => by
    rw [← hC0]; exact h.anti_C (Fin.mk_lt_mk.mpr (by omega))
  have hcons : ∀ (f : Fin r → ℤ) (v : ℤ), f ⟨m, hm⟩ = v →
      ∀ i : Fin (r - m), (f ∘ tailIdx r m h.m_le) i =
        (Fin.cons (α := fun _ => ℤ) v (fun k : Fin n => f ⟨m + 1 + k, by omega⟩))
          (Fin.cast hn i) := by
    intro f v hv i
    obtain ⟨k, hk⟩ := i
    cases k with
    | zero => simpa [tailIdx] using hv
    | succ k =>
      have : (Fin.cast hn ⟨k + 1, hk⟩ : Fin (n + 1)) = Fin.succ ⟨k, by omega⟩ := Fin.ext rfl
      rw [this, Fin.cons_succ]
      simp only [Function.comp_apply, tailIdx]
      congr 1
      ext
      simp only
      omega
  have hRI := hcons I s hI0
  have hRC := hcons C s hC0
  refine ⟨n, Pi, Pc, hPi, hPc, fun i => h.le _, fun j => h.pos _, hlt, hltc, ?_, ?_⟩
  · rw [srcR_congr_fin hn hRI hRC]
    exact srcR_cons_unit hPi hPc (fun i => h.le _) (fun j => h.pos _) hlt
  · have hd := det_cons_unit (I := Pi) (C := Pc) (x := s) hlt
    rw [← hd]
    have : jtMatrix (Fin.cons (α := fun _ => ℤ) s Pi) (Fin.cons (α := fun _ => ℤ) s Pc) =
        (jtMatrix (I ∘ tailIdx r m h.m_le) (C ∘ tailIdx r m h.m_le)).submatrix
          (finCongr hn).symm (finCongr hn).symm := by
      ext i j
      simp only [jtMatrix, Matrix.of_apply, Matrix.submatrix_apply]
      have e1 : ∀ k : Fin (n + 1), Fin.cast hn ((finCongr hn).symm k) = k := fun k => Fin.ext rfl
      rw [hRI ((finCongr hn).symm i), hRC ((finCongr hn).symm j), e1 i, e1 j]
    rw [this, Matrix.det_submatrix_equiv_self]


theorem strictAnti_snoc {m : ℕ} {x : ℤ} {f : Fin m → ℤ} (hf : StrictAnti f) (hx : ∀ i, x < f i) :
    StrictAnti (Fin.snoc (α := fun _ => ℤ) f x) := by
  intro a b hab
  induction b using Fin.lastCases with
  | last =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (lt_irrefl _)
    | cast a => simpa using hx a
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (not_lt.mpr (Fin.le_last _))
    | cast a => simpa using hf (Fin.castSucc_lt_castSucc_iff.mp hab)

set_option maxHeartbeats 800000 in
/-- **The shifted unit is impossible.**  One parent carries a unit at `s = C + 1` and the other a
unit at `s + 1`; the original product forces the bordered Schur complement of the common prefix at
`s` to equal that of the reflected fixed tail; a prime dividing the tail determinant but not the
prefix determinant makes that impossible. -/
theorem shift_contradiction {r m Cc : ℕ} {N : ℤ} {a : ℕ} {IA CA IB CB : Fin r → ℤ} {g : Lambda}
    (hA : TailBlock N a IA CA m) (hB : TailBlock N a IB CB m)
    (hsame : SameTail m IA CA IB CB) (hCa : (a : ℤ) + Cc = N) (ha : a = Cc + 3)
    (hF : srcF IA CA N = srcF IB CB N) (hm : m < r)
    (hAI : IA ⟨m, hm⟩ = (Cc : ℤ) + 1) (hAC : CA ⟨m, hm⟩ = (Cc : ℤ) + 1)
    (hAnoR : ∀ i, IA i ≠ (Cc : ℤ) + 2) (hBnoC : ∀ j, CB j ≠ (Cc : ℤ) + 1)
    (hBI : IB ⟨m, hm⟩ = (Cc : ℤ) + 2) (hBC : CB ⟨m, hm⟩ = (Cc : ℤ) + 2) (hg : Prime g)
    (hgT : g ∣ (jtMatrix (fun i : Fin m => IA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩)
      (fun i : Fin m => CA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩)).det)
    (hgP : ¬ g ∣ (jtMatrix (IA ∘ tailIdx r m hA.m_le) (CA ∘ tailIdx r m hA.m_le)).det) :
    False := by
  have haZ : (a : ℤ) = Cc + 3 := by exact_mod_cast ha
  have hNeq : N = 2 * Cc + 3 := by omega
  have ha1 : 1 ≤ a := by omega
  have hT := tail_srcR_truncEq hA hB hsame hCa hF ha1
  have hL := tail_srcL_truncEq hA hB hsame hCa
  have hprod := srcF_eq_product_truncEq hA.anti_I hA.anti_C hA.le hA.pos hA.top hB.anti_I
    hB.anti_C hB.le hB.pos hB.top hF (q := Cc + 2) (by omega)
  have hkey := coeff_mul_sub_of_truncEq (A := srcR IA CA) (A' := srcR IB CB)
    (B := srcL IA CA N) (B' := srcL IB CB N) (s := Cc + 1) (by omega) hT hL
    (srcR_coeff_zero hA.pos) (srcL_coeff_zero_of_top hA.top)
  have h0 : ((srcR IB CB) * (srcL IB CB N)).coeff (Cc + 1) =
      ((srcR IA CA) * (srcL IA CA N)).coeff (Cc + 1) := (hprod (Cc + 1) (by omega)).symm
  rw [h0, sub_self] at hkey
  -- the lower defect
  have hRB : (srcR IB CB).coeff (Cc + 1) = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := (srcR_coeff_ne_zero_iff hB.anti_I hB.anti_C hB.le hB.pos (u := Cc + 1)
      (by omega)).mp hne
    exact hBnoC j (by rw [hj]; push_cast; ring)
  obtain ⟨n, Pi, Pc, hPi, hPc, hlePc, hposPc, hltPi, hltPc, hRpre, hdet⟩ :=
    prefix_unit_decomp hA hm hAI hAC
  have hp := tail_srcR_prefix_truncEq hA ha1 (Cc + 1) (by omega)
  have hRA : (srcR IA CA).coeff (Cc + 1) = -srcF Pi Pc ((Cc : ℤ) + 1) := by
    rw [hp, hRpre, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hts : ((Cc : ℤ) + 1).toNat = Cc + 1 := by omega
    rw [hts, if_pos rfl]
    have h0' : (srcR Pi Pc).coeff (Cc + 1) = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := (srcR_coeff_ne_zero_iff hPi hPc hlePc hposPc (u := Cc + 1)
        (by omega)).mp hne
      have := hltPc j
      push_cast at hj
      omega
    rw [h0']
    ring
  -- the upper defect
  have hLA : (srcL IA CA N).coeff (Cc + 1) = 0 :=
    srcL_coeff_eq_zero_of_no_row hA.top (by omega) (fun i hi => hAnoR i (by push_cast at hi; omega))
  let It : Fin m → ℤ := fun i => IA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩
  let Ct : Fin m → ℤ := fun i => CA ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩
  have hIt : StrictAnti It := fun a b hab =>
    hA.anti_I (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))
  have hCt : StrictAnti Ct := fun a b hab =>
    hA.anti_C (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))
  have hlet : ∀ i, Ct i ≤ It i := fun i => hA.le _
  have hpost : ∀ j, 0 < Ct j := fun j => hA.pos _
  have htopt : ∀ i, It i < N := fun i => hA.top _
  have hxI : ∀ i, (Cc : ℤ) + 2 < It i := fun i => by
    have := hA.tail_rows ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩ i.isLt; simp only [It]; omega
  have hxC : ∀ i, (Cc : ℤ) + 2 < Ct i := fun i => by
    have := hA.tail_cols ⟨i, lt_of_lt_of_le i.isLt hA.m_le⟩ i.isLt; simp only [Ct]; omega
  have hIQ := strictAnti_snoc hIt hxI
  have hCQ := strictAnti_snoc hCt hxC
  have hleQ : ∀ i, (Fin.snoc (α := fun _ => ℤ) Ct ((Cc : ℤ) + 2) : Fin (m + 1) → ℤ) i ≤
      (Fin.snoc (α := fun _ => ℤ) It ((Cc : ℤ) + 2) : Fin (m + 1) → ℤ) i := by
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hlet i
  have hINQ : ∀ i, (Fin.snoc (α := fun _ => ℤ) It ((Cc : ℤ) + 2) : Fin (m + 1) → ℤ) i < N := by
    intro i
    induction i using Fin.lastCases with
    | last => simp; omega
    | cast i => simpa using htopt i
  have hLQ : TruncEq (Cc + 2) (srcL IB CB N)
      (srcL (Fin.snoc (α := fun _ => ℤ) It ((Cc : ℤ) + 2))
        (Fin.snoc (α := fun _ => ℤ) Ct ((Cc : ℤ) + 2)) N) := by
    refine srcL_truncEq_common_prefix (m := m + 1) hB.anti_I hB.anti_C hB.le hB.top hIQ hCQ hleQ
      hINQ (by omega) le_rfl (fun i hi => ?_) ?_ ?_ (fun i hi => ?_) (fun i hi => ?_)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hieq
      · have e := hsame i (by omega) (by omega) hi'
        have e1 : (Fin.snoc (α := fun _ => ℤ) Ct ((Cc : ℤ) + 2) : Fin (m + 1) → ℤ) ⟨i, hi⟩ =
            Ct ⟨i, hi'⟩ := by
          have : (⟨i, hi⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hi'⟩ := rfl
          rw [this, Fin.snoc_castSucc]
        have e2 : (Fin.snoc (α := fun _ => ℤ) It ((Cc : ℤ) + 2) : Fin (m + 1) → ℤ) ⟨i, hi⟩ =
            It ⟨i, hi'⟩ := by
          have : (⟨i, hi⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hi'⟩ := rfl
          rw [this, Fin.snoc_castSucc]
        rw [e1, e2]
        simp only [It, Ct]
        rw [e.2, e.1]
        exact ⟨rfl, rfl⟩
      · have hfin : (⟨i, hi⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hieq
        have hfin' : (⟨i, by omega⟩ : Fin r) = ⟨m, hm⟩ := Fin.ext hieq
        have e1 : (Fin.snoc (α := fun _ => ℤ) Ct ((Cc : ℤ) + 2) : Fin (m + 1) → ℤ) ⟨i, hi⟩ =
            (Cc : ℤ) + 2 := by rw [hfin, Fin.snoc_last]
        have e2 : (Fin.snoc (α := fun _ => ℤ) It ((Cc : ℤ) + 2) : Fin (m + 1) → ℤ) ⟨i, hi⟩ =
            (Cc : ℤ) + 2 := by rw [hfin, Fin.snoc_last]
        rw [e1, e2, hfin', hBC, hBI]
        exact ⟨rfl, rfl⟩
    · intro i j hj hi
      have hij : IB i < IB ⟨m, hm⟩ := hB.anti_I (Fin.mk_lt_mk.mpr (by omega))
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjm
      · have := hB.tail_cols j hj'
        omega
      · have hjj : j = ⟨m, hm⟩ := Fin.ext hjm
        rw [hjj, hBC]
        omega
    · intro i j hj hi
      exact absurd i.isLt (by omega)
    · have hij : IB i < IB ⟨m, hm⟩ := hB.anti_I (Fin.mk_lt_mk.mpr (by omega))
      omega
    · exact absurd i.isLt (by omega)
  have hLB := hLQ (Cc + 1) (by omega)
  have hsnoc := srcL_snoc_unit (N := N) hIt hCt hlet hpost htopt hxI hxC
  rw [hsnoc] at hLB
  have hNx : N - ((Cc : ℤ) + 2) = (Cc : ℤ) + 1 := by omega
  have hts : (N - ((Cc : ℤ) + 2)).toNat = Cc + 1 := by omega
  rw [hts, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl,
    hNx] at hLB
  have hz : (srcR (reflRows Ct N) (reflCols It N)).coeff (Cc + 1) = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := (srcR_coeff_ne_zero_iff (reflRows_strictAnti hCt) (reflCols_strictAnti hIt)
      (refl_le hlet) (reflCols_pos htopt) (u := Cc + 1) (by omega)).mp hne
    have := hxI (Fin.rev j)
    simp only [reflCols] at hj
    push_cast at hj
    omega
  rw [hz] at hLB
  -- the two defects cancel
  have heq : srcF Pi Pc ((Cc : ℤ) + 1) = srcF (reflRows Ct N) (reflCols It N) ((Cc : ℤ) + 1) := by
    rw [hRB, hRA, hLA, hLB] at hkey
    linear_combination (-1 : LamK) * hkey
  refine shift_contradiction_alg hPi hPc hlePc hposPc (reflRows_strictAnti hCt)
    (reflCols_strictAnti hIt) (refl_le hlet) (reflCols_pos htopt) (c := (Cc : ℤ) + 1) hltPi
    (fun i => ?_) (by omega) hg ?_ ?_ heq
  · have := hA.tail_cols ⟨(Fin.rev i).val, lt_of_lt_of_le (Fin.rev i).isLt hA.m_le⟩
      (Fin.rev i).isLt
    simp only [reflRows, Ct]
    omega
  · rw [det_refl]
    exact hgT
  · rw [← hdet]
    exact hgP

end SkewRestorationBash
