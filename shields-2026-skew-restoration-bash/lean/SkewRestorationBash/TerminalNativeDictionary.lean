/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalMeasuredCoframe
import SkewGluing.Decoder.Ports
import SkewAreaInduction.NativeFlagIntervals

/-!
# Native terminal contact edits

A native contact retains the old columns and uses only old rows and the
true terminal row. The complete inverse change is then a single outer
product with the genuine terminal row. Neither the old board nor the new
board has to be connected (`a12terminal:dictionary`, `a20local:native-terminal`).
-/

namespace SkewRestorationBash

open scoped Matrix BigOperators

section EditAlgebra

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private def nativeSelect (I : Finset ι) : Matrix I ι K :=
  (1 : Matrix ι ι K).submatrix Subtype.val id

private def nativeInclude (C : Finset ι) : Matrix ι C K :=
  (1 : Matrix ι ι K).submatrix id Subtype.val

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
private theorem nativeSelect_mul {J : Type*} (I : Finset ι) (A : Matrix ι J K) :
    (nativeSelect I : Matrix I ι K) * A = A.submatrix Subtype.val id := by
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (i : ι)]
  · change (1 : Matrix ι ι K) i.val i.val * A i.val j = A i.val j
    rw [Matrix.one_apply_eq, one_mul]
  · intro k _ hk
    change (1 : Matrix ι ι K) i.val k * A k j = 0
    rw [Matrix.one_apply_ne (Ne.symm hk), zero_mul]
  · simp

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
private theorem mul_nativeInclude {J : Type*} (A : Matrix J ι K) (C : Finset ι) :
    A * (nativeInclude C : Matrix ι C K) = A.submatrix id Subtype.val := by
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (j : ι)]
  · change A i j.val * (1 : Matrix ι ι K) j.val j.val = A i j.val
    rw [Matrix.one_apply_eq, mul_one]
  · intro k _ hk
    change A i k * (1 : Matrix ι ι K) k j.val = 0
    rw [Matrix.one_apply_ne hk, mul_zero]
  · simp

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
private theorem nativeSubmatrix (H : Matrix ι ι K) (I C : Finset ι) :
    (nativeSelect I : Matrix I ι K) * H * (nativeInclude C : Matrix ι C K) =
      H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) := by
  simp only [nativeSelect_mul, mul_nativeInclude, Matrix.submatrix_submatrix,
    Function.id_comp, Function.comp_id]

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
omit [Fintype ι] in
private theorem nativeWeakInverse_eq (I C : Finset ι) (B : Matrix C I K) :
    terminalWeakInverse I C B =
      -((nativeInclude C : Matrix ι C K) * B * (nativeSelect I : Matrix I ι K)) := by
  change -((nativeSelect C : Matrix C ι K).transpose * B *
    (nativeSelect I : Matrix I ι K)) = _
  have ht : (nativeSelect C : Matrix C ι K).transpose = nativeInclude C := by
    change ((1 : Matrix ι ι K).submatrix (Subtype.val : C → ι) id).transpose =
      (1 : Matrix ι ι K).submatrix id (Subtype.val : C → ι)
    rw [Matrix.transpose_submatrix, Matrix.transpose_one]
  rw [ht]

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
omit [Fintype ι] in
private theorem nativeInclude_subset {C D : Finset ι} (h : C ⊆ D) :
    ∃ J : Matrix D C K, (nativeInclude D : Matrix ι D K) * J = nativeInclude C := by
  let e : C → D := fun j => ⟨j.val, h j.property⟩
  refine ⟨(1 : Matrix D D K).submatrix id e, ?_⟩
  rw [show (nativeInclude D : Matrix ι D K) * (1 : Matrix D D K).submatrix id e =
      (nativeInclude D : Matrix ι D K).submatrix id e from by
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
      Matrix.mul_submatrix_one (Equiv.refl D) e (nativeInclude D : Matrix ι D K)]
  rfl

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
/-- The complete inverse correction of a native terminal edit. A replacement
or addition need not change the board. If the unchanged board omits the
terminal row, its terminal inverse column is zero. Both inverse laws are
for the actual weak squares in their original row and column positions. -/
theorem terminal_native_rank_one_of_flag_edit (H : Matrix ι ι K) {I C J D : Finset ι}
    (B : Matrix C I K) (B' : Matrix D J K) (w : ι)
    (hJ : J ⊆ insert w I) (hC : C ⊆ D)
    (hOld : H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) * B = (1 : Matrix I I K))
    (hNew : B' * H.submatrix (Subtype.val : J → ι) (Subtype.val : D → ι) = (1 : Matrix D D K)) :
    let P := terminalWeakInverse I C B
    let Q := terminalWeakInverse J D B'
    Q = P + Matrix.vecMulVec (Q.col w) (terminalResidual H P w) := by
  intro P Q
  let S : Matrix I ι K := nativeSelect I
  let S' : Matrix J ι K := nativeSelect J
  let U : Matrix ι C K := nativeInclude C
  let U' : Matrix ι D K := nativeInclude D
  have hP : P = -(U * B * S) := nativeWeakInverse_eq I C B
  have hQ : Q = -(U' * B' * S') := nativeWeakInverse_eq J D B'
  have hRaw : S * H * U = H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) :=
    nativeSubmatrix H I C
  have hRaw' : S' * H * U' = H.submatrix (Subtype.val : J → ι) (Subtype.val : D → ι) :=
    nativeSubmatrix H J D
  have hRows : S * (H * P) = -S := by
    rw [hP]
    simp only [Matrix.mul_neg]
    congr 1
    calc
      _ = ((S * H * U) * B) * S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRaw, hOld, Matrix.one_mul]
  have hCols : Q * H * U' = -U' := by
    rw [hQ]
    simp only [Matrix.neg_mul]
    congr 1
    calc
      _ = U' * (B' * (S' * H * U')) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRaw', hNew, Matrix.mul_one]
  obtain ⟨V, hV⟩ := nativeInclude_subset (K := K) hC
  change U' * V = U at hV
  have hKeep : Q * H * U = -U := by
    calc
      _ = (Q * H) * (U' * V) := congrArg (fun A : Matrix ι C K => (Q * H) * A) hV.symm
      _ = ((Q * H) * U') * V := (Matrix.mul_assoc (Q * H) U' V).symm
      _ = -U := by rw [hCols, Matrix.neg_mul, hV]
  have hCross : Q * H * P = -P := by
    rw [hP]
    calc
      _ = -(((Q * H * U) * B) * S) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = _ := by rw [hKeep, Matrix.neg_mul, Matrix.neg_mul]
  have hSelecting : S * (H * P) = (H * P).submatrix (Subtype.val : I → ι) id :=
    nativeSelect_mul I (H * P)
  have hRowZero (i : ι) (hi : i ∈ I) (j : ι) : (1 + H * P) i j = 0 := by
    have h := congrArg (fun A : Matrix I ι K => A ⟨i, hi⟩ j) (hSelecting.symm.trans hRows)
    change (H * P) i j = -(1 : Matrix ι ι K) i j at h
    change (1 : Matrix ι ι K) i j + (H * P) i j = 0
    rw [h, add_neg_cancel]
  have hColZero (i j : ι) (hj : j ∉ J) : Q i j = 0 := by
    rw [hQ, Matrix.neg_apply]
    suffices (U' * B' * S' : Matrix ι ι K) i j = 0 by
      change -((U' * B' * S' : Matrix ι ι K) i j) = 0
      rw [this, neg_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : S' k j = 0 :=
      Matrix.one_apply_ne (fun he => hj (by
        change (k : ι) = j at he
        rw [← he]
        exact k.property))
    rw [hk, mul_zero]
  have hOuter : Q * (1 + H * P) = Matrix.vecMulVec (Q.col w) (terminalResidual H P w) := by
    ext i j : 1
    rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_eq_single w]
    · rfl
    · intro k _ hk
      by_cases hK : k ∈ J
      · obtain h | h := Finset.mem_insert.mp (hJ hK)
        · exact (hk h).elim
        · rw [hRowZero k h j, mul_zero]
      · rw [hColZero i k hK, zero_mul]
    · simp
  rw [Matrix.mul_add, Matrix.mul_one,
    show Q * (H * P) = Q * H * P by rw [Matrix.mul_assoc], hCross,
    ← sub_eq_add_neg, sub_eq_iff_eq_add] at hOuter
  exact hOuter.trans (add_comm _ _)

end EditAlgebra

section PortSlots

open SkewGluing
open SkewAreaInduction

/-- The two ordinary contact slots are read in the original composite, at
their true absolute positions even in a non-ribbon coarse outer. -/
theorem terminal_ordinary_native_port_slots {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {A : Diagram} (hA : IsConnectedSkew A) (hcase : ω.case = .a)
    {s t j : ℤ} (hphase : ω.IsPhases s t) (hj : 0 ≤ j) (hj' : j ≤ (span A : ℤ)) :
    Xw (ω.compose A) (j * ω.period + s) = Xw A j ∧
      Yw (ω.compose A) (j * ω.period + t) = Yw A j := by
  simpa only [hcase, portDecode, Prod.mk.injEq] using hω.ports_a hA hcase hphase j hj hj'

/-- Both mixed (d) ports are column slots. The first uses the complemented
outer word, without replacing it by a forward ordinary contact. -/
theorem terminal_mixed_native_port_slots {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {A : Diagram} (hA : IsConnectedSkew A) (hcase : ω.case = .d)
    {s t j : ℤ} (hphase : ω.IsPhases s t) (hj : 0 ≤ j) (hj' : j ≤ (span A : ℤ)) :
    Yw (ω.compose A) (j * ω.period + s) = 1 - Xw A j ∧
      Yw (ω.compose A) (j * ω.period + t) = Yw A j := by
  have he := hω.ports_d hA hcase hphase j hj hj'
  simp only [hcase, portDecode, Prod.mk.injEq] at he
  exact ⟨by have := he.1; omega, he.2⟩


/-- Whole reflection reverses the absolute position and exchanges the two
closed flags. The original genuine end flags are retained. -/
theorem terminal_closed_words_rotate {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ}
    (hx : 0 ≤ x) (hx' : x ≤ (span D : ℤ)) :
    Xw (rotate D) ((span D : ℤ) - x) = Yw D x ∧
      Yw (rotate D) ((span D : ℤ) - x) = Xw D x := by
  have hr : span (rotate D) = span D := span_rotate
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    rw [sub_zero, ← hr]
    exact ⟨(Xw_span (span_pos (isConnectedSkew_rotate hD))).trans (Yw_zero D).symm,
      (Yw_span (span_pos (isConnectedSkew_rotate hD))).trans (Xw_zero D).symm⟩
  rcases eq_or_lt_of_le hx' with hr' | hr'
  · subst x
    rw [sub_self]
    exact ⟨(Xw_zero _).trans (Yw_span (span_pos hD)).symm,
      (Yw_zero _).trans (Xw_span (span_pos hD)).symm⟩
  rw [Xw_of_mem (P := rotate D) (by omega) (by omega),
    Yw_of_mem (P := rotate D) (by omega) (by omega),
    Xw_of_mem (P := D) (by omega) (by omega), Yw_of_mem (P := D) (by omega) (by omega),
    wordB_rotate hD, wordA_rotate hD, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

private theorem terminal_close_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ (span D : ℤ)) :
    Xw (translate v D) x = Xw D x ∧ Yw (translate v D) x = Yw D x := by
  have ht : span (translate v D) = span D := span_translate _
  rcases eq_or_lt_of_le hx with ho | ho
  · subst x
    simp [Xw_zero, Yw_zero]
  rcases eq_or_lt_of_le hx' with h | h
  · subst x
    rw [← ht, Xw_span (span_pos (isConnectedSkew_translate v hD)),
      Yw_span (span_pos (isConnectedSkew_translate v hD)), ht,
      Xw_span (span_pos hD), Yw_span (span_pos hD)]
    exact ⟨rfl, rfl⟩
  rw [Xw_of_mem (P := translate v D) (by omega) (by omega),
    Yw_of_mem (P := translate v D) (by omega) (by omega),
    Xw_of_mem (P := D) (by omega) h, Yw_of_mem (P := D) (by omega) h]
  exact ⟨wordB_translate hD v (by omega) h, wordA_translate hD v (by omega) h⟩

private theorem terminal_turned_lower_mark {ω : MarkedInner} (h : ω.IsLegalNonempty)
    {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ ω.widthZ) :
    Xw ω.rotate.W (ω.widthZ - x) = Yw ω.W x ∧
      Yw ω.rotate.W (ω.widthZ - x) = Xw ω.W x := by
  have hW := h.nonemptyMark.2.1
  have hr := terminal_closed_words_rotate (isConnectedSkew_translate ω.v hW) hx
    (by rw [span_translate]; exact hx')
  rw [span_translate] at hr
  have ht := terminal_close_translate hW ω.v hx hx'
  exact ⟨hr.1.trans ht.2, hr.2.trans ht.1⟩

private theorem terminal_dual_mark_words {ω : MarkedInner} (h : ω.IsLegalNonempty)
    {s t x : ℤ} (hphase : ω.IsPhases s t) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    let V := ω.case = .b ∨ ω.case = .c
    (Xw ω.W x = Xw ω.E (ω.period + x) - (if V ∧ x = t then 1 else 0) ∧
      Yw ω.W x = Yw ω.E (ω.period + x) + (if ¬ V ∧ x = t then 1 else 0)) ∧
    (Xw ω.W x = Xw ω.E x + (if ω.case = .a ∨ ω.case = .c then
      if x = s then 1 else 0 else 0) ∧
      Yw ω.W x = Yw ω.E x - (if ω.case = .b ∨ ω.case = .d then
        if x = s then 1 else 0 else 0)) := by
  intro V
  refine ⟨native_upper_mark_words h hphase hx hw, ?_⟩
  have hs : (span ω.E : ℤ) = ω.period + ω.widthZ := h.1.1.span_eq
  have hE := terminal_closed_words_rotate h.isConnectedSkew_E hx
    (by rw [hs]; have := h.1.period_pos; omega)
  rw [hs] at hE
  have hW := terminal_turned_lower_mark h hx hw
  have hR := native_upper_mark_words h.rotate (h.isPhases_rotate hphase)
    (k := ω.widthZ - x) (by omega) (by rw [MarkedInner.widthZ_rotate]; omega)
  dsimp only at hR
  rw [MarkedInner.period_rotate, MarkedInner.rotate_E,
    show ω.period + (ω.widthZ - x) = ω.period + ω.widthZ - x by ring,
    hW.1, hW.2, hE.1, hE.2] at hR
  have hEq : ω.widthZ - x = ω.widthZ - s ↔ x = s := by omega
  cases hc : ω.case <;>
    simp only [hc, MarkedInner.rotate_case, AttachCase.rotate, hEq, reduceCtorEq, or_false,
      or_true, or_self, false_and, true_and, not_false_eq_true, not_true_eq_false,
      ite_true, ite_false, add_zero, sub_zero] at hR ⊢ <;>
    (constructor <;> split_ifs at * <;> omega)

private theorem terminal_native_position {p w m j x : ℤ}
    (hp : 0 < p) (hj : 0 ≤ j) (hjm : j ≤ m) (hxp : 0 ≤ x) (hx : x ≤ w) (hw : w < p) :
    natPos p m (j * p + x) = x ∨ natPos p m (j * p + x) = p + x := by
  by_cases hx0 : x = 0
  · subst x
    by_cases hj0 : j = 0
    · subst j
      simp [natPos]
    · right
      have hg := natPos_suffix_seam (f := p) (a := j) (b := m - j) hp
        (by omega) (by omega)
      rw [show j + (m - j) = m by ring] at hg
      simpa only [add_zero] using hg
  · have hpos : 0 < j * p + x := by have := mul_nonneg hj hp.le; omega
    have hdiv : (j * p + x - 1) / p = j := by
      apply ediv_eq_of_bounds hp (by omega)
      rw [show (j + 1) * p = j * p + p by ring]
      omega
    rw [natPos, ite_eq_right (not_le.mpr hpos), hdiv]
    by_cases h : j ≤ m - 1
    · left
      rw [min_eq_left h]
      ring
    · right
      rw [min_eq_right (by omega), show j = m by omega]
      ring

/-- Every nonport slot in the complete marked window is literally a flag of
the mark, at every physical grid including both ends. The residue-zero
position at a positive grid uses the upper native position, not the lower
endpoint of the inner. -/
theorem terminal_native_word_nonport {ω : MarkedInner} (h : ω.IsLegalNonempty)
    {s t : ℤ} (hphase : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j x : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    (x ∉ holesB ω.case s t → Xw (ω.compose A) (j * ω.period + x) = Xw ω.W x) ∧
    (x ∉ holesA ω.case s t → Yw (ω.compose A) (j * ω.period + x) = Yw ω.W x) := by
  have hp := h.1.period_pos
  have hw' := h.width_lt_period
  have hpj := mul_nonneg hj hp.le
  have hBound := mul_le_mul_of_nonneg_right hjm hp.le
  have hspan := MarkedInner.span_compose_Z h.1 hA
  have hmod : (j * ω.period + x) % ω.period = x := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hx (hw.trans_lt hw')]
  have hNative := h.1.compose_native (Or.inr ⟨h.2, hphase⟩) hf hA
    (j * ω.period + x) (by omega) (by rw [hspan]; omega)
  rw [hmod] at hNative
  obtain ⟨hUpper, hLower⟩ := terminal_dual_mark_words h hphase hx hw
  rcases terminal_native_position hp hj hjm hx hw hw' with hn | hn
  · rw [hn] at hNative
    constructor
    · intro hnB
      have he := hNative.1 hnB
      cases hc : ω.case <;> simp_all [holesB]
    · intro hnA
      have he := hNative.2 hnA
      cases hc : ω.case <;> simp_all [holesA]
  · rw [hn] at hNative
    constructor
    · intro hnB
      have he := hNative.1 hnB
      cases hc : ω.case <;> simp_all [holesB]
    · intro hnA
      have he := hNative.2 hnA
      cases hc : ω.case <;> simp_all [holesA]

/-- Complete ordinary closed words at a native grid, not just the two port
derivatives. The two words may have different variable residues. -/
theorem terminal_ordinary_native_band_words {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (ha : ω.case = .a) {s t : ℤ} (hphase : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j x : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    Xw (ω.compose A) (j * ω.period + x) = (if x = s then Xw A j else Xw ω.W x) ∧
    Yw (ω.compose A) (j * ω.period + x) = (if x = t then Yw A j else Yw ω.W x) := by
  have hp := terminal_ordinary_native_port_slots h hA ha hphase hj hjm
  have hn := terminal_native_word_nonport h hphase hf hA hj hjm hx hw
  constructor
  · by_cases hs : x = s
    · subst x
      simpa only [ite_eq_left rfl, ite_true] using hp.1
    · rw [ite_eq_right hs]
      exact hn.1 (by simp [ha, holesB, hs])
  · by_cases ht : x = t
    · subst x
      simpa only [ite_eq_left rfl, ite_true] using hp.2
    · rw [ite_eq_right ht]
      exact hn.2 (by simp [ha, holesA, ht])

/-- Complete mixed (d) closed words. The ordered phases separate the
complemented lower column port from the upper column port. -/
theorem terminal_mixed_native_band_words {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hd : ω.case = .d) {s t : ℤ} (hphase : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j x : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    Xw (ω.compose A) (j * ω.period + x) = Xw ω.W x ∧
    Yw (ω.compose A) (j * ω.period + x) =
      (if x = s then 1 - Xw A j else if x = t then Yw A j else Yw ω.W x) := by
  have hp := terminal_mixed_native_port_slots h hA hd hphase hj hjm
  have hn := terminal_native_word_nonport h hphase hf hA hj hjm hx hw
  refine ⟨hn.1 (by simp [hd, holesB]), ?_⟩
  by_cases hs : x = s
  · subst x
    simpa only [ite_eq_left rfl, ite_true] using hp.1
  · rw [ite_eq_right hs]
    by_cases ht : x = t
    · subst x
      simpa only [ite_eq_left rfl, ite_true] using hp.2
    · rw [ite_eq_right ht]
      exact hn.2 (by simp [hd, holesA, hs, ht])

/-- The turned reading at grid `j` is exactly the original reading at its
complementary grid and complementary phase. This exchange preserves literal
closed flags, including the genuine terminal row and initial column. -/
theorem terminal_turned_native_band_words {ω : MarkedInner} (h : ω.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) {j x : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) :
    let k := ((span A : ℤ) - j) * ω.period + (ω.widthZ - x)
    Xw (rotate (ω.compose A)) (j * ω.period + x) = Yw (ω.compose A) k ∧
      Yw (rotate (ω.compose A)) (j * ω.period + x) = Xw (ω.compose A) k := by
  intro k
  have hp := h.period_pos
  have hp0 := mul_nonneg (sub_nonneg.mpr hjm) hp.le
  have hp1 := mul_le_mul_of_nonneg_right (show (span A : ℤ) - j ≤ span A by omega) hp.le
  have hs := MarkedInner.span_compose_Z h hA
  have hk : 0 ≤ k := by dsimp only [k]; omega
  have hk' : k ≤ (span (ω.compose A) : ℤ) := by rw [hs]; dsimp only [k]; omega
  have he := terminal_closed_words_rotate (h.isConnectedSkew_compose hA) hk hk'
  have hpos : (span (ω.compose A) : ℤ) - k = j * ω.period + x := by
    rw [hs]
    dsimp only [k]
    ring
  rwa [hpos] at he

/-- For the empty mark there are no nonport seats; both actual closed words
at the sole phase directly read the original outer flags. -/
theorem terminal_empty_native_band_words {ω : MarkedInner} (h : ω.IsLegalEmpty)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) :
    Xw (ω.compose A) (j * ω.period) = Xw A j ∧
      Yw (ω.compose A) (j * ω.period) = Yw A j := by
  simpa only [h.case_a, portDecode, add_zero, Prod.mk.injEq] using h.ports hA j hj hjm

end PortSlots

section LiteralFlags

open SkewGluing SkewAreaInduction

/-- The closed relative flags of a word on the literal marked interval. -/
def terminalWordFlags (w : ℤ) (f : ℤ → ℤ) : Finset ℤ :=
  (Finset.Icc 0 w).filter fun x => f x = 1

/-- All closed row flags in the literal band `q+[0,w]`, in relative
physical coordinates. -/
def terminalClosedRows (D : Diagram) (q w : ℤ) : Finset ℤ :=
  terminalWordFlags w fun x => Xw D (q + x)

/-- All closed column flags, measured separately on that same band. -/
def terminalClosedCols (D : Diagram) (q w : ℤ) : Finset ℤ :=
  terminalWordFlags w fun x => Yw D (q + x)

/-- Set the single actual flag at `r` to its compiled word value. -/
def terminalPatch (F : Finset ℤ) (r v : ℤ) : Finset ℤ :=
  if v = 1 then insert r F else F.erase r

private theorem terminalWordFlags_congr {w : ℤ} {f g : ℤ → ℤ}
    (h : ∀ x, 0 ≤ x → x ≤ w → f x = g x) :
    terminalWordFlags w f = terminalWordFlags w g := by
  ext x
  simp only [terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hx, hx'⟩, hf⟩
    exact ⟨⟨hx, hx'⟩, (h x hx hx').symm.trans hf⟩
  · rintro ⟨⟨hx, hx'⟩, hg⟩
    exact ⟨⟨hx, hx'⟩, (h x hx hx').trans hg⟩

private theorem terminalWordFlags_patch (w : ℤ) (f : ℤ → ℤ) {r v : ℤ}
    (hr : 0 ≤ r) (hr' : r ≤ w) :
    terminalWordFlags w (fun x => if x = r then v else f x) =
      terminalPatch (terminalWordFlags w f) r v := by
  ext x
  by_cases hv : v = 1 <;> by_cases hx : x = r <;>
    simp [terminalWordFlags, terminalPatch, Finset.mem_Icc, hv, hx, hr, hr']

/-- Ordinary native flag lists are the two independent port patches. -/
theorem terminal_ordinary_band_flags {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (ha : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) :
    terminalClosedRows (ω.compose A) (j * ω.period) ω.widthZ =
      terminalPatch (terminalClosedRows ω.W 0 ω.widthZ) s (Xw A j) ∧
    terminalClosedCols (ω.compose A) (j * ω.period) ω.widthZ =
      terminalPatch (terminalClosedCols ω.W 0 ω.widthZ) t (Yw A j) := by
  have hS : 0 ≤ s := by have := hp.1; omega
  have hT : t ≤ ω.widthZ := hp.2.2.2.1.le
  constructor
  · calc
      _ = terminalWordFlags ω.widthZ (fun x => if x = s then Xw A j else Xw ω.W x) :=
        terminalWordFlags_congr fun _ hx hx' =>
          (terminal_ordinary_native_band_words h ha hp hf hA hj hjm hx hx').1
      _ = _ := by
        rw [terminalWordFlags_patch _ _ hS hp.2.1]
        simp only [terminalClosedRows, zero_add]
  · calc
      _ = terminalWordFlags ω.widthZ (fun x => if x = t then Yw A j else Yw ω.W x) :=
        terminalWordFlags_congr fun _ hx hx' =>
          (terminal_ordinary_native_band_words h ha hp hf hA hj hjm hx hx').2
      _ = _ := by
        rw [terminalWordFlags_patch _ _ hp.2.2.1 hT]
        simp only [terminalClosedCols, zero_add]

/-- Mixed native flag lists retain every row and patch the two actual columns. -/
theorem terminal_mixed_band_flags {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hd : ω.case = .d) {s t : ℤ} (hp : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ}
    (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) :
    terminalClosedRows (ω.compose A) (j * ω.period) ω.widthZ = terminalClosedRows ω.W 0 ω.widthZ ∧
    terminalClosedCols (ω.compose A) (j * ω.period) ω.widthZ =
      terminalPatch (terminalPatch (terminalClosedCols ω.W 0 ω.widthZ) t (Yw A j))
        s (1 - Xw A j) := by
  have hS : 0 ≤ s := by have := hp.1; omega
  have hT : t ≤ ω.widthZ := hp.2.2.2.1.le
  constructor
  · apply terminalWordFlags_congr
    intro x hx hx'
    rw [zero_add]
    exact (terminal_mixed_native_band_words h hd hp hf hA hj hjm hx hx').1
  · calc
      _ = terminalWordFlags ω.widthZ
          (fun x => if x = s then 1 - Xw A j else if x = t then Yw A j else Yw ω.W x) :=
        terminalWordFlags_congr fun _ hx hx' =>
          (terminal_mixed_native_band_words h hd hp hf hA hj hjm hx hx').2
      _ = _ := by
        rw [terminalWordFlags_patch _ _ hS hp.2.1, terminalWordFlags_patch _ _ hp.2.2.1 hT]
        simp only [terminalClosedCols, zero_add]

/-- Relative reflection of an entire closed flag list. -/
def terminalReflectFlags (w : ℤ) (F : Finset ℤ) : Finset ℤ :=
  F.image fun x => w - x

/-- Membership in the reflected list is read at the complementary phase. -/
theorem terminal_mem_reflect_flags {w x : ℤ} {F : Finset ℤ} :
    x ∈ terminalReflectFlags w F ↔ w - x ∈ F := by
  rw [terminalReflectFlags, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    have hyx : w - x = y := by omega
    rwa [hyx]
  · intro h
    exact ⟨w - x, h, sub_sub_cancel _ _⟩

/-- Relative reflection transports one compiled flag patch. -/
theorem terminalReflectFlags_patch (w : ℤ) (F : Finset ℤ) (r v : ℤ) :
    terminalReflectFlags w (terminalPatch F r v) =
      terminalPatch (terminalReflectFlags w F) (w - r) v := by
  ext x
  have he : w - x = r ↔ x = w - r := by omega
  by_cases hv : v = 1 <;>
    simp [terminalPatch, hv, terminal_mem_reflect_flags, he]

/-- Whole rotation reflects the complete band, swapping row and column
flags. The offset is the true complementary offset, not a reused cap. -/
theorem terminal_closed_flags_rotate {D : Diagram} (hD : IsConnectedSkew D) {q w : ℤ}
    (hq : 0 ≤ q) (_hw : 0 ≤ w) (hqw : q + w ≤ (span D : ℤ)) :
    let q' := (span D : ℤ) - q - w
    terminalClosedRows (rotate D) q' w = terminalReflectFlags w (terminalClosedCols D q w) ∧
      terminalClosedCols (rotate D) q' w = terminalReflectFlags w (terminalClosedRows D q w) := by
  intro q'
  have hBounds (x : ℤ) : (0 ≤ w - x ∧ w - x ≤ w) ↔ (0 ≤ x ∧ x ≤ w) := by omega
  have hTurn (x : ℤ) (hx : 0 ≤ x) (h'x : x ≤ w) :
      Xw (rotate D) (q' + x) = Yw D (q + (w - x)) ∧
      Yw (rotate D) (q' + x) = Xw D (q + (w - x)) := by
    have he := terminal_closed_words_rotate hD (x := q + (w - x)) (by omega) (by omega)
    rw [show (span D : ℤ) - (q + (w - x)) = q' + x by dsimp only [q']; ring] at he
    exact he
  constructor <;> ext x <;>
    simp only [terminal_mem_reflect_flags, terminalClosedRows, terminalClosedCols,
      terminalWordFlags, Finset.mem_filter, Finset.mem_Icc, hBounds]
  · by_cases hx : 0 ≤ x ∧ x ≤ w
    · rw [(hTurn x hx.1 hx.2).1]
    · simp [hx]
  · by_cases hx : 0 ≤ x ∧ x ≤ w
    · rw [(hTurn x hx.1 hx.2).2]
    · simp [hx]

end LiteralFlags

end SkewRestorationBash
