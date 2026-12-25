/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Half
import SkewExistenceAyb.Boundary.Pivot
import SkewExistenceAyb.Induction.FourWords
import SkewCoframeRigidity.Periods.CutWindow

/-!
# The coequal cut window, discharged

The cited corollary of `shields-2026-skew-coframe-rigidity.tex` (`sc:coequal-cut-window`),
`SkewCoframeRigidity.Periods.coequal_cut_window`, carried into the vocabulary of
`shields-2026-skew-existence-ayb.tex`: the supports of the two words listed decreasingly are a
beta diagram, coequality is equality of its function, and the lag is its least changed index `q`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix
open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange

variable {n : ℕ}

/-! ## The beta diagram of a listing of the two supports -/

/-- The two supports listed decreasingly. -/
def betaOf (x y : Fin (n + 1) → ℕ) (hx : StrictMono x) (hy : StrictMono y)
    (hlt : ∀ i, y i < x i) : BetaDiagram (n + 1) where
  row i := x i.rev
  col i := y i.rev
  row_strictAnti a b h := Int.ofNat_lt.mpr (hx (Fin.rev_lt_rev.mpr h))
  col_strictAnti a b h := Int.ofNat_lt.mpr (hy (Fin.rev_lt_rev.mpr h))
  row_nonempty i := by exact_mod_cast hlt i.rev

theorem complete_eq_hh (k : ℤ) : complete k = hh k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [hh_of_neg h, complete, Base.complete, ite_eq_right h.ne,
      dite_eq_right (not_lt.mpr h.le), map_zero]
  · rw [hh_zero, complete, Base.complete_zero, map_one]
  · rw [complete, Base.complete, ite_eq_right h.ne', dite_eq_left h]
    have hk : 0 < k.toNat := by omega
    have e : hh k = X (⟨k.toNat, hk⟩ : ℕ+) := by
      rw [hh, ite_eq_right (by omega)]
      exact hPos_pnat ⟨k.toNat, hk⟩
    rw [e, integerLift]
    exact MvPolynomial.map_X _ _

theorem schur_betaOf (x y : Fin (n + 1) → ℕ) (hx : StrictMono x) (hy : StrictMono y)
    (hlt : ∀ i, y i < x i) : (betaOf x y hx hy hlt).schur = jtDet x y := by
  have e : (betaOf x y hx hy hlt).matrix
      = (Matrix.of fun i j : Fin (n + 1) => hh ((x i : ℤ) - y j)).submatrix Fin.revPerm
          Fin.revPerm := by
    ext i j
    simp only [BetaDiagram.matrix, betaOf, of_apply, submatrix_apply, Fin.revPerm_apply,
      complete_eq_hh]
  rw [BetaDiagram.schur, e, det_submatrix_equiv_self, jtDet]

/-! ## Evaluating the inputs at a point -/

/-- The evaluation of the complete letters at a sequence. -/
noncomputable def evalAt {E : Type*} [Field E] [CharZero E] (h : ℕ → E) : Lambda →+* E :=
  (aeval fun k : ℕ+ => h k).toRingHom

theorem evalAt_X {E : Type*} [Field E] [CharZero E] (h : ℕ → E) (k : ℕ+) :
    evalAt h (X k) = h k := aeval_X _ _

theorem evalAt_hh {E : Type*} [Field E] [CharZero E] {h : ℕ → E} (h0 : h 0 = 1) (k : ℤ) :
    evalAt h (hh k) = letterOf h k := by
  unfold letterOf
  split_ifs with hk
  · rw [hh_of_neg hk, map_zero]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
  rw [hh_natCast, Int.toNat_natCast]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hPos_zero, map_one, h0]
  · exact (congrArg _ (hPos_pnat ⟨m, hm⟩)).trans (evalAt_X h _)

/-- Independent letters below `M` make the evaluation injective on polynomials in them. -/
theorem evalAt_inj {E : Type*} [Field E] [CharZero E] {h : ℕ → E} {M : ℕ}
    (hi : AlgebraicIndependent ℚ fun k : Set.Ioo 0 M => h k) {p q : Lambda}
    (hp : p ∈ supported ℚ (lettersBelow M)) (hq : q ∈ supported ℚ (lettersBelow M))
    (e : evalAt h p = evalAt h q) : p = q := by
  have key : ∀ r : Lambda, r ∈ supported ℚ (lettersBelow M) → evalAt h r = 0 → r = 0 := by
    intro r hr h0
    let f : lettersBelow M → Set.Ioo 0 M := fun k => ⟨(k.1 : ℕ), ⟨k.1.pos, k.2⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      have e := congrArg Subtype.val hab
      exact Subtype.ext (PNat.coe_injective e)
    have hi' := hi.comp f hf
    rw [supported_eq_range_rename] at hr
    obtain ⟨s, hs⟩ := hr
    have : aeval ((fun k : Set.Ioo 0 M => h k) ∘ f) s = 0 := by
      rw [← h0, ← hs]
      change _ = aeval (fun k : ℕ+ => h k) (rename Subtype.val s)
      rw [aeval_rename]
      rfl
    rw [← hs, algebraicIndependent_iff.mp hi' s this, map_zero]
  exact sub_eq_zero.mp (key _ (sub_mem hp hq) (by rw [map_sub, e, sub_self]))

/-- The cleared numerator of `U_A` at `z^i`. -/
noncomputable def clearedNum {A : Diagram} (S : Seats A) (i : ℕ) : Lambda :=
  if i = 0 then S.properDet else ∑ j, if S.y j.succ = i then S.numer j else 0

theorem uA_eq_cleared {A : Diagram} (hA : IsConnectedSkew A) (S : Seats A) (i : ℕ) :
    uA hA i = algebraMap Lambda HField (clearedNum S i)
      / algebraMap Lambda HField S.properDet := by
  rw [uA_eq_input hA S, Seats.input, clearedNum]
  split_ifs with h
  · rw [div_self S.properDet_map_ne_zero]
  · rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · rw [map_zero, zero_div]

theorem clearedNum_mem {A : Diagram} (S : Seats A) (i : ℕ) :
    clearedNum S i ∈ supported ℚ (lettersBelow (span A)) := by
  unfold clearedNum
  split_ifs
  · exact S.properDet_mem
  refine sum_mem fun j _ => ?_
  split_ifs
  swap
  · exact zero_mem _
  rw [Seats.numer, Pi.neg_apply]
  refine neg_mem ?_
  change (∑ k, S.properMatrix.adjugate j k * S.forcing k) ∈ _
  refine sum_mem fun k _ => mul_mem ?_ ?_
  · rw [adjugate_apply, det_apply]
    refine sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    refine zsmul_mem (prod_mem fun t _ => ?_) _
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · refine hh_mem_supported ?_
      have := S.properX_lt (σ t)
      omega
  · have hk := S.properX_lt k
    rw [Seats.forcing, ← hh_natCast]
    exact hh_mem_supported (by omega)

/-- **The coframe of the beta diagram is `U_A` read at the point.** -/
theorem coeff_coframe {A : Diagram} (x y : Fin (n + 1) → ℕ)
    (hx : StrictMono x) (hy : StrictMono y) (hlt : ∀ i, y i < x i) (S : Seats A)
    (hn : S.rows = n) (hxS : ∀ i, x i = S.x (Fin.cast (by rw [hn]) i))
    (hyS : ∀ i, y i = S.y (Fin.cast (by rw [hn]) i)) {E : Type*} [Field E] [CharZero E]
    {h : ℕ → E} (h0 : h 0 = 1) (hdet : evalAt h S.properDet ≠ 0) (i : ℕ) :
    (coframeOf h (betaOf x y hx hy hlt)).coeff i * evalAt h S.properDet
      = evalAt h (clearedNum S i) := by
  subst hn
  obtain rfl : x = S.x := funext fun i => by simpa using hxS i
  obtain rfl : y = S.y := funext fun i => by simpa using hyS i
  set D := betaOf S.x S.y hx hy hlt with hD
  have hy0 : S.y 0 = 0 := S.y_zero
  have hcol : D.col (Fin.last S.rows) = 0 := by
    simp [hD, betaOf, Fin.rev_last, hy0]
  have hrow : ∀ i : Fin S.rows, D.row i.succ = S.properX i.rev := fun i => by
    simp only [hD, betaOf, Fin.rev_succ, Seats.properX]
  have hcolc : ∀ j : Fin S.rows, D.col j.castSucc = S.properY j.rev := fun j => by
    simp only [hD, betaOf, Fin.rev_castSucc, Seats.properY]
  have hpos : ∀ j : Fin S.rows, colPos D j = S.properY j.rev := fun j => by
    rw [colPos, hcolc, hcol, sub_zero, Int.toNat_natCast]
  have hP : properMatrixOf h D
      = (S.properMatrix.map (evalAt h)).submatrix Fin.revPerm Fin.revPerm := by
    ext a b
    simp only [properMatrixOf, of_apply, submatrix_apply, map_apply, Seats.properMatrix,
      Fin.revPerm_apply, evalAt_hh h0, hrow, hcolc]
  have hb : topVecOf h D = fun i => evalAt h (S.forcing i.rev) := by
    funext a
    rw [topVecOf, hrow, hcol, sub_zero, Seats.forcing, ← hh_natCast, evalAt_hh h0]
  have hdetP : (S.properMatrix.map (evalAt h)).det = evalAt h S.properDet := by
    have := (evalAt h).map_det S.properMatrix
    rw [RingHom.mapMatrix_apply] at this
    rw [← this, S.det_properMatrix]
  have hPdet : IsUnit (properMatrixOf h D).det := by
    rw [hP, det_submatrix_equiv_self, hdetP]
    exact isUnit_iff_ne_zero.mpr hdet
  have hsol : coframeVecOf h D
      = fun j => evalAt h (S.numer j.rev) / evalAt h S.properDet := by
    have key : properMatrixOf h D *ᵥ (fun j => evalAt h (S.numer j.rev) / evalAt h S.properDet)
        = -topVecOf h D := by
      have e : (fun j : Fin S.rows => evalAt h (S.numer j.rev) / evalAt h S.properDet)
          = (evalAt h S.properDet)⁻¹ • ((evalAt h ∘ S.numer) ∘ Fin.revPerm) := by
        funext j
        simp [div_eq_inv_mul]
      rw [e, hP, mulVec_smul, submatrix_mulVec_equiv, hb]
      funext a
      have hv : ((evalAt h ∘ S.numer) ∘ Fin.revPerm) ∘ ⇑(Fin.revPerm (n := S.rows)).symm
          = evalAt h ∘ S.numer := by
        funext b; simp
      have hm := (evalAt h).map_mulVec S.properMatrix S.numer a.rev
      rw [S.mulVec_numer] at hm
      simp only [Pi.smul_apply, Function.comp_apply, Fin.revPerm_apply, hv, Pi.neg_apply,
        smul_eq_mul]
      rw [← hm, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_mul]
      field_simp
    have := congrArg ((properMatrixOf h D)⁻¹ *ᵥ ·) key
    simp only [mulVec_mulVec, nonsing_inv_mul _ hPdet, one_mulVec, mulVec_neg] at this
    rw [coframeVecOf, this]
  rw [coframeOf, Polynomial.coeff_add, Polynomial.finsetSum_coeff, clearedNum]
  simp only [Polynomial.coeff_C_mul_X_pow, hpos, hsol, Polynomial.coeff_one]
  split_ifs with hi
  · subst hi
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right ?_, add_zero, one_mul]
    have := S.y_succ_pos j.rev
    simp only [Seats.properY]; omega
  · rw [zero_add, map_sum, Finset.sum_mul]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    simp only [Fin.revPerm_apply, Seats.properY, eq_comm (a := i)]
    split_ifs
    · rw [div_mul_cancel₀ _ hdet]
    · rw [zero_mul, map_zero]

/-! ## The cut window -/

/-- **`CutWindow` holds** (`sc:coequal-cut-window`). -/
theorem cutWindow : CutWindow := by
  intro A B hA hB hsch D hD0 hagree hdiff
  have hspan : span A = span B := (coequal_invariants hA hB hsch).1
  obtain ⟨S⟩ := nonempty_seats hA
  obtain ⟨T⟩ := nonempty_seats hB
  have hrows : T.rows = S.rows := by
    have h := (coequal_invariants hA hB hsch).2.2.1
    rw [← S.image_x, ← T.image_x, Finset.card_image_of_injective _ S.x_mono.injective,
      Finset.card_image_of_injective _ T.x_mono.injective, Finset.card_fin, Finset.card_fin] at h
    omega
  have hmono : StrictMono (Fin.cast (by rw [hrows] : S.rows + 1 = T.rows + 1)) :=
    fun _ _ h => h
  set tx : Fin (S.rows + 1) → ℕ := fun i => T.x (Fin.cast (by rw [hrows]) i) with htx
  set ty : Fin (S.rows + 1) → ℕ := fun i => T.y (Fin.cast (by rw [hrows]) i) with hty
  set DA := betaOf S.x S.y S.x_mono S.y_mono S.y_lt_x with hDA
  set DB := betaOf tx ty (T.x_mono.comp hmono) (T.y_mono.comp hmono)
    (fun i => T.y_lt_x _) with hDB
  have hTlast : tx (Fin.last S.rows) = span B := by
    change T.x (Fin.cast _ (Fin.last S.rows)) = span B
    rw [show (Fin.cast (by rw [hrows] : S.rows + 1 = T.rows + 1) (Fin.last S.rows))
      = Fin.last T.rows from Fin.ext (by simp [hrows])]
    exact T.x_last
  have hT0 : ty 0 = 0 := by
    change T.y (Fin.cast _ (0 : Fin (S.rows + 1))) = 0
    rw [show (Fin.cast (by rw [hrows] : S.rows + 1 = T.rows + 1) (0 : Fin (S.rows + 1))) = 0
      from Fin.ext rfl]
    exact T.y_zero
  have schur_eq : DA.schur = DB.schur := by
    rw [hDA, hDB, schur_betaOf, schur_betaOf, ← S.schur_eq, hsch, T.schur_eq]
    unfold jtDet
    rw [← det_submatrix_equiv_self (finCongr (by rw [hrows] : S.rows + 1 = T.rows + 1))]
    rfl
  have connected : DA.Connected := by
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    have hi' : i.val < S.rows := by omega
    set j : Fin S.rows := ⟨S.rows - 1 - i.val, by omega⟩ with hj
    have e1 : i.rev = j.succ := Fin.ext (by simp only [Fin.val_rev, Fin.val_succ, hj]; omega)
    have e2 : (⟨i.val + 1, hi⟩ : Fin (S.rows + 1)).rev = j.castSucc :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, hj]; omega)
    change (S.y i.rev : ℤ) ≤ S.x (⟨i.val + 1, hi⟩ : Fin (S.rows + 1)).rev
    rw [e1, e2]
    exact_mod_cast S.y_succ_le j
  have nA : DA.col (Fin.last S.rows) = 0 := by
    simp [hDA, betaOf, Fin.rev_last, S.y_zero]
  have nB : DB.col (Fin.last S.rows) = 0 := by
    simp [hDB, betaOf, Fin.rev_last, hT0]
  set St := Setting.ofSchurEq DA DB connected nA nB schur_eq with hSt
  have hM : St.M = span A := by
    change (DA.row 0 - DA.col (Fin.last S.rows)).toNat = span A
    rw [nA, sub_zero, hDA]
    change ((S.x (0 : Fin (S.rows + 1)).rev : ℤ)).toNat = span A
    rw [Fin.rev_zero, S.x_last, Int.toNat_natCast]
  set p := genericPoint St with hp
  have h0 : p.h 0 = 1 := p.h_zero
  have hind : AlgebraicIndependent ℚ fun k : Set.Ioo 0 (span A) => p.h k := by
    have key : ∀ M, St.M = M → AlgebraicIndependent ℚ fun k : Set.Ioo 0 M => p.h k :=
      fun M h => by subst h; exact p.indep
    exact key _ hM
  have hSdet : S.properDet ∈ supported ℚ (lettersBelow (span A)) := S.properDet_mem
  have hTdet : T.properDet ∈ supported ℚ (lettersBelow (span A)) := hspan ▸ T.properDet_mem
  have ne0 : ∀ r : Lambda, r ∈ supported ℚ (lettersBelow (span A)) → r ≠ 0 →
      evalAt p.h r ≠ 0 := fun r hr hr0 h =>
    hr0 (evalAt_inj hind hr (zero_mem _) (by rw [h, map_zero]))
  have dS := ne0 _ hSdet S.properDet_ne_zero
  have dT := ne0 _ hTdet T.properDet_ne_zero
  have cA : ∀ i, (p.U St.A).coeff i * evalAt p.h S.properDet = evalAt p.h (clearedNum S i) :=
    fun i => coeff_coframe S.x S.y S.x_mono S.y_mono S.y_lt_x S rfl (fun _ => rfl)
      (fun _ => rfl) h0 dS i
  have cB : ∀ i, (p.U St.B).coeff i * evalAt p.h T.properDet = evalAt p.h (clearedNum T i) :=
    fun i => coeff_coframe tx ty (T.x_mono.comp hmono) (T.y_mono.comp hmono)
      (fun i => T.y_lt_x _) T hrows (fun _ => rfl) (fun _ => rfl) h0 dT i
  -- equality of the inputs is equality of the coframes
  have transfer : ∀ i, uA hA i = uA hB i ↔ (p.U St.A).coeff i = (p.U St.B).coeff i := by
    intro i
    have inj := IsFractionRing.injective Lambda HField
    have hTn : clearedNum T i ∈ supported ℚ (lettersBelow (span A)) :=
      hspan ▸ clearedNum_mem T i
    have h1 : uA hA i = uA hB i
        ↔ clearedNum S i * T.properDet = clearedNum T i * S.properDet := by
      rw [uA_eq_cleared hA S, uA_eq_cleared hB T,
        div_eq_div_iff S.properDet_map_ne_zero T.properDet_map_ne_zero, ← map_mul, ← map_mul]
      exact inj.eq_iff
    have h2 : (p.U St.A).coeff i = (p.U St.B).coeff i
        ↔ evalAt p.h (clearedNum S i * T.properDet)
          = evalAt p.h (clearedNum T i * S.properDet) := by
      rw [map_mul, map_mul, ← cA, ← cB]
      constructor
      · intro h; rw [h]; ring
      · intro h
        refine mul_right_cancel₀ (mul_ne_zero dS dT) ?_
        linear_combination h
    rw [h1, h2]
    exact ⟨fun h => by rw [h], evalAt_inj hind (mul_mem (clearedNum_mem S i) hTdet)
      (mul_mem hTn hSdet)⟩
  have hne : St.A ≠ St.B := fun h => hdiff ((transfer D).mpr (by rw [h]))
  -- the lag is `q`
  have hq : p.q = D := by
    have horder := p.q_eq_order hne
    have this : PowerSeries.order (p.beta - 1) = (D : ℕ∞) := by
      set uAs : PowerSeries (SkewCoframeRigidity.Exchange.GenField St) :=
        (p.U St.A : PowerSeries (SkewCoframeRigidity.Exchange.GenField St))
          with huA
      set uBs : PowerSeries (SkewCoframeRigidity.Exchange.GenField St) :=
        (p.U St.B : PowerSeries (SkewCoframeRigidity.Exchange.GenField St))
          with huB
      have hunit : PowerSeries.constantCoeff uAs = 1 := p.constantCoeff_U _
      have hinv : uAs * uAs⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by rw [hunit]; exact one_ne_zero)
      have e : p.beta - 1 = (uBs - uAs) * uAs⁻¹ := by
        change uBs * uAs⁻¹ - 1 = _
        rw [sub_mul, hinv]
      have o1 : PowerSeries.order (uBs - uAs) = (D : ℕ∞) := by
        rw [PowerSeries.order_eq_nat]
        refine ⟨?_, fun i hi => ?_⟩
        · rw [map_sub, sub_ne_zero, huA, huB, Polynomial.coeff_coe, Polynomial.coeff_coe]
          exact fun h => hdiff ((transfer D).mpr h.symm)
        · rw [map_sub, sub_eq_zero, huA, huB, Polynomial.coeff_coe, Polynomial.coeff_coe]
          exact ((transfer i).mp (hagree i hi)).symm
      have o2 : PowerSeries.order uAs⁻¹ = 0 := by
        refine PowerSeries.order_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨uAs, ?_⟩)
        rw [mul_comm, hinv]
      rw [e, PowerSeries.order_mul, o1, o2, add_zero]
    rw [this] at horder
    exact_mod_cast horder
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := SkewCoframeRigidity.Periods.coequal_cut_window p
  obtain ⟨k0, c0, hk0, hc0⟩ := w1 hne
  obtain ⟨k1, c1, hk1, hc1⟩ := w3 hne
  have e0 := w2 k0 c0 hk0 hc0
  have e1 := w4 k1 c1 hk1 hc1
  rw [hq] at e0 e1 w5
  rw [hM] at e1
  -- heights
  have height_A : ∀ c ≤ span A,
      SkewCoframeRigidity.LastCut.height St.A c = heightB A c := by
    intro c hc
    rw [heightB_eq_card hA hc, SkewCoframeRigidity.LastCut.height, ← S.image_x, ← S.image_y]
    have count : ∀ f : Fin (S.rows + 1) → ℕ, StrictMono f →
        (Finset.univ.filter fun i : Fin (S.rows + 1) => ((f i.rev : ℕ) : ℤ) ≤ (c : ℤ)).card
          = ((Finset.univ.image f).filter (· ≤ c)).card := by
      intro f hf
      rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
      refine Finset.card_equiv Fin.revPerm fun i => ?_
      simp
    change ((Finset.univ.filter fun j : Fin (S.rows + 1) =>
          ((S.y j.rev : ℕ) : ℤ) ≤ (c : ℤ)).card : ℤ)
      - ((Finset.univ.filter fun i : Fin (S.rows + 1) =>
          ((S.x i.rev : ℕ) : ℤ) ≤ (c : ℤ)).card : ℤ) = _
    rw [count S.y S.y_mono, count S.x S.x_mono]
  have height_B : ∀ c ≤ span A,
      SkewCoframeRigidity.LastCut.height St.B c = heightB B c := by
    intro c hc
    rw [heightB_eq_card hB (hspan ▸ hc), SkewCoframeRigidity.LastCut.height, ← T.image_x,
      ← T.image_y]
    have count : ∀ f : Fin (T.rows + 1) → ℕ, StrictMono f →
        (Finset.univ.filter fun i : Fin (S.rows + 1) =>
            ((f (Fin.cast (by rw [hrows]) i.rev) : ℕ) : ℤ) ≤ (c : ℤ)).card
          = ((Finset.univ.image f).filter (· ≤ c)).card := by
      intro f hf
      rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
      refine Finset.card_equiv (Fin.revPerm.trans (finCongr (by rw [hrows]))) fun i => ?_
      simp
    change ((Finset.univ.filter fun j : Fin (S.rows + 1) =>
          ((T.y (Fin.cast (by rw [hrows]) j.rev) : ℕ) : ℤ) ≤ (c : ℤ)).card : ℤ)
      - ((Finset.univ.filter fun i : Fin (S.rows + 1) =>
          ((T.x (Fin.cast (by rw [hrows]) i.rev) : ℕ) : ℤ) ≤ (c : ℤ)).card : ℤ) = _
    rw [count T.y T.y_mono, count T.x T.x_mono]
  have hq2 : D ≤ span A := by
    have := (w5 k0 hk0.1).1
    have := (w5 k0 hk0.1).2
    rw [hM] at this
    omega
  have hcuts : IsCut A (D - 1) ∧ IsCut B (D - 1) := by
    have h := hc0.2.1
    have hc : c0 = D - 1 := by omega
    rw [hc] at h
    have hle : D - 1 < span A := by omega
    exact ⟨⟨hle, by rw [← height_A _ hle.le]; exact h.1⟩,
      ⟨hspan ▸ hle, by rw [← height_B _ hle.le]; exact h.2⟩⟩
  have hcuts' : IsCut A (span A - D) ∧ IsCut B (span A - D) := by
    have h := hc1.2.1
    have hc : c1 = span A - D := by omega
    rw [hc] at h
    have hle : span A - D < span A := by omega
    exact ⟨⟨hle, by rw [← height_A _ hle.le]; exact h.1⟩,
      ⟨hspan ▸ hle, by rw [← height_B _ hle.le]; exact h.2⟩⟩
  -- the words agree outside `[D, N - D]`
  have window : ∀ k ≤ span A, (k < D ∨ span A < k + D) →
      (k ∈ boundaryX A ↔ k ∈ boundaryX B) ∧ (k ∈ boundaryY A ↔ k ∈ boundaryY B) := by
    intro k hk hout
    have hno : ¬ SkewCoframeRigidity.LastCut.FlagsDiffer St.A St.B (k : ℤ) := fun h => by
      have := w5 k h
      rw [hM] at this
      omega
    simp only [SkewCoframeRigidity.LastCut.FlagsDiffer, not_or, not_not] at hno
    have mem : ∀ f : Fin (S.rows + 1) → ℕ,
        (∃ i : Fin (S.rows + 1), ((f i.rev : ℕ) : ℤ) = (k : ℤ)) ↔ ∃ i, f i = k := by
      intro f
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i.rev, by exact_mod_cast hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i.rev, by rw [Fin.rev_rev]; exact_mod_cast hi⟩
    have memT : ∀ g : Fin (T.rows + 1) → ℕ,
        (∃ i : Fin (S.rows + 1), g (Fin.cast (by rw [hrows]) i) = k) ↔ ∃ i, g i = k := by
      intro g
      constructor
      · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨Fin.cast (by rw [hrows]) i, by simpa using hi⟩
    constructor
    · rw [S.mem_boundaryX, T.mem_boundaryX, ← mem S.x, ← memT T.x, ← mem tx]
      exact hno.1
    · rw [S.mem_boundaryY, T.mem_boundaryY, ← mem S.y, ← memT T.y, ← mem ty]
      exact hno.2
  refine ⟨fun k hk hout => ?_, hcuts.1, hcuts'.1, hcuts.2, hcuts'.2⟩
  have hcA := closedWord_wordX_wordY hA
  have hcB : ClosedWord (span A) (wordX B) (wordY B) := hspan ▸ closedWord_wordX_wordY hB
  have bits : ∀ {a b : ℤ}, a = 0 ∨ a = 1 → b = 0 ∨ b = 1 → (a = 1 ↔ b = 1) → a = b := by
    intro a b ha hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab ⊢
  have hw := window k hk hout
  simp only [boundaryX, boundaryY, Finset.mem_filter, Finset.mem_range, ← hspan,
    Nat.lt_succ_of_le hk, true_and] at hw
  exact ⟨bits (hcB.binary_le hk).1 (hcA.binary_le hk).1 hw.1.symm,
    bits (hcB.binary_le hk).2 (hcA.binary_le hk).2 hw.2.symm⟩

/-- **The cut at the lag**: height one just before the first index at which the inputs differ. -/
theorem cutAtLag : SkewExistenceAyb.Induction.CutAtLagStatement := by
  intro A B hA hB hsch q hq
  have h0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun h => hq.differ ?_
    rw [h, uA_zero, uA_zero]
  exact (cutWindow A B hA hB hsch q h0 (fun i hi => (hq.agree i hi).symm)
    (fun h => hq.differ h.symm)).2.1.2

/-! ## The unconditional forms -/

/-- **`eq:half`**: the lag of a nonliteral coequal pair satisfies `2 D < N`. -/
theorem eq_half {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hne : ¬ IsTranslate A B) {D : ℕ} (hD : 0 < D)
    (hu : ∀ i < D, uA hA i = uA hB i) (hd : uA hA D ≠ uA hB D) : 2 * D < span A :=
  two_mul_lt_of_window hA hB h hne (cutWindow A B hA hB h D hD hu hd).1

/-- **`eq:pivot`**, unconditionally. -/
theorem Coequal.pivot_unconditional {F G : Diagram} {N : ℕ} (h : Coequal F G N)
    (hne : ¬ IsTranslate F G) :
    ∃ D m Q, 0 < D ∧ (∀ i < D, uA h.left i = uA h.right i) ∧ uA h.left D ≠ uA h.right D ∧
      VanishesBelow (ent h.xM) N m ∧ Q ≤ m ∧ ent h.xM Q (m - Q) ≠ 0 ∧
      (∀ i < Q, ent h.xM i (m - i) = 0) ∧
      D ≤ Q ∧ 2 * Q + 1 ≤ m ∧ m ≤ N ∧ (m = N → Q = D) :=
  h.pivot cutWindow hne

/-- **`lem:first-coefficient`**, the index of the first difference, unconditionally. -/
theorem first_difference_unconditional {N : ℕ} {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hAN : span A = N) (hBN : span B = N) (hne : ¬ IsTranslate A B) :
    ∃ l, 1 ≤ l ∧ l < N ∧ IsCut A (l - 1) ∧
      (∀ k < l, wordX B k = wordX A k ∧ wordY B k = wordY A k) ∧
      (∀ i < l, uA hA i = uA hB i) ∧ ∃ a : ℕ+, l ≤ a ∧ dh a (uA hB l - uA hA l) ≠ 0 ∧
        (heightB A l ≠ 1 ∨ heightB B l ≠ 1 → l < a) :=
  first_difference cutWindow hA hB hAN hBN hne

end SkewExistenceAyb
