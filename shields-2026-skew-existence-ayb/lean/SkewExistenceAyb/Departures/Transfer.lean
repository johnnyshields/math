/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.SortedMinor
import SkewExistenceAyb.Departures.TerminalProduct

/-!
# The transfer of the vacancy test

`VacancyTransfer`, and with it `eq:complementary-test` of `lem:complementary-sites`.

**Differs from the paper's route.**  The deformation `u_i = λ Y_i (Lu)_i` is read as a change of
the heat matrix over the dual numbers, so that the product formula at a vacancy is one identity of
determinants of a lower triangular matrix, valid before and after the deformation.  The turned
word is not used: its determinants are those of the reflected transpose.  The first insertion on
each factor comes from the substitution `h_M ↦ h_M + 1`.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)
open TrivSqZeroExt (inl inr fst snd)

variable {N : ℕ}

/-! ### The deformed heat matrix -/

theorem lamT_eq_zero {i k : Fin (N + 1)} (h : i < k) : lamT N i k = 0 := by
  rw [lamT, of_apply, hh_of_neg]
  have : i.val < k.val := h
  omega

theorem lamT_diag (v : Fin (N + 1)) : lamT N v v = 1 := by
  rw [lamT, of_apply, sub_self, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, hh_natCast, hPos,
    dite_eq_right (lt_irrefl 0)]

theorem lamT_rev (i k : Fin (N + 1)) : lamT N i.rev k.rev = lamT N k i := by
  rw [lamT, of_apply, of_apply]
  congr 1
  have h1 := i.isLt
  have h2 := k.isLt
  simp only [Fin.val_rev]
  omega

/-- The first order change of the heat matrix when the position `q` is installed with weight
`Y q`. -/
noncomputable def heatShift (N : ℕ) (Y : Fin (N + 1) → ℤ) (i k : Fin (N + 1)) : Lambda :=
  -∑ q, (Y q : Lambda) * (lamT N i q * lamT N q k)

/-- The deformed heat matrix over the dual numbers. -/
noncomputable def heatDual (N : ℕ) (Y : Fin (N + 1) → ℤ) (i k : Fin (N + 1)) :
    TrivSqZeroExt Lambda Lambda :=
  inl (lamT N i k) + inr (heatShift N Y i k)

theorem lamT_low (i k : Fin (N + 1)) (h : i < k) : lamT N i k = 0 := lamT_eq_zero h

theorem heatDual_low (Y : Fin (N + 1) → ℤ) (i k : Fin (N + 1)) (h : i < k) :
    heatDual N Y i k = 0 := by
  have z : heatShift N Y i k = 0 := by
    unfold heatShift
    rw [sum_eq_zero, neg_zero]
    intro q _
    rcases lt_or_ge i q with c | c
    · rw [lamT_eq_zero c, zero_mul, mul_zero]
    · rw [lamT_eq_zero (lt_of_le_of_lt c h), mul_zero, mul_zero]
  rw [heatDual, lamT_eq_zero h, z, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]

theorem heatDual_rev (Y : Fin (N + 1) → ℤ) (i k : Fin (N + 1)) :
    heatDual N (Y ∘ Fin.rev) i k = heatDual N Y k.rev i.rev := by
  have z : heatShift N (Y ∘ Fin.rev) i k = heatShift N Y k.rev i.rev := by
    unfold heatShift
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm fun q => (Y q : Lambda) * (lamT N k.rev q * lamT N q i.rev)]
    refine sum_congr rfl fun q _ => ?_
    simp only [Function.comp_apply, Fin.revPerm_apply, lamT_rev]
    ring
  rw [heatDual, heatDual, lamT_rev, z]

/-- The first order part of a minor of the deformed heat matrix. -/
noncomputable def dminor (Y : Fin (N + 1) → ℤ) (P Q : Finset (Fin (N + 1))) : Lambda :=
  (minor (heatDual N Y) P Q).snd

theorem fst_minor_heatDual (Y : Fin (N + 1) → ℤ) (P Q : Finset (Fin (N + 1))) :
    (minor (heatDual N Y) P Q).fst = minor (lamT N) P Q := by
  have h := minor_map (TrivSqZeroExt.fstHom Lambda Lambda Lambda).toRingHom (heatDual N Y) P Q
  have e : (fun i k => (TrivSqZeroExt.fstHom Lambda Lambda Lambda).toRingHom (heatDual N Y i k))
      = lamT N := by
    funext i k
    change fst (heatDual N Y i k) = _
    rw [heatDual, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  rw [e] at h
  exact h

/-- The first order part as a sum over the installed positions. -/
theorem dminor_eq (Y : Fin (N + 1) → ℤ) {P Q : Finset (Fin (N + 1))} {n : ℕ}
    (f g : Fin n → Fin (N + 1)) (hf : StrictMono f) (hg : StrictMono g)
    (iP : univ.image f = P) (iQ : univ.image g = Q) :
    dminor Y P Q = -∑ q, (Y q : Lambda) * ((fun k => lamT N q (g k))
      ⬝ᵥ ((Matrix.of fun i k => lamT N (f i) (g k)).adjugate *ᵥ fun i => lamT N (f i) q)) := by
  set A : Matrix (Fin n) (Fin n) Lambda := Matrix.of fun i k => lamT N (f i) (g k) with hA
  set B : Matrix (Fin n) (Fin n) Lambda := Matrix.of fun i k => heatShift N Y (f i) (g k) with hB
  have e : (Matrix.of fun i k => heatDual N Y (f i) (g k))
      = Matrix.of fun i k => (inl (A i k) + inr (B i k) : TrivSqZeroExt Lambda Lambda) := rfl
  rw [dminor, minor_eq (heatDual N Y) f g hf hg iP iQ, e, snd_det]
  have Be : B = -∑ q, (Y q : Lambda)
      • vecMulVec (fun i => lamT N (f i) q) (fun k => lamT N q (g k)) := by
    ext i k : 1
    simp only [hB, of_apply, heatShift, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
  rw [Be, Matrix.mul_neg, trace_neg, Matrix.mul_sum, trace_sum]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem dminor_neg (Y : Fin (N + 1) → ℤ) (P Q : Finset (Fin (N + 1))) :
    dminor (-Y) P Q = -dminor Y P Q := by
  by_cases h : P.card = Q.card
  · set f := P.orderEmbOfFin h
    set g := Q.orderEmbOfFin rfl
    have iP : univ.image f = P := image_orderEmbOfFin_univ P h
    have iQ : univ.image g = Q := image_orderEmbOfFin_univ Q rfl
    rw [dminor_eq (-Y) f g f.strictMono g.strictMono iP iQ,
      dminor_eq Y f g f.strictMono g.strictMono iP iQ]
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib]
  · have z : ∀ Z : Fin (N + 1) → ℤ, dminor Z P Q = 0 := fun Z => by
      rw [dminor, minor, dite_eq_right h, TrivSqZeroExt.snd_zero]
    rw [z, z, neg_zero]

theorem self_eq_neg_lambda {a : Lambda} (h : a = -a) : a = 0 := by
  have : (2 : Lambda) * a = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-! ### Positions and shifts -/

/-- The rise set of a diagram as positions of `[0, M]`. -/
def bX (Z : Diagram) (M : ℕ) : Finset (Fin (M + 1)) := univ.filter fun k => k.val ∈ boundaryX Z

/-- The fall set of a diagram as positions of `[0, M]`. -/
def bY (Z : Diagram) (M : ℕ) : Finset (Fin (M + 1)) := univ.filter fun k => k.val ∈ boundaryY Z

theorem mem_bX {Z : Diagram} {M : ℕ} {k : Fin (M + 1)} : k ∈ bX Z M ↔ k.val ∈ boundaryX Z := by
  simp [bX]

theorem mem_bY {Z : Diagram} {M : ℕ} {k : Fin (M + 1)} : k ∈ bY Z M ↔ k.val ∈ boundaryY Z := by
  simp [bY]

/-- The increasing listings of the two supports of a connected diagram. -/
theorem exists_seat_listing {Z : Diagram} (hZ : IsConnectedSkew Z) {M : ℕ} (hM : span Z = M) :
    ∃ (n : ℕ) (f g : Fin (n + 1) → Fin (M + 1)), StrictMono f ∧ StrictMono g
      ∧ univ.image f = bX Z M ∧ univ.image g = bY Z M ∧ f (Fin.last n) = Fin.last M
      ∧ g 0 = 0 ∧ cellSchur Z = (Matrix.of fun i k => lamT M (f i) (g k)).det := by
  obtain ⟨T⟩ := nonempty_seats hZ
  have xM : ∀ i, T.x i < M + 1 := fun i => Nat.lt_succ_of_le (hM ▸ T.x_le i)
  have yM : ∀ i, T.y i < M + 1 := fun i => (hM ▸ T.y_lt i).trans (Nat.lt_succ_self _)
  refine ⟨T.rows, fun i => ⟨T.x i, xM i⟩, fun i => ⟨T.y i, yM i⟩, fun a b h => T.x_mono h,
    fun a b h => T.y_mono h, ?_, ?_, ?_, ?_, ?_⟩
  · ext k
    rw [mem_bX, T.mem_boundaryX, mem_image]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, congrArg Fin.val h⟩, fun ⟨i, h⟩ => ⟨i, mem_univ _, Fin.ext h⟩⟩
  · ext k
    rw [mem_bY, T.mem_boundaryY, mem_image]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, congrArg Fin.val h⟩, fun ⟨i, h⟩ => ⟨i, mem_univ _, Fin.ext h⟩⟩
  · exact Fin.ext (T.x_last.trans hM)
  · exact Fin.ext T.y_zero
  · rw [T.schur_eq, jtDet]
    rfl

theorem minor_eq_cellSchur {Z : Diagram} (hZ : IsConnectedSkew Z) {M : ℕ} (hM : span Z = M) :
    minor (lamT M) (bX Z M) (bY Z M) = cellSchur Z := by
  obtain ⟨n, f, g, hf, hg, iX, iY, -, -, e⟩ := exists_seat_listing hZ hM
  rw [e, minor_eq (lamT M) f g hf hg iX iY]

/-- The position `lo + k` of `[0, N]`. -/
def shiftPos (lo M : ℕ) (h : lo + M ≤ N) (k : Fin (M + 1)) : Fin (N + 1) :=
  ⟨lo + k.val, by have := k.isLt; omega⟩

theorem shiftPos_strictMono (lo M : ℕ) (h : lo + M ≤ N) : StrictMono (shiftPos (N := N) lo M h) :=
  fun a b c => by
    have : a.val < b.val := c
    exact Fin.lt_def.2 (by simp only [shiftPos]; omega)

theorem lamT_shiftPos (lo M : ℕ) (h : lo + M ≤ N) (a b : Fin (M + 1)) :
    lamT N (shiftPos lo M h a) (shiftPos lo M h b) = lamT M a b := by
  rw [lamT, lamT, of_apply, of_apply]
  congr 1
  simp only [shiftPos]
  push_cast
  ring

theorem heatDual_shiftPos (lo M : ℕ) (h : lo + M ≤ N) (Y : Fin (N + 1) → ℤ) (a b : Fin (M + 1)) :
    heatDual N Y (shiftPos lo M h a) (shiftPos lo M h b)
      = heatDual M (Y ∘ shiftPos lo M h) a b := by
  have z : heatShift N Y (shiftPos lo M h a) (shiftPos lo M h b)
      = heatShift M (Y ∘ shiftPos lo M h) a b := by
    unfold heatShift
    congr 1
    have inj := (shiftPos_strictMono (N := N) lo M h).injective
    rw [← sum_subset (subset_univ (univ.image (shiftPos (N := N) lo M h))),
      sum_image inj.injOn]
    · refine sum_congr rfl fun q _ => ?_
      rw [lamT_shiftPos, lamT_shiftPos]
      rfl
    · intro q _ hq
      have out : q.val < lo + b.val ∨ lo + a.val < q.val := by
        by_contra c
        push Not at c
        have := a.isLt
        refine hq (mem_image.2 ⟨⟨q.val - lo, by omega⟩, mem_univ _, Fin.ext ?_⟩)
        simp only [shiftPos]
        omega
      rcases out with c | c
      · rw [lamT_eq_zero (show q < shiftPos lo M h b from c), mul_zero, mul_zero]
      · rw [lamT_eq_zero (show shiftPos lo M h a < q from c), zero_mul, mul_zero]
  rw [heatDual, heatDual, lamT_shiftPos, z]

theorem minor_shift {R : Type*} [CommRing R] (lo M : ℕ) (h : lo + M ≤ N)
    (A : Fin (N + 1) → Fin (N + 1) → R) (B : Fin (M + 1) → Fin (M + 1) → R)
    (e : ∀ a b, A (shiftPos lo M h a) (shiftPos lo M h b) = B a b)
    (P Q : Finset (Fin (M + 1))) (c : P.card = Q.card) :
    minor A (P.image (shiftPos lo M h)) (Q.image (shiftPos lo M h)) = minor B P Q := by
  set f := P.orderEmbOfFin c
  set g := Q.orderEmbOfFin rfl
  have iP : univ.image f = P := image_orderEmbOfFin_univ P c
  have iQ : univ.image g = Q := image_orderEmbOfFin_univ Q rfl
  have m := shiftPos_strictMono (N := N) lo M h
  rw [minor_eq B f g f.strictMono g.strictMono iP iQ,
    minor_eq A (shiftPos lo M h ∘ f) (shiftPos lo M h ∘ g) (m.comp f.strictMono)
      (m.comp g.strictMono) (by rw [← image_image, iP]) (by rw [← image_image, iQ])]
  congr 1
  ext i k : 1
  exact e _ _

/-! ### The outputs as determinants -/

/-- **The output at a vacancy** is a determinant with the last row replaced, over the adjugate
entry at the corner. -/
theorem signal_mul_adjugate {Z : Diagram} (hZ : IsConnectedSkew Z) {M : ℕ} (hM : span Z = M)
    {n : ℕ} (f g : Fin (n + 1) → Fin (M + 1)) (hf : StrictMono f) (hg : StrictMono g)
    (iX : univ.image f = bX Z M) (iY : univ.image g = bY Z M) (top : f (Fin.last n) = Fin.last M)
    (bot : g 0 = 0) (s : Fin (M + 1)) (sY : s.val ∉ boundaryY Z) (sM : s.val < M) :
    coeff s.val (signal hZ M) * algebraMap Lambda HField
          ((Matrix.of fun i k => lamT M (f i) (g k)).adjugate 0 (Fin.last n))
        = algebraMap Lambda HField (rowSub (lamT M) f g (Fin.last M) s)
      ∧ (Matrix.of fun i k => lamT M (f i) (g k)).adjugate 0 (Fin.last n) ≠ 0 := by
  set κf : Lambda →+* HField := algebraMap Lambda HField with hκf
  have κi : Function.Injective κf := IsFractionRing.injective Lambda HField
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i k => lamT M (f i) (g k) with hA
  set AK := A.map κf with hAK
  set P : Fin (n + 1) → HField := fun k => uA hZ (g k).val with hP
  set row : Fin (n + 1) → HField := fun k => κf (lamT M s (g k)) with hrow
  set χ : HField := coeff M (hS * uS hZ) with hχ
  have gY : ∀ k, (g k).val ∈ boundaryY Z := fun k => by
    have : g k ∈ bY Z M := iY ▸ mem_image_of_mem _ (mem_univ _)
    exact mem_bY.1 this
  have fX : ∀ k, (f k).val ∈ boundaryX Z := fun k => by
    have : f k ∈ bX Z M := iX ▸ mem_image_of_mem _ (mem_univ _)
    exact mem_bX.1 this
  have entry : ∀ i k : Fin (M + 1), κf (lamT M i k)
      = if k.val ≤ i.val then hK (i.val - k.val) else 0 := by
    intro i k
    rw [lamT, of_apply]
    split_ifs with h
    · rw [← Nat.cast_sub h, hh_natCast]
      rfl
    · rw [hh_of_neg (by omega), map_zero]
  have ginj : Function.Injective fun k => (g k).val := fun a b h => hg.injective (Fin.ext h)
  have heat : ∀ v : Fin (M + 1),
      coeff v.val (hS * uS hZ) = ∑ k, κf (lamT M v (g k)) * P k := by
    intro v
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have l : ∑ k ∈ range (v.val + 1), coeff k (uS hZ) * coeff (v.val - k) hS
        = ∑ k ∈ (univ.image fun k => (g k).val).filter (· ≤ v.val),
            hK (v.val - k) * coeff k (uS hZ) := by
      symm
      refine (sum_congr rfl fun k _ => ?_).trans (sum_subset (fun k hk => ?_) fun k hk hk' => ?_)
      · rw [mul_comm, hS, PowerSeries.coeff_mk]
      · exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hk).2)
      · have z : coeff k (uS hZ) = 0 := by
          rw [coeff_uS]
          refine (isInput_uA hZ).support k fun h => hk' (mem_filter.2 ⟨?_, ?_⟩)
          · have kM : k ≤ M := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans
              (Nat.lt_succ_iff.1 v.isLt)
            have : (⟨k, Nat.lt_succ_of_le kM⟩ : Fin (M + 1)) ∈ univ.image g := by
              rw [iY]
              exact mem_bY.2 h
            obtain ⟨i, -, e⟩ := mem_image.1 this
            exact mem_image.2 ⟨i, mem_univ _, congrArg Fin.val e⟩
          · exact Nat.lt_succ_iff.1 (mem_range.1 hk)
        rw [z, zero_mul]
    rw [l, sum_filter, sum_image ginj.injOn]
    refine sum_congr rfl fun k _ => ?_
    rw [entry, hP]
    simp only [coeff_uS, ite_mul, zero_mul]
  have AP : AK *ᵥ P = χ • Pi.single (Fin.last n) 1 := by
    funext i
    have z : (AK *ᵥ P) i = ∑ k, κf (lamT M (f i) (g k)) * P k := rfl
    rw [z, ← heat, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · rw [h, top, Fin.val_last, mul_one]
    · rw [mul_zero, coeff_hS_mul_uS]
      refine (isInput_uA hZ).test _ (fX i) fun c => h ?_
      exact hf.injective ((Fin.ext (c.trans hM)).trans top.symm)
  have AK0 : AK.det ≠ 0 := by
    have e : A.det = cellSchur Z := by
      rw [← minor_eq_cellSchur hZ hM, minor_eq (lamT M) f g hf hg iX iY]
    obtain ⟨T⟩ := nonempty_seats hZ
    rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.map_det, e]
    exact (map_ne_zero_iff κf κi).2 T.cellSchur_ne_zero
  have scaled : AK.det • P = χ • (AK.adjugate *ᵥ Pi.single (Fin.last n) 1) := by
    rw [← mulVec_smul, ← AP, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have P0 : P 0 = 1 := by
    simp only [hP, bot, Fin.val_zero, uA_zero]
  have atHead : AK.det = χ * AK.adjugate 0 (Fin.last n) := by
    have := congrFun scaled 0
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this
    rwa [P0, mul_one] at this
  have sig : coeff s.val (signal hZ M) = row ⬝ᵥ P := by
    have z : coeff s.val (uS hZ) = 0 := by
      rw [coeff_uS]
      exact (isInput_uA hZ).support _ sY
    rw [signal, map_sub, coeff_strictHead, ite_eq_left sM, ← coeff_hS_mul_uS hZ, z, sub_zero,
      heat]
    rfl
  have d : row ⬝ᵥ (AK.adjugate *ᵥ Pi.single (Fin.last n) 1)
      = (AK.updateRow (Fin.last n) row).det := by
    rw [dotProduct_mulVec, dotProduct_single, mul_one, ← cramer_transpose_apply,
      cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
  have cramer : coeff s.val (signal hZ M) * AK.adjugate 0 (Fin.last n)
      = (AK.updateRow (Fin.last n) row).det := by
    have e : AK.det * (row ⬝ᵥ P)
        = χ * (row ⬝ᵥ (AK.adjugate *ᵥ Pi.single (Fin.last n) 1)) := by
      rw [← smul_eq_mul, ← dotProduct_smul, scaled, dotProduct_smul, smul_eq_mul]
    have χ0 : χ ≠ 0 := fun h => AK0 (by rw [atHead, h, zero_mul])
    refine mul_left_cancel₀ χ0 ?_
    rw [← d, ← e, atHead, sig]
    ring
  have adj : AK.adjugate 0 (Fin.last n) = κf (A.adjugate 0 (Fin.last n)) := by
    rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  have upd : (AK.updateRow (Fin.last n) row).det = κf (rowSub (lamT M) f g (Fin.last M) s) := by
    unfold rowSub
    rw [RingHom.map_det]
    congr 1
    ext i k : 1
    rw [RingHom.mapMatrix_apply, map_apply, of_apply, updateRow_apply]
    split_ifs with h
    · rw [h, top, Function.update_self]
    · rw [Function.update_of_ne fun c => h (hf.injective (c.trans top.symm))]
      rfl
  refine ⟨by rw [← adj, ← upd, cramer], fun h => AK0 ?_⟩
  rw [atHead, adj, h, map_zero, mul_zero]

/-- The corner entry of the adjugate is the proper minor up to sign. -/
theorem adjugate_corner {R : Type*} [CommRing R] {M n : ℕ} (A : Fin (M + 1) → Fin (M + 1) → R)
    (f g : Fin (n + 1) → Fin (M + 1)) (hf : StrictMono f) (hg : StrictMono g)
    {P Q : Finset (Fin (M + 1))} (iP : univ.image f = P) (iQ : univ.image g = Q)
    (top : f (Fin.last n) = Fin.last M) (bot : g 0 = 0) :
    (Matrix.of fun i k => A (f i) (g k)).adjugate 0 (Fin.last n)
      = (-1) ^ n * minor A (P.erase (Fin.last M)) (Q.erase 0) := by
  have iP' : univ.image (f ∘ Fin.castSucc) = P.erase (Fin.last M) := by
    ext x
    rw [mem_erase, ← iP, ← top]
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨fun c => (Fin.castSucc_lt_last i).ne (hf.injective c), _, rfl⟩
    · rintro ⟨x0, i, rfl⟩
      have : i ≠ Fin.last n := fun e => x0 (by rw [e])
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 this
      exact ⟨k, rfl⟩
  have iQ' : univ.image (g ∘ Fin.succ) = Q.erase 0 := by
    ext x
    rw [mem_erase, ← iQ, ← bot]
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨fun c => Fin.succ_ne_zero i (hg.injective c), _, rfl⟩
    · rintro ⟨x0, i, rfl⟩
      have : i ≠ 0 := fun e => x0 (by rw [e])
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 this
      exact ⟨k, rfl⟩
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.val_last, Fin.val_zero, add_zero,
    minor_eq A (f ∘ Fin.castSucc) (g ∘ Fin.succ) (hf.comp Fin.strictMono_castSucc)
      (hg.comp Fin.strictMono_succ) iP' iQ']
  congr 2
  ext i k : 1
  simp only [submatrix_apply, of_apply, Fin.succAbove_last, Fin.succAbove_zero,
    Function.comp_apply]

/-- `v[s] (Mv)_s K² = rowSub · colSub`, with `K` the proper minor. -/
theorem vacancyValue_mul_sq {Z : Diagram} (hZ : IsConnectedSkew Z) {M : ℕ} (hM : span Z = M)
    {n : ℕ} (f g : Fin (n + 1) → Fin (M + 1)) (hf : StrictMono f) (hg : StrictMono g)
    (iX : univ.image f = bX Z M) (iY : univ.image g = bY Z M) (top : f (Fin.last n) = Fin.last M)
    (bot : g 0 = 0) (s : Fin (M + 1)) (sY : s.val ∉ boundaryY Z) (sX : s.val ∉ boundaryX Z) :
    vacancyValue hZ M s * algebraMap Lambda HField
          (minor (lamT M) ((bX Z M).erase (Fin.last M)) ((bY Z M).erase 0)) ^ 2
        = algebraMap Lambda HField (rowSub (lamT M) f g (Fin.last M) s
            * colSub (lamT M) f g 0 s)
      ∧ minor (lamT M) ((bX Z M).erase (Fin.last M)) ((bY Z M).erase 0) ≠ 0 := by
  have s0 : 0 < s.val := Nat.pos_of_ne_zero fun h =>
    sY (mem_boundaryY_iff.2 ⟨by omega, by rw [h, wordY_zero]⟩)
  have sM : s.val < M := lt_of_le_of_ne (Nat.lt_succ_iff.1 s.isLt) fun h =>
    sX (mem_boundaryX_iff.2 ⟨by omega, by rw [h, ← hM, wordX_span hZ]⟩)
  have hZr := isConnectedSkew_rotate hZ
  have hMr : span (rotate Z) = M := by rw [span_rotate, hM]
  set f' := Fin.rev ∘ g ∘ Fin.rev with hf'
  set g' := Fin.rev ∘ f ∘ Fin.rev with hg'
  have rv : ∀ k : Fin (M + 1), k.rev.val = M - k.val := fun k => by rw [Fin.val_rev]; omega
  have XR : (bY Z M).image Fin.rev = bX (rotate Z) M := by
    ext k
    rw [mem_bX, mem_boundaryX_rotate hZ, hM, mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨by rw [rv]; omega, ?_⟩
      rw [rv, Nat.sub_sub_self (Nat.lt_succ_iff.1 a.isLt)]
      exact mem_bY.1 ha
    · rintro ⟨-, h⟩
      exact ⟨k.rev, mem_bY.2 (by rwa [rv]), Fin.rev_rev _⟩
  have YR : (bX Z M).image Fin.rev = bY (rotate Z) M := by
    ext k
    rw [mem_bY, mem_boundaryY_rotate hZ, hM, mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨by rw [rv]; omega, ?_⟩
      rw [rv, Nat.sub_sub_self (Nat.lt_succ_iff.1 a.isLt)]
      exact mem_bX.1 ha
    · rintro ⟨-, h⟩
      exact ⟨k.rev, mem_bX.2 (by rwa [rv]), Fin.rev_rev _⟩
  have iX' : univ.image f' = bX (rotate Z) M := by rw [hf', image_rev_listing, iY, XR]
  have iY' : univ.image g' = bY (rotate Z) M := by rw [hg', image_rev_listing, iX, YR]
  have top' : f' (Fin.last n) = Fin.last M := by
    simp only [hf', Function.comp_apply, Fin.rev_last, bot, Fin.rev_zero]
  have bot' : g' 0 = 0 := by
    simp only [hg', Function.comp_apply, Fin.rev_zero, top, Fin.rev_last]
  have tY : s.rev.val ∉ boundaryY (rotate Z) := fun c => sX (by
    have := ((mem_boundaryY_rotate hZ).1 c).2
    rwa [hM, rv, Nat.sub_sub_self sM.le] at this)
  have tM : s.rev.val < M := by rw [rv]; omega
  obtain ⟨e1, a1⟩ := signal_mul_adjugate hZ hM f g hf hg iX iY top bot s sY sM
  obtain ⟨e2, -⟩ := signal_mul_adjugate hZr hMr f' g' (strictMono_rev_listing hg)
    (strictMono_rev_listing hf) iX' iY' top' bot' s.rev tY tM
  have anti : ∀ i k : Fin (M + 1), lamT M i k = lamT M k.rev i.rev := fun i k =>
    (lamT_rev k i).symm
  have row : rowSub (lamT M) f' g' (Fin.last M) s.rev = colSub (lamT M) f g 0 s := by
    rw [hf', hg', rowSub_anti (lamT M) (lamT M) anti f g s.rev, Fin.rev_rev]
  have cX : (bX Z M).card = (bY Z M).card := by
    rw [← iX, ← iY, card_image_of_injective _ hf.injective, card_image_of_injective _ hg.injective]
  have K' : minor (lamT M) ((bX (rotate Z) M).erase (Fin.last M)) ((bY (rotate Z) M).erase 0)
      = minor (lamT M) ((bX Z M).erase (Fin.last M)) ((bY Z M).erase 0) := by
    have l : (Fin.last M) ∈ bX Z M := by
      rw [← iX, ← top]
      exact mem_image_of_mem _ (mem_univ _)
    have z : (0 : Fin (M + 1)) ∈ bY Z M := by
      rw [← iY, ← bot]
      exact mem_image_of_mem _ (mem_univ _)
    have e3 : (bX (rotate Z) M).erase (Fin.last M) = ((bY Z M).erase 0).image Fin.rev := by
      rw [image_erase Fin.rev_injective, XR, Fin.rev_zero]
    have e4 : (bY (rotate Z) M).erase 0 = ((bX Z M).erase (Fin.last M)).image Fin.rev := by
      rw [image_erase Fin.rev_injective, YR, Fin.rev_last]
    rw [e3, e4]
    have back : ∀ s : Finset (Fin (M + 1)), (s.image Fin.rev).image Fin.rev = s := fun s => by
      rw [image_image]
      simp [Function.comp_def]
    rw [minor_anti (lamT M) (lamT M) anti _ _ (by
      rw [card_image_of_injective _ Fin.rev_injective, card_image_of_injective _ Fin.rev_injective,
        card_erase_of_mem z, card_erase_of_mem l, cX]), back, back]
  have c1 := adjugate_corner (lamT M) f g hf hg iX iY top bot
  have c2 := adjugate_corner (lamT M) f' g' (strictMono_rev_listing hg)
    (strictMono_rev_listing hf) iX' iY' top' bot'
  rw [K'] at c2
  set K := minor (lamT M) ((bX Z M).erase (Fin.last M)) ((bY Z M).erase 0) with hK'
  have K0 : K ≠ 0 := fun h => a1 (by rw [c1, h, mul_zero])
  refine ⟨?_, K0⟩
  have jX : s.val ∉ boundaryX Z := sX
  rw [c1] at e1
  rw [c2, row] at e2
  rw [vacancyValue_eq_mul hZ hM s s0 sM jX, ← rv]
  have sq : ((-1 : HField)) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [map_mul, map_pow, map_neg, map_one] at e1 e2 ⊢
  linear_combination (coeff s.rev.val (signal hZr M) * ((-1 : HField) ^ n
      * algebraMap Lambda HField K)) * e1
    + algebraMap Lambda HField (rowSub (lamT M) f g (Fin.last M) s) * e2
    - coeff s.val (signal hZ M) * coeff s.rev.val (signal hZr M)
      * algebraMap Lambda HField K ^ 2 * sq

/-! ### The first insertion from the first order part -/

/-- **Derivative proportional to the determinant implies the first insertion.** -/
theorem firstInsertion_of_dminor {Z : Diagram} (hZ : IsConnectedSkew Z) {M : ℕ} (hM : span Z = M)
    (hM0 : 0 < M) {S : Finset (Fin (M + 1))}
    (hSm : ∀ k, k ∈ S ↔ k.val ∉ boundaryY Z ∧ k.val ∉ boundaryX Z)
    (Y : Fin (M + 1) → ℤ) (supp : ∀ k, Y k ≠ 0 → k ∈ S) {r : ℚ}
    (der : dminor Y (bX Z M) (bY Z M) = MvPolynomial.C r * minor (lamT M) (bX Z M) (bY Z M)) :
    FirstInsertion hZ M S fun s => (Y s.1 : ℚ) := by
  obtain ⟨n, f, g, hf, hg, iX, iY, top, bot, eS⟩ := exists_seat_listing hZ hM
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i k => lamT M (f i) (g k) with hA
  set rr : Fin (M + 1) → Fin (n + 1) → Lambda := fun q k => lamT M q (g k) with hrr
  set cc : Fin (M + 1) → Fin (n + 1) → Lambda := fun q i => lamT M (f i) q with hcc
  have D : -∑ q, (Y q : Lambda) * (rr q ⬝ᵥ (A.adjugate *ᵥ cc q))
      = MvPolynomial.C r * A.det := by
    rw [← dminor_eq Y f g hf hg iX iY, der, minor_eq (lamT M) f g hf hg iX iY]
  set κf : Lambda →+* HField := algebraMap Lambda HField with hκf
  have κi : Function.Injective κf := IsFractionRing.injective Lambda HField
  set σ := shiftHom M 1 with hσ
  set AK := A.map κf with hAK
  set u : Fin (n + 1) → HField := Pi.single (Fin.last n) 1 with hu
  set w : Fin (n + 1) → HField := Pi.single 0 1 with hw
  set xx : Fin (M + 1) → HField := fun q => (κf ∘ rr q) ⬝ᵥ (AK⁻¹ *ᵥ u) with hxx
  set yy : Fin (M + 1) → HField := fun q => (w ᵥ* AK⁻¹) ⬝ᵥ (κf ∘ cc q) with hyy
  obtain ⟨T⟩ := nonempty_seats hZ
  have AK0 : AK.det ≠ 0 := by
    rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← eS]
    exact (map_ne_zero_iff κf κi).2 T.cellSchur_ne_zero
  have unitA : IsUnit AK.det := isUnit_iff_ne_zero.2 AK0
  have shift : ∀ i k : Fin (M + 1), σ (lamT M i k)
      = lamT M i k + if i.val = M ∧ k.val = 0 then 1 else 0 := by
    intro i k
    have e : lamT M i k
        = (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) Lambda) i k + strictT M i k := by
      rw [strictT, Matrix.sub_apply, add_sub_cancel]
    have o : σ ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) Lambda) i k)
        = (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) Lambda) i k := by
      rw [one_apply]
      split_ifs <;> simp
    rw [e, map_add, o, hσ, shiftHom_strictT hM0, add_assoc]
  have row0 : ∀ i, (f i).val = M ↔ i = Fin.last n := by
    intro i
    constructor
    · intro h
      exact hf.injective ((Fin.ext h).trans top.symm)
    · rintro rfl
      rw [top, Fin.val_last]
  have col0 : ∀ k, (g k).val = 0 ↔ k = 0 := by
    intro k
    constructor
    · intro h
      exact hg.injective ((Fin.ext h).trans bot.symm)
    · rintro rfl
      rw [bot, Fin.val_zero]
  have shiftA : A.map (κf.comp σ) = AK + vecMulVec u w := by
    ext i k : 1
    rw [map_apply, RingHom.comp_apply, hA, of_apply, shift, map_add, Matrix.add_apply, hAK,
      map_apply]
    congr 1
    rw [vecMulVec_apply, hu, hw, Pi.single_apply, Pi.single_apply]
    simp only [row0, col0]
    by_cases q1 : i = Fin.last n <;> by_cases q2 : k = 0 <;> simp [q1, q2]
  set δ : HField := 1 + w ⬝ᵥ (AK⁻¹ *ᵥ u) with hδ
  have detA' : (AK + vecMulVec u w).det = AK.det * δ := by
    have e : AK + vecMulVec u w
        = AK * (1 + replicateCol Unit (AK⁻¹ *ᵥ u) * replicateRow Unit w) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec,
        mulVec_mulVec, mul_nonsing_inv _ unitA, one_mulVec, vecMulVec_eq Unit]
    rw [e, det_mul, det_one_add_replicateCol_mul_replicateRow, ← hδ]
  have mapdet : κf (σ A.det) = AK.det * δ := by
    rw [← detA', ← shiftA, ← RingHom.comp_apply, RingHom.map_det]
    rfl
  have δ0 : δ ≠ 0 := by
    intro z
    rw [z, mul_zero, ← eS] at mapdet
    refine T.cellSchur_ne_zero (shiftHom_injective M ?_)
    rw [map_zero]
    exact κi (mapdet.trans (map_zero _).symm)
  have inv : (AK + vecMulVec u w)⁻¹
      = AK⁻¹ - δ⁻¹ • vecMulVec (AK⁻¹ *ᵥ u) (w ᵥ* AK⁻¹) := by
    refine inv_eq_right_inv ?_
    have a1 : AK * vecMulVec (AK⁻¹ *ᵥ u) (w ᵥ* AK⁻¹) = vecMulVec u (w ᵥ* AK⁻¹) := by
      rw [mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv _ unitA, one_mulVec]
    have a2 : vecMulVec u w * AK⁻¹ = vecMulVec u (w ᵥ* AK⁻¹) := by
      rw [vecMulVec_mul]
    have a3 : vecMulVec u w * vecMulVec (AK⁻¹ *ᵥ u) (w ᵥ* AK⁻¹)
        = (δ - 1) • vecMulVec u (w ᵥ* AK⁻¹) := by
      rw [vecMulVec_mul_vecMulVec, hδ, add_sub_cancel_left, vecMulVec_smul]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      mul_nonsing_inv _ unitA, a1, a2, a3, smul_smul]
    have : δ⁻¹ * (δ - 1) = 1 - δ⁻¹ := by
      rw [mul_sub, inv_mul_cancel₀ δ0, mul_one]
    rw [this, sub_smul, one_smul]
    abel
  have adjK : ∀ (B : Matrix (Fin (n + 1)) (Fin (n + 1)) HField), B.det ≠ 0 →
      B.adjugate = B.det • B⁻¹ := by
    intro B h
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ h, one_smul]
  have adjmap : ∀ (φ : Lambda →+* HField) (q : Fin (M + 1)),
      φ (rr q ⬝ᵥ (A.adjugate *ᵥ cc q)) = (φ ∘ rr q) ⬝ᵥ ((A.map φ).adjugate *ᵥ (φ ∘ cc q)) := by
    intro φ q
    have e : (A.map φ).adjugate = (A.adjugate).map φ := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
      rfl
    rw [e, RingHom.map_dotProduct]
    congr 1
    funext i
    exact RingHom.map_mulVec φ A.adjugate (cc q) i
  -- the shift on one term
  have term : ∀ q ∈ S, κf (σ (rr q ⬝ᵥ (A.adjugate *ᵥ cc q)))
      = δ * κf (rr q ⬝ᵥ (A.adjugate *ᵥ cc q)) - AK.det * (xx q * yy q) := by
    intro q hq
    obtain ⟨qY, qX⟩ := (hSm q).1 hq
    have q0 : q.val ≠ 0 := fun h => qY (mem_boundaryY_iff.2 ⟨by omega, by rw [h, wordY_zero]⟩)
    have qM : q.val ≠ M := fun h => qX (mem_boundaryX_iff.2
      ⟨by omega, by rw [h, ← hM, wordX_span hZ]⟩)
    have r1 : (κf.comp σ) ∘ rr q = κf ∘ rr q := by
      funext k
      simp only [Function.comp_apply, RingHom.comp_apply, hrr]
      rw [shift, ite_eq_right (fun c => qM c.1), add_zero]
    have c1 : (κf.comp σ) ∘ cc q = κf ∘ cc q := by
      funext i
      simp only [Function.comp_apply, RingHom.comp_apply, hcc]
      rw [shift, ite_eq_right (fun c => q0 c.2), add_zero]
    have A' : (AK + vecMulVec u w).det ≠ 0 := by
      rw [detA']
      exact mul_ne_zero AK0 δ0
    rw [← RingHom.comp_apply, adjmap, r1, c1, shiftA, adjmap, ← hAK, adjK _ A', adjK _ AK0,
      detA', inv, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, smul_mulVec,
      dotProduct_smul, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_mulVec,
      dotProduct_smul]
    simp only [smul_eq_mul, hxx, hyy]
    linear_combination (-(AK.det * ((κf ∘ rr q) ⬝ᵥ (AK⁻¹ *ᵥ u))
      * ((w ᵥ* AK⁻¹) ⬝ᵥ (κf ∘ cc q)))) * (mul_inv_cancel₀ δ0)
  -- the sum of the quadratic values vanishes
  have zero : ∑ q ∈ S, (Y q : HField) * (xx q * yy q) = 0 := by
    have full : ∀ F : Fin (M + 1) → HField, ∑ q, (Y q : HField) * F q
        = ∑ q ∈ S, (Y q : HField) * F q := by
      intro F
      symm
      refine sum_subset (subset_univ _) fun q _ hq => ?_
      rw [show Y q = 0 from not_not.1 fun c => hq (supp q c), Int.cast_zero, zero_mul]
    have D1 : -∑ q ∈ S, (Y q : HField) * κf (rr q ⬝ᵥ (A.adjugate *ᵥ cc q))
        = κf (MvPolynomial.C r) * AK.det := by
      have := congrArg κf D
      rw [map_neg, map_sum, map_mul] at this
      simp only [map_mul, map_intCast] at this
      rw [full] at this
      rw [this, hAK, RingHom.map_det]
      rfl
    have D2 : -∑ q ∈ S, (Y q : HField) * κf (σ (rr q ⬝ᵥ (A.adjugate *ᵥ cc q)))
        = κf (MvPolynomial.C r) * (AK.det * δ) := by
      have := congrArg (fun z => κf (σ z)) D
      simp only [map_neg, map_sum, map_mul, map_intCast] at this
      rw [full] at this
      have c : σ (MvPolynomial.C r) = MvPolynomial.C r := by
        rw [hσ, shiftHom, MvPolynomial.eval₂Hom_C]
      rw [this, c, mapdet]
    rw [sum_congr rfl fun q hq => by rw [term q hq]] at D2
    have split : ∑ q ∈ S, (Y q : HField)
          * (δ * κf (rr q ⬝ᵥ (A.adjugate *ᵥ cc q)) - AK.det * (xx q * yy q))
        = δ * ∑ q ∈ S, (Y q : HField) * κf (rr q ⬝ᵥ (A.adjugate *ᵥ cc q))
          - AK.det * ∑ q ∈ S, (Y q : HField) * (xx q * yy q) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ => by ring
    rw [split] at D2
    have : AK.det * ∑ q ∈ S, (Y q : HField) * (xx q * yy q) = 0 := by
      linear_combination D2 - δ * D1
    exact (mul_eq_zero.1 this).resolve_left AK0
  -- the quadratic values
  have value : ∀ q ∈ S, vacancyValue hZ M q
      * algebraMap Lambda HField
          (minor (lamT M) ((bX Z M).erase (Fin.last M)) ((bY Z M).erase 0)) ^ 2
      = AK.det ^ 2 * (xx q * yy q) := by
    intro q hq
    obtain ⟨qY, qX⟩ := (hSm q).1 hq
    rw [(vacancyValue_mul_sq hZ hM f g hf hg iX iY top bot q qY qX).1, map_mul]
    have r1 : κf (rowSub (lamT M) f g (Fin.last M) q) = AK.det * xx q := by
      have e : rowSub (lamT M) f g (Fin.last M) q = (A.updateRow (Fin.last n) (rr q)).det := by
        unfold rowSub
        congr 1
        ext i k : 1
        rw [of_apply, updateRow_apply]
        split_ifs with h
        · rw [h, top, Function.update_self]
        · rw [Function.update_of_ne fun c => h (hf.injective (c.trans top.symm))]
          rfl
      have d : (A.updateRow (Fin.last n) (rr q)).det
          = rr q ⬝ᵥ (A.adjugate *ᵥ Pi.single (Fin.last n) 1) := by
        rw [dotProduct_mulVec, dotProduct_single, mul_one, ← cramer_transpose_apply,
          cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
      have m : κf ∘ (Pi.single (Fin.last n) 1) = u := by
        funext i
        simp only [Function.comp_apply, hu, Pi.single_apply]
        split_ifs <;> simp
      have adjm : (A.adjugate).map κf = AK.adjugate := by
        rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
      have mv : κf ∘ (A.adjugate *ᵥ Pi.single (Fin.last n) 1) = AK.adjugate *ᵥ u := by
        funext i
        rw [Function.comp_apply, RingHom.map_mulVec, adjm, m]
      rw [e, d, RingHom.map_dotProduct, mv, adjK _ AK0, smul_mulVec, dotProduct_smul,
        smul_eq_mul, hxx]
    have r2 : κf (colSub (lamT M) f g 0 q) = AK.det * yy q := by
      have e : colSub (lamT M) f g 0 q = (A.updateCol 0 (cc q)).det := by
        unfold colSub
        congr 1
        ext i k : 1
        rw [of_apply, updateCol_apply]
        split_ifs with h
        · rw [h, bot, Function.update_self]
        · rw [Function.update_of_ne fun c => h (hg.injective (c.trans bot.symm))]
          rfl
      have d : (A.updateCol 0 (cc q)).det
          = (Pi.single 0 1 ᵥ* A.adjugate) ⬝ᵥ cc q := by
        rw [← cramer_apply, cramer_eq_adjugate_mulVec, ← dotProduct_mulVec,
          single_one_dotProduct]
      have adjm : (A.adjugate).map κf = AK.adjugate := by
        rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
      have m : κf ∘ (Pi.single 0 1 : Fin (n + 1) → Lambda) = w := by
        funext i
        simp only [Function.comp_apply, hw, Pi.single_apply]
        split_ifs <;> simp
      have vm : κf ∘ (Pi.single 0 1 ᵥ* A.adjugate) = w ᵥ* AK.adjugate := by
        funext i
        rw [Function.comp_apply, RingHom.map_vecMul, adjm, m]
      rw [e, d, RingHom.map_dotProduct, vm, adjK _ AK0, vecMul_smul, smul_dotProduct,
        smul_eq_mul, hyy]
    change κf _ * κf _ = _
    rw [r1, r2]
    ring
  unfold FirstInsertion
  have K0 : ∀ q ∈ S, algebraMap Lambda HField
      (minor (lamT M) ((bX Z M).erase (Fin.last M)) ((bY Z M).erase 0)) ≠ 0 := by
    intro q hq
    obtain ⟨qY, qX⟩ := (hSm q).1 hq
    exact (map_ne_zero_iff κf κi).2
      (vacancyValue_mul_sq hZ hM f g hf hg iX iY top bot q qY qX).2
  have e : ∑ s : S, algebraMap ℚ HField (Y s.1 : ℚ) * coeff s.1.val (signal hZ M)
      * (antiBoard M (reflectedRatio hZ) *ᵥ fun j => coeff j.val (signal hZ M)) s.1
      = ∑ q ∈ S, (Y q : HField) * vacancyValue hZ M q := by
    rw [← sum_coe_sort S fun q => (Y q : HField) * vacancyValue hZ M q]
    refine sum_congr rfl fun s _ => ?_
    rw [map_intCast, vacancyValue, mul_assoc]
  rw [e]
  rcases S.eq_empty_or_nonempty with h | ⟨q0, hq0⟩
  · rw [h, sum_empty]
  have : (∑ q ∈ S, (Y q : HField) * vacancyValue hZ M q) * algebraMap Lambda HField
      (minor (lamT M) ((bX Z M).erase (Fin.last M)) ((bY Z M).erase 0)) ^ 2
      = AK.det ^ 2 * ∑ q ∈ S, (Y q : HField) * (xx q * yy q) := by
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mul_assoc, value q hq]
    ring
  rw [zero, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 (K0 q0 hq0))

end SkewExistenceAyb
