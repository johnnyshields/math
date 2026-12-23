/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FirstHeadCounts.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FirstHeadDiag
import SkewRestorationClock.Operators.UniqueEndRow

/-!
# The `d`-diagonal of the first head from the counts of starts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "This is the same total `m + 1` as in the owning initial cap. [...] Hence the
changes off the first row sum to zero.  For `d > 0` these changes are the residues on the
`d`-diagonal of the row-deleted difference.  The double pole coefficient in `eq:top-square` makes
their sum of squares zero, so each vanishes."

`diag_zero_of_counts` is `diag_zero_of_starts` with the pointwise equality `hst` of the start
indicators replaced by the equality of the totals over the head (`hcount`) and of the indicators at
the local position `0` (`hzero0`).  At a pole of `r = D_{0,d}` of span `d` the `d`-diagonal
entries of the change have simple poles with residues `z_l`, the change of start indicators; `r`
has a simple pole; the coefficient of `T^{-2}` of `eq:top-square` is
`∑ z_l^2 = res(r) ∑ z_l = 0`, so every residue vanishes and the entries are regular there.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix
  Finset

theorem simplePole_add {f g : LaurentSeries KK} {a b : KK} (hf : SimplePole f a)
    (hg : SimplePole g b) : SimplePole (f + g) (a + b) := by
  obtain ⟨f', hf', rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hg
  refine ⟨f' + g', hf'.add hg', ?_⟩
  rw [HahnSeries.single_add]
  abel

theorem simplePole_sum {ι' : Type*} (S : Finset ι') (f : ι' → LaurentSeries KK) (a : ι' → KK)
    (h : ∀ l ∈ S, SimplePole (f l) (a l)) : SimplePole (∑ l ∈ S, f l) (∑ l ∈ S, a l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using SimplePole.zero_of_regular (g := 0) ⟨0, by simp⟩
  | insert l S hl ih =>
    rw [Finset.sum_insert hl, Finset.sum_insert hl]
    exact simplePole_add (h l (Finset.mem_insert_self _ _))
      (ih fun l' hl' => h l' (Finset.mem_insert_of_mem hl'))

/-- **The residues of a sum of squares with a vanishing residue sum vanish.**  If `y_l` have simple
poles with residues `z_l`, `r` has a simple pole, `∑ y_l² = r ∑ y_l` and `∑ z_l = 0`, then
`∑ z_l² = 0`. -/
theorem sum_sq_residues {ι' : Type*} (S : Finset ι') (y : ι' → LaurentSeries KK) (z : ι' → KK)
    (r : LaurentSeries KK) (ρ : KK) (hy : ∀ l ∈ S, SimplePole (y l) (z l)) (hr : SimplePole r ρ)
    (h : ∑ l ∈ S, y l ^ 2 = r * ∑ l ∈ S, y l) (hz : ∑ l ∈ S, z l = 0) :
    ∑ l ∈ S, z l ^ 2 = 0 := by
  have h1 : (∑ l ∈ S, y l ^ 2).coeff (-2) = ∑ l ∈ S, z l ^ 2 := by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [sq, (hy l hl).mul_coeff_neg_two (hy l hl), sq]
  have hs : SimplePole (∑ l ∈ S, y l) (∑ l ∈ S, z l) := simplePole_sum S y z hy
  rw [hz] at hs
  have h2 : (r * ∑ l ∈ S, y l).coeff (-2) = ρ * 0 := hr.mul_coeff_neg_two hs
  rw [← h1, h, h2, mul_zero]

set_option maxHeartbeats 1600000 in
-- the proof assembles the residue calculation with several large gauged-matrix terms
/-- **The `d`-diagonal of `X_1` is zero from the counts of starts.** -/
theorem diag_zero_of_counts {w : ℕ} (HP HM H0P : HeadBoard w) (uP vP uM vM : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1) (d : ℕ) (hd : 0 < d)
    (hdw : d < w + 1)
    (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) → HP.L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) → HM.L 0 y = 0)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (hX0 : ∀ j, X 0 j = 0)
    (hp : mulMat w uP * HP.L * mulMat w vP - mulMat w uP * H0P.L * mulMat w vP =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) ((mulMat w uP * HP.L * mulMat w vP) 0) +
        (1 : LambdaField) • X)
    (hpolar : ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
        Matrix.trace ((mulMat w x * mulMat w (act (mulMat w uP * HP.L * mulMat w vP -
              mulMat w uM * HM.L * mulMat w vM) u) +
            mulMat w u * mulMat w (act (mulMat w uP * HP.L * mulMat w vP -
              mulMat w uM * HM.L * mulMat w vM) x)) * X) -
          fapp ((mulMat w uP * HP.L * mulMat w vP) 0 - (mulMat w uM * HM.L * mulMat w vM) 0)
            (x * act X u))
    (hcount : ∀ E : PoleExp, (E.b : ℕ) = d →
      ∑ l ∈ range (w + 1), HP.start E.s l = ∑ l ∈ range (w + 1), H0P.start E.s l)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = d → HP.start E.s 0 = H0P.start E.s 0)
    (hH0 : ∀ j, (mulMat w uP * H0P.L * mulMat w vP) 0 j = 0) :
    ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → X i j = 0 := by
  have hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      (mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM) 0 k = 0 := by
    intro k hk
    rw [Matrix.sub_apply, gauged_row0_zero uP vP HP.L d hrowP k hk,
      gauged_row0_zero uM vM HM.L d hrowM k hk, sub_zero]
  have hup : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X a b = 0 :=
    upper_zero_above _ X (by omega) hrz hX0 hpolar
  have hXa : ∀ a c : Fin (w + 1), a ≠ 0 →
      X a c = (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c := by
    intro a c ha
    have hv0 : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        ((mulMat w uP * HP.L * mulMat w vP) 0)) a c = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, ha]
    have h := congrFun (congrFun hp a) c
    rw [Matrix.sub_apply, Matrix.add_apply, hv0, zero_add, Matrix.smul_apply, one_smul] at h
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    exact h.symm
  have hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c = 0 := by
    intro a c hac
    by_cases ha : a = 0
    · subst ha
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
        gauged_row0_zero uP vP HP.L d hrowP c (by omega), hH0, sub_zero]
    · rw [← hXa a c ha]; exact hup a c hac
  have hid := top_square (mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM)
    X d hd (by omega) hrz hX0 hup (hpolar _ _)
  have pP := gauge_peel uP vP huP hvP d (HP.L - H0P.L) _ rfl hvan
  have hD : ∀ x, x ≠ 0 → dDiag X d x = dDiag (HP.L - H0P.L) d x := by
    intro x hx
    rw [pP.2 x]
    unfold dDiag
    split_ifs with h
    · exact hXa _ _ (fun h0 => hx (by simpa using congrArg Fin.val h0))
    · rfl
  have hD0 : dDiag X d 0 = 0 := by
    unfold dDiag
    split_ifs with h
    · exact hX0 _
    · rfl
  -- the poles of `r`
  have e1 := gauge_row0 uP vP huP hvP d HP.L hrowP
  have e2 := gauge_row0 uM vM huM hvM d HM.L hrowM
  unfold dDiag at e1 e2
  simp only [Nat.zero_add, hdw, dite_true] at e1 e2
  have e1' : (mulMat w uP * HP.L * mulMat w vP) 0 ⟨d, hdw⟩ = HP.L 0 ⟨d, hdw⟩ := e1
  have e2' : (mulMat w uM * HM.L * mulMat w vM) 0 ⟨d, hdw⟩ = HM.L 0 ⟨d, hdw⟩ := e2
  have hsing : ∀ E : PoleExp,
      ¬ Regular (E.ι ((mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM)
        0 ⟨d, hdw⟩)) →
      ∀ l ∈ range (w + 1), Regular (E.ι (dDiag X d l)) := by
    intro E hE l hl
    by_cases hb : (E.b : ℕ) = d
    swap
    · exact absurd (by
        rw [Matrix.sub_apply, e1', e2', map_sub]
        exact (row0_regular HP E d hd hdw hrowP hb).sub (row0_regular HM E d hd hdw hrowM hb)) hE
    -- residues
    have hres : ∀ l' ∈ range (w + 1), SimplePole (E.ι (dDiag X d l'))
        (((HP.start E.s l' - H0P.start E.s l' : ℤ)) : KK) := by
      intro l' _
      by_cases hl0 : l' = 0
      · subst hl0
        rw [hD0, map_zero, hzero0 E hb, sub_self, Int.cast_zero]
        exact SimplePole.zero_of_regular ⟨0, by simp⟩
      · rw [hD l' hl0, dDiag_sub, map_sub, Int.cast_sub]
        have := (simplePole_dDiag HP E.hs E.hirr E.ι E.hι l').sub
          (simplePole_dDiag H0P E.hs E.hirr E.ι E.hι l')
        subst hb
        exact this
    have hrpole : SimplePole (E.ι ((mulMat w uP * HP.L * mulMat w vP -
        mulMat w uM * HM.L * mulMat w vM) 0 ⟨d, hdw⟩))
        (((HP.start E.s 0 : ℤ) : KK) - ((HM.start E.s 0 : ℤ) : KK)) := by
      rw [Matrix.sub_apply, e1', e2', map_sub]
      have h1 := simplePole_dDiag HP E.hs E.hirr E.ι E.hι 0
      have h2 := simplePole_dDiag HM E.hs E.hirr E.ι E.hι 0
      subst hb
      have e3 : dDiag HP.L (E.b : ℕ) 0 = HP.L 0 ⟨(E.b : ℕ), hdw⟩ := by
        unfold dDiag; simp [hdw]
      have e4 : dDiag HM.L (E.b : ℕ) 0 = HM.L 0 ⟨(E.b : ℕ), hdw⟩ := by
        unfold dDiag; simp [hdw]
      rw [e3] at h1
      rw [e4] at h2
      exact h1.sub h2
    have hid' : ∑ x ∈ range (w + 1), (E.ι (dDiag X d x)) ^ 2 =
        E.ι ((mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM)
          0 ⟨d, hdw⟩) * ∑ x ∈ range (w + 1), E.ι (dDiag X d x) := by
      have := congrArg E.ι hid
      simp only [map_sum, map_mul, map_pow] at this
      exact this
    have hz : ∑ l' ∈ range (w + 1), (((HP.start E.s l' - H0P.start E.s l' : ℤ)) : KK) = 0 := by
      rw [← Int.cast_sum, Finset.sum_sub_distrib, hcount E hb, sub_self, Int.cast_zero]
    have hsq := sum_sq_residues (range (w + 1)) (fun x => E.ι (dDiag X d x))
      (fun l' => (((HP.start E.s l' - H0P.start E.s l' : ℤ)) : KK)) _ _ hres hrpole hid' hz
    have hsq' : ∑ l' ∈ range (w + 1), (HP.start E.s l' - H0P.start E.s l') ^ 2 = 0 := by
      have : (((∑ l' ∈ range (w + 1), (HP.start E.s l' - H0P.start E.s l') ^ 2 : ℤ)) : KK) = 0 := by
        rw [Int.cast_sum]
        simpa only [Int.cast_pow] using hsq
      exact Int.cast_eq_zero.mp this
    have hl0 : HP.start E.s l - H0P.start E.s l = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsq' l hl
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have := hres l hl
    rw [hl0, Int.cast_zero] at this
    exact this.regular_of_zero
  have hz := unique_end_diag_zero HP H0P uP vP huP hvP d hd hvan X hXa hX0 _ hid hsing
  intro i j hij
  have := hz i
  unfold dDiag at this
  rw [dif_pos (by have := j.2; omega)] at this
  have hj : (⟨i + d, by have := j.2; omega⟩ : Fin (w + 1)) = j := Fin.ext (by simp; omega)
  rw [hj] at this
  exact this

/-- **The totals of the first head and the initial head agree.**  With `HP(x) = HT(x)` for `x < c`
(`starts_first_terminal_of_free`), a start of the first head at `c` and none of the terminal head
there (the terminal copy is lost), no starts beyond `c` in either head, and the total drop
`∑ HT + 1 = ∑ H0P` of the plus reading, the first head and the initial head have the same number of
starts. -/
theorem hcount_of_drop {w c : ℕ} (hc : c ≤ w) (P T Q : ℕ → ℤ)
    (hlt : ∀ x, x < c → P x = T x) (hP : P c = 1) (hT : T c = 0)
    (hPz : ∀ x, c < x → P x = 0) (hTz : ∀ x, c < x → T x = 0)
    (hdrop : ∑ x ∈ range (w + 1), T x + 1 = ∑ x ∈ range (w + 1), Q x) :
    ∑ x ∈ range (w + 1), P x = ∑ x ∈ range (w + 1), Q x := by
  rw [← hdrop]
  have hsplit : ∀ f : ℕ → ℤ, (∀ x, c < x → f x = 0) →
      ∑ x ∈ range (w + 1), f x = ∑ x ∈ range c, f x + f c := by
    intro f hf
    rw [← Finset.sum_range_succ]
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun x hx hx' => ?_
    apply hf
    simp only [Finset.mem_range] at hx hx'
    omega
  rw [hsplit P hPz, hsplit T hTz, hP, hT]
  rw [Finset.sum_congr rfl fun x hx => hlt x (Finset.mem_range.mp hx)]
  ring

end SkewRestorationClock.Cell
