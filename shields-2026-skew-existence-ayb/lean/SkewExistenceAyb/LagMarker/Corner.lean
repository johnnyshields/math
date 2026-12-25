/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.LagTests

/-!
# The lag corner after a common substitution

`lem:lag-corner` of `shields-2026-skew-existence-ayb.tex` with its hypothesis on the substituted
entries `X'`.  Substitution is triangular, so the extreme `(D, m)` and the zero rectangle past the
column of `m` are the same before and after it.  The visible square on `[D, m]` then has a
completion of rank one, both words have their cuts and there is one change.  A single row
`D < i ≤ m` which vanishes through the column of `m` vanishes entirely.

Here `[X]_{i,j}` is `ent h.xM i (N - j)` and `X'` is `substXY φ (ent h.xM)`.

**Differs from the paper's route.**  The completion on the square is carried through the
substitution entry by entry, not as a rank of the substituted matrix.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient
open PowerSeries (coeff X)

variable {F G : Diagram} {N D m : ℕ}

/-! ## Triangularity -/

/-- An entry below and before which everything vanishes is unchanged by the substitution. -/
theorem substXY_corner {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) (M : ℕ → ℕ → HField)
    {i a : ℕ} (below : ∀ p ≤ i, ∀ q ≤ a, ¬(p = i ∧ q = a) → M p q = 0) :
    substXY φ M i a = M i a := by
  unfold substXY
  rw [sum_eq_single i, sum_eq_single a, powC_self h0 h1, powC_self h0 h1, one_mul, one_mul]
  · intro q hq ne
    have := mem_range.mp hq
    rw [below i le_rfl q (by omega) (fun c => ne c.2), mul_zero]
  · exact fun c => absurd (mem_range.mpr (Nat.lt_succ_self _)) c
  · intro p hp ne
    have := mem_range.mp hp
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [below p (by omega) q (by omega) (fun c => ne c.1), mul_zero]
  · exact fun c => absurd (mem_range.mpr (Nat.lt_succ_self _)) c

/-- An entry outside the box and the column `0` vanish. -/
theorem ent_column_zero (h : Coequal F G N) (i : ℕ) : ent h.xM i 0 = 0 := by
  unfold ent
  split_ifs
  · exact h.xM_zero_col _
  · rfl

/-- The zero rectangle past `m` and the extreme `(D, m)`, taken after a common substitution, hold
for the physical entries. -/
theorem rect_of_subst (h : Coequal F G N) {r : ℕ} (hD : 0 < D) (hDm : D ≤ m) (hmr : m ≤ r)
    (hmN : m ≤ N) (low : ∀ i < D, uA h.left i = uA h.right i)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1)
    (visible : ∀ i j, D < i → i ≤ r → i ≤ j → j ≤ N → substXY φ (ent h.xM) i (N - j) = 0)
    (last : ∀ a < N - m, substXY φ (ent h.xM) D a = 0) :
    (∀ p ≤ m, ∀ a < N - m, ent h.xM p a = 0) ∧
      substXY φ (ent h.xM) D (N - m) = ent h.xM D (N - m) ∧
      ∀ i j, m < i → i ≤ r → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0 := by
  have under : ∀ p < D, ∀ a, ent h.xM p a = 0 := by
    intro p hp a
    by_cases hpN : p ≤ N ∧ a ≤ N
    · exact rows_below_lag h hD low hp hpN.1 a hpN.2
    · unfold ent
      rw [dite_eq_right fun c => hpN ⟨by omega, by omega⟩]
  have rect : ∀ p ≤ m, ∀ a < N - m, ent h.xM p a = 0 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp a
      induction a using Nat.strong_induction_on with
      | _ a ih' =>
        intro ha
        rcases Nat.lt_or_ge p D with c | c
        · exact under p c a
        have e : substXY φ (ent h.xM) p a = ent h.xM p a := by
          refine substXY_corner h0 h1 _ fun p' hp' q hq ne => ?_
          rcases hp'.lt_or_eq with c' | c'
          · exact ih p' c' (by omega) q (by omega)
          · subst c'
            exact ih' q (by omega) (by omega)
        rw [← e]
        rcases c.lt_or_eq with c' | c'
        · have v := visible p (N - a) c' (by omega) (by omega) (by omega)
          rwa [show N - (N - a) = a by omega] at v
        · subst c'
          exact last a ha
  refine ⟨rect, substXY_corner h0 h1 _ fun p hp q hq ne => ?_, ?_⟩
  · rcases hp.lt_or_eq with c | c
    · exact under p c q
    · exact rect p (by omega) q (by omega)
  · have row : ∀ i, m < i → i ≤ r → ∀ a, a + i ≤ N → ent h.xM i a = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro mi ir a
        induction a using Nat.strong_induction_on with
        | _ a ih' =>
          intro ha
          have e : substXY φ (ent h.xM) i a = ent h.xM i a := by
            refine substXY_corner h0 h1 _ fun p hp q hq ne => ?_
            rcases hp.lt_or_eq with c | c
            · rcases Nat.lt_or_ge m p with c' | c'
              · exact ih p c c' (by omega) q (by omega)
              · exact rect p c' q (by omega)
            · subst c
              exact ih' q (by omega) (by omega)
          rw [← e]
          have v := visible i (N - a) (by omega) ir (by omega) (by omega)
          rwa [show N - (N - a) = a by omega] at v
    exact fun i j a b c d => row i a b (N - j) (by omega)

/-! ## The completion on the square -/

/-- The sum over a window of positions. -/
private theorem sum_window {n M : ℕ} (pos : Fin n → ℕ) (inj : Function.Injective pos)
    (f : ℕ → HField) (supp : ∀ p < M, f p ≠ 0 → ∃ x, pos x = p)
    (out : ∀ x, M ≤ pos x → f (pos x) = 0) : ∑ p ∈ range M, f p = ∑ x, f (pos x) := by
  have e : ∑ x, f (pos x) = ∑ p ∈ univ.image pos, f p :=
    (sum_image fun a _ b _ c => inj c).symm
  rw [e]
  have a : ∑ p ∈ range M, f p = ∑ p ∈ range M ∩ univ.image pos, f p := by
    symm
    refine sum_subset inter_subset_left fun p hp np => ?_
    by_contra c
    obtain ⟨x, hx⟩ := supp p (mem_range.mp hp) c
    exact np (mem_inter.mpr ⟨hp, mem_image.mpr ⟨x, mem_univ _, hx⟩⟩)
  rw [a]
  refine sum_subset inter_subset_right fun p hp np => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.mp hp
  refine out x (not_lt.mp fun c => np (mem_inter.mpr ⟨mem_range.mpr c, hp⟩))

/-- The first column of the inverse of a lower unitriangular array. -/
private noncomputable def firstColumn (A : ℕ → ℕ → HField) : ℕ → HField
  | 0 => 1
  | x + 1 => -∑ y : Fin (x + 1), A (x + 1) y * firstColumn A y

private theorem firstColumn_solve (A : ℕ → ℕ → HField) (diag : ∀ x, A x x = 1) (x : ℕ) :
    ∑ y ∈ range (x + 1), A x y * firstColumn A y = if x = 0 then 1 else 0 := by
  rcases x with _ | x
  · rw [sum_range_one, diag, firstColumn, mul_one, ite_eq_left rfl]
  · rw [sum_range_succ, diag, one_mul, ite_eq_right x.succ_ne_zero, firstColumn,
      ← Fin.sum_univ_eq_sum_range (fun y => A (x + 1) y * firstColumn A y), add_neg_cancel]

/-- The visible square on `[D, m]` has a completion of rank one when the visible substituted
entries vanish on the rows `D < i ≤ m` and the zero rectangle past `m` holds. -/
theorem completion_of_subst (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (_h2 : m < 2 * D)
    (hmN : m < N) (low : ∀ i < D, uA h.left i = uA h.right i)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1)
    (rect : ∀ p ≤ m, ∀ a < N - m, ent h.xM p a = 0)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → substXY φ (ent h.xM) i (N - j) = 0) :
    ∀ n, n = m - D + 1 → ∃ W : Matrix (Fin n) (Fin n) HField,
      rectRank W (∅ : Finset (Fin n))ᶜ (∅ : Finset (Fin n))ᶜ ≤ 1 ∧
        ∀ i j : Fin n, i ≤ j → ent h.xM (D + i) (N - (D + j)) = W i j := by
  intro n hn
  have under : ∀ p < D, ∀ a, ent h.xM p a = 0 := by
    intro p hp a
    by_cases hpN : p ≤ N ∧ a ≤ N
    · exact rows_below_lag h hD low hp hpN.1 a hpN.2
    · unfold ent
      rw [dite_eq_right fun c => hpN ⟨by omega, by omega⟩]
  set A : ℕ → ℕ → HField := fun x x' => powC φ (D + x) (D + x') with hA
  set B : ℕ → ℕ → HField := fun y y' => powC φ (N - (D + y)) (N - (D + y')) with hB
  set M : ℕ → ℕ → HField := fun x y => ent h.xM (D + x) (N - (D + y)) with hM
  have Ad : ∀ x, A x x = 1 := fun x => powC_self h0 h1 _
  have Bd : ∀ y, B y y = 1 := fun y => powC_self h0 h1 _
  have Az : ∀ x x', x < x' → A x x' = 0 := fun x x' c => powC_of_lt h0 (by omega)
  have Bz : ∀ y y', y' < y → y < n → B y y' = 0 := fun y y' c d => powC_of_lt h0 (by omega)
  -- the substituted square
  have square : ∀ x < n, ∀ y < n, substXY φ (ent h.xM) (D + x) (N - (D + y))
      = ∑ x' : Fin n, ∑ y' : Fin n, A x x' * M x' y' * B y y' := by
    intro x hx y hy
    unfold substXY
    rw [sum_window (n := n) (fun x' : Fin n => D + (x' : ℕ))
      (fun a b e => Fin.ext (by simpa using e))]
    · refine sum_congr rfl fun x' _ => ?_
      have := x'.isLt
      rw [sum_window (n := n) (fun y' : Fin n => N - (D + (y' : ℕ)))
        (fun a b e => Fin.ext (by
          have := a.isLt
          have := b.isLt
          simp only at e
          omega))]
      · refine sum_congr rfl fun y' _ => ?_
        simp only [hA, hB, hM]
        ring
      · intro q hq ne
        have q0 : N - m ≤ q := by
          by_contra c
          exact ne (by rw [rect (D + x') (by omega) q (by omega), mul_zero])
        exact ⟨⟨N - D - q, by omega⟩, by simp only; omega⟩
      · intro y' hy'
        have := y'.isLt
        rw [powC_of_lt h0 (show N - (D + y) < N - (D + (y' : ℕ)) by omega),
          mul_zero, zero_mul]
    · intro p hp ne
      have pD : D ≤ p := by
        by_contra c
        exact ne (sum_eq_zero fun q _ => by rw [under p (by omega) q, mul_zero])
      have := mem_range.mpr hp
      exact ⟨⟨p - D, by omega⟩, by simp only; omega⟩
    · intro x' hx'
      refine sum_eq_zero fun q _ => ?_
      rw [powC_of_lt h0 (show D + x < D + (x' : ℕ) by omega), zero_mul, zero_mul]
  set u := firstColumn A with hu
  set E : ℕ → ℕ → HField := fun x y => M x y - u x * M 0 y with hE
  -- the square of the difference is strictly lower
  have lower : ∀ x < n, ∀ y < n, x ≤ y →
      ∑ x' : Fin n, ∑ y' : Fin n, A x x' * E x' y' * B y y' = 0 := by
    intro x hx y hy xy
    have split : ∑ x' : Fin n, ∑ y' : Fin n, A x x' * E x' y' * B y y'
        = (∑ x' : Fin n, ∑ y' : Fin n, A x x' * M x' y' * B y y')
          - (∑ x' : Fin n, A x x' * u x') * ∑ y' : Fin n, M 0 y' * B y y' := by
      rw [sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x' _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y' _ => ?_
      simp only [hE]
      ring
    have col : ∑ x' : Fin n, A x x' * u x' = if x = 0 then 1 else 0 := by
      rw [← firstColumn_solve A Ad x, Fin.sum_univ_eq_sum_range (fun x' => A x x' * u x')]
      symm
      refine sum_subset (range_mono (by omega)) fun p _ np => ?_
      have : x < p := by
        by_contra c
        exact np (mem_range.mpr (by omega))
      rw [Az x p this, zero_mul]
    rw [split, col, ← square x hx y hy]
    split_ifs with x0
    · have first : ∑ y' : Fin n, M 0 y' * B y y'
          = substXY φ (ent h.xM) (D + x) (N - (D + y)) := by
        have only : ∑ x' : Fin n, ∑ y' : Fin n, A x x' * M x' y' * B y y'
            = ∑ y' : Fin n, A x 0 * M 0 y' * B y y' := by
          refine sum_eq_single (⟨0, by omega⟩ : Fin n) (fun x' _ ne => ?_)
            (fun c => absurd (mem_univ _) c)
          have : (x' : ℕ) ≠ 0 := fun c => ne (Fin.ext c)
          refine sum_eq_zero fun y' _ => ?_
          rw [Az x x' (by omega), zero_mul, zero_mul]
        rw [square x hx y hy, only]
        refine sum_congr rfl fun y' _ => ?_
        rw [x0, Ad, one_mul]
      rw [one_mul, first, sub_self]
    · rw [zero_mul, sub_zero]
      exact visible (D + x) (D + y) (by omega) (by omega) (by omega) (by omega)
  have zero : ∀ x < n, ∀ y < n, x ≤ y → E x y = 0 := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx y hy
      induction hk : n - y using Nat.strong_induction_on generalizing y with
      | _ k ih' =>
        intro xy
        have s := lower x hx y hy xy
        rw [sum_eq_single (⟨x, hx⟩ : Fin n), sum_eq_single (⟨y, hy⟩ : Fin n)] at s
        · simpa only [Ad, Bd, one_mul, mul_one] using s
        · intro y' _ ne
          have := y'.isLt
          have ne' : (y' : ℕ) ≠ y := fun c => ne (Fin.ext c)
          rcases Nat.lt_or_ge y' y with c | c
          · rw [Bz y y' c hy, mul_zero]
          · rw [ih' (n - y') (by omega) y' y'.isLt rfl (by omega), mul_zero, zero_mul]
        · exact fun c => absurd (mem_univ _) c
        · intro x' _ ne
          have := x'.isLt
          have ne' : (x' : ℕ) ≠ x := fun c => ne (Fin.ext c)
          rcases Nat.lt_or_ge x' x with c | c
          · refine sum_eq_zero fun y' _ => ?_
            rcases Nat.lt_or_ge y' y with d | d
            · rw [Bz y y' d hy, mul_zero]
            · rw [ih x' c x'.isLt y' y'.isLt (by omega), mul_zero, zero_mul]
          · refine sum_eq_zero fun y' _ => ?_
            rw [Az x x' (by omega), zero_mul, zero_mul]
        · exact fun c => absurd (mem_univ _) c
  refine ⟨vecMulVec (fun x : Fin n => u x) (fun y : Fin n => M 0 y), ?_, fun i j ij => ?_⟩
  · unfold rectRank
    refine le_trans ?_ (rank_vecMulVec_le
      (fun x : ((∅ : Finset (Fin n))ᶜ : Finset (Fin n)) => u ((x : Fin n) : ℕ))
      (fun y : ((∅ : Finset (Fin n))ᶜ : Finset (Fin n)) => M 0 ((y : Fin n) : ℕ)))
    exact le_of_eq rfl
  · have := zero i i.isLt j j.isLt ij
    simp only [hE, sub_eq_zero] at this
    exact this

/-! ## The head -/

/-- Two series with constant term one which agree below `D` have inverses which agree there. -/
private theorem coeff_inv_congr {a b : PowerSeries HField} (a0 : PowerSeries.constantCoeff a ≠ 0)
    (b0 : PowerSeries.constantCoeff b ≠ 0) {D : ℕ} (hab : ∀ t < D, coeff t a = coeff t b) :
    ∀ t < D, coeff t a⁻¹ = coeff t b⁻¹ := by
  intro t ht
  have d : (X : PowerSeries HField) ^ D ∣ a - b :=
    PowerSeries.X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, hab i hi, sub_self]
  have : (X : PowerSeries HField) ^ D ∣ a⁻¹ - b⁻¹ := by
    have e : a⁻¹ - b⁻¹ = -(a - b) * (a⁻¹ * b⁻¹) := by
      have x1 := PowerSeries.mul_inv_cancel a a0
      have x2 := PowerSeries.mul_inv_cancel b b0
      linear_combination (-(a⁻¹)) * x2 + b⁻¹ * x1
    rw [e]
    exact (dvd_neg.mpr d).mul_right _
  have := PowerSeries.X_pow_dvd_iff.mp this t ht
  rwa [map_sub, sub_eq_zero] at this

private theorem inv_coeff_zero {A : Diagram} (hA : IsConnectedSkew A) :
    coeff 0 (uS hA)⁻¹ = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
    PowerSeries.constantCoeff_mk, uA_zero, inv_one]

/-- If one word has a cut after `m` and the other does not, an entry of the difference past the
column of `m`, in a row between the other's last cut and `m`, is nonzero. -/
theorem cut_of_rect {E H : Diagram} (hE : IsConnectedSkew E) (hH : IsConnectedSkew H) {N : ℕ}
    (hEN : span E = N) (hHN : span H = N) {e m : ℕ} (heH : IsCut H e) (hem : e ≤ m)
    (hmE : IsCut E m)
    (vis : ∀ i j, e < i → i ≤ m → m < j → j ≤ N →
      ent (cM hE hEN) i (N - j) = ent (cM hH hHN) i (N - j)) : IsCut H m := by
  have hmN : m < N := hEN ▸ hmE.1
  have hcwH := closedWord_wordX_wordY hH
  refine ⟨by omega, ?_⟩
  by_contra hm
  have hm1 : m + 1 < span H := by
    rcases (show m + 1 < N ∨ m + 1 = N by omega) with c | c
    · omega
    · have := hcwH.height_pred
      rw [hHN, show N - 1 = m by omega] at this
      exact absurd this hm
  obtain ⟨a, b, ha, hb, hitem, hbN⟩ := exists_covering_item hH (u := m) (v := m + 1)
    (by have := heH.1; have := hmE.1; have : 0 < m := by
          rcases Nat.eq_zero_or_pos m with c | c
          · exact absurd (by rw [c]; exact hcwH.height_first) hm
          · exact c
        omega)
    (Nat.lt_succ_self m) hm1 (fun c h1 h2 hc => by
      have : c = m := by omega
      exact hm (this ▸ hc.2))
  have hea : e < a := by
    by_contra c
    have := hitem.above e (by omega) (by omega)
    have h1 : heightB H e = 1 := heH.2
    rw [heightB] at h1
    omega
  obtain ⟨C, hC⟩ := exists_itemOf hH hitem hbN
  have hab : a + (b - a) = b := by omega
  have ex := hC.extreme_ne_zero hH hHN
  rw [hab] at ex
  apply ex
  rw [← vis a b hea ha (by omega) (by omega),
    cM_eq_zero_of_cut hE hEN hmE ha (by omega) (by omega)]

private theorem item_eq {P C C' : Diagram} (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') {l s : ℕ} (hchi : chi hC' = chi hC)
    (hu : uA (isConnectedSkew_rotate hC) = uA (isConnectedSkew_rotate hC')) :
    itemInput hP hC' l s = itemInput hP hC l s := by
  have hS' : uS (isConnectedSkew_rotate hC') = uS (isConnectedSkew_rotate hC) := by
    ext i
    simp only [uS, PowerSeries.coeff_mk, hu]
  unfold itemInput
  rw [hchi, hS']

private theorem eq_of_highest {a b : ℕ+} {x : HField} (ha : HighestLetter a x) (ha' : dh a x ≠ 0)
    (hb : HighestLetter b x) (hb' : dh b x ≠ 0) : a = b := by
  rcases lt_trichotomy a b with c | c | c
  · exact absurd (ha b c) hb'
  · exact c
  · exact absurd (hb a c) ha'

/-- The log coefficient at the lag is `D` times the difference of the inputs. -/
private theorem zlog_at_lag {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    {D : ℕ} (_hD : 0 < D) (low : ∀ i < D, uA hF i = uA hG i) :
    coeff D (zlog hG) - coeff D (zlog hF) = D * (uA hG D - uA hF D) := by
  have rec_eq : ∀ {A : Diagram} (hA : IsConnectedSkew A) (n : ℕ),
      ∑ p ∈ antidiagonal n, coeff p.1 (zlog hA) * uA hA p.2 = n * uA hA n := by
    intro A hA n
    have e : zlog hA * uS hA = X * PowerSeries.derivative (uS hA) := by
      rw [zlog, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA), mul_one]
    have := congrArg (coeff n) e
    rw [PowerSeries.coeff_mul] at this
    simp only [uS, PowerSeries.coeff_mk] at this
    refine this.trans ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      push_cast
      ring
  have z0 : ∀ {A : Diagram} (hA : IsConnectedSkew A), coeff 0 (zlog hA) = 0 := by
    intro A hA
    have := rec_eq hA 0
    simpa [uA_zero] using this
  have same : ∀ k < D, coeff k (zlog hG) = coeff k (zlog hF) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have a := rec_eq hF k
      have b := rec_eq hG k
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self,
        uA_zero, mul_one] at a b
      rw [eq_sub_of_add_eq' a, eq_sub_of_add_eq' b, low k hk]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [ih i this (by omega), low (k - i) (by omega)]
  have a := rec_eq hF D
  have b := rec_eq hG D
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self, uA_zero,
    mul_one] at a b
  have s : ∑ i ∈ range D, coeff i (zlog hG) * uA hG (D - i)
      = ∑ i ∈ range D, coeff i (zlog hF) * uA hF (D - i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with c | c
    · rw [c, z0, z0, zero_mul, zero_mul]
    · rw [same i this, low (D - i) (by omega)]
  linear_combination b - a - s

/-- **The head of a lag corner has both cuts after `m`**, from the zero rectangle alone. -/
theorem head_cuts_of_rect {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (h2 : m < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (rect : ∀ p ≤ m, ∀ a < N - m, ent h.xM p a = 0)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0) :
    m < N ∧ IsCut F m ∧ IsCut G m := by
  classical
  have hmN : m < N := by
    by_contra c
    apply input
    rw [show N - m = 0 by omega]
    unfold ent
    split_ifs with hh
    · exact h.xM_zero_col _
    · rfl
  refine ⟨hmN, ?_⟩
  obtain ⟨words, cutF, -, cutG, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
  have hFN := h.span_left
  have hGN := h.span_right
  have hDN : D < N := by omega
  -- the highest letter of the difference at the lag is `h_m`
  set Δ := uA h.right D - uA h.left D with hΔ
  have row : ∀ a : ℕ+, (a : ℕ) ≤ N →
      dh a Δ = ∑ b ∈ range (N - a + 1), ent h.xM D b * coeff (N - a - b) (wS h.left) :=
    fun a ha => dh_row h a ha (by omega) hD (zlog_at_lag h.left h.right hD low)
  set am : ℕ+ := ⟨m, by omega⟩ with ham
  have top : dh am Δ ≠ 0 := by
    rw [row am (show m ≤ N by omega), sum_eq_single (N - m)]
    · change ent h.xM D (N - m) * coeff (N - m - (N - m)) (wS h.left) ≠ 0
      rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one,
        mul_one]
      exact input
    · intro b hb hne
      have := mem_range.mp hb
      change b < N - m + 1 at this
      rw [last b (by omega), zero_mul]
    · intro c
      exact absurd (mem_range.mpr (show N - m < N - m + 1 by omega)) c
  have high : HighestLetter am Δ := by
    intro a ha
    have ha' : m < (a : ℕ) := ha
    by_cases haN : (a : ℕ) ≤ N
    · rw [row a haN]
      refine sum_eq_zero fun b hb => ?_
      have := mem_range.mp hb
      rw [last b (by omega), zero_mul]
    · rw [hΔ, dh_sub, dh_uA h.right (by omega), dh_uA h.left (by omega), sub_zero]
  have level : ∀ {a : ℕ+}, HighestLetter a Δ → (SimpleZero a Δ ∨ SimplePole a Δ) →
      (a : ℕ) = m := by
    intro a h1 h3
    have := eq_of_highest h1 (dh_ne_zero_of_simple h3) high top
    rw [this]
    rfl
  -- the two items at the lag
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix h.left cutF
  have hPs' : span P = D := by omega
  have atF := item_at h.left hP (show 1 ≤ D by omega) (hFN ▸ hDN) cutF hPs'
    fun i hi => hPu i (by omega)
  have atG := item_at h.right hP (show 1 ≤ D by omega) (hGN ▸ hDN) cutG hPs'
    fun i hi => (hPu i (by omega)).trans (low i hi)
  -- it suffices that both items end by `m` and one of them at `m`
  have finish : ∀ eF eG : ℕ, IsCut F eF → IsCut G eG → eF ≤ m → eG ≤ m → D ≤ eF → D ≤ eG →
      (eF = m ∨ eG = m) → IsCut F m ∧ IsCut G m := by
    intro eF eG cF cG leF leG DF DG one
    have zero : ∀ i j : ℕ, i ≤ m → m < j → j ≤ N →
        ent (cM h.right hGN) i (N - j) = ent (cM h.left hFN) i (N - j) := by
      intro i j h3 h4 h5
      have v := rect i h3 (N - j) (by omega)
      simp only [Coequal.xM] at v
      rw [ent_of_lt _ (by omega) (by omega), Matrix.sub_apply, sub_eq_zero] at v
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega)]
      exact v
    rcases one with c | c
    · have cFm : IsCut F m := c ▸ cF
      exact ⟨cFm, cut_of_rect h.left h.right hFN hGN cG leG cFm fun i j _ h3 h4 h5 =>
        (zero i j h3 h4 h5).symm⟩
    · have cGm : IsCut G m := c ▸ cG
      exact ⟨cut_of_rect h.right h.left hGN hFN cF leF cGm fun i j _ h3 h4 h5 =>
        zero i j h3 h4 h5, cGm⟩
  have neΔ : Δ ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  rcases atF with ⟨cF, vF⟩ | ⟨s, C, hC, hs, vF⟩ <;>
    rcases atG with ⟨cG, vG⟩ | ⟨s', C', hC', hs', vG⟩
  · have concl : HighestLetter ⟨D, by omega⟩ Δ ∧ SimpleZero ⟨D, by omega⟩ Δ := by
      rcases vF with a | a <;> rcases vG with b | b
      · exact absurd (by rw [hΔ, a, b, sub_self]) neΔ
      · exact neutral_pair hP (show 1 ≤ D by omega) hPs' a b _ (Or.inl rfl)
      · exact neutral_pair hP (show 1 ≤ D by omega) hPs' b a _ (Or.inr rfl)
      · exact absurd (by rw [hΔ, a, b, sub_self]) neΔ
    have e := level concl.1 (Or.inl concl.2)
    change D = m at e
    exact finish D D cF cG (by omega) (by omega) le_rfl le_rfl (Or.inl e)
  · have concl := item_neutral hP hC'.connected (show 1 ≤ D by omega) hPs' hC'.span_eq hs' vF Δ
      (Or.inl (by rw [hΔ, vG]))
    have e := level concl.1 (Or.inl concl.2)
    change D + s' = m at e
    exact finish D (D + s') cF hC'.cut_right (by omega) (by omega) le_rfl (by omega) (Or.inr e)
  · have concl := item_neutral hP hC.connected (show 1 ≤ D by omega) hPs' hC.span_eq hs vG Δ
      (Or.inr (by rw [hΔ, vF]))
    have e := level concl.1 (Or.inl concl.2)
    change D + s = m at e
    exact finish (D + s) D hC.cut_right cG (by omega) (by omega) (by omega) le_rfl (Or.inl e)
  by_cases hsame : cellSchur C = cellSchur C' ∧ s = s'
  swap
  · have hcls : cellSchur C ≠ cellSchur C' := by
      intro c
      refine hsame ⟨c, ?_⟩
      rw [← hC.span_eq, ← hC'.span_eq]
      exact (coequal_invariants hC.connected hC'.connected c).1
    rcases le_total s s' with c | c
    · have concl := class_change hP hC.connected hC'.connected (show 1 ≤ D by omega) hPs'
        hC.span_eq hC'.span_eq c hs' hcls Δ (Or.inl (by rw [hΔ, vF, vG]))
      have e := level concl.1 (Or.inl concl.2)
      change D + s' = m at e
      exact finish (D + s) (D + s') hC.cut_right hC'.cut_right (by omega) (by omega)
        (by omega) (by omega) (Or.inr e)
    · have concl := class_change hP hC'.connected hC.connected (show 1 ≤ D by omega) hPs'
        hC'.span_eq hC.span_eq c hs (Ne.symm hcls) Δ (Or.inr (by rw [hΔ, vF, vG]))
      have e := level concl.1 (Or.inl concl.2)
      change D + s = m at e
      exact finish (D + s) (D + s') hC.cut_right hC'.cut_right (by omega) (by omega)
        (by omega) (by omega) (Or.inl e)
  exfalso
  obtain ⟨hcls, rfl⟩ := hsame
  have hCc := hC.connected
  have hCc' := hC'.connected
  have hsp : span C = span C' := hC.span_eq.trans hC'.span_eq.symm
  have hchi : chi hC'.connected = chi hC.connected := by
    have hL : lastLetter hC'.connected = lastLetter hC.connected := Subtype.ext hsp.symm
    simp only [chi, hL, hcls]
  have hEc := isConnectedSkew_rotate hCc
  have hEc' := isConnectedSkew_rotate hCc'
  have hEs : span (rotate C) = s := span_rotate.trans hC.span_eq
  have hEs' : span (rotate C') = s := span_rotate.trans hC'.span_eq
  have hne : ¬ IsTranslate C C' := by
    intro ht
    have hu : uA hC.connected = uA hC'.connected :=
      uA_congr hC.connected hC'.connected hsp fun j hj => words_of_isTranslate hCc ht hj
    have hS : uS hC.connected = uS hC'.connected := by
      ext i
      simp only [uS, PowerSeries.coeff_mk, hu]
    have hu' : uA hEc = uA hEc' := by
      refine uA_congr hEc hEc' (hEs.trans hEs'.symm) fun j hj => ?_
      have hj' : j ≤ s := hEs ▸ hj
      have w := words_of_isTranslate hCc ht (k := s - j) (by rw [hC.span_eq]; omega)
      have e : span C' = s := hC'.span_eq
      rw [wordX_rotate hCc' (by omega), wordX_rotate hCc (by rw [hC.span_eq]; omega),
        wordY_rotate hCc' (by omega), wordY_rotate hCc (by rw [hC.span_eq]; omega), e,
        hC.span_eq, w.1, w.2]
      exact ⟨rfl, rfl⟩
    apply neΔ
    rw [hΔ, vF, vG, item_eq hP hCc hCc' hchi hu', sub_self]
  have hEne : ¬ IsTranslate (rotate C) (rotate C') := by
    intro ⟨v, hv⟩
    have hu' : uA hEc = uA hEc' := by
      refine uA_congr hEc hEc' (hEs.trans hEs'.symm) fun j hj => ?_
      exact words_of_isTranslate hEc ⟨v, hv⟩ hj
    apply neΔ
    rw [hΔ, vF, vG, item_eq hP hCc hCc' hchi hu', sub_self]
  obtain ⟨k, hk1, hks, -, -, hku, a1, -, hd1, -⟩ :=
    first_difference_unconditional hEc hEc' hEs hEs' hEne
  have hkne : uA hEc k ≠ uA hEc' k := fun c => hd1 (by rw [c, sub_self, dh_zero])
  have concl := same_class hP hCc hCc' (show 1 ≤ D by omega) hPs' hC.span_eq hC'.span_eq hs
    hcls hk1 hks hku hkne
  have eΔ : itemInput hP hCc' D s - itemInput hP hCc D s = Δ := by rw [hΔ, vF, vG]
  rw [eΔ] at concl
  have half : 2 * k < s := by
    have := eq_half hEc hEc' (by rw [cellSchur_rotate, cellSchur_rotate, hcls]) hEne
      (show 0 < k by omega) hku hkne
    rwa [hEs] at this
  rcases Nat.lt_or_ge k D with c | c
  swap
  · obtain ⟨hh, hz⟩ := concl.2 c
    have e := level hh (Or.inr hz)
    change s = m at e
    omega
  obtain ⟨hh, hz⟩ := concl.1 c
  have e := level hh (Or.inl hz)
  change D + s - k = m at e
  -- the unrotated items first differ at the same index
  have ratio : ∀ n ≤ s, coeff n (uS hC'.connected * (uS hC.connected)⁻¹)
      = coeff n (uS hEc * (uS hEc')⁻¹) := by
    intro n hn
    exact paired_ratio hCc hCc' hcls (hC.span_eq.symm ▸ hn)
  have order : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (n : ℕ),
      (∀ i < n, uA hA i = uA hB i) →
      coeff n (uS hB * (uS hA)⁻¹) = (if n = 0 then 1 else 0) + (uA hB n - uA hA n) := by
    intro A B hA hB n hl
    have e1 : uS hB * (uS hA)⁻¹ = 1 + (uS hB - uS hA) * (uS hA)⁻¹ := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS hA)]
      ring
    rw [e1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mul, sum_eq_single (n, 0)]
    · rw [inv_coeff_zero, mul_one, map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    · intro p hp hpne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have : p.1 < n := by
        have : p.2 ≠ 0 := fun c' => hpne (Prod.ext (show p.1 = n by omega) c')
        omega
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hl p.1 this, sub_self,
        zero_mul]
    · intro c'
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) c'
  have cl : ∀ n ≤ k, (∀ i < n, uA hC.connected i = uA hC'.connected i) ∧
      (n < k → uA hC.connected n = uA hC'.connected n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have below : ∀ i < n, uA hC.connected i = uA hC'.connected i := fun i hi =>
        (ih i hi (by omega)).2 (by omega)
      refine ⟨below, fun hnk => ?_⟩
      have r := ratio n (by omega)
      rw [order hC.connected hC'.connected n below,
        order hEc' hEc n fun i hi => (hku i (by omega)).symm, hku n hnk, sub_self] at r
      exact (sub_eq_zero.mp (add_left_cancel r)).symm
  have ck : uA hC.connected k ≠ uA hC'.connected k := by
    intro c'
    have r := ratio k (by omega)
    rw [order hC.connected hC'.connected k (cl k le_rfl).1,
      order hEc' hEc k fun i hi => (hku i hi).symm, c', sub_self] at r
    exact hkne (sub_eq_zero.mp (add_left_cancel r).symm)
  refine border_ne_zero h hC hC' hchi (show k ≤ s by omega) c low (cl k le_rfl).1 ck ?_
  exact rect (D + k) (by omega) _ (by have := hC.lt_span; omega)

/-- **One gain and loss**, from a completion of rank one of the visible entries. -/
theorem head_changes_of_completion {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ}
    (hD : 0 < D)
    (hDm : D ≤ m) (h2 : m < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) (cF : IsCut F m) (cG : IsCut G m)
    (completion : ∀ n, n = m - D + 1 → ∃ W : Matrix (Fin n) (Fin n) HField,
      rectRank W (∅ : Finset (Fin n))ᶜ (∅ : Finset (Fin n))ᶜ ≤ 1 ∧
        ∀ i j : Fin n, i ≤ j → ent h.xM (D + i) (N - (D + j)) = W i j) :
    changes F G D m = 1 := by
  classical
  obtain ⟨-, cutF, -, cutG, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
  have hFN := h.span_left
  have hGN := h.span_right
  have hmN : m < N := hFN ▸ cF.1
  refine le_antisymm ?_ ?_
  swap
  · -- some change
    by_contra c
    have c0 : changes F G D m = 0 := by omega
    unfold changes at c0
    obtain ⟨cY, cX⟩ := Nat.add_eq_zero_iff.mp c0
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at cY cX
    set v : ℕ → HField := fun k => if k ≤ m then uA h.right k - uA h.left k else 0 with hv
    have vD : v D ≠ 0 := by
      simp only [hv, ite_eq_left hDm]
      exact sub_ne_zero.mpr (Ne.symm ne)
    refine vD (window_unique h.left hD cF v (fun k hk => ?_) (fun x hx hDx hxm => ?_) D)
    · simp only [hv] at hk
      split_ifs at hk with hkm
      swap
      · exact absurd rfl hk
      have hDk : D ≤ k := by
        by_contra c'
        exact hk (by rw [low k (by omega), sub_self])
      refine ⟨hDk, hkm, ?_⟩
      by_contra c'
      apply hk
      rw [(isInput_uA h.left).support k c', sub_zero]
      refine (isInput_uA h.right).support k fun hm => c' ?_
      exact cY (mem_filter.mpr ⟨hm, hDk, hkm⟩)
    · have e : heat v x = heat (uA h.right) x - heat (uA h.left) x := by
        unfold heat
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun y hy => ?_
        have := mem_range.mp hy
        simp only [hv, ite_eq_left (show y ≤ m by omega), mul_sub]
      have xG : x ∈ boundaryX G := cX (mem_filter.mpr ⟨hx, hDx, hxm⟩)
      rw [e, (isInput_uA h.right).test x xG (by omega),
        (isInput_uA h.left).test x hx (by omega), sub_self]
  -- at most one
  obtain ⟨n, hn⟩ : ∃ n, n = m - D + 1 := ⟨_, rfl⟩
  have hnm : ∀ x : Fin n, D + (x : ℕ) ≤ m := fun x => by have := x.isLt; omega
  have hnN : ∀ x : Fin n, D + (x : ℕ) < N + 1 := fun x => by have := hnm x; omega
  obtain ⟨sqF, cardF⟩ := local_square h.left hFN hn hD hDm cutF cF hnN
  obtain ⟨sqG, -⟩ := local_square h.right hGN hn hD hDm cutG cG hnN
  set u := uS h.left with hu
  set u' := uS (isConnectedSkew_rotate h.left) with hu'
  have one : ∀ {A : Diagram} (hA : IsConnectedSkew A), PowerSeries.constantCoeff (uS hA) = 1 :=
    fun hA => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have c0 : n - 1 < n := by omega
  have units := head_rank_units (K := HField) (n := n) hS u u' (one _) (one _)
    (LA := localL h.left hFN hnN) (LB := localL h.right hGN hnN)
    (SA := localSet n D (boundaryY F)) (PA := localSet n D (boundaryX F))
    (SB := localSet n D (boundaryY G)) (PB := localSet n D (boundaryX G)) (H := ∅) (Z := ∅)
    (c := ⟨n - 1, c0⟩) (by rw [sdiff_empty]; exact sqF) (by rw [sdiff_empty]; exact sqG)
    (by simp) (by rw [card_empty, add_zero]; exact cardF) (by simp)
    (fun c => absurd c (singleton_ne_empty _).symm) (fun c => absurd c (by simp))
    (fun c => absurd c (singleton_ne_empty _).symm)
  have lower := units.2
  have invF : ∀ t < D, coeff t (uS h.right)⁻¹ = coeff t u⁻¹ :=
    coeff_inv_congr (constantCoeff_uS h.right) (constantCoeff_uS h.left) fun t ht => by
      simp only [uS, PowerSeries.coeff_mk, low t ht]
  have invT : ∀ t < D, coeff t (uS (isConnectedSkew_rotate h.right))⁻¹ = coeff t u'⁻¹ :=
    coeff_inv_congr (constantCoeff_uS (isConnectedSkew_rotate h.right))
      (constantCoeff_uS (isConnectedSkew_rotate h.left)) fun t ht => by
        simp only [uS, PowerSeries.coeff_mk,
          uA_rotate_agree h (by omega : D ≤ N) low t ht]
  -- the entries of the difference are the entries of `[X]`
  have entry : ∀ x y : Fin n,
      ((-mulMat n u⁻¹) * localL h.right hGN hnN * (mulMat n u'⁻¹)
          - (-mulMat n u⁻¹) * localL h.left hFN hnN * (mulMat n u'⁻¹)) x y
        = ent h.xM (D + x) (N - (D + y)) := by
    intro x y
    have eF := local_entry h.left hFN hn hD hDm h2 cutF cF hnN u⁻¹ u'⁻¹
      (fun _ _ => rfl) (fun _ _ => rfl) x y
    have eG := local_entry h.right hGN hn hD hDm h2 cutG cG hnN u⁻¹ u'⁻¹ invF invT x y
    have split : ent h.xM (D + x) (N - (D + y))
        = ent (cM h.right hGN) (D + x) (N - (D + y))
          - ent (cM h.left hFN) (D + x) (N - (D + y)) := by
      have := hnm x
      have := hnm y
      simp only [Coequal.xM]
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
        ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]
    rw [split, eF, eG]
    simp only [Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply]
  obtain ⟨W, rankW, hW⟩ := completion n hn
  have bound := lower W (fun i j hij _ _ => by
    rw [entry]
    exact (hW i j hij).symm)
  have total := bound.trans rankW
  have image : ∀ (s t : Finset ℕ), ((s.filter fun k => D ≤ k ∧ k ≤ m) \ t).card
      = (localSet n D s \ localSet n D t).card := by
    intro s t
    symm
    refine Finset.card_bij (fun x _ => D + (x : ℕ)) (fun x hx => ?_)
      (fun a _ b _ e => Fin.ext (by omega)) (fun k hk => ?_)
    · obtain ⟨a, b⟩ := mem_sdiff.mp hx
      have := hnm x
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_localSet.mp a, by omega, this⟩,
        fun c => b (mem_localSet.mpr c)⟩
    · obtain ⟨a, b⟩ := mem_sdiff.mp hk
      obtain ⟨h1, h3, h4⟩ := mem_filter.mp a
      have e : D + (k - D) = k := by omega
      refine ⟨⟨k - D, by omega⟩, mem_sdiff.mpr ⟨mem_localSet.mpr ?_, fun c => ?_⟩, e⟩
      · change D + (k - D) ∈ s
        rwa [e]
      · have := mem_localSet.mp c
        change D + (k - D) ∈ t at this
        rw [e] at this
        exact b this
  have eX := image (boundaryX F) (boundaryX G)
  have eY := image (boundaryY G) (boundaryY F)
  unfold changes
  rw [eY, eX]
  exact total

/-! ## `lem:lag-corner` -/

/-- **`lem:lag-corner`, after a common substitution.**  If the visible substituted difference on
the rows `D, …, m` is confined to row `D`, with last input `m`, then the extreme and the zero
rectangle past `m` are physical, both words have cuts before `D` and after `m`, and there is one
change on `[D, m]`.  The case `m = D` is a switch at width zero. -/
theorem lag_corner_subst (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → substXY φ (ent h.xM) i (N - j) = 0)
    (input : substXY φ (ent h.xM) D (N - m) ≠ 0)
    (last : ∀ a < N - m, substXY φ (ent h.xM) D a = 0) :
    m < N ∧ IsCut F (D - 1) ∧ IsCut G (D - 1) ∧ IsCut F m ∧ IsCut G m ∧ changes F G D m = 1 ∧
      ent h.xM D (N - m) ≠ 0 ∧ ∀ p ≤ m, ∀ a < N - m, ent h.xM p a = 0 := by
  have hmN : m < N := by
    by_contra c
    apply input
    rw [show N - m = 0 by omega]
    unfold substXY
    refine sum_eq_zero fun p _ => sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [show q = 0 by omega, ent_column_zero, mul_zero]
  obtain ⟨rect, pivot, -⟩ := rect_of_subst h (r := m) hD hDm le_rfl hmN.le low h0 h1 visible last
  have input' : ent h.xM D (N - m) ≠ 0 := pivot ▸ input
  have last' : ∀ a < N - m, ent h.xM D a = 0 := fun a ha => rect D hDm a ha
  obtain ⟨-, cF, cG⟩ := head_cuts_of_rect h hD hDm h2 low ne rect input' last'
  have one := head_changes_of_completion h hD hDm h2 low ne cF cG
    (completion_of_subst h hD hDm h2 hmN low h0 h1 rect visible)
  obtain ⟨-, bF, -, bG, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
  exact ⟨hmN, bF, bG, cF, cG, one, input', rect⟩

/-- **One row of `lem:lag-corner`.**  With the cuts and the one change, a row `D < i ≤ m` which
vanishes through the column of `m` vanishes entirely. -/
theorem lag_corner_row (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (hm : IsCut F m) (one : changes F G D m = 1)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0)
    {i : ℕ} (hDi : D < i) (him : i ≤ m) (row : ∀ b ≤ N - m, ent h.xM i b = 0) :
    ∀ a ≤ N, ent h.xM i a = 0 := by
  classical
  have hmN : m < N := h.span_left ▸ hm.1
  obtain ⟨c, zl, factor⟩ := log_factor h hD hDm h2 low ne hm one
  set cD := c D with hcD
  set a : ℕ+ := ⟨m, by omega⟩ with ha
  have haD : D ≤ a := hDm
  have deriv : ∀ i ≤ N, i < 2 * D → 0 < i → dh a (c i)
      = ∑ b ∈ range (N - m + 1), ent h.xM i b * coeff (N - m - b) (wS h.left) :=
    fun i hiN hi hi0 => dh_row h a (show m ≤ N by omega) hiN hi0 (zl i hi)
  have dD : dh a cD ≠ 0 := by
    rw [hcD, deriv D (by omega) (by omega) hD, sum_eq_single (N - m)]
    · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one,
        mul_one]
      exact input
    · intro b hb hne
      rw [last b (by have := mem_range.mp hb; omega), zero_mul]
    · intro c
      exact absurd (mem_range.mpr (Nat.lt_succ_self _)) c
  have iN : i ≤ N := by omega
  refine (h.row_eq_zero_iff iN (by omega)).2 (sub_eq_zero.1 ?_)
  rw [zl i (by omega)]
  obtain ⟨lam, el, lfree⟩ := factor i him hDi.le
  have d0 : dh a (c i) = 0 := by
    rw [deriv i iN (by omega) (by omega)]
    refine sum_eq_zero fun b hb => ?_
    have := mem_range.mp hb
    rw [row b (by omega), zero_mul]
  rw [el, dh_mul, lfree a haD, mul_zero, add_zero] at d0
  rw [el, (mul_eq_zero.mp d0).resolve_left dD, mul_zero, mul_zero]

end SkewExistenceAyb.LagMarker
