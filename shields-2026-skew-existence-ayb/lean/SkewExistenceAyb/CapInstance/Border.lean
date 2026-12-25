/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Reach.Conjugation

/-!
# The border correction of `eq:cap-gauge` at input zero

`Matched.kernel_conjugation` is `eq:short-conjugation` at the inputs `j > 0`.  At `j = 0` the
column `e` of a matched item (at `e = 0` the heat column) carries one extra term, the first
differing coefficient of the
column border, and the identity holds with the value of the leading list at the start of the item
in place of the axis.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l e : ℕ}

private theorem constantCoeff_wS_eq {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (wS hA) = 1 := by
  rw [wS, map_mul, uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero,
    uA_zero, mul_one]

private noncomputable def corr (n : ℕ) (f : ℕ → HField) (g : PowerSeries HField) (s : ℕ) : HField :=
  ∑ t ∈ Finset.range n, f (s + t) * coeff t g

private theorem corr_corr {n : ℕ} (f : ℕ → HField) (g g' : PowerSeries HField) {s B : ℕ}
    (hf : ∀ t, B < t → f t = 0) (hn : B < s + n) :
    corr n (corr n f g) g' s = corr n f (g' * g) s := by
  unfold corr
  have inner : ∀ t ∈ Finset.range n,
      (∑ u ∈ Finset.range n, f (s + t + u) * coeff u g) * coeff t g'
        = ∑ u ∈ Finset.range (n - t), f (s + (t + u)) * (coeff t g' * coeff u g) := by
    intro t ht
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.sub_le _ _)) (fun u hu => ?_)
      (fun u _ => by rw [Nat.add_assoc]; ring)
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hu
    rw [hf (s + t + u) (by omega), zero_mul, zero_mul]
  rw [Finset.sum_congr rfl inner,
    ← Finset.sum_range_diag_flip n (fun t u => f (s + (t + u)) * (coeff t g' * coeff u g))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  rw [show t + (m - t) = m by omega]

namespace Coequal

variable {F G : Diagram}

/-- **The column `0` of `[X]` under a bounded reach**, by heat annihilation: its correlation with
`W` is `-∑_s D_{i,s} h_s` over the raw rows. -/
theorem heat_column (h : Coequal F G N) (r : h.ReachLE e) {i n : ℕ} (hi : i + e ≤ N)
    (hn : i + e < n) :
    ∑ t ∈ Finset.range n, h.rx i t * coeff t (wS h.left)
      = -∑ s ∈ Finset.range (i + e),
          (coeff i (qS h.right (s + 1).toPNat') - coeff i (qS h.left (s + 1).toPNat'))
            * hK (s + 1) := by
  have hiN : i < N + 1 := by omega
  set D := h.dQ with hD
  -- the row of `X H_W` at column `0`
  have col0 : D ⟨i, hiN⟩ 0 = ∑ t ∈ Finset.range n, h.rx i t * coeff t (wS h.left) := by
    have c0 := congrFun (congrFun h.xM_mul_hankelW ⟨i, hiN⟩) 0
    rw [mul_apply] at c0
    rw [hD, ← c0]
    have term : ∀ k : Fin (N + 1), h.xM ⟨i, hiN⟩ k * hankelW N (wS h.left) k 0
        = (fun k => h.rx i (N - k) * coeff (N - k) (wS h.left)) k.val := by
      intro k
      have hW : hankelW N (wS h.left) k 0 = coeff (N - k.val) (wS h.left) := by
        simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.zero_le, ↓reduceIte,
          Fin.val_zero, Nat.sub_zero, Fin.val_rev]
        rw [show N + 1 - (k.val + 1) = N - k.val by omega]
      have := k.isLt
      rw [hW]
      dsimp only
      rw [rx, show N - (N - k.val) = k.val by omega, ent_of_lt _ hiN k.isLt]
    simp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun k => h.rx i (N - k) * coeff (N - k) (wS h.left)),
      ← Finset.sum_range_reflect]
    have : ∑ j ∈ Finset.range (N + 1),
          h.rx i (N - (N + 1 - 1 - j)) * coeff (N - (N + 1 - 1 - j)) (wS h.left)
        = ∑ t ∈ Finset.range (N + 1), h.rx i t * coeff t (wS h.left) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [show N - (N + 1 - 1 - j) = j by omega]
    rw [this]
    have vanish : ∀ t, i + e < t ∨ N ≤ t → h.rx i t * coeff t (wS h.left) = 0 := by
      rintro t (c | c)
      · rw [rx_of_reach r c, zero_mul]
      · rw [h.rx_top i c, zero_mul]
    rcases Nat.le_total (N + 1) n with c | c
    · refine Finset.sum_subset (Finset.range_mono c) fun t _ ht => vanish t (Or.inr ?_)
      rw [Finset.mem_range] at ht; omega
    · refine (Finset.sum_subset (Finset.range_mono c) fun t _ ht => vanish t (Or.inl ?_)).symm
      rw [Finset.mem_range] at ht; omega
  -- heat annihilation
  have ann : D *ᵥ vec N hS = 0 := by
    rw [hD, dQ, sub_mulVec, qM_mulVec_hS, qM_mulVec_hS, sub_self]
  have entry : ∀ s : ℕ+, (hs : (s : ℕ) < N + 1) →
      D ⟨i, hiN⟩ ⟨s, hs⟩ = coeff i (qS h.right s) - coeff i (qS h.left s) := by
    intro s hs
    have v := eVec_eq_single (N := N) ⟨s, hs⟩
    have one : ∀ {E : Diagram} (hE : IsConnectedSkew E) (sE : span E = N),
        qM hE sE ⟨i, hiN⟩ ⟨s, hs⟩ = coeff i (qS hE s) := by
      intro E hE sE
      have e1 := congrFun (qM_mulVec_eVec hE sE s) ⟨i, hiN⟩
      change (qM hE sE *ᵥ eVec N (⟨s, hs⟩ : Fin (N + 1)).val) ⟨i, hiN⟩ = _ at e1
      rwa [v, mulVec_single_one, col_apply] at e1
    rw [hD, dQ, Matrix.sub_apply, one, one]
  have row := congrFun ann ⟨i, hiN⟩
  change ∑ k, D ⟨i, hiN⟩ k * coeff k.val hS = 0 at row
  rw [Fin.sum_univ_succ] at row
  have h0 : coeff (0 : Fin (N + 1)).val hS = 1 := by
    rw [Fin.val_zero, hS, PowerSeries.coeff_mk, hK,
      show hPos 0 = 1 from dite_eq_right (lt_irrefl 0), map_one]
  have tail : ∑ k : Fin N, D ⟨i, hiN⟩ k.succ * coeff k.succ.val hS
      = ∑ s ∈ Finset.range (i + e),
          (coeff i (qS h.right (s + 1).toPNat') - coeff i (qS h.left (s + 1).toPNat'))
            * hK (s + 1) := by
    have step : ∀ k : Fin N, D ⟨i, hiN⟩ k.succ * coeff k.succ.val hS
        = (fun s => (coeff i (qS h.right (s + 1).toPNat')
            - coeff i (qS h.left (s + 1).toPNat')) * hK (s + 1)) k.val := by
      intro k
      have := entry (k.val + 1).toPNat' (show k.val + 1 < N + 1 by omega)
      rw [show k.succ = (⟨k.val + 1, by omega⟩ : Fin (N + 1)) from rfl]
      dsimp only
      rw [hS, PowerSeries.coeff_mk]
      exact congrArg (· * hK (k.val + 1)) this
    simp only [step]
    rw [Fin.sum_univ_eq_sum_range (fun s => (coeff i (qS h.right (s + 1).toPNat')
      - coeff i (qS h.left (s + 1).toPNat')) * hK (s + 1))]
    refine (Finset.sum_subset (Finset.range_mono hi) fun s hs hs' => ?_).symm
    rw [Finset.mem_range] at hs hs'
    have z := h.qdiff_eq_sum r (i := i) (by omega) (s + 1).toPNat' (show s + 1 ≤ N by omega)
      (n := 0) (show i + e < s + 1 + 0 by omega)
    rw [z, Finset.sum_range_zero, zero_mul]
  rw [h0, mul_one, tail, col0] at row
  exact eq_neg_of_add_eq_zero_left row

end Coequal

namespace Matched

variable {F G D D' : Diagram} {h : Coequal F G N}

/-- **The initial rows at the column `e`**: `Matched.initial_eq` holds at `s = e` too. -/
theorem initial_eq_center (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e)
    (el : e ≤ l) {i : ℕ} (hi : i + e < l) :
    h.rx i e = ∑ t ∈ Finset.range (N + 1),
      M.coequal.rx i (e + t) * coeff t (M.left.nu h.left * M.left.mu h.left) := by
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have rD := M.reach_interior r
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [h.rx_zero_row]
    exact (Finset.sum_eq_zero fun t _ => by rw [M.coequal.rx_zero_row, zero_mul]).symm
  set q := M.left.nu h.left * M.left.mu h.left with hq
  set w := wS h.left with hw
  set wD := wS M.coequal.left with hwD
  have qw : w * q = wD := by
    have e' : q = wD * w⁻¹ := by
      rw [hq, hwD, hw, ItemOf.nu, ItemOf.mu, wS, wS, PowerSeries.mul_inv_rev]
      change _ = uS M.left.connected * uS (isConnectedSkew_rotate M.left.connected) * _
      ring
    rw [e', mul_left_comm,
      PowerSeries.mul_inv_cancel w (by rw [hw, constantCoeff_wS_eq]; exact one_ne_zero), mul_one]
  set x : ℕ → HField := fun c => h.rx i c with hx
  set xD : ℕ → HField := fun c => M.coequal.rx i c with hxD
  set y : ℕ → HField := corr (N + 1) xD q with hy
  have xbig : ∀ t, i + e < t → x t = 0 := fun t ht => Coequal.rx_of_reach r ht
  have xDbig : ∀ t, i + e < t → xD t = 0 := fun t ht => Coequal.rx_of_reach rD ht
  -- above `e` the two agree; at `e` the raw rows decide
  have above : ∀ t, e < t → x t = y t := fun t ht => M.initial_eq r (i := i) (s := t) hi ht
  have at_e : corr (N + 1) x w e = corr (N + 1) y w e := by
    have yw : corr (N + 1) y w e = corr (N + 1) xD wD e := by
      rw [hy, corr_corr xD q w (B := i + e) xDbig (by omega), qw]
    rw [yw]
    rcases Nat.eq_zero_or_pos e with e0 | e0
    · have c1 := h.heat_column r (i := i) (n := N + 1) (by omega) (by omega)
      have c2 := M.coequal.heat_column rD (i := i) (n := N + 1) (by omega) (by omega)
      have z : ∀ f : ℕ → HField, ∀ g : PowerSeries HField,
          corr (N + 1) f g e = ∑ t ∈ Finset.range (N + 1), f t * coeff t g := fun f g => by
        rw [corr, e0]
        exact Finset.sum_congr rfl fun t _ => by rw [Nat.zero_add]
      rw [z, z, hx, hxD, hw, hwD]
      refine c1.trans (Eq.trans ?_ c2.symm)
      refine congrArg Neg.neg (Finset.sum_congr rfl fun s hs => ?_)
      have := Finset.mem_range.mp hs
      exact congrArg (· * hK (s + 1)) (M.reach_raw r hi0 hi _).symm
    set s' : ℕ+ := ⟨e, e0⟩ with hs'
    have e1 := h.qdiff_eq_sum r (i := i) (by omega) s' (show e ≤ N by omega) (n := N + 1)
      (show i + e < e + (N + 1) by omega)
    have e2 := M.coequal.qdiff_eq_sum rD (i := i) (by omega) s' el (n := N + 1)
      (show i + e < e + (N + 1) by omega)
    exact e1.symm.trans ((M.reach_raw r hi0 hi s').symm.trans e2)
  have split : ∀ z : ℕ → HField,
      corr (N + 1) z w e = z e + ∑ t ∈ Finset.range N, z (e + (t + 1)) * coeff (t + 1) w := by
    intro z
    rw [corr, Finset.sum_range_succ', PowerSeries.coeff_zero_eq_constantCoeff_apply, hw,
      constantCoeff_wS_eq, mul_one, Nat.add_zero, add_comm]
  rw [split, split, Finset.sum_congr rfl fun t _ => by rw [above (e + (t + 1)) (by omega)]]
    at at_e
  exact add_right_cancel at_e

/-- **The item block at the column `e`**: the block of `Matched.block_eq` with the border term
`ν[i] [X]_{a, a+e}`. -/
theorem block_center (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e)
    (el : e ≤ l) {i : ℕ} (hi : i + e < l) :
    h.rx (a + i) (a + e) = (∑ p ∈ Finset.range (i + 1), coeff (i - p) (M.left.nu h.left)
        * ∑ t ∈ Finset.range (N + 1), M.coequal.rx p (e + t) * coeff t (M.left.mu h.left))
      + coeff i (M.left.nu h.left) * h.rx a (a + e) := by
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have rD := M.reach_interior r
  set y := l - e with hy
  set ν := M.left.nu h.left with hν
  set μ := M.left.mu h.left with hμ
  set μ' := M.right.mu h.right with hμ'
  set κ : HField := (coeff y μ' - coeff y μ) * -(chi M.left.connected)⁻¹ with hκ
  -- every row of the block, up to the border constant
  have row : ∀ i, i + e < l → h.rx (a + i) (a + e)
      = (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν
          * ∑ t ∈ Finset.range (N + 1), M.coequal.rx p (e + t) * coeff t μ) + coeff i ν * κ := by
    intro i hi
    have expand : h.rx (a + i) (a + e)
        = ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (y + 1),
            (coeff (i - p) ν * coeff (y - q) μ * ent M.coequal.xM p q
              + if p = 0 ∧ q = 0 then coeff i ν * κ else 0) := by
      have hae : a + e = a + l - y := by omega
      rw [Coequal.rx, hae, h.ent_xM,
        M.right.local_block h.right h.span_right (x := i) (y := y) (by omega) (by omega),
        M.left.local_block h.left h.span_left (x := i) (y := y) (by omega) (by omega),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp' := Finset.mem_range.mp hp
      have hq' := Finset.mem_range.mp hq
      have nu_eq : coeff (i - p) (M.right.nu h.right) = coeff (i - p) ν :=
        (M.reach_nu r (i - p) (by omega)).symm
      rw [nu_eq, M.chi_eq, ← hμ, ← hμ', M.coequal.ent_xM p q]
      rcases Nat.eq_zero_or_pos q with rfl | q0
      · rw [ent_cM_col_zero, ent_cM_col_zero]
        by_cases p0 : p = 0
        · subst p0
          simp only [and_self, ↓reduceIte, Nat.sub_zero]
          rw [hκ]
          ring
        · simp [p0]
      · have mu_eq : coeff (y - q) μ' = coeff (y - q) μ :=
          (M.reach_mu r (y - q) (by omega)).symm
        rw [mu_eq, ite_eq_right (fun c => by omega), ite_eq_right (fun c => by omega)]
        ring
    rw [expand]
    simp only [Finset.sum_add_distrib]
    congr 1
    swap
    · rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro q _ q0; simp [q0]
        · exact fun c => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) c
      · intro p _ p0; simp [p0]
      · exact fun c => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) c
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_range.mp hp
    have ext : ∑ t ∈ Finset.range (y + 1), M.coequal.rx p (e + t) * coeff t μ
        = ∑ t ∈ Finset.range (N + 1), M.coequal.rx p (e + t) * coeff t μ := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht => ?_
      rw [Finset.mem_range] at ht
      rw [M.coequal.rx_top p (by omega), zero_mul]
    rw [← ext, Finset.mul_sum, ← Finset.sum_range_reflect
      (fun t => coeff (i - p) ν * (M.coequal.rx p (e + t) * coeff t μ))]
    refine Finset.sum_congr rfl fun q hq => ?_
    have := Finset.mem_range.mp hq
    rw [show y + 1 - 1 - q = y - q by omega, Coequal.rx,
      show l - (e + (y - q)) = q by omega]
    ring
  -- the constant is the value at the start
  have base := row 0 (by omega)
  rw [Nat.add_zero, Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (constantCoeff_nu M.left h.left).1, one_mul, one_mul,
    Finset.sum_eq_zero fun t _ => by rw [M.coequal.rx_zero_row, zero_mul], zero_add] at base
  rw [base]
  exact row i hi

/-- **`eq:cap-gauge` at input zero.**  For `w < l - e`,
`∑_{s ≤ w} ν[s] [X]_{a+w, a+e+s} = ∑_{s < w} ν[s] [X]_{w-s, e} + ν[w] [X]_{a, a+e}`. -/
theorem kernel_conjugation_center (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e)
    {w : ℕ} (hw : w + e < l) :
    ∑ s ∈ Finset.range (w + 1), coeff s (M.left.nu h.left) * h.rx (a + w) (a + e + s)
      = (∑ s ∈ Finset.range w, coeff s (M.left.nu h.left) * h.rx (w - s) e)
        + coeff w (M.left.nu h.left) * h.rx a (a + e) := by
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have rD := M.reach_interior r
  set ν := M.left.nu h.left with hν
  set μ := M.left.mu h.left with hμ
  set xD : ℕ → ℕ → HField := fun p c => M.coequal.rx p c with hxD
  have step : ∀ p ∈ Finset.range (w + 1),
      ∑ s ∈ Finset.range (w + 1), coeff s ν * corr (N + 1) (xD p) μ (e + s) = h.rx p e := by
    intro p hp
    have hp' := Finset.mem_range.mp hp
    have big : ∀ t, p + e < t → xD p t = 0 := fun t ht => Coequal.rx_of_reach rD ht
    have ext : ∑ s ∈ Finset.range (w + 1), coeff s ν * corr (N + 1) (xD p) μ (e + s)
        = corr (N + 1) (corr (N + 1) (xD p) μ) ν e := by
      rw [corr]
      rw [Finset.sum_subset (Finset.range_mono (show w + 1 ≤ N + 1 by omega))]
      · exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      · intro s _ hs
        rw [Finset.mem_range] at hs
        have : corr (N + 1) (xD p) μ (e + s) = 0 :=
          Finset.sum_eq_zero fun t _ => by rw [big _ (by omega), zero_mul]
        rw [this, mul_zero]
    rw [ext, corr_corr (xD p) μ ν (B := p + e) big (by omega),
      M.initial_eq_center r (by omega) (i := p) (by omega)]
    rfl
  have expand : ∀ s ∈ Finset.range (w + 1), coeff s ν * h.rx (a + w) (a + e + s)
      = (∑ p ∈ Finset.range (w + 1),
          coeff (w - p) ν * (coeff s ν * corr (N + 1) (xD p) μ (e + s)))
        + if s = 0 then coeff w ν * h.rx a (a + e) else 0 := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rcases Nat.eq_zero_or_pos s with rfl | s0
    · rw [ite_eq_left rfl, Nat.add_zero, M.block_center r (by omega) (i := w) hw,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1,
        one_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [one_mul]
      rfl
    · rw [ite_eq_right (by omega), add_zero, show a + e + s = a + (e + s) by omega,
        M.block_eq r (i := w) (c := e + s) hw (by omega) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [corr]; ring
  rw [Finset.sum_congr rfl expand, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_ite_eq' (Finset.range (w + 1)) 0,
    ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos w))]
  congr 1
  rw [Finset.sum_congr rfl fun p hp => by rw [← Finset.mul_sum, step p hp]]
  rw [← Finset.sum_range_reflect (fun p => coeff (w - p) ν * h.rx p e) (w + 1),
    Finset.sum_range_succ, show w + 1 - 1 - w = 0 by omega, h.rx_zero_row, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun s hs => ?_
  have := Finset.mem_range.mp hs
  rw [show w + 1 - 1 - s = w - s by omega, show w - (w - s) = s by omega]

end Matched

end SkewExistenceAyb
