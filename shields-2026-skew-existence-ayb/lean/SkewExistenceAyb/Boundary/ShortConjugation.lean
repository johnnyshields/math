/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.ReachMatch
import SkewExistenceAyb.Boundary.LowerIdentities

/-!
# The conjugation on an item wider than the reach

Formalizes `eq:short-conjugation` of `shields-2026-skew-existence-ayb.tex`
(`subsec:proper-alignment`), on the raw rows `[Q_G - Q_F]`: with `f_u(i)` their entry
`(i, i + e - u)`, `∑_{s ≤ w} ν_s (f_{w-s}(a+j+w) - f_{w-s}(j+w-s)) = 0` for `0 < j`,
`j + w < l - e`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l e n : ℕ}

/-- Upper reach at most `e`: entries with column more than `e` past the row vanish. -/
def MReach (e : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) : Prop :=
  ∀ i j : Fin (n + 1), i.val + e < j.val → M i j = 0

theorem MReach.toep_left {M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField} (h : MReach e M)
    (f : PowerSeries HField) : MReach e (toep n f * M) := fun i j hij => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ≤ i
  · rw [h k j (by have : k.val ≤ i.val := hk; omega), mul_zero]
  · simp only [toep, of_apply]
    rw [ite_eq_right hk, zero_mul]

theorem MReach.toep_right {M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField} (h : MReach e M)
    (f : PowerSeries HField) : MReach e (M * toep n f) := fun i j hij => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : j ≤ k
  · rw [h i k (by have : j.val ≤ k.val := hk; omega), zero_mul]
  · simp only [toep, of_apply]
    rw [ite_eq_right hk, mul_zero]

namespace Matched

variable {F G D D' : Diagram} {h : Coequal F G N}

/-- **`eq:short-conjugation`.** -/
theorem short_conjugation (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) {j w : ℕ}
    (hj : 0 < j) (hw : j + w + e < l) :
    ∑ s ∈ Finset.range (w + 1), coeff s (M.left.nu h.left)
      * (ent h.dQ (a + j + w) (a + e + j + s) - ent h.dQ (j + w - s) (e + j)) = 0 := by
  have hN : a + l < N := h.span_left ▸ M.left.lt_span
  set ν := M.left.nu h.left with hν
  set μ := M.left.mu h.left with hμ
  set wA := wS h.left with hwA
  set wD := wS M.coequal.left with hwD
  set XD : Matrix (Fin (l + 1)) (Fin (l + 1)) HField :=
    M.coequal.xM.submatrix id Fin.rev with hXD
  set QD := M.coequal.dQ with hQD
  have XDent : ∀ p q : Fin (l + 1), XD p q = ent M.coequal.xM p (l - q) := by
    intro p q
    have h1 : l - q.val < l + 1 := by omega
    rw [ent_of_lt _ p.isLt h1, hXD, submatrix_apply, id_eq]
    congr 1
    exact Fin.ext (by simp only [Fin.val_rev]; omega)
  have XDr : MReach e XD := fun p q hpq => by
    rw [XDent]
    exact (M.reach_interior r).entry hpq (by omega)
  have dQD : XD * toep l wD = QD := by
    rw [hQD, ← M.coequal.xM_mul_hankelW, hXD, ← hwD]
    have := Matrix.submatrix_mul_equiv M.coequal.xM (hankelW l wD) id (Fin.revPerm (n := l + 1))
      id
    have e1 : (hankelW l wD).submatrix Fin.revPerm id = toep l wD := by
      ext p q
      simp [hankelW, Fin.revPerm_apply]
    rw [e1, submatrix_id_id] at this
    exact this
  have c1 : PowerSeries.constantCoeff ν ≠ 0 := by
    rw [hν, (constantCoeff_nu M.left h.left).1]; exact one_ne_zero
  have hμw : toep l μ * toep l wA = toep l wD * toep l ν⁻¹ := by
    have e1 : μ * wA = wD * ν⁻¹ := by
      have hνμ : ν * μ = wD * wA⁻¹ := by
        rw [hν, hμ, hwD, hwA, ItemOf.nu, ItemOf.mu, wS, wS, PowerSeries.mul_inv_rev]
        change _ = uS M.left.connected * uS (isConnectedSkew_rotate M.left.connected) * _
        ring
      have h1 := PowerSeries.inv_mul_cancel _ c1
      have h2 := PowerSeries.inv_mul_cancel _ (constantCoeff_wS h.left)
      rw [← hwA] at h2
      linear_combination (wA * ν⁻¹) * hνμ - (μ * wA) * h1 + (wD * ν⁻¹) * h2
    rw [toep_mul, toep_mul, e1]
  have prod : toep l ν * XD * toep l μ * toep l wA = toep l ν * QD * toep l ν⁻¹ := by
    rw [Matrix.mul_assoc (toep l ν * XD), hμw, ← Matrix.mul_assoc, Matrix.mul_assoc (toep l ν),
      dQD]
  set i := j + w with hi
  have i' : i < l + 1 := by omega
  -- the block of `[X]`
  have block : ∀ q : Fin (l + 1), e < q.val → q.val < l + 1 →
      ent h.xM (a + i) (N - (a + q.val)) = (toep l ν * XD * toep l μ) ⟨i, i'⟩ q := by
    intro q hq _
    have hql : q.val ≤ l := by omega
    have hd := M.diff (x := i) (y := l - q.val) (by omega) (Nat.sub_le _ _)
      (fun k hk => M.reach_nu r k (by omega)) (fun k hk => M.reach_mu r k (by omega))
    rw [show a + l - (l - q.val) = a + q.val by omega] at hd
    rw [hd, mul_apply]
    have inner : ∀ t : Fin (l + 1), (toep l ν * XD) ⟨i, i'⟩ t
        = ∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p (l - t.val) := by
      intro t
      rw [mul_apply]
      have : ∀ p : Fin (l + 1), toep l ν ⟨i, i'⟩ p * XD p t
          = if p.val ≤ i then coeff (i - p.val) ν * ent M.coequal.xM p.val (l - t.val) else 0 := by
        intro p
        simp only [toep, of_apply, Fin.le_def, XDent]
        split_ifs
        · rfl
        · rw [zero_mul]
      simp only [this]
      rw [Fin.sum_univ_eq_sum_range
        (fun p => if p ≤ i then coeff (i - p) ν * ent M.coequal.xM p (l - t.val) else 0),
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i'))]
      · refine Finset.sum_congr rfl fun p hp => ite_eq_left ?_
        have := Finset.mem_range.mp hp; omega
      · intro p _ hp
        rw [Finset.mem_range] at hp
        exact ite_eq_right (by omega)
    have outer : ∑ t, (toep l ν * XD) ⟨i, i'⟩ t * toep l μ t q
        = ∑ t ∈ Finset.range (l - q.val + 1),
            (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p t)
              * coeff (l - q.val - t) μ := by
      have : ∀ t : Fin (l + 1), (toep l ν * XD) ⟨i, i'⟩ t * toep l μ t q
          = if q.val ≤ t.val then
              (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p (l - t.val))
                * coeff (t.val - q.val) μ else 0 := by
        intro t
        rw [inner]
        simp only [toep, of_apply, Fin.le_def]
        split_ifs
        · rfl
        · rw [mul_zero]
      simp only [this]
      rw [← Equiv.sum_comp Fin.revPerm]
      have e1 : ∀ t : Fin (l + 1), (if q.val ≤ (Fin.revPerm t).val then
            (∑ p ∈ Finset.range (i + 1),
              coeff (i - p) ν * ent M.coequal.xM p (l - (Fin.revPerm t).val))
              * coeff ((Fin.revPerm t).val - q.val) μ else 0)
          = if t.val ≤ l - q.val then
            (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p t.val)
              * coeff (l - q.val - t.val) μ else 0 := by
        intro t
        have ht : (Fin.revPerm t).val = l - t.val := by
          rw [Fin.revPerm_apply, Fin.val_rev]; omega
        rw [ht]
        have := t.isLt
        split_ifs with h1 h2 h2
        · rw [show l - (l - t.val) = t.val by omega,
            show l - t.val - q.val = l - q.val - t.val by omega]
        · omega
        · omega
        · rfl
      simp only [e1]
      rw [Fin.sum_univ_eq_sum_range (fun t => if t ≤ l - q.val then
          (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p t)
            * coeff (l - q.val - t) μ else 0),
        ← Finset.sum_subset (Finset.range_mono (show l - q.val + 1 ≤ l + 1 by omega))]
      · refine Finset.sum_congr rfl fun t ht => ite_eq_left ?_
        have := Finset.mem_range.mp ht; omega
      · intro t _ ht
        rw [Finset.mem_range] at ht
        exact ite_eq_right (by omega)
    rw [outer]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => by ring
  have prodr : MReach e (toep l ν * XD * toep l μ) := (XDr.toep_left ν).toep_right μ
  -- the raw row is `[X] M_W`
  have raw : ∀ q : Fin (l + 1), e < q.val → q.val ≤ i + e →
      ent h.dQ (a + i) (a + q.val) = (toep l ν * QD * toep l ν⁻¹) ⟨i, i'⟩ q := by
    intro q hqe hqi
    rw [← prod]
    have hai : a + i < N + 1 := by omega
    have haq : a + q.val < N + 1 := by omega
    rw [ent_of_lt _ hai haq, ← h.xM_mul_hankelW, mul_apply,
      mul_apply (M := toep l ν * XD * toep l μ), ← Equiv.sum_comp Fin.revPerm]
    have term : ∀ c : Fin (N + 1),
        h.xM ⟨a + i, hai⟩ (Fin.revPerm c) * hankelW N wA (Fin.revPerm c) ⟨a + q.val, haq⟩
          = if a + q.val ≤ c.val ∧ c.val ≤ a + i + e then
              ent h.xM (a + i) (N - c.val) * coeff (c.val - (a + q.val)) wA else 0 := by
      intro c
      have hc : (Fin.revPerm c).val = N - c.val := by
        rw [Fin.revPerm_apply, Fin.val_rev]; omega
      have hH : hankelW N wA (Fin.revPerm c) ⟨a + q.val, haq⟩
          = if a + q.val ≤ c.val then coeff (c.val - (a + q.val)) wA else 0 := by
        simp only [hankelW, submatrix_apply, id_eq, Fin.revPerm_apply, Fin.rev_rev, toep,
          of_apply, Fin.le_def]
      have hX : h.xM ⟨a + i, hai⟩ (Fin.revPerm c) = ent h.xM (a + i) (N - c.val) := by
        have h1 : N - c.val < N + 1 := by omega
        rw [ent_of_lt _ hai h1]
        congr 1
        exact Fin.ext hc
      rw [hH, hX]
      by_cases h1 : a + q.val ≤ c.val
      swap
      · rw [ite_eq_right h1, mul_zero, ite_eq_right fun c' => h1 c'.1]
      rw [ite_eq_left h1]
      by_cases h2 : c.val ≤ a + i + e
      · rw [ite_eq_left ⟨h1, h2⟩]
      · rw [r.entry (i := a + i) (j := c.val) (by omega) (by omega), zero_mul,
          ite_eq_right fun c' => h2 c'.2]
    simp only [← hwA, term]
    have term2 : ∀ t : Fin (l + 1),
        (toep l ν * XD * toep l μ) ⟨i, i'⟩ t * toep l wA t q
          = if q.val ≤ t.val ∧ t.val ≤ i + e then
              ent h.xM (a + i) (N - (a + t.val)) * coeff (t.val - q.val) wA else 0 := by
      intro t
      by_cases h1 : q.val ≤ t.val
      swap
      · have : toep l wA t q = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          exact ite_eq_right h1
        rw [this, mul_zero, ite_eq_right fun c => h1 c.1]
      have hw' : toep l wA t q = coeff (t.val - q.val) wA := by
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_left h1
      by_cases h2 : t.val ≤ i + e
      · rw [ite_eq_left ⟨h1, h2⟩, block t (by omega) t.isLt, hw']
      · rw [prodr ⟨i, i'⟩ t (by change i + e < t.val; omega), zero_mul,
          ite_eq_right fun c => h2 c.2]
    simp only [term2]
    rw [Fin.sum_univ_eq_sum_range (fun c => if a + q.val ≤ c ∧ c ≤ a + i + e then
        ent h.xM (a + i) (N - c) * coeff (c - (a + q.val)) wA else 0),
      Fin.sum_univ_eq_sum_range (fun t => if q.val ≤ t ∧ t ≤ i + e then
        ent h.xM (a + i) (N - (a + t)) * coeff (t - q.val) wA else 0),
      ← Finset.sum_filter, ← Finset.sum_filter]
    have s1 : (Finset.range (N + 1)).filter (fun c => a + q.val ≤ c ∧ c ≤ a + i + e)
        = (Finset.Icc q.val (i + e)).image (a + ·) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨c - a, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩; omega
    have s2 : (Finset.range (l + 1)).filter (fun t => q.val ≤ t ∧ t ≤ i + e)
        = Finset.Icc q.val (i + e) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [s1, s2, Finset.sum_image fun x _ y _ e => by omega]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.add_sub_add_left]
  have ej : e + j < l + 1 := by omega
  have QDr : MReach e QD := by
    rw [← dQD]
    exact XDr.toep_right wD
  have key : (toep l ν * QD * toep l ν⁻¹ * toep l ν) ⟨i, i'⟩ ⟨e + j, ej⟩
      = (toep l ν * QD) ⟨i, i'⟩ ⟨e + j, ej⟩ := by
    rw [Matrix.mul_assoc, toep_mul, PowerSeries.inv_mul_cancel _ c1, toep_one, Matrix.mul_one]
  have lhs : (toep l ν * QD * toep l ν⁻¹ * toep l ν) ⟨i, i'⟩ ⟨e + j, ej⟩
      = ∑ s ∈ Finset.range (w + 1), coeff s ν * ent h.dQ (a + j + w) (a + e + j + s) := by
    rw [mul_apply]
    have low : MReach e (toep l ν * QD * toep l ν⁻¹) := (QDr.toep_left ν).toep_right ν⁻¹
    have term : ∀ t : Fin (l + 1),
        (toep l ν * QD * toep l ν⁻¹) ⟨i, i'⟩ t * toep l ν t ⟨e + j, ej⟩
          = if e + j ≤ t.val ∧ t.val ≤ i + e then
              coeff (t.val - (e + j)) ν * ent h.dQ (a + i) (a + t.val) else 0 := by
      intro t
      by_cases h1 : e + j ≤ t.val
      swap
      · have : toep l ν t ⟨e + j, ej⟩ = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          exact ite_eq_right h1
        rw [this, mul_zero, ite_eq_right fun c => h1 c.1]
      have hν' : toep l ν t ⟨e + j, ej⟩ = coeff (t.val - (e + j)) ν := by
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_left h1
      by_cases h2 : t.val ≤ i + e
      · rw [ite_eq_left ⟨h1, h2⟩, hν', ← raw t (by omega) h2, mul_comm]
      · rw [low ⟨i, i'⟩ t (by change i + e < t.val; omega), zero_mul,
          ite_eq_right fun c => h2 c.2]
    simp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun t => if e + j ≤ t ∧ t ≤ i + e then
        coeff (t - (e + j)) ν * ent h.dQ (a + i) (a + t) else 0), ← Finset.sum_filter]
    have s1 : (Finset.range (l + 1)).filter (fun t => e + j ≤ t ∧ t ≤ i + e)
        = (Finset.range (w + 1)).image (e + j + ·) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨t - (e + j), by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩; omega
    rw [s1, Finset.sum_image fun x _ y _ e => by omega]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_cancel_left, show a + i = a + j + w by omega,
      show a + (e + j + s) = a + e + j + s by omega]
  have rhs : (toep l ν * QD) ⟨i, i'⟩ ⟨e + j, ej⟩
      = ∑ s ∈ Finset.range (w + 1), coeff s ν * ent h.dQ (j + w - s) (e + j) := by
    rw [mul_apply]
    have term : ∀ p : Fin (l + 1), toep l ν ⟨i, i'⟩ p * QD p ⟨e + j, ej⟩
        = if j ≤ p.val ∧ p.val ≤ i then coeff (i - p.val) ν * ent h.dQ p.val (e + j)
          else 0 := by
      intro p
      by_cases h2 : p.val ≤ i
      swap
      · have : toep l ν ⟨i, i'⟩ p = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          exact ite_eq_right h2
        rw [this, zero_mul, ite_eq_right fun c => h2 c.2]
      have hν' : toep l ν ⟨i, i'⟩ p = coeff (i - p.val) ν := by
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_left h2
      by_cases h1 : j ≤ p.val
      swap
      · rw [QDr p ⟨e + j, ej⟩ (by change p.val + e < e + j; omega), mul_zero,
          ite_eq_right fun c => h1 c.1]
      rw [ite_eq_left ⟨h1, h2⟩, hν']
      congr 1
      set s : ℕ+ := ⟨e + j, by omega⟩ with hs
      have e1 : QD p ⟨e + j, ej⟩ = ent M.coequal.dQ p.val (s : ℕ) := by
        rw [hQD]; exact (ent_of_lt _ p.isLt ej).symm
      change _ = ent h.dQ p.val (s : ℕ)
      rw [e1, M.coequal.ent_dQ (by omega) s (by change e + j ≤ l; omega),
        h.ent_dQ (by omega) s (by change e + j ≤ N; omega)]
      exact M.reach_raw r (by omega) (by omega) s
    simp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun p => if j ≤ p ∧ p ≤ i then
        coeff (i - p) ν * ent h.dQ p (e + j) else 0), ← Finset.sum_filter]
    have s1 : (Finset.range (l + 1)).filter (fun p => j ≤ p ∧ p ≤ i)
        = (Finset.range (w + 1)).image (fun s => j + w - s) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨j + w - p, by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩; omega
    rw [s1, Finset.sum_image fun x hx y hy e => by
      have := Finset.mem_range.mp hx
      have := Finset.mem_range.mp hy
      omega]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.mp hs
    rw [show i - (j + w - s) = s by omega]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← lhs, ← rhs, key, sub_self]

end Matched

end SkewExistenceAyb
