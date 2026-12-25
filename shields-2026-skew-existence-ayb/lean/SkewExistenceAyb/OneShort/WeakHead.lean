/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NaturalWeight
import SkewExistenceAyb.Forces.HeadData
import SkewExistenceAyb.Boxes.CutRanks

/-!
# The natural head

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads`: with `H = N - m < p` and the
normalized carrier equal to its leading layer through total `N`, an active position `a` with a
covering item `[a, a + H]` carries a weak head of width `H` on both words, with exactly one gain.

* `cut_transfer`: neither word crosses an edge of the other's head.
* `visible_entry`: the visible entries of `[X]` on `[a, a + H]` are
  `a_a [z^i] θ^a [z^{H-j}] θ^{m-a}`, hence of rank one.
* `natural_gain`: the two heads differ by exactly one gain.

**Differs from the paper's route.**  The gain bound is read from the closed rank-one form of the
visible entries, without passing through the flags of the normalized difference.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Forces
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff X)

variable {F B : Diagram} {N m P a H : ℕ} {h : Coequal F B N} {φ θ : PowerSeries HField}

/-- The normalized entries through total `N` are the leading layer, supported on multiples of
`p`.  This is the conclusion of `carrier_leading_only`. -/
structure LeadingLayer (h : Coequal F B N) (φ : PowerSeries HField) (m P : ℕ) : Prop where
  lead : ∀ i j, i + j ≤ N → substXY φ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0
  period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → P ∣ i

/-- A multiple of `p` within less than `p` of a multiple of `p` is that multiple. -/
private theorem eq_of_near {p a P : ℕ} (hp : P ∣ p) (ha : P ∣ a) (h₁ : p < a + P)
    (h₂ : a < p + P) : p = a := by
  rcases le_total a p with c | c
  · have : p - a = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hp ha) (by omega)
    omega
  · have : a - p = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub ha hp) (by omega)
    omega

/-- A nonzero normalized entry through total `N` is a leading one on a multiple of `p`. -/
private theorem LeadingLayer.support (L : LeadingLayer h φ m P) {p q : ℕ} (tot : p + q ≤ N)
    (ne : substXY φ (ent h.xM) p q ≠ 0) :
    p + q = m ∧ P ∣ p ∧ substXY φ (ent h.xM) p q = ent h.xM p q := by
  have e := L.lead p q tot
  split_ifs at e with c
  · refine ⟨c, L.period p (by omega) ?_, e⟩
    rw [show m - p = q by omega, ← e]
    exact ne
  · exact absurd e ne

/-- **No crossing**: at `c = a - 1` or `c = a + H`, both words are cut if either is. -/
theorem cut_transfer (L : LeadingLayer h φ m P) (hφ : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) (mN : N = m + H) (HP : H < P) (Pa : P ∣ a) (Pa' : P ≤ a) {c : ℕ}
    (hc : c = a - 1 ∨ c = a + H) (cN : c < N) (cut : IsCut F c ∨ IsCut B c) :
    IsCut F c ∧ IsCut B c := by
  have P0 : 0 < P := by omega
  obtain ⟨V, V1, inv⟩ := exists_subst_inverse hφ h1
  have ψ0 : PowerSeries.constantCoeff (X * V) = 0 := by simp
  -- the crossing entries of `X` vanish
  have cross : ∀ x j, x ≤ c → c < j → j ≤ N → ent h.xM x (N - j) = 0 := by
    intro x j xc cj jN
    rw [← substXY_inverse hφ ψ0 inv (ent h.xM) x (N - j), substXY]
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
    have := mem_range.1 hp
    have := mem_range.1 hq
    by_cases z : substXY φ (ent h.xM) p q = 0
    · rw [z, mul_zero]
    obtain ⟨tot, Pp, -⟩ := L.support (by omega) z
    exfalso
    rcases hc with e | e
    · have dvd : P ∣ a - p := Nat.dvd_sub Pa Pp
      have := Nat.le_of_dvd (by omega) dvd
      omega
    · have dvd : P ∣ p - a := Nat.dvd_sub Pp Pa
      have := Nat.le_of_dvd (by omega) dvd
      omega
  have kap : ∀ x j, x ≤ c → c < j → j ≤ N →
      Boxes.kap h.right h.span_right x j = Boxes.kap h.left h.span_left x j := by
    intro x j xc cj jN
    have e := cross x j xc cj jN
    have i1 : x < N + 1 := by omega
    have i2 : N - j < N + 1 := by omega
    rw [ent_of_lt _ i1 i2, Coequal.xM, Matrix.sub_apply, sub_eq_zero] at e
    unfold Boxes.kap
    rw [ent_of_lt _ i1 i2, ent_of_lt _ i1 i2, e]
  have of : ∀ {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
      (sA : span A = N) (sA' : span A' = N), IsCut A c →
      (∀ x j, x ≤ c → c < j → j ≤ N → Boxes.kap hA' sA' x j = Boxes.kap hA sA x j) →
      IsCut A' c := by
    intro A A' hA hA' sA sA' hcut e
    refine ⟨sA' ▸ cN, Boxes.cut_of_zero hA' sA' cN fun x j xc cj jN => ?_⟩
    rw [e x j xc cj jN]
    exact cM_eq_zero_of_cut hA sA hcut xc cj jN
  rcases cut with c' | c'
  · exact ⟨c', of h.left h.right h.span_left h.span_right c' kap⟩
  · exact ⟨of h.right h.left h.span_right h.span_left c'
      (fun x j xc cj jN => (kap x j xc cj jN).symm), c'⟩

/-- **The visible entries on the head** are of rank one:
`[X]_{a+i, a+j} = a_a [z^i] θ^a [z^{H-j}] θ^{m-a}` for `i ≤ j ≤ H`. -/
theorem visible_entry (L : LeadingLayer h φ m P) (hφ : PowerSeries.constantCoeff φ = 0)
    (inv : φ.subst (X * θ) = X) (mN : N = m + H)
    (HP : H < P) (Pa : P ∣ a) (am : a ≤ m) {i j : ℕ} (ij : i ≤ j) (jH : j ≤ H) :
    ent h.xM (a + i) (N - (a + j))
      = ent h.xM a (m - a) * coeff i (θ ^ a) * coeff (H - j) (θ ^ (m - a)) := by
  have P0 : 0 < P := by omega
  have ψ0 : PowerSeries.constantCoeff (X * θ) = 0 := by simp
  have shift : ∀ k d : ℕ, powC (X * θ) (k + d) k = coeff d (θ ^ k) := fun k d => by
    rw [powC, mul_pow, add_comm k d, PowerSeries.coeff_X_pow_mul]
  have only : ∀ p ≤ a + i, ∀ q ≤ N - (a + j), substXY φ (ent h.xM) p q ≠ 0 →
      p = a ∧ q = m - a := by
    intro p hp q hq ne
    obtain ⟨tot, Pp, -⟩ := L.support (by omega) ne
    have : p = a := eq_of_near Pp Pa (by omega) (by omega)
    omega
  have lead : substXY φ (ent h.xM) a (m - a) = ent h.xM a (m - a) := by
    rw [L.lead a (m - a) (by omega), ite_eq_left (by omega)]
  rw [← substXY_inverse hφ ψ0 inv (ent h.xM) (a + i) (N - (a + j)), substXY,
    sum_eq_single a, sum_eq_single (m - a), lead]
  · rw [shift, show N - (a + j) = (m - a) + (H - j) by omega, shift]
    ring
  · intro q hq ne
    have := mem_range.1 hq
    by_cases z : substXY φ (ent h.xM) a q = 0
    · rw [z, mul_zero]
    · exact absurd (only a (by omega) q (by omega) z).2 ne
  · exact fun d => absurd (mem_range.2 (by omega)) d
  · intro p hp ne
    have := mem_range.1 hp
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.1 hq
    by_cases z : substXY φ (ent h.xM) p q = 0
    · rw [z, mul_zero]
    · exact absurd (only p (by omega) q (by omega) z).1 ne
  · exact fun d => absurd (mem_range.2 (by omega)) d

/-- `[C_A]` on the square `[a, a + H]` between two cuts, through the weak inverse of the head. -/
private theorem window {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (cut₀ : IsCut A (a - 1)) (cut₁ : IsCut A (a + H)) (aH : a + H < N) (i j : Fin (H + 1)) :
    ent (cM hA hN) (a + i.val) (N - (a + j.val))
      = -(toep H (uS hA)⁻¹ * (gapMask hA a0 cut₀ cut₁).inverse
          * toep H (uS (isConnectedSkew_rotate hA))⁻¹) i j := by
  have iH := i.isLt
  have jH := j.isLt
  set u := (uS hA)⁻¹ with hu
  set v := (uS (isConnectedSkew_rotate hA))⁻¹ with hv
  have e1 : a + i.val < N + 1 := by omega
  have e2 : N - (a + j.val) < N + 1 := by omega
  have rv : (⟨N - (a + j.val), e2⟩ : Fin (N + 1)).rev = ⟨a + j.val, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [ent_of_lt _ e1 e2, cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq, rv, neg_inj]
  -- the window embedding
  set e : Fin (H + 1) → Fin (N + 1) := fun k => ⟨a + k.val, by have := k.isLt; omega⟩ with he
  have einj : Function.Injective e := fun x y c => by
    have := congrArg Fin.val c
    exact Fin.ext (by simpa [he] using this)
  have inside : ∀ x : Fin (N + 1), a ≤ x.val → x.val ≤ a + H → x ∈ univ.image e :=
    fun x lo hi => mem_image.2 ⟨⟨x.val - a, by omega⟩, mem_univ _,
      Fin.ext (by simp only [he]; omega)⟩
  have cross : ∀ p q : Fin (N + 1), p.val ≤ a + i.val → a + j.val ≤ q.val →
      lM hA hN p q ≠ 0 → p ∈ univ.image e ∧ q ∈ univ.image e := by
    intro p q hp hq ne
    have pa : a ≤ p.val := by
      by_contra c
      exact ne (lM_eq_zero_of_cut hA hN cut₀ (by omega) (by omega))
    have qa : q.val ≤ a + H := by
      by_contra c
      exact ne (lM_eq_zero_of_cut hA hN cut₁ (by omega) (by omega))
    exact ⟨inside p pa (by omega), inside q (by omega) qa⟩
  have entry : ∀ x y : Fin (H + 1), (gapMask hA a0 cut₀ cut₁).inverse x y
      = lM hA hN (e x) (e y) := fun x y => gapMask_inverse hA hN a0 cut₀ cut₁ aH x y
  have left : ∀ x y : Fin (H + 1), toep H u x y = toep N u (e x) (e y) := by
    intro x y
    simp only [toep, of_apply, he]
    have c : (⟨a + y.val, by have := y.isLt; omega⟩ : Fin (N + 1))
        ≤ ⟨a + x.val, by have := x.isLt; omega⟩ ↔ y ≤ x := by
      rw [Fin.mk_le_mk, Fin.le_def]; omega
    simp only [c, show a + x.val - (a + y.val) = x.val - y.val by omega]
  have right : ∀ x y : Fin (H + 1), toep H v x y = toep N v (e x) (e y) := by
    intro x y
    simp only [toep, of_apply, he]
    have c : (⟨a + y.val, by have := y.isLt; omega⟩ : Fin (N + 1))
        ≤ ⟨a + x.val, by have := x.isLt; omega⟩ ↔ y ≤ x := by
      rw [Fin.mk_le_mk, Fin.le_def]; omega
    simp only [c, show a + x.val - (a + y.val) = x.val - y.val by omega]
  have ei : e i = ⟨a + i.val, e1⟩ := rfl
  have ej : e j = ⟨a + j.val, by omega⟩ := rfl
  rw [← ei, ← ej]
  simp only [mul_apply, sum_mul]
  rw [← sum_subset (subset_univ (univ.image e)), sum_image einj.injOn]
  · refine sum_congr rfl fun q _ => ?_
    rw [← sum_subset (subset_univ (univ.image e)), sum_image einj.injOn]
    · exact sum_congr rfl fun p _ => by rw [left, right, entry]
    · intro p _ hp
      by_cases c1 : toep N u (e i) p = 0
      · rw [c1, zero_mul, zero_mul]
      by_cases c2 : toep N v (e q) (e j) = 0
      · rw [c2, mul_zero]
      have pi : p.val ≤ a + i.val := by
        by_contra c
        exact c1 (by rw [toep, of_apply, ite_eq_right (by rw [ei, Fin.le_def]; simpa using c)])
      have qj : a + j.val ≤ (e q).val := by
        by_contra c
        exact c2 (by rw [toep, of_apply, ite_eq_right (by rw [ej, Fin.le_def]; simpa using c)])
      by_cases c3 : lM hA hN p (e q) = 0
      · rw [c3, mul_zero, zero_mul]
      exact absurd (cross p (e q) pi qj c3).1 hp
  · intro q _ hq
    by_cases c2 : toep N v q (e j) = 0
    · rw [← sum_mul, c2, mul_zero]
    have qj : a + j.val ≤ q.val := by
      by_contra c
      exact c2 (by rw [toep, of_apply, ite_eq_right (by rw [ej, Fin.le_def]; simpa using c)])
    refine sum_eq_zero fun p _ => ?_
    by_cases c1 : toep N u (e i) p = 0
    · rw [c1, zero_mul, zero_mul]
    have pi : p.val ≤ a + i.val := by
      by_contra c
      exact c1 (by rw [toep, of_apply, ite_eq_right (by rw [ei, Fin.le_def]; simpa using c)])
    by_cases c3 : lM hA hN p q = 0
    · rw [c3, mul_zero, zero_mul]
    exact absurd (cross p q pi qj c3).2 hq

private theorem toep_low (f : PowerSeries HField) (i j : Fin (H + 1)) (c : i < j) :
    toep H f i j = 0 := by
  rw [toep, of_apply, ite_eq_right (not_le.2 c)]

private theorem toep_unit {A : Diagram} (hA : IsConnectedSkew A) (i : Fin (H + 1)) :
    toep H (uS hA)⁻¹ i i = 1 := by
  rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero, inv_one]

/-- **The natural head**: both heads differ by exactly one gain (hence one loss). -/
theorem natural_gain (L : LeadingLayer h φ m P) (hφ : PowerSeries.constantCoeff φ = 0)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X) (mN : N = m + H)
    (HP : H < P) (Pa : P ∣ a) (a0 : 0 < a) (am : a < m)
    (active : ent h.xM a (m - a) ≠ 0)
    (cF₀ : IsCut F (a - 1)) (cF₁ : IsCut F (a + H))
    (cB₀ : IsCut B (a - 1)) (cB₁ : IsCut B (a + H)) :
    ∑ i ∈ range (H + 1), gain F B (a + i) = 1 := by
  have aH : a + H < N := by omega
  set WF := gapMask h.left a0 cF₀ cF₁ with hWF
  set WB := gapMask h.right a0 cB₀ cB₁ with hWB
  have PF := WF.isPaddedInverse
  have PB := WB.isPaddedInverse
  set u : Fin (H + 1) → HField :=
    fun i => -(ent h.xM a (m - a) * coeff i.val (θ ^ a)) with hu
  set v : Fin (H + 1) → HField := fun j => coeff (H - j.val) (θ ^ (m - a)) with hv
  set DF := toep H (uS h.left)⁻¹ with hDF
  set DB := toep H (uS h.right)⁻¹ with hDB
  set EF := toep H (uS (isConnectedSkew_rotate h.left))⁻¹ with hEF
  set EB := toep H (uS (isConnectedSkew_rotate h.right))⁻¹ with hEB
  have diff : ∀ i j : Fin (H + 1), ent h.xM (a + i.val) (N - (a + j.val))
      = (DF * WF.inverse * EF) i j - (DB * WB.inverse * EB) i j := by
    intro i j
    have iH := i.isLt
    have jH := j.isLt
    have e1 : a + i.val < N + 1 := by omega
    have e2 : N - (a + j.val) < N + 1 := by omega
    have r := window h.right h.span_right a0 cB₀ cB₁ aH i j
    have l := window h.left h.span_left a0 cF₀ cF₁ aH i j
    rw [ent_of_lt _ e1 e2] at r l ⊢
    rw [Coequal.xM, Matrix.sub_apply, r, l]
    simp only [hDF, hDB, hEF, hEB, hWF, hWB]
    ring
  have vis : VisiblyEq (vecMulVec u v) (DB * WB.inverse * EB - DF * WF.inverse * EF) := by
    intro i j ij
    have jH := j.isLt
    have e := visible_entry L hφ inv mN HP Pa am.le (i := i.val) (j := j.val)
      (Fin.le_def.1 ij) (by omega)
    rw [diff] at e
    rw [Matrix.sub_apply, vecMulVec_apply]
    simp only [hu, hv]
    linear_combination e
  have rank : (vecMulVec u v).rank ≤ 1 := rank_vecMulVec_le u v
  have diag : ∀ (A : Diagram) (hA : IsConnectedSkew A) (i : Fin (H + 1)),
      toep H (uS hA)⁻¹ i i ≠ 0 := fun A hA i => by
    rw [toep_unit]; exact one_ne_zero
  have gains := (gains_le_rank (heatSquare_lower (n := H)) (heatSquare_lower (n := H)) PF PB
    (toep_low _) (diag _ h.left) (toep_low _) (diag _ h.right) (toep_low _)
    (diag _ (isConnectedSkew_rotate h.left)) (toep_low _)
    (diag _ (isConnectedSkew_rotate h.right)) vis).trans rank
  have losses : (WF.S \ WB.S).card + (WB.P \ WF.P).card ≤ 1 :=
    (losses_le_rank (heatSquare_lower (n := H)) (heatSquare_lower (n := H)) PF PB
      (toep_low _) (diag _ h.left) (toep_low _) (diag _ h.right) (toep_low _)
      (diag _ (isConnectedSkew_rotate h.left)) (toep_low _)
      (diag _ (isConnectedSkew_rotate h.right)) vis).trans rank
  have positive : 0 < (WB.S \ WF.S).card + (WF.P \ WB.P).card := by
    by_contra c
    have s1 : WB.S ⊆ WF.S := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega))
    have p1 : WF.P ⊆ WB.P := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega))
    have cs := card_le_card s1
    have cp := card_le_card p1
    have eF := WF.card_eq
    have eB := WB.card_eq
    have s2 : WB.S = WF.S := eq_of_subset_of_card_le s1 (by omega)
    have p2 : WF.P = WB.P := eq_of_subset_of_card_le p1 (by omega)
    have same : WF.inverse = WB.inverse := by
      refine paddedInverse_unique PF ?_
      rw [← s2, p2]
      exact PB
    have corner : ∀ (A : Diagram) (hA : IsConnectedSkew A)
        (M : Matrix (Fin (H + 1)) (Fin (H + 1)) HField),
        (toep H (uS hA)⁻¹ * M * toep H (uS (isConnectedSkew_rotate hA))⁻¹) 0 (Fin.last H)
          = M 0 (Fin.last H) := by
      intro A hA M
      rw [mul_apply, sum_eq_single (Fin.last H), mul_apply, sum_eq_single 0, toep_unit, toep_unit,
        one_mul, mul_one]
      · intro p _ ne
        rw [toep_low _ 0 p (Fin.pos_iff_ne_zero.2 ne), zero_mul]
      · exact fun c => absurd (mem_univ _) c
      · intro q _ ne
        rw [toep_low _ q (Fin.last H) (lt_of_le_of_ne (Fin.le_last q) ne), mul_zero]
      · exact fun c => absurd (mem_univ _) c
    have e := diff 0 (Fin.last H)
    rw [corner _ h.left, corner _ h.right, same, sub_self] at e
    have e' := visible_entry L hφ inv mN HP Pa am.le (i := 0) (j := H) (Nat.zero_le _) le_rfl
    simp only [Fin.val_zero, Fin.val_last] at e
    rw [e, Nat.sub_self] at e'
    have one : ∀ k : ℕ, coeff 0 (θ ^ k) = 1 := fun k => by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hθ, one_pow]
    rw [one, one, mul_one, mul_one] at e'
    exact active e'.symm
  -- balance: as many gains as losses
  have bal : (WB.S \ WF.S).card + (WF.P \ WB.P).card = 1 := by omega
  -- the count of gains
  have count : ∑ i ∈ range (H + 1), gain F B (a + i)
      = (WB.S \ WF.S).card + (WF.P \ WB.P).card := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => gain F B (a + i))]
    unfold gain
    rw [sum_add_distrib, ← card_filter, ← card_filter]
    congr 1 <;> congr 1 <;> ext k <;> simp [hWF, hWB, gapMask, gapS, gapP]
  rw [count, bal]

/-- **The natural head from the covering** of `lem:width`: an item `[a, a + H]` on either word
gives both words the cuts before `a` and after `a + H`, and one gain between the two heads. -/
theorem natural_head (L : LeadingLayer h φ m P) (hφ : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) (mN : N = m + H) (HP : H < P) (Pa : P ∣ a) (a0 : 0 < a) (am : a < m)
    (active : ent h.xM a (m - a) ≠ 0) (cover : h.Covers a H a (a + H)) :
    IsCut F (a - 1) ∧ IsCut F (a + H) ∧ IsCut B (a - 1) ∧ IsCut B (a + H) ∧
      ∑ i ∈ range (H + 1), gain F B (a + i) = 1 := by
  have aH : a + H < N := by omega
  have Pa' : P ≤ a := Nat.le_of_dvd a0 Pa
  have cuts : (IsCut F (a - 1) ∨ IsCut B (a - 1)) ∧ (IsCut F (a + H) ∨ IsCut B (a + H)) := by
    have sF := h.span_left
    have sB := h.span_right
    rcases cover.1 with item | item
    · exact ⟨Or.inl ⟨by omega, item.cut⟩, Or.inl ⟨by omega, item.ret⟩⟩
    · exact ⟨Or.inr ⟨by omega, item.cut⟩, Or.inr ⟨by omega, item.ret⟩⟩
  have lo := cut_transfer L hφ h1 mN HP Pa Pa' (Or.inl rfl) (by omega) cuts.1
  have hi := cut_transfer L hφ h1 mN HP Pa Pa' (Or.inr rfl) aH cuts.2
  obtain ⟨θ, hθ, inv⟩ := exists_subst_inverse hφ h1
  exact ⟨lo.1, hi.1, lo.2, hi.2,
    natural_gain L hφ hθ inv mN HP Pa a0 am active lo.1 hi.1 lo.2 hi.2⟩

/-- The leading layer of the carrier from the data of the case, at `H = N - m < l`. -/
theorem leadingLayer_of {Q t D q₀ p l : ℕ} {W : ℤ → HField} (data : Entry h m N Q t D q₀)
    (L : LeadingData h m N p l W) (G : Gridded h m N l D q₀ l φ) (narrow : N - m < l) :
    LeadingLayer h φ m p := by
  refine ⟨fun i j tot => carrier_leading_only data L G narrow tot, fun i im ne => ?_⟩
  have s : (i : ℤ) ∈ Function.support (intList (diagList (ent h.xM) m)) := by
    rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast,
      diagList, ite_eq_left im]
    exact ne
  have := AddSubgroup.subset_closure s
  rw [L.gen, SetLike.mem_coe, Int.mem_zmultiples_iff] at this
  exact_mod_cast this

/-- **The natural head at an active position** (`subsec:natural-heads`): at `H = N - m < l` an
active `a` with covering item `[a, a + H]` has the cuts on both words and one gain. -/
theorem natural_head_of_data {Q t D q₀ p l : ℕ} {W : ℤ → HField} (data : Entry h m N Q t D q₀)
    (L : LeadingData h m N p l W) (G : Gridded h m N l D q₀ l φ) (narrow : N - m < l)
    (am : a ≤ m) (active : ent h.xM a (m - a) ≠ 0) (cover : h.Covers a (N - m) a (a + (N - m))) :
    IsCut F (a - 1) ∧ IsCut F (a + (N - m)) ∧ IsCut B (a - 1) ∧ IsCut B (a + (N - m)) ∧
      ∑ i ∈ range (N - m + 1), gain F B (a + i) = 1 := by
  have mN : m ≤ N := data.mN
  have layer := leadingLayer_of data L G narrow
  have zero : ent h.xM 0 m = 0 := by
    rw [ent_of_lt _ (Nat.succ_pos N) (by omega)]
    exact h.xM_zero_row _
  have a0 : 0 < a := Nat.pos_of_ne_zero fun c => active (by rw [c, Nat.sub_zero]; exact zero)
  have am' : a < m := lt_of_le_of_ne am fun c => active (by
    rw [c, Nat.sub_self, h.ent_skew, zero, neg_zero])
  have lp : l ≤ p := Nat.le_of_dvd L.p_pos L.l_dvd
  exact natural_head layer G.zero G.one (by omega) (by omega) (layer.period a am active) a0 am'
    active cover

end SkewExistenceAyb.OneShort
