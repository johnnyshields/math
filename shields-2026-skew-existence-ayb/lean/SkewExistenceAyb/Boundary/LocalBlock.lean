/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Items
import SkewExistenceAyb.Boundary.Polarization

/-!
# The two borders of a positive item

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:local-borders`: `eq:local-block`, and
the vanishing of a strict upper entry across a proper cut.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N l a : ℕ}

/-- `D` is the intrinsic word of the positive item `[a, a + l]` of `A`. -/
structure ItemOf (A : Diagram) (a l : ℕ) (D : Diagram) : Prop where
  connected : IsConnectedSkew D
  span_eq : span D = l
  one_le : 1 ≤ a
  cut_left : IsCut A (a - 1)
  cut_right : IsCut A (a + l)
  wordX_eq : ∀ k ≤ l, wordX D k = wordX A (a + k)
  wordY_eq : ∀ k ≤ l, wordY D k = wordY A (a + k)

/-- A positive item ending at a proper position has an intrinsic word. -/
theorem exists_itemOf {A : Diagram} (hA : IsConnectedSkew A) {b : ℕ}
    (h : IsPositiveItem (wordX A) (wordY A) a b) (hb : b < span A) :
    ∃ D, ItemOf A a (b - a) D := by
  have hcw := closedWord_wordX_wordY hA
  have h1 := h.one_le
  have h2 := h.lt
  obtain ⟨D, hD, hspan, hw, -⟩ := exists_connectedSkew_of_closedWord (h.closedWord hcw hb)
  refine ⟨D, hD, hspan, h1, ⟨by omega, h.cut⟩, ?_, fun k hk => (hw k hk).1, fun k hk => (hw k hk).2⟩
  rw [show a + (b - a) = b by omega]
  exact ⟨hb, h.ret⟩

namespace ItemOf

variable {A D : Diagram}

theorem lt_span (h : ItemOf A a l D) : a + l < span A := h.cut_right.1

theorem mem_boundaryX (h : ItemOf A a l D) {k : ℕ} (hk : k ≤ l) :
    k ∈ boundaryX D ↔ a + k ∈ boundaryX A := by
  have := h.lt_span
  simp only [boundaryX, Finset.mem_filter, Finset.mem_range, h.span_eq, h.wordX_eq k hk]
  constructor <;> rintro ⟨-, h'⟩ <;> exact ⟨by omega, h'⟩

theorem mem_boundaryY (h : ItemOf A a l D) {k : ℕ} (hk : k ≤ l) :
    k ∈ boundaryY D ↔ a + k ∈ boundaryY A := by
  have := h.lt_span
  simp only [boundaryY, Finset.mem_filter, Finset.mem_range, h.span_eq, h.wordY_eq k hk]
  constructor <;> rintro ⟨-, h'⟩ <;> exact ⟨by omega, h'⟩

/-- The seat `a + k` of the ambient word. -/
def seat (h : ItemOf A a l D) (hN : span A = N) (k : Fin (l + 1)) : Fin (N + 1) :=
  ⟨a + k.val, by have := h.lt_span; have := k.isLt; omega⟩

theorem seat_injective (h : ItemOf A a l D) (hN : span A = N) :
    Function.Injective (h.seat hN) := fun x y e => by
  have := congrArg Fin.val e
  simp only [seat] at this
  exact Fin.ext (by omega)

private theorem exists_seat (h : ItemOf A a l D) (hN : span A = N) {z : Fin (N + 1)}
    (h1 : a ≤ z.val) (h2 : z.val ≤ a + l) : ∃ k, h.seat hN k = z :=
  ⟨⟨z.val - a, by omega⟩, Fin.ext (by simp only [seat]; omega)⟩

/-- **The block of `L_A` on a positive item is the whole inverse of its intrinsic word**
(`eq:border` substituted). -/
theorem lM_block (h : ItemOf A a l D) (hA : IsConnectedSkew A) (hN : span A = N) :
    (lM hA hN).submatrix (h.seat hN) (h.seat hN) = borderM h.connected h.span_eq := by
  have hLA := isProperInv_lM hA hN
  set M := (lM hA hN).submatrix (h.seat hN) (h.seat hN) with hM
  set G := borderM h.connected h.span_eq with hG
  have ha := h.one_le
  have hal := h.lt_span
  have hkl : ∀ k : Fin (l + 1), k.val ≤ l := fun k => by have := k.isLt; omega
  have hMsupp : ∀ y x, M y x ≠ 0 → y.val ∈ boundaryY D ∧ x.val ∈ boundaryX D := by
    intro y x hne
    have := hLA.support _ _ hne
    exact ⟨(h.mem_boundaryY (hkl y)).mpr this.1.1, (h.mem_boundaryX (hkl x)).mpr this.2.1⟩
  have hGsupp : ∀ y x, G y x ≠ 0 → y.val ∈ boundaryY D ∧ x.val ∈ boundaryX D := by
    intro y x hne
    constructor
    · by_contra hc
      refine hne ?_
      rw [hG, borderM, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, vec_uS_apply,
        (isInput_uA h.connected).support _ hc,
        (isProperInv_lM h.connected h.span_eq).row_eq_zero (fun c => hc c.1), zero_mul,
        smul_zero, add_zero]
    · by_contra hc
      refine hne ?_
      rw [hG, borderM, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
        wRev_eq_zero h.connected h.span_eq hc,
        (isProperInv_lM h.connected h.span_eq).col_eq_zero (fun c => hc c.1), mul_zero,
        smul_zero, add_zero]
  have hMT : ∀ y y' : Fin (l + 1), y.val ∈ boundaryY D → y'.val ∈ boundaryY D →
      (M * toep l hS) y y' = (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) HField) y y' := by
    intro y y' hy hy'
    have pos : ∀ k : Fin (l + 1), (h.seat hN k).val ≠ 0 := fun k => by
      simp only [seat]; omega
    have key := hLA.left (h.seat hN y) (h.seat hN y') ((h.mem_boundaryY (hkl y)).mp hy) (pos y)
      ((h.mem_boundaryY (hkl y')).mp hy') (pos y')
    have e : (M * toep l hS) y y' = (lM hA hN * toep N hS) (h.seat hN y) (h.seat hN y') := by
      rw [mul_apply, mul_apply]
      have hsum : ∑ z, lM hA hN (h.seat hN y) z * toep N hS z (h.seat hN y')
          = ∑ k, lM hA hN (h.seat hN y) (h.seat hN k)
              * toep N hS (h.seat hN k) (h.seat hN y') := by
        rw [← Finset.sum_image (f := fun z => lM hA hN (h.seat hN y) z
          * toep N hS z (h.seat hN y')) fun x _ z _ e => h.seat_injective hN e]
        refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
        have hz' : z.val < a ∨ a + l < z.val := by
          by_contra hc
          obtain ⟨k, hk⟩ := h.exists_seat hN (z := z) (by omega) (by omega)
          exact hz (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
        rcases hz' with hz' | hz'
        · have : toep N hS z (h.seat hN y') = 0 := by
            rw [toep_hS_apply, hh_of_neg (by simp only [seat]; omega), map_zero]
          rw [this, mul_zero]
        · rw [lM_eq_zero_of_cut hA hN h.cut_right (by
            simp only [seat]; have := hkl y; omega) hz', zero_mul]
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hM, submatrix_apply, toep_hS_apply, toep_hS_apply]
      congr 3
      simp only [seat]; push_cast; ring
    rw [e, key]
    simp only [one_apply, (h.seat_injective hN).eq_iff]
  ext y x
  by_cases hyx : y.val ∈ boundaryY D ∧ x.val ∈ boundaryX D
  swap
  · have h1 : M y x = 0 := not_not.mp fun c => hyx (hMsupp y x c)
    have h2 : G y x = 0 := not_not.mp fun c => hyx (hGsupp y x c)
    rw [h1, h2]
  have e1 : (M * toep l hS * G) y x = G y x := by
    rw [mul_apply, Finset.sum_eq_single y]
    · rw [hMT y y hyx.1 hyx.1, one_apply_eq, one_mul]
    · intro z _ hz
      by_cases hzY : z.val ∈ boundaryY D
      · rw [hMT y z hyx.1 hzY, one_apply_ne hz.symm, zero_mul]
      · rw [show G z x = 0 from not_not.mp fun c => hzY (hGsupp z x c).1, mul_zero]
    · simp
  have e2 : (M * toep l hS * G) y x = M y x := by
    rw [Matrix.mul_assoc, mul_apply, Finset.sum_eq_single x]
    · rw [hG, toep_mul_borderM h.connected h.span_eq hyx.2 hyx.2, one_apply_eq, mul_one]
    · intro z _ hz
      by_cases hzX : z.val ∈ boundaryX D
      · rw [hG, toep_mul_borderM h.connected h.span_eq hzX hyx.2, one_apply_ne hz, mul_zero]
      · rw [show M y z = 0 from not_not.mp fun c => hzX (hMsupp y z c).2, zero_mul]
    · simp
  rw [← e2, e1]

end ItemOf

/-- **A strict upper entry across a proper cut vanishes**: `[C_A]_{ij} = 0` for `i ≤ c < j`. -/
theorem cM_eq_zero_of_cut {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) {c i j : ℕ}
    (hc : IsCut A c) (hi : i ≤ c) (hj : c < j) (hjN : j ≤ N) :
    ent (cM hA hN) i (N - j) = 0 := by
  have hcN : c < N := hN ▸ hc.1
  rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq,
    neg_eq_zero, mul_apply]
  have hrev : (⟨N - j, by omega⟩ : Fin (N + 1)).rev = ⟨j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [hrev]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : j ≤ q.val
  swap
  · have : toep N (uS (isConnectedSkew_rotate hA))⁻¹ q ⟨j, by omega⟩ = 0 := by
      simp only [toep, of_apply]
      exact ite_eq_right fun h => hq h
    rw [this, mul_zero]
  rw [mul_apply, Finset.sum_eq_zero, zero_mul]
  intro p _
  by_cases hp : p.val ≤ i
  · rw [lM_eq_zero_of_cut hA hN hc (by omega) (by omega), mul_zero]
  · have : toep N (uS hA)⁻¹ ⟨i, by omega⟩ p = 0 := by
      simp only [toep, of_apply]
      exact ite_eq_right fun h => hp h
    rw [this, zero_mul]

namespace ItemOf

variable {A D : Diagram}

/-- `ν = U_D / U_A`. -/
noncomputable def nu (h : ItemOf A a l D) (hA : IsConnectedSkew A) : PowerSeries HField :=
  uS h.connected * (uS hA)⁻¹

/-- `μ = U_{D*} / U_{A*}`. -/
noncomputable def mu (h : ItemOf A a l D) (hA : IsConnectedSkew A) : PowerSeries HField :=
  uS (isConnectedSkew_rotate h.connected) * (uS (isConnectedSkew_rotate hA))⁻¹

/-- **`eq:local-block`.**  For `x, y ≤ l`,
`[C_A]_{a+x, a+l-y} = [u^x v^y] ν(u) μ(v) (C_D(u,v) - 1/χ_D)`. -/
theorem local_block (h : ItemOf A a l D) (hA : IsConnectedSkew A) (hN : span A = N) {x y : ℕ}
    (hx : x ≤ l) (hy : y ≤ l) :
    ent (cM hA hN) (a + x) (N - (a + l - y))
      = ∑ p ∈ Finset.range (x + 1), ∑ q ∈ Finset.range (y + 1),
          coeff (x - p) (h.nu hA) * coeff (y - q) (h.mu hA)
            * (ent (cM h.connected h.span_eq) p q
              - if p = 0 ∧ q = 0 then (chi h.connected)⁻¹ else 0) := by
  have ha := h.one_le
  have hal := h.lt_span
  have hD := h.connected
  set f := (uS hA)⁻¹ with hf
  set g := (uS (isConnectedSkew_rotate hA))⁻¹ with hg
  set x' : Fin (l + 1) := ⟨x, by omega⟩ with hx'
  set y' : Fin (l + 1) := ⟨y, by omega⟩ with hy'
  set ly : Fin (l + 1) := ⟨l - y, by omega⟩ with hly
  have hlyrev : ly = y'.rev := Fin.ext (by simp only [hly, hy', Fin.val_rev]; omega)
  -- restriction of the ambient product to the item
  have restrict : (toep N f * lM hA hN * toep N g) (h.seat hN x') (h.seat hN ly)
      = (toep l f * borderM hD h.span_eq * toep l g) x' ly := by
    rw [← h.lM_block hA hN]
    have htoep : ∀ (e : PowerSeries HField) (i j : Fin (l + 1)),
        toep N e (h.seat hN i) (h.seat hN j) = toep l e i j := by
      intro e i j
      simp only [toep, of_apply, Fin.le_def, seat, Nat.add_le_add_iff_left, Nat.add_sub_add_left]
    have restr : ∀ (F : Fin (N + 1) → HField), (∀ z, F z ≠ 0 → a ≤ z.val ∧ z.val ≤ a + l) →
        ∑ z, F z = ∑ k, F (h.seat hN k) := by
      intro F hF
      rw [← Finset.sum_image (f := F) fun x _ z _ e => h.seat_injective hN e]
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      by_contra hne
      obtain ⟨k, hk⟩ := h.exists_seat hN (z := z) (hF z hne).1 (hF z hne).2
      exact hz (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    have key : ∀ p q : Fin (N + 1), toep N f (h.seat hN x') p ≠ 0 → lM hA hN p q ≠ 0 →
        toep N g q (h.seat hN ly) ≠ 0 →
        (a ≤ p.val ∧ p.val ≤ a + l) ∧ (a ≤ q.val ∧ q.val ≤ a + l) := by
      intro p q h1 h2 h3
      have hp : p.val ≤ a + x := by
        by_contra c
        refine h1 ?_
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_right c
      have hq : a + (l - y) ≤ q.val := by
        by_contra c
        refine h3 ?_
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_right c
      have hpa : a ≤ p.val := by
        by_contra c
        exact h2 (lM_eq_zero_of_cut hA hN h.cut_left (by omega) (by omega))
      have hql : q.val ≤ a + l := by
        by_contra c
        exact h2 (lM_eq_zero_of_cut hA hN h.cut_right (by omega) (by omega))
      omega
    rw [mul_apply, mul_apply]
    have inner : ∀ q, (toep N f * lM hA hN) (h.seat hN x') q
        = ∑ p, toep N f (h.seat hN x') p * lM hA hN p q := fun q => mul_apply
    rw [restr _ fun q hq => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [htoep]
      by_cases h3 : toep l g k ly = 0
      · rw [h3, mul_zero, mul_zero]
      congr 1
      rw [inner, mul_apply, restr _ fun p hp => ?_]
      · exact Finset.sum_congr rfl fun j _ => by rw [htoep, submatrix_apply]
      · exact (key p (h.seat hN k) (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)
          (by rwa [htoep])).1
    · have h3 := right_ne_zero_of_mul hq
      have h12 := left_ne_zero_of_mul hq
      rw [inner] at h12
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h12
      exact (key p q (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp) h3).2
  -- the intrinsic product
  set Z : Matrix (Fin (l + 1)) (Fin (l + 1)) HField :=
    cM hD h.span_eq - (chi hD)⁻¹ • Matrix.single 0 0 1 with hZ
  have intrinsic : toep l (uS hD)⁻¹ * borderM hD h.span_eq
        * toep l (uS (isConnectedSkew_rotate hD))⁻¹ = -(Z.submatrix id Fin.rev) := by
    set b := toep l (uS hD)⁻¹ with hb
    set c := toep l (uS (isConnectedSkew_rotate hD))⁻¹ with hc
    have h1 : b *ᵥ vec l (uS hD) = eVec l 0 := by
      rw [hb, toep_mulVec_vec, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hD), eVec,
        pow_zero]
    have h2 : wRev hD l ᵥ* c = fun j => eVec l 0 j.rev := by
      funext j
      have e : (wRev hD l ᵥ* c) j
          = (c *ᵥ vec l (uS (isConnectedSkew_rotate hD))) j.rev := by
        simp only [vecMul, mulVec, dotProduct]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
        rw [Fin.revPerm_apply, hc, toep_rev, wRev, mul_comm]
      rw [e, hc, toep_mulVec_vec, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), eVec,
        pow_zero]
    have h3 : b * lM hD h.span_eq * c = -((cM hD h.span_eq).submatrix id Fin.rev) := by
      rw [cM_eq hD h.span_eq]
      ext i j
      simp only [Matrix.neg_apply, submatrix_apply, id_eq, Fin.rev_rev, neg_neg]
      rfl
    have h4 : vecMulVec (eVec l 0) (fun j => eVec l 0 j.rev)
        = (Matrix.single 0 0 (1 : HField)).submatrix id Fin.rev := by
      ext i j
      have e0 : ∀ k : Fin (l + 1), eVec l 0 k = if 0 = k then 1 else 0 := fun k => by
        simp only [eVec, vec, pow_zero, PowerSeries.coeff_one, eq_comm (a := (0 : Fin (l + 1))),
          Fin.ext_iff, Fin.val_zero]
      rw [vecMulVec_apply, submatrix_apply, id_eq, Matrix.single_apply, e0, e0]
      by_cases hi : (0 : Fin (l + 1)) = i <;> by_cases hj : (0 : Fin (l + 1)) = j.rev <;>
        simp [hi, hj]
    rw [borderM, Matrix.mul_add, Matrix.add_mul, h3, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec, vecMulVec_mul, h1, h2, h4]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, submatrix_apply, hZ,
      Matrix.sub_apply]
    ring
  have hfν : toep l f = toep l (h.nu hA) * toep l (uS hD)⁻¹ := by
    rw [toep_mul, nu, mul_comm (uS h.connected), mul_assoc,
      PowerSeries.mul_inv_cancel _ (constantCoeff_uS _), mul_one]
  have hgμ : toep l g = toep l (uS (isConnectedSkew_rotate hD))⁻¹ * toep l (h.mu hA) := by
    rw [toep_mul, mu, ← mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), one_mul]
  have total : (toep l f * borderM hD h.span_eq * toep l g)
      = -((toep l (h.nu hA) * Z * (toep l (h.mu hA))ᵀ).submatrix id Fin.rev) := by
    have e1 : toep l f * borderM hD h.span_eq * toep l g
        = toep l (h.nu hA) * (toep l (uS hD)⁻¹ * borderM hD h.span_eq
          * toep l (uS (isConnectedSkew_rotate hD))⁻¹) * toep l (h.mu hA) := by
      rw [hfν, hgμ]
      simp only [Matrix.mul_assoc]
    rw [e1, intrinsic, Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    have e2 : toep l (h.mu hA) = (toep l (h.mu hA))ᵀ.submatrix Fin.rev Fin.rev := by
      ext i j
      rw [submatrix_apply, transpose_apply, toep_rev]
    have e3 : toep l (h.nu hA) * Z.submatrix id Fin.rev
        = (toep l (h.nu hA) * Z).submatrix id Fin.rev := rfl
    rw [e3]
    conv_lhs => rw [e2]
    have := Matrix.submatrix_mul_equiv (toep l (h.nu hA) * Z) (toep l (h.mu hA))ᵀ id
      Fin.revPerm Fin.rev
    simpa [Fin.revPerm] using this
  -- assemble
  have hrev : (⟨N - (a + l - y), by omega⟩ : Fin (N + 1)).rev = h.seat hN ly :=
    Fin.ext (by simp only [Fin.val_rev, seat, hly]; omega)
  have hseat : (⟨a + x, by omega⟩ : Fin (N + 1)) = h.seat hN x' := rfl
  have lhs : ent (cM hA hN) (a + x) (N - (a + l - y))
      = (toep l (h.nu hA) * Z * (toep l (h.mu hA))ᵀ) x' y' := by
    rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq,
      hrev, hseat, restrict, total, Matrix.neg_apply, neg_neg, submatrix_apply, id_eq, hlyrev,
      Fin.rev_rev]
  rw [lhs, mul_apply]
  have sumr : ∀ (m : Fin (l + 1)) (F : ℕ → HField) (G : Fin (l + 1) → HField),
      (∀ p : Fin (l + 1), G p = if p.val ≤ m.val then F p.val else 0) →
      ∑ p, G p = ∑ p ∈ Finset.range (m.val + 1), F p := by
    intro m F G hG
    simp only [hG]
    rw [Fin.sum_univ_eq_sum_range (fun p => if p ≤ m.val then F p else 0),
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt m.isLt))]
    · refine Finset.sum_congr rfl fun p hp => ite_eq_left ?_
      have := Finset.mem_range.mp hp; omega
    · intro p _ hp
      rw [Finset.mem_range] at hp
      exact ite_eq_right (by omega)
  have hZent : ∀ p q : ℕ, p ≤ l → q ≤ l → ent Z p q
      = ent (cM hD h.span_eq) p q - if p = 0 ∧ q = 0 then (chi hD)⁻¹ else 0 := by
    intro p q hp hq
    have hp' : p < l + 1 := by omega
    have hq' : q < l + 1 := by omega
    rw [ent_of_lt _ hp' hq', ent_of_lt _ hp' hq', hZ, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.single_apply]
    congr 1
    simp only [Fin.ext_iff, Fin.val_zero, eq_comm (a := 0)]
    split_ifs <;> simp
  have step : ∀ q : Fin (l + 1), (toep l (h.nu hA) * Z) x' q
      = ∑ p ∈ Finset.range (x + 1), coeff (x - p) (h.nu hA) * ent Z p q.val := by
    intro q
    rw [mul_apply]
    refine sumr x' (fun p => coeff (x - p) (h.nu hA) * ent Z p q.val) _ fun p => ?_
    simp only [toep, of_apply, Fin.le_def, hx']
    split_ifs
    · rw [ent_of_lt _ p.isLt q.isLt]
    · rw [zero_mul]
  have outer : ∑ q, (toep l (h.nu hA) * Z) x' q * (toep l (h.mu hA))ᵀ q y'
      = ∑ q ∈ Finset.range (y + 1),
          (∑ p ∈ Finset.range (x + 1), coeff (x - p) (h.nu hA) * ent Z p q)
            * coeff (y - q) (h.mu hA) := by
    refine sumr y' (fun q => (∑ p ∈ Finset.range (x + 1), coeff (x - p) (h.nu hA) * ent Z p q)
      * coeff (y - q) (h.mu hA)) _ fun q => ?_
    rw [transpose_apply, step]
    simp only [toep, of_apply, Fin.le_def, hy']
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [outer]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  have := Finset.mem_range.mp hp
  have := Finset.mem_range.mp hq
  rw [hZent p q (by omega) (by omega)]
  ring

end ItemOf

/-! ## Strict entries need a covering item -/

/-- A proper interval `[u, v]` without a cut in `[u, v)` lies in a positive item. -/
theorem exists_covering_item {A : Diagram} (hA : IsConnectedSkew A) {u v : ℕ} (hu : 1 ≤ u)
    (huv : u < v) (hv : v < span A) (hnc : ∀ c, u ≤ c → c < v → ¬ IsCut A c) :
    ∃ a b, a ≤ u ∧ v ≤ b ∧ IsPositiveItem (wordX A) (wordY A) a b ∧ b < span A := by
  have hcw := closedWord_wordX_wordY hA
  classical
  -- the last cut below `u` and the first cut from `v` on
  have h0 : heightB A 0 = 1 := hcw.height_first
  set P : ℕ → Prop := fun c => heightB A c = 1 with hP
  set c0 := Nat.findGreatest P (u - 1) with hc0
  have hc0P : P c0 := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) h0
  have hc0u : c0 ≤ u - 1 := Nat.findGreatest_le _
  have hex : ∃ b, v ≤ b ∧ P b := ⟨span A - 1, by omega, hcw.height_pred⟩
  set b := Nat.find hex with hb
  have hbP := Nat.find_spec hex
  have hbN : b ≤ span A - 1 := Nat.find_min' hex ⟨by omega, hcw.height_pred⟩
  refine ⟨c0 + 1, b, by omega, hbP.1, ?_, by omega⟩
  refine ⟨by omega, by omega, by simpa [hP, heightB] using hc0P, hbP.2, fun k hk hkb => ?_⟩
  have hpos : 0 < wordHeight (wordX A) (wordY A) k := hcw.height_pos k (by omega)
  have hne : heightB A k ≠ 1 := by
    intro hk1
    rcases lt_or_ge k u with hku | hku
    · have := Nat.le_findGreatest (P := P) (n := u - 1) (m := k) (by omega) hk1
      omega
    rcases lt_or_ge k v with hkv | hkv
    · exact hnc k hku hkv ⟨by omega, hk1⟩
    · exact Nat.find_min hex hkb ⟨hkv, hk1⟩
  change heightB A k ≠ 1 at hne
  change 1 < heightB A k
  change 0 < heightB A k at hpos
  omega

/-- A nonzero strict entry `[C_A]_{u,v}`, `u < v`, is covered by a positive item. -/
theorem exists_item_of_cM_ne_zero {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) (hv : v < N) (hne : ent (cM hA hN) u (N - v) ≠ 0) :
    ∃ a b, a ≤ u ∧ v ≤ b ∧ IsPositiveItem (wordX A) (wordY A) a b ∧ b < span A :=
  exists_covering_item hA hu huv (hN ▸ hv) fun _ h1 h2 hc =>
    hne (cM_eq_zero_of_cut hA hN hc h1 h2 hv.le)

namespace Coequal

variable {F G : Diagram}

/-- **`lem:width`, first assertion.**  A nonzero `a_u = X_{u,m-u}` with `H = N - m > 0` forces a
positive item of one of the two words covering `[u, u + H]`. -/
theorem exists_item_of_diag (h : Coequal F G N) {m u : ℕ} (hm : m < N) (hu : 1 ≤ u)
    (hum : u < m) (ha : ent h.xM u (m - u) ≠ 0) :
    ∃ (A : Diagram) (_ : A = F ∨ A = G) (a b : ℕ), a ≤ u ∧ u + (N - m) ≤ b ∧
      IsPositiveItem (wordX A) (wordY A) a b ∧ b < span A := by
  have e : ent h.xM u (m - u)
      = ent (cM h.right h.span_right) u (N - (u + (N - m)))
        - ent (cM h.left h.span_left) u (N - (u + (N - m))) := by
    have e1 : N - (u + (N - m)) = m - u := by omega
    have hu' : u < N + 1 := by omega
    have hmu : m - u < N + 1 := by omega
    rw [e1, ent_of_lt _ hu' hmu, ent_of_lt _ hu' hmu, ent_of_lt _ hu' hmu, xM, Matrix.sub_apply]
  have hv : u + (N - m) < N := by omega
  have huv : u < u + (N - m) := by omega
  by_cases hF : ent (cM h.left h.span_left) u (N - (u + (N - m))) = 0
  · have hG : ent (cM h.right h.span_right) u (N - (u + (N - m))) ≠ 0 := fun c =>
      ha (by rw [e, c, hF, sub_zero])
    obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_item_of_cM_ne_zero h.right h.span_right hu huv hv hG
    exact ⟨G, Or.inr rfl, a, b, h1, h2, h3, h4⟩
  · obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_item_of_cM_ne_zero h.left h.span_left hu huv hv hF
    exact ⟨F, Or.inl rfl, a, b, h1, h2, h3, h4⟩

end Coequal

end SkewExistenceAyb
