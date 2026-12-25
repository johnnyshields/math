/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Margins
import SkewExistenceAyb.Slab.Align
import SkewExistenceAyb.Slab.SlabCorner

/-!
# The third comparison of `prop:upper-chain`: the weak head with one added bit

* `IsWeakHead`: a weak interval `[A, A + n)` cut on both sides whose words are those of the
  initial piece up to one added bit at its first position.
* `IsWeakHead.copy`, `IsWeakHead.vanish`: the copy of the first `b` rows and the vanishing of
  the longer entries, from `Slab.weak_copy`.
* `upper_chain_of_weak_heads`: the confinement at `c < d` from a weak head in each heading.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {N A n b c : ℕ} {F : Diagram}

/-- A weak head at `A` of length `n`: actual cuts before it, after it and after the initial
stretch of the same length, the added input bit at `A`, and elsewhere no input lost and no output
gained. -/
structure IsWeakHead (F : Diagram) (A n : ℕ) : Prop where
  pos : 0 < n
  one_le : 1 ≤ A
  le : A + n ≤ span F
  cut₀ : IsCut F (n - 1)
  cutL : IsCut F (A - 1)
  cutR : IsCut F (A + n - 1)
  added : wordY F A ≠ 1
  input : ∀ i, 0 < i → i < n → wordY F i = 1 → wordY F (A + i) = 1
  output : ∀ i < n, wordX F (A + i) = 1 → wordX F i = 1

/-- **The copy of a weak head** (`prop:upper-chain`, third comparison): the rows `0 < i < n` of
the individual entries of the initial stretch and of the weak head agree. -/
theorem IsWeakHead.copy_window (hF : IsConnectedSkew F) (hN : span F = N) (w : IsWeakHead F A n)
    {i j : ℕ} (hi0 : 0 < i) (hi : i < n) (hj : j < n) :
    ent (cM hF hN) i (N - j) = ent (cM hF hN) (A + i) (N - (A + j)) := by
  classical
  have hn := w.pos
  have hA := w.one_le
  have hAn : A + n ≤ N := hN ▸ w.le
  have eA : A - 1 + n = A + n - 1 := by omega
  have wA : Window hF hN (A - 1) n :=
    ⟨by omega, sep_of_isCut hF hN w.cutL, eA ▸ sep_of_isCut hF hN w.cutR⟩
  have s0 : Sep hF hN (n - 1) := sep_of_isCut hF hN w.cut₀
  have posA : ∀ p : Fin n, (Slab.pos wA p).val = A + p.val := fun p => by
    rw [pos_val]; omega
  -- the initial stretch
  let e : Fin n → Fin (N + 1) := fun p => ⟨p.val, by omega⟩
  have sum_e : ∀ g : Fin (N + 1) → HField, (∀ q : Fin (N + 1), n ≤ q.val → g q = 0) →
      ∑ q, g q = ∑ p, g (e p) := by
    intro g hg
    symm
    refine Fintype.sum_of_injective e (fun x y h => ?_) _ g (fun q hq => ?_) fun _ => rfl
    · have := congrArg Fin.val h
      exact Fin.ext this
    · refine hg q ?_
      by_contra h
      exact hq ⟨⟨q.val, by omega⟩, rfl⟩
  set L := lM hF hN with hL
  have hL' := isProperInv_lM hF hN
  set LB : Matrix (Fin n) (Fin n) HField := L.submatrix e e with hLB
  set SB : Finset (Fin n) := univ.filter (fun p => p.val ∈ boundaryY F ∧ p.val ≠ 0) with hSB
  set PB : Finset (Fin n) := univ.filter (fun p => p.val ∈ boundaryX F) with hPB
  have memS : ∀ p : Fin n, p ∈ SB ↔ p.val ∈ boundaryY F ∧ p.val ≠ 0 := fun p => by
    rw [hSB, mem_filter]
    exact and_iff_right (mem_univ p)
  have memP : ∀ p : Fin n, p ∈ PB ↔ p.val ∈ boundaryX F := fun p => by
    rw [hPB, mem_filter]
    exact and_iff_right (mem_univ p)
  have htoep : ∀ a c' : Fin n, lower n hS a c' = toep N hS (e a) (e c') := by
    intro a c'
    simp only [lower, toep, of_apply, e]
    exact if_congr Iff.rfl rfl rfl
  have h0 : ∀ q q' : Fin (N + 1), q.val < q'.val → toep N hS q q' = 0 := fun q q' hq => by
    simp only [toep, of_apply]
    exact ite_eq_right (by omega)
  have one_iff : ∀ a c' : Fin n, (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (e a) (e c')
      = if a = c' then 1 else 0 := by
    intro a c'
    rw [one_apply]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
    have h' := congrArg Fin.val h
    exact Fin.ext h'
  have notN : ∀ p : Fin n, p.val ≠ N := fun p => by have := p.isLt; omega
  have squareB : IsPaddedInverse (lower n hS) SB PB LB := by
    refine ⟨fun x y hxy => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
    · have := hL'.support _ _ hxy
      exact ⟨(memS x).2 this.1, (memP y).2 this.2.1⟩
    · have m := (memS x).1 hx
      have m' := (memS x').1 hx'
      rw [← one_iff, ← hL'.left (e x) (e x') m.1 m.2 m'.1 m'.2, mul_apply, mul_apply, sum_e]
      · exact sum_congr rfl fun p _ => by rw [htoep]; rfl
      · intro q hq
        rw [s0 _ q (by have := x.isLt; change x.val ≤ n - 1; omega) (by omega), zero_mul]
    · have m := (memP y).1 hy
      have m' := (memP y').1 hy'
      rw [← one_iff, ← hL'.right (e y) (e y') m (notN y) m' (notN y'), mul_apply, mul_apply,
        sum_e]
      · exact sum_congr rfl fun p _ => by rw [htoep]; rfl
      · intro q hq
        rw [h0 _ q (by have := y.isLt; change y.val < q.val; omega), zero_mul]
  -- the two units
  set D := lower n (uS hF)⁻¹ with hD
  set E := lower n (uS (isConnectedSkew_rotate hF))⁻¹ with hE
  have tri : ∀ f : PowerSeries HField, ∀ x y : Fin n, x < y → lower n f x y = 0 := by
    intro f x y h
    simp only [lower, of_apply]
    exact ite_eq_right (by have := Fin.lt_def.1 h; omega)
  have diag : ∀ (P : Diagram) (hP : IsConnectedSkew P) (x : Fin n),
      lower n (uS hP)⁻¹ x x ≠ 0 := by
    intro P hP x
    simp only [lower, of_apply, le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (constantCoeff_uS hP)
  -- the BT side of the comparison
  have inner : ∀ (i' j' : Fin n),
      (D * LB * E) i' j' = -ent (cM hF hN) i'.val (N - j'.val) := by
    intro i' j'
    have hi' := i'.isLt
    have hj' := j'.isLt
    rw [ent_of_lt _ (by omega) (by omega), cM_eq hF hN, Matrix.neg_apply, neg_neg,
      submatrix_apply, id_eq]
    have hrev : (⟨N - j'.val, by omega⟩ : Fin (N + 1)).rev = e j' :=
      Fin.ext (by simp only [Fin.val_rev, e]; omega)
    have hpi : (⟨i'.val, by omega⟩ : Fin (N + 1)) = e i' := rfl
    rw [hrev, hpi, ← hL]
    have hT : ∀ (f : PowerSeries HField) (x y : Fin n),
        lower n f x y = toep N f (e x) (e y) := by
      intro f x y
      simp only [lower, toep, of_apply, e]
      exact if_congr Iff.rfl rfl rfl
    have tz : ∀ (f : PowerSeries HField) (q q' : Fin (N + 1)), q.val < q'.val →
        toep N f q q' = 0 := fun f q q' hq => by
      simp only [toep, of_apply]
      exact ite_eq_right (by omega)
    have r1 : ∀ q : Fin (N + 1), (toep N (uS hF)⁻¹ * L) (e i') q
        = ∑ p, toep N (uS hF)⁻¹ (e i') (e p) * L (e p) q := by
      intro q
      rw [mul_apply, sum_e]
      intro p hp
      rw [tz _ _ p (by change i'.val < p.val; omega), zero_mul]
    conv_rhs => rw [mul_apply, sum_e _ (fun q hq => by
      rw [r1, sum_eq_zero, zero_mul]
      intro p _
      rw [show L (e p) q = 0 from
        s0 (e p) q (by have := p.isLt; change p.val ≤ n - 1; omega) (by omega), mul_zero])]
    rw [mul_apply]
    refine sum_congr rfl fun q _ => ?_
    have eDL : (D * LB) i' q = (toep N (uS hF)⁻¹ * L) (e i') (e q) := by
      rw [r1, mul_apply]
      refine sum_congr rfl fun p _ => ?_
      rw [show D i' p = toep N (uS hF)⁻¹ (e i') (e p) from hT _ _ _]
      rfl
    rw [eDL, show E q j' = toep N (uS (isConnectedSkew_rotate hF))⁻¹ (e q) (e j') from hT _ _ _]
  have outer : ∀ (i' j' : Fin n),
      (D * Slab.wL wA * E) i' j' = -ent (cM hF hN) (A + i'.val) (N - (A + j'.val)) := by
    intro i' j'
    have h := congrFun (congrFun (Slab.wK_eq wA) i') j'
    rw [Slab.wK, of_apply, Matrix.neg_apply, ← hD, ← hE] at h
    rw [show A + i'.val = A - 1 + 1 + i'.val by omega,
      show A + j'.val = A - 1 + 1 + j'.val by omega, h, neg_neg]
  -- the head-rank data
  have memA : ∀ p : Fin n, p ∈ Slab.wS wA ↔ (A + p.val) ∈ boundaryY F := fun p => by
    unfold Slab.wS
    rw [mem_filter, posA]
    exact and_iff_right (mem_univ p)
  have memB : ∀ p : Fin n, p ∈ Slab.wP wA ↔ (A + p.val) ∈ boundaryX F ∧ A + p.val ≠ N := fun p => by
    unfold Slab.wP
    rw [mem_filter, posA]
    exact and_iff_right (mem_univ p)
  have bY : ∀ k, k < N + 1 → (k ∈ boundaryY F ↔ wordY F k = 1) := fun k hk => by
    rw [boundaryY, mem_filter, mem_range, hN]
    exact and_iff_right hk
  have bX : ∀ k, k < N + 1 → (k ∈ boundaryX F ↔ wordX F k = 1) := fun k hk => by
    rw [boundaryX, mem_filter, mem_range, hN]
    exact and_iff_right hk
  set z : Fin n := ⟨0, hn⟩ with hz
  have z0 : z ∉ Slab.wS wA := by
    rw [memA, bY _ (by simp only [hz]; omega)]
    exact w.added
  have squareA := isPaddedInverse_window wA
  have data : HeadRankData (lower n hS) D E (Slab.wL wA) LB (insert z (Slab.wS wA)) (Slab.wP wA)
      SB PB {z}
      ∅ z := by
    refine
      { hT := tri hS
        hD := tri _
        hD' := diag F hF
        hE := tri _
        hE' := diag _ (isConnectedSkew_rotate hF)
        squareA := ?_
        squareB := ?_
        head := fun y hy => ?_
        balA := ?_
        term := fun y hy => absurd hy (notMem_empty y)
        balB := fun h => absurd h.symm (singleton_ne_empty _)
        input := fun _ => ⟨fun p => uA hF p.val, fun x hx => ?_, fun p hp => ?_,
          fun y hy => ?_, fun x hx => ?_⟩
        unit := fun h => absurd h.symm (singleton_ne_empty _) }
    · rw [insert_sdiff_of_mem _ (mem_singleton_self z), sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem z0]
      exact squareA
    · rwa [sdiff_empty]
    · rw [mem_singleton] at hy
      subst hy
      exact ⟨rfl, mem_insert_self _ _⟩
    · rw [card_insert_of_notMem z0, card_singleton, card_eq_of_padded squareA]
    · by_contra h
      have hx0 : x.val ≠ 0 := fun h0 => hx (by
        rw [show x = z from Fin.ext h0]
        exact mem_insert_self _ _)
      have hxY : x.val ∈ boundaryY F := by_contra fun c' => h ((isInput_uA hF).support _ c')
      refine hx (mem_insert_of_mem ?_)
      have := x.isLt
      rw [memA, bY _ (by omega)]
      exact w.input _ (Nat.pos_of_ne_zero hx0) x.isLt ((bY _ (by omega)).1 hxY)
    · have hp' := (memB p).1 hp
      have := p.isLt
      have pX : p.val ∈ boundaryX F :=
        (bX _ (by omega)).2 (w.output _ p.isLt ((bX _ (by omega)).1 hp'.1))
      have t := (isInput_uA hF).test p.val pX (by rw [hN]; omega)
      rw [← t]
      unfold heat
      change ∑ s : Fin n, lower n hS p s * uA hF s.val = _
      have e1 : ∀ s : Fin n, lower n hS p s * uA hF s.val
          = if s.val ≤ p.val then hK (p.val - s.val) * uA hF s.val else 0 := by
        intro s
        simp only [lower, of_apply, hS, PowerSeries.coeff_mk, ite_mul, zero_mul]
      rw [sum_congr rfl fun s _ => e1 s,
        Fin.sum_univ_eq_sum_range (fun s => if s ≤ p.val then hK (p.val - s) * uA hF s else 0),
        ← sum_subset (range_mono (show p.val + 1 ≤ n by omega)) fun s _ hs => by
          rw [mem_range] at hs
          rw [ite_eq_right (by omega)]]
      exact sum_congr rfl fun s hs => ite_eq_left (by have := mem_range.1 hs; omega)
    · rw [mem_singleton] at hy
      subst hy
      change uA hF 0 ≠ 0
      rw [uA_zero]
      exact one_ne_zero
    · have hx0 : x.val ≠ 0 := fun h0 => hx (mem_singleton.2 (Fin.ext h0))
      have hxn := x.isLt
      change ∑ s : Fin n, D x s * uA hF s.val = 0
      have e1 : ∀ s : Fin n, D x s * uA hF s.val
          = if s.val ≤ x.val then coeff (x.val - s.val) (uS hF)⁻¹ * uA hF s.val else 0 := by
        intro s
        simp only [hD, lower, of_apply, ite_mul, zero_mul]
      rw [sum_congr rfl fun s _ => e1 s,
        Fin.sum_univ_eq_sum_range
          (fun s => if s ≤ x.val then coeff (x.val - s) (uS hF)⁻¹ * uA hF s else 0),
        ← sum_subset (range_mono (show x.val + 1 ≤ n by omega)) fun s _ hs => by
          rw [mem_range] at hs
          rw [ite_eq_right (by omega)]]
      have t : coeff x.val (uS hF * (uS hF)⁻¹) = 0 := by
        rw [PowerSeries.mul_inv_cancel _ (constantCoeff_uS hF),
          PowerSeries.coeff_one, ite_eq_right hx0]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at t
      rw [← t]
      refine sum_congr rfl fun s hs => ?_
      have := mem_range.1 hs
      rw [ite_eq_left (by omega), mul_comm, uS, PowerSeries.coeff_mk]
  have sub : SB ⊆ insert z (Slab.wS wA) := by
    intro p hp
    have m := (memS p).1 hp
    have := p.isLt
    refine mem_insert_of_mem ((memA p).2 ((bY _ (by omega)).2 ?_))
    exact w.input _ (Nat.pos_of_ne_zero m.2) p.isLt ((bY _ (by omega)).1 m.1)
  have sup : Slab.wP wA ⊆ PB := by
    intro p hp
    have m := (memB p).1 hp
    have := p.isLt
    exact (memP p).2 ((bX _ (by omega)).2 (w.output _ p.isLt ((bX _ (by omega)).1 m.1)))
  have key := weak_copy data sub sup (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    (fun h => by
      rw [mem_singleton] at h
      have := congrArg Fin.val h
      simp only [hz] at this
      omega) (notMem_empty _)
  rw [inner, outer, neg_inj] at key
  exact key

/-- An entry of the first `b` rows of reach at least `n - 1` vanishes. -/
theorem IsWeakHead.vanish (hF : IsConnectedSkew F) (hN : span F = N) (w : IsWeakHead F A n)
    {y R : ℕ} (hy : y ≤ n - 1) (hR : n - 1 < y + R) : ent (cM hF hN) y (N - (y + R)) = 0 := by
  by_cases h : N ≤ y + R
  · rw [show N - (y + R) = 0 by omega]
    exact ent_cM_col_zero _ _ _
  exact cM_eq_zero_of_cut hF hN w.cut₀ hy hR (by omega)

/-- **The copy of the end strip by a weak head.** -/
theorem IsWeakHead.copy (hF : IsConnectedSkew F) (hN : span F = N) (w : IsWeakHead F A n)
    (hbn : b ≤ n) {y T : ℕ} (hy : 0 < y) (hyb : y < b) (hl : y + A + T ≤ N) :
    ent (cM hF hN) y (N - (y + T)) = ent (cM hF hN) (y + A) (N - (y + A + T)) := by
  have hn := w.pos
  have hA := w.one_le
  by_cases h : y + T < n
  · have k := w.copy_window hF hN (i := y) (j := y + T) hy (by omega) h
    rw [Nat.add_comm y A, Nat.add_assoc]
    exact k
  rw [w.vanish hF hN (by omega) (by omega)]
  symm
  by_cases h' : N ≤ y + A + T
  · rw [show N - (y + A + T) = 0 by omega]
    exact ent_cM_col_zero _ _ _
  exact cM_eq_zero_of_cut hF hN w.cutR (by omega) (by omega) (by omega)

variable {l d : ℕ} {F₀ G : Diagram} {H : ℕ → ZMod b → HField}

open Short in
/-- **`prop:upper-chain`, the confinement at `c < d`, third comparison**: a weak head with one
added bit in each heading, of length between `b` and `b + c + 1`, at multiples of `b`. -/
theorem upper_chain_of_weak_heads [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B H c) (hdb' : d < b) (hcd : c < d)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 8 * b + 2 * c ≤ l)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = H u (i : ZMod b))
    {A A' n n' : ℕ} (w : IsWeakHead F₀ A n) (w' : IsWeakHead (rotate F₀) A' n')
    (hbn : b ≤ n) (hnc : n ≤ b + c + 1) (hbn' : b ≤ n') (hnc' : n' ≤ b + c + 1)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A')
    (h2A : 2 * A + A' ≤ l) (h2A' : A + 2 * A' ≤ l)
    (margins : 2 * c = d → 2 * b ≤ A ∧ 2 * b ≤ A')
    {D : ℕ} (hD : Grid c d H D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : c < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d H D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  refine upper_chain_of_end_copies L hdb' hcd h hreach hlc hl periodic (A := A) (A' := A')
    w.cutL w'.cutL
    (fun y R _ h2 h3 => w.vanish h.left h.span_left (by omega) (by omega))
    (fun y R _ h2 h3 => w'.vanish h.rot.left h.rot.span_left (by omega) (by omega))
    (fun y T _ h2 h3 h4 => w.copy h.left h.span_left hbn h2 h3 h4)
    (fun y T _ h2 h3 h4 => w'.copy h.rot.left h.rot.span_left hbn' h2 h3 h4)
    hA hA' hbA hbA' h2A h2A' margins hD y T hy hyl hT hne

end SkewExistenceAyb.Tests
