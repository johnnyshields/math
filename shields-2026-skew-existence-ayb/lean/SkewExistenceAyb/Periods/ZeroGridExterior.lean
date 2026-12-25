/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.ZeroGridGauge
import SkewExistenceAyb.Forces.HeadData

/-!
# Ordered pieces at the zero-grid short return

Rank closure of the uncovered tests of `subsec:cell-exterior` and `subsec:cell-lower`,
and the whole-piece assembly of the grid-part-zero case of `subsec:cell-completion`.
The exterior kernel comparisons and the child induction returns are separate inputs.
-/

namespace SkewExistenceAyb.ShortReturn

open Finset Matrix PowerSeries SkewGluing SkewRestorationClock.Words

variable {N b c ε L : ℕ} {Φ : ℕ → ℤ → HField} {φ : PowerSeries HField}

/-- The actual uncovered head has no gain over its initial mask when its positive visible
triangle agrees with the initial one. The initial square drops only its homogeneous input. -/
theorem uncovered_head_upper {A : Diagram} (hA : IsConnectedSkew A) (sA : span A = N) {p : ℕ}
    (p0 : 0 < p) (left : IsCut A (p - 1)) (right : IsCut A (p + c)) (init : IsCut A c)
    (agree : ∀ i j, 0 < i → i ≤ j → j ≤ c →
      LastColumn.kernelEntry hA sA (p + i) (p + j) = LastColumn.kernelEntry hA sA i j) :
    Caps.labels A p c ⊆ Caps.labels A 0 c := by
  classical
  let u := uS hA
  let v := uS (isConnectedSkew_rotate hA)
  have u0 : coeff 0 u = 1 := by simp [u, uS, uA_zero]
  have v0 : coeff 0 v = 1 := by simp [v, uS, uA_zero]
  let S := Forces.gapS A 0 c
  let R := Forces.gapP A 0 c
  have mem : vec c u ∈ Forces.homog S R := by
    refine (Forces.vec_mem_homog_iff _ _ _).2 ⟨fun i ni => ?_, fun j hj => ?_⟩
    · rw [show u = uS hA from rfl, uS, coeff_mk]
      exact (isInput_uA hA).support _ (fun m => ni (mem_filter.mpr ⟨mem_univ _, by simpa using m⟩))
    · change coeff j (hS * uS hA) = 0
      rw [coeff_hS_mul_uS]
      exact vA_test hA
        (by simpa only [R, Forces.gapP, mem_filter, zero_add] using (mem_filter.mp hj).2)
        (by have := j.isLt; have := init.1; omega)
  have bal : S.card = R.card + 1 := by
    have ht := heightB_eq_card hA init.1.le
    rw [init.2] at ht
    have count : ∀ T : Finset ℕ, (univ.filter fun x : Fin (c + 1) => 0 + x.val ∈ T).card
        = (T.filter (· ≤ c)).card := by
      intro T
      refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun x _ y _ eq => Fin.ext eq)
        (fun y hy => ?_)
      · have := x.isLt
        exact mem_filter.mpr ⟨by simpa only [zero_add] using (mem_filter.mp hx).2, by omega⟩
      · obtain ⟨m, le⟩ := mem_filter.mp hy
        exact ⟨⟨y, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simpa only [zero_add] using m⟩, rfl⟩
    dsimp only [S, R, Forces.gapS, Forces.gapP]
    rw [count, count]
    omega
  obtain ⟨Z, ZS, ZP, Z0⟩ := Forces.initial_square bal u0 mem
  let I := Forces.gapMask hA p0 left right
  have data := Forces.free_head_data bal u0 mem I Z ZS ZP Z0 (E := toep c v⁻¹)
    (fun i j ij => by simp only [toep, Matrix.of_apply]; exact ite_eq_right (not_le.mpr ij))
    (fun i => by
      rw [toep, Matrix.of_apply, ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, v0, inv_one]
      exact one_ne_zero)
  have fit : p + c < N := sA ▸ right.1
  have initN : c < N := sA ▸ init.1
  refine (fun inc => ?_) (Forces.contains_of_agree data ?_)
  · obtain ⟨inS, inP⟩ := inc
    rintro ⟨k, flag⟩ mk
    have kc := Caps.le_of_mem_labels mk
    let q : Fin (c + 1) := ⟨k, by omega⟩
    cases flag
    · rw [Caps.mem_labels_false] at mk ⊢
      refine ⟨kc, fun memX => mk.2 ?_⟩
      have test : q ∈ R := mem_filter.mpr ⟨mem_univ _, by simpa [q] using memX⟩
      exact (mem_filter.mp (inP test)).2
    · rw [Caps.mem_labels_true] at mk ⊢
      have inp : q ∈ I.S := mem_filter.mpr ⟨mem_univ _, mk.2⟩
      exact ⟨kc, by simpa only [zero_add] using (mem_filter.mp (inS inp)).2⟩
  · intro i j ij ih _
    have i0 : i ≠ 0 := by simpa using ih
    obtain ⟨B, square, initial⟩ := Forces.initial_entry hA sA init initN j
    have same : B = Z.inverse := by
      refine Forces.paddedInverse_unique square ?_
      have q := Z.isPaddedInverse
      rw [ZS, ZP] at q
      have e : Forces.initialS A c = S.erase 0 := by
        ext x
        rw [mem_erase]
        change x ∈ univ.filter _ ↔ x ≠ 0 ∧ x ∈ univ.filter _
        rw [mem_filter, mem_filter, zero_add]
        have : x.val ≠ 0 ↔ x ≠ 0 := by rw [Ne, Ne, Fin.ext_iff]; rfl
        tauto
      rwa [e]
    have moving := Forces.head_entry hA sA p0 left right fit j i
    have ip : 0 < i.val := Nat.pos_of_ne_zero fun z => i0 (Fin.ext z)
    rw [agree i j ip (Fin.le_def.mp ij) (by have := j.isLt; omega),
      initial i, same] at moving
    have col : ∀ M : Matrix (Fin (c + 1)) (Fin (c + 1)) HField,
        (toep c u⁻¹ *ᵥ -(M *ᵥ Forces.columnForcing hA c j)) i
          = -(toep c u⁻¹ * M * toep c v⁻¹) i j := by
      intro M
      rw [Matrix.mulVec_neg, Pi.neg_apply, Matrix.mulVec_mulVec]
      rfl
    rw [col _, col _, neg_inj] at moving
    change (toep c u⁻¹ * I.inverse * toep c v⁻¹ - toep c u⁻¹ * Z.inverse * toep c v⁻¹) i j = 0
    rw [Matrix.sub_apply, ← moving, sub_self]

/-- In a genuine uncovered slab, inclusive upper agreement with the stationary reference
suffices for the actual slab flags. No equality of unmatched lower supports is assumed. -/
theorem uncovered_slab_flags {A : Diagram} (hA : IsConnectedSkew A) (sA : span A = N)
    {p q n : ℕ} (l₀ : IsCut A p) (r₀ : IsCut A (p + n))
    (l₁ : IsCut A q) (r₁ : IsCut A (q + n))
    (agree : ∀ i j, 0 < i → i ≤ j → j ≤ n →
      LastColumn.kernelEntry hA sA (p + i) (p + j) = LastColumn.kernelEntry hA sA (q + i) (q + j)) :
    ∀ i, 0 < i → i ≤ n → wordX A (p + i) = wordX A (q + i) ∧ wordY A (p + i) = wordY A (q + i) := by
  let V : Slab.Window hA sA p n :=
    ⟨Nat.le_of_lt (sA ▸ r₀.1), Slab.sep_of_isCut hA sA l₀, Slab.sep_of_isCut hA sA r₀⟩
  let W : Slab.Window hA sA q n :=
    ⟨Nat.le_of_lt (sA ▸ r₁.1), Slab.sep_of_isCut hA sA l₁, Slab.sep_of_isCut hA sA r₁⟩
  have eq : ∀ i j : Fin n, i ≤ j → Slab.wK V i j = Slab.wK W i j := by
    intro i j ij
    have jl := j.isLt
    change LastColumn.kernelEntry hA sA (p + 1 + i.val) (p + 1 + j.val) =
      LastColumn.kernelEntry hA sA (q + 1 + i.val) (q + 1 + j.val)
    simpa only [Nat.add_assoc] using agree (1 + i.val) (1 + j.val) (by omega) (by omega) (by omega)
  have corners : Slab.CornersOnly V W 0 1 0 := by
    intro i j ij ne
    exact False.elim (ne (by rw [Matrix.sub_apply, eq i j ij, sub_self]))
  intro i i0 in'
  let k : Fin n := ⟨i - 1, by omega⟩
  obtain ⟨sy, sx⟩ := Slab.masks_of_corners V W
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ corners (fun u v eqv _ => eq u v (by
      rw [Fin.le_def]; omega)) k
  have pr : p + n < N := sA ▸ r₀.1
  have qr : q + n < N := sA ▸ r₁.1
  have px : p + i < span A := by omega
  have qx : q + i < span A := by omega
  have pe : p + 1 + k.val = p + i := by dsimp [k]; omega
  have qe : q + 1 + k.val = q + i := by dsimp [k]; omega
  rw [pe, qe] at sy sx
  simp only [boundaryY, boundaryX, mem_filter, mem_range, show p + i < span A + 1 by omega,
    show q + i < span A + 1 by omega, true_and] at sy sx
  obtain ⟨pX, pY⟩ := (closedWord_wordX_wordY hA).binary_le px.le
  obtain ⟨qX, qY⟩ := (closedWord_wordX_wordY hA).binary_le qx.le
  omega

/-- The terminal bound is the initial bound on the actual turn, so the two retained comparisons
on a real head yield both inclusions. -/
theorem uncovered_head_bounds {A : Diagram} (hA : IsConnectedSkew A) (sA : span A = N) {p : ℕ}
    (p0 : 0 < p) (left : IsCut A (p - 1)) (right : IsCut A (p + c))
    (init : IsCut A c) (term : IsCut (rotate A) c)
    (front : ∀ i j, 0 < i → i ≤ j → j ≤ c →
      LastColumn.kernelEntry hA sA (p + i) (p + j) = LastColumn.kernelEntry hA sA i j)
    (back : ∀ i j, 0 < i → i ≤ j → j ≤ c →
      LastColumn.kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans sA)
        (N - (p + c) + i) (N - (p + c) + j) =
      LastColumn.kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans sA) i j) :
    Caps.labels A (N - c) c ⊆ Caps.labels A p c ∧ Caps.labels A p c ⊆ Caps.labels A 0 c := by
  have fit : p + c < N := sA ▸ right.1
  have reverseLeft := Caps.height_rotate hA (k := N - (p + c) - 1) (by omega)
  have reverseRight := Caps.height_rotate hA (k := N - (p + c) + c) (by omega)
  rw [show span A - (N - (p + c) - 1) - 1 = p + c by omega] at reverseLeft
  rw [show span A - (N - (p + c) + c) - 1 = p - 1 by omega] at reverseRight
  have up := uncovered_head_upper (isConnectedSkew_rotate hA) (span_rotate.trans sA) (by omega)
    ⟨by rw [span_rotate, sA]; omega, reverseLeft.trans right.2⟩
    ⟨by rw [span_rotate, sA]; omega, reverseRight.trans left.2⟩ term back
  refine ⟨?_, uncovered_head_upper hA sA p0 left right init front⟩
  rintro ⟨r, flag⟩ last
  have rc := Caps.le_of_mem_labels last
  by_contra missing
  have one := Caps.mem_labels_rotate hA (p := N - (p + c)) (c := c) (i := c - r)
    (by omega) (by omega) (!flag)
  have two := Caps.mem_labels_rotate hA (p := 0) (c := c) (i := c - r)
    (by omega) (by omega) (!flag)
  simp only [Bool.not_not, sA, show c - (c - r) = r by omega,
    show N - (N - (p + c) + c) = p by omega, zero_add] at one two
  exact (two.mp (up (one.mpr missing))) last

/-- An exterior slab may use the real post slab in place of the initial one. Its complete
upper comparison on the actual cut square determines both bits, and the stationary transition
identifies the reference with the initial slab. -/
theorem uncovered_slab_from_post {A : Diagram} (hA : IsConnectedSkew A) (sA : span A = N)
    {p : ℕ} (R : NaturalSlabs A N b c) (hc : c < b)
    (left : IsCut A (p + c)) (right : IsCut A (p + b - 1))
    (agree : ∀ i j, c < i → i ≤ j → j < b →
      LastColumn.kernelEntry hA sA (p + i) (p + j) =
        LastColumn.kernelEntry hA sA (b + i) (b + j)) :
    ∀ i, c < i → i < b → wordX A (p + i) = wordX A i ∧ wordY A (p + i) = wordY A i := by
  have wr : IsCut A (p + c + (b - c - 1)) := by
    simpa only [show p + c + (b - c - 1) = p + b - 1 by omega] using right
  have rr : IsCut A (b + c + (b - c - 1)) := by
    simpa only [show b + c + (b - c - 1) = 2 * b - 1 by omega] using R.cut_next
  have comp := uncovered_slab_flags hA sA left wr R.cut_after rr fun i j i0 ij jb => by
    simpa only [Nat.add_assoc] using agree (c + i) (c + j) (by omega) (by omega) (by omega)
  intro i ci ib
  obtain ⟨X, Y⟩ := comp (i - c) (by omega) (by omega)
  rw [show p + c + (i - c) = p + i by omega, show b + c + (i - c) = b + i by omega] at X Y
  exact ⟨X.trans (R.post i ci ib).1, Y.trans (R.post i ci ib).2⟩

/-- First-fragment upper mask, repeated by phase. -/
def upperEnd (A : Diagram) (ℓ : Label) (r : ℕ) : ℤ := support (wordX A) (wordY A) ℓ r

/-- Last-head lower mask and the stationary initial slab. -/
def lowerEnd (A : Diagram) (c : ℕ) (ℓ : Label) (r : ℕ) : ℤ :=
  upperEnd A ℓ (if r ≤ c then span A - c + r else r)

private def isInputLabel : Label → Bool
  | .X => false
  | .Y => true

private def asPhase (q : ℕ × Bool) : Label × ℕ :=
  (if q.2 then .Y else .X, q.1)

private theorem label_eq_support {A : Diagram} (hA : IsConnectedSkew A)
    (ℓ : Label) {p r : ℕ} (rc : r ≤ c) (fit : p + r ≤ span A) :
    (r, isInputLabel ℓ) ∈ Caps.labels A p c ↔ upperEnd A ℓ (p + r) = 1 := by
  have pos : p + r < span A + 1 := by omega
  have bits := (closedWord_wordX_wordY hA).binary_le fit
  cases ℓ
  · change (r, false) ∈ Caps.labels A p c ↔ 1 - wordX A (p + r) = 1
    simp only [Caps.mem_labels_false, boundaryX, mem_filter, mem_range, pos, rc, true_and]
    omega
  · simp only [isInputLabel, Caps.mem_labels_true, boundaryY, mem_filter, mem_range, pos, rc,
      true_and, upperEnd, support]

private theorem two_free_end_masks {A : Diagram} (hA : IsConnectedSkew A) (cN : c ≤ span A)
    (bound : Caps.labels A (span A - c) c ⊆ Caps.labels A 0 c)
    (two : (Caps.labels A 0 c \ Caps.labels A (span A - c) c).card ≤ 2) :
    CellsSec.TwoFree b (lowerEnd A c) (upperEnd A) := by
  refine ⟨(Caps.labels A 0 c \ Caps.labels A (span A - c) c).image asPhase,
    card_image_le.trans two, fun ℓ r _ mem => ?_⟩
  by_cases rc : r ≤ c
  swap
  · simp [lowerEnd, rc]
  simp only [lowerEnd, ite_eq_left rc]
  have first := label_eq_support hA ℓ (p := 0) rc (by omega)
  rw [zero_add] at first
  have last := label_eq_support hA ℓ (p := span A - c) rc (by omega)
  have eq : (upperEnd A ℓ (span A - c + r) = 1) ↔ upperEnd A ℓ r = 1 := by
    rw [← first, ← last]
    refine ⟨fun m => bound m, fun m => ?_⟩
    by_contra no
    apply mem
    exact mem_image.mpr ⟨(r, isInputLabel ℓ), mem_sdiff.mpr ⟨m, no⟩, by cases ℓ <;> rfl⟩
  have i := CellsSec.support_binary hA ℓ (by omega : r ≤ span A)
  have j := CellsSec.support_binary hA ℓ (by omega : span A - c + r ≤ span A)
  unfold upperEnd at eq ⊢
  omega

/-- A paid matched child's bounds carry to its actual interval, without identifying its
interior with the ambient reference. The hypotheses are on the child's own two end masks. -/
theorem child_bounds_on_parent {A D : Diagram} (hA : IsConnectedSkew A) {p : ℕ}
    (I : ItemOf A p l D) (ends : ChildEndMasks A D b)
    (bl : b ≤ l) (cb : c < b) (pb : b ∣ p)
    (bounds : CellsSec.Obeys b (lowerEnd D c) (upperEnd D) D) {k : ℕ} (hk : k ≤ l) (ℓ : Label) :
    lowerEnd A c ℓ ((p + k) % b) ≤ upperEnd A ℓ (p + k) ∧
      upperEnd A ℓ (p + k) ≤ upperEnd A ℓ ((p + k) % b) := by
  let r := k % b
  have rB : r < b := Nat.mod_lt _ (by omega)
  have mr : (p + k) % b = r := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd pb, zero_add, Nat.mod_mod]
  have s := I.span_eq
  have top := I.lt_span
  have bit : ∀ m ≤ b - 1, upperEnd A ℓ m = upperEnd D ℓ m := by
    intro m hm
    have one := label_eq_support hA ℓ (c := b - 1) (p := 0) hm (by omega)
    have two := label_eq_support I.connected ℓ (c := b - 1) (p := 0) hm (by omega)
    rw [zero_add] at one two
    have e := one.symm.trans ((Finset.ext_iff.mp ends.initial.symm (m, isInputLabel ℓ)).trans two)
    have a := CellsSec.support_binary hA ℓ (by omega : m ≤ span A)
    have d := CellsSec.support_binary I.connected ℓ (by omega : m ≤ span D)
    unfold upperEnd at e ⊢
    omega
  have low : lowerEnd A c ℓ r = lowerEnd D c ℓ r := by
    unfold lowerEnd
    by_cases rc : r ≤ c
    · simp only [ite_eq_left rc]
      -- Use membership in the complete *turned* initial mask at depth `c-r`.
      have z : (c - r, !isInputLabel ℓ) ∈ Caps.labels (rotate A) 0 c ↔
          (c - r, !isInputLabel ℓ) ∈ Caps.labels (rotate D) 0 c := by
        cases ℓ
        · simpa only [isInputLabel, Bool.not_false, Caps.mem_labels_true, zero_add,
            show c - r ≤ c by omega, show c - r ≤ b - 1 by omega, true_and] using
            Finset.ext_iff.mp ends.final.symm (c - r, true)
        · simpa only [isInputLabel, Bool.not_true, Caps.mem_labels_false, zero_add,
            show c - r ≤ c by omega, show c - r ≤ b - 1 by omega, true_and] using
            Finset.ext_iff.mp ends.final.symm (c - r, false)
      have vA := Caps.mem_labels_rotate hA (p := 0) (c := c) (i := c - r)
        (by omega) (by omega) (!isInputLabel ℓ)
      have vD := Caps.mem_labels_rotate I.connected (p := 0) (c := c) (i := c - r)
        (by omega) (by omega) (!isInputLabel ℓ)
      simp only [zero_add, Bool.not_not, show c - (c - r) = r by omega] at vA vD
      have a := label_eq_support hA ℓ (p := span A - c) rc (by omega)
      have d := label_eq_support I.connected ℓ (p := span D - c) rc (by omega)
      have u := a.symm.trans ((not_iff_not.mp (vA.symm.trans (z.trans vD))).trans d)
      have aa := CellsSec.support_binary hA ℓ (by omega : span A - c + r ≤ span A)
      have dd := CellsSec.support_binary I.connected ℓ (by omega : span D - c + r ≤ span D)
      unfold upperEnd at u ⊢
      omega
    · simp only [ite_eq_right rc]
      exact bit r (by omega)
  have u := bounds ℓ k (by omega)
  change lowerEnd D c ℓ r ≤ upperEnd D ℓ k ∧ upperEnd D ℓ k ≤ upperEnd D ℓ r at u
  have actual : upperEnd A ℓ (p + k) = upperEnd D ℓ k := by
    cases ℓ
    · simp [upperEnd, support, I.wordX_eq k hk]
    · simp [upperEnd, support, I.wordY_eq k hk]
  rwa [mr, actual, low, bit r (by omega)]

/-- A chart on the original word once each actual period is covered by the two ordered head
bounds and the stationary slab flags. This is the last step of the grid-part-zero induction;
`uncovered_head_bounds`, `uncovered_slab_from_post`, and `child_bounds_on_parent` have precisely
these bounds as their outputs. -/
theorem chart_from_piece_flags (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (heads : ∀ j, j * W.b + W.ρ ≤ W.N →
      Caps.labels W.F (W.N - W.ρ) W.ρ ⊆ Caps.labels W.F (j * W.b) W.ρ ∧
        Caps.labels W.F (j * W.b) W.ρ ⊆ Caps.labels W.F 0 W.ρ)
    (slabs : ∀ j r, W.ρ < r → r < W.b → j * W.b + r ≤ W.N →
      wordX W.F (j * W.b + r) = wordX W.F r ∧ wordY W.F (j * W.b + r) = wordY W.F r) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf W.F ∧ χ.period = W.b := by
  have hS := W.pair.span_left
  have b0 : 0 < W.b := by have := W.two_le; omega
  have cN := Nat.mod_le W.N W.b
  rw [← W.rem] at cN
  have union := Y.head_reference
  have bnd := (heads 0 (by simpa using cN)).1
  rw [zero_mul] at bnd
  have free := two_free_end_masks (b := W.b) W.pair.left (c := W.ρ) (by omega)
    (by simpa only [hS] using bnd) (by rw [hS, union.2.2.1])
  refine CellsSec.exists_chart_of_obeys W.pair.left W.two_le
    ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by have := W.room; omega)) free ?_
  intro ℓ k kN
  let r := k % W.b
  let p := k / W.b * W.b
  have kp : p + r = k := Nat.div_add_mod' k W.b
  have rB := Nat.mod_lt k b0
  change lowerEnd W.F W.ρ ℓ r ≤ upperEnd W.F ℓ k ∧
    upperEnd W.F ℓ k ≤ upperEnd W.F ℓ r
  by_cases rc : r ≤ W.ρ
  · have div : k / W.b ≤ W.N / W.b := Nat.div_le_div_right (by omega)
    have mul := Nat.mul_le_mul_right W.b div
    have n := Nat.div_add_mod' W.N W.b
    rw [← W.rem] at n
    have pfit : p + W.ρ ≤ W.N := by dsimp [p]; omega
    have inclusions := heads (k / W.b) pfit
    have lo := label_eq_support W.pair.left ℓ (p := W.N - W.ρ) rc (by omega)
    have cur := label_eq_support W.pair.left ℓ (p := p) rc (by omega)
    have up := label_eq_support W.pair.left ℓ (p := 0) rc (by omega)
    rw [kp] at cur
    rw [zero_add] at up
    simp only [lowerEnd, rc, ite_true, hS]
    have bot : upperEnd W.F ℓ (W.N - W.ρ + r) = 1 → upperEnd W.F ℓ k = 1 :=
      fun e => cur.mp (inclusions.1 (lo.mpr e))
    have top : upperEnd W.F ℓ k = 1 → upperEnd W.F ℓ r = 1 :=
      fun e => up.mp (inclusions.2 (cur.mpr e))
    have a := CellsSec.support_binary W.pair.left ℓ (by omega : W.N - W.ρ + r ≤ span W.F)
    have b := CellsSec.support_binary W.pair.left ℓ kN
    have d := CellsSec.support_binary W.pair.left ℓ (by omega : r ≤ span W.F)
    unfold upperEnd at bot top ⊢
    omega
  · have w := slabs (k / W.b) r (by omega) rB (by change p + r ≤ W.N; omega)
    change wordX W.F (p + r) = wordX W.F r ∧ wordY W.F (p + r) = wordY W.F r at w
    rw [kp] at w
    have same : upperEnd W.F ℓ k = upperEnd W.F ℓ r := by
      cases ℓ <;> simp [upperEnd, support, w.1, w.2]
    simp [lowerEnd, rc, same]

/-- The active-cover step, now with both individual low gauges and actual end masks of each
shorter child available to the length induction. -/
theorem gauged_contact_at_pitch (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (X : ZeroGridLive W.pair.turn φ W.b W.ρ ε L Φ) {x : ℕ}
    (active : diagList (ent W.pair.turn.xM) (W.N - W.ρ) x ≠ 0) :
    RetainedContact W.pair.turn x W.ρ ∨
      ∃ a e, W.pair.turn.Covers x W.ρ a e ∧ e - a < W.N ∧ W.b ∣ a ∧
        ∃ P Q, ∃ M : Matched (D := P) (D' := Q) W.pair.turn a (e - a),
          ChildEndMasks W.F P W.b ∧ ChildEndMasks (rotate W.G) Q W.b ∧
            (∀ i s, i + s < e - a - ε → ent M.coequal.xM i s ≠ 0 → L ∣ i ∧ L ∣ s) ∧
            (∀ j, 0 < j → j < W.b →
              coeff j (M.left.nu W.pair.turn.left) = 0 ∧ coeff j (M.left.mu W.pair.turn.left) = 0 ∧
              coeff j (M.right.nu W.pair.turn.right) = 0 ∧
              coeff j (M.right.mu W.pair.turn.right) = 0) := by
  rcases grid_part_zero_contact_at_pitch W Y X active with free |
    ⟨a, e, C, big, short, ah, eh, kh, P, Q, M⟩
  · exact Or.inl free
  · have ax := C.2.2.1
    have xe := C.2.2.2
    have hL : 0 < L := by
      have cN := Nat.mod_le W.N W.b
      rw [← W.rem] at cN
      have xa := (X.active_support cN Y.zero Y.one Y.flat active).1
      have x0 : 0 < x := by
        by_contra no
        have eq : x = 0 := by omega
        exact active (eq ▸ W.pair.turn.diagList_zero (by omega))
      exact Nat.pos_of_dvd_of_pos xa x0
    have bL := Nat.le_of_dvd hL X.grid
    obtain ⟨mF, mG, paid⟩ := matched_child_at_pitch W Y X active M ah
      (by simpa only [Nat.add_sub_of_le (show a ≤ e by omega)] using eh)
      kh (by omega) ax (by omega)
    have margins : L ∣ W.N - (e - a) := by
      have eN := C.2.1
      rw [show W.N - (e - a) = a + (W.N - e) by omega]
      exact dvd_add ah eh
    have old := matched_child_older_axes M X margins (by omega) Y.zero Y.one Y.flat
      (fun j hj jb => (paid j hj jb).1) (fun j hj jb => (paid j hj jb).2.1)
    exact Or.inr ⟨a, e, C, short, X.grid.trans ah, P, Q, M, mF, mG, old, paid⟩

/-- An actual uncovered head is compared to the initial fragment in each orientation. This
stores the positive visible entries only, not an assumed equality of whole inverse squares. -/
structure UncoveredHeadTest {A : Diagram} (hA : IsConnectedSkew A) (sA : span A = N)
    (p c : ℕ) : Prop where
  left : IsCut A (p - 1)
  right : IsCut A (p + c)
  front : ∀ i j, 0 < i → i ≤ j → j ≤ c →
    LastColumn.kernelEntry hA sA (p + i) (p + j) = LastColumn.kernelEntry hA sA i j
  back : ∀ i j, 0 < i → i ≤ j → j ≤ c →
    LastColumn.kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans sA)
      (N - (p + c) + i) (N - (p + c) + j) =
    LastColumn.kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans sA) i j

/-- A whole uncovered slab is compared in the same ambient units to the genuine post slab. -/
structure UncoveredSlabTest {A : Diagram} (hA : IsConnectedSkew A) (sA : span A = N)
    (p b c : ℕ) : Prop where
  left : IsCut A (p + c)
  right : IsCut A (p + b - 1)
  upper : ∀ i j, c < i → i ≤ j → j < b →
    LastColumn.kernelEntry hA sA (p + i) (p + j) =
      LastColumn.kernelEntry hA sA (b + i) (b + j)

/-- A whole piece retained inside a strictly shorter genuine child. `ordered` is the result
returned by the recursive call on that child, using its own end masks. -/
structure OrderedChild {A : Diagram} (hA : IsConnectedSkew A) (b c s e : ℕ) where
  word : Diagram
  start : ℕ
  width : ℕ
  item : ItemOf A start width word
  fit : b ≤ width
  phase : b ∣ start
  covers_left : start ≤ s
  covers_right : e ≤ start + width
  masks : ChildEndMasks A word b
  ordered : CellsSec.Obeys b (lowerEnd word c) (upperEnd word) word

/-- A child with its inductively ordered labels pays for each actual position of the whole
piece in the parent, with the parent's own two end masks. -/
theorem OrderedChild.bounds_at {A : Diagram} {hA : IsConnectedSkew A} {s e : ℕ}
    (C : OrderedChild hA b c s e) (cb : c < b) {k : ℕ} (sk : s ≤ k) (ke : k ≤ e) (ℓ : Label) :
    lowerEnd A c ℓ (k % b) ≤ upperEnd A ℓ k ∧ upperEnd A ℓ k ≤ upperEnd A ℓ (k % b) := by
  have z := child_bounds_on_parent hA C.item C.masks C.fit cb C.phase C.ordered
    (k := k - C.start) (by have := C.covers_left; have := C.covers_right; omega) ℓ
  rwa [Nat.add_sub_of_le (C.covers_left.trans sk)] at z

private theorem label_inclusions_of_bounds {A : Diagram} (hA : IsConnectedSkew A) {p : ℕ}
    (pN : p + c ≤ span A)
    (ordered : ∀ ℓ r, r ≤ c →
      lowerEnd A c ℓ r ≤ upperEnd A ℓ (p + r) ∧ upperEnd A ℓ (p + r) ≤ upperEnd A ℓ r) :
    Caps.labels A (span A - c) c ⊆ Caps.labels A p c ∧
      Caps.labels A p c ⊆ Caps.labels A 0 c := by
  have both : ∀ ℓ r, r ≤ c →
      ((r, isInputLabel ℓ) ∈ Caps.labels A (span A - c) c →
        (r, isInputLabel ℓ) ∈ Caps.labels A p c) ∧
      ((r, isInputLabel ℓ) ∈ Caps.labels A p c → (r, isInputLabel ℓ) ∈ Caps.labels A 0 c) := by
    intro ℓ r rc
    have low := label_eq_support hA ℓ (p := span A - c) rc (by omega)
    have mid := label_eq_support hA ℓ (p := p) rc (by omega)
    have hi := label_eq_support hA ℓ (p := 0) rc (by omega)
    rw [zero_add] at hi
    rw [low, mid, hi]
    have o := ordered ℓ r rc
    simp only [lowerEnd, ite_eq_left rc] at o
    have a := CellsSec.support_binary hA ℓ (by omega : p + r ≤ span A)
    have b := CellsSec.support_binary hA ℓ (by omega : r ≤ span A)
    unfold upperEnd at o ⊢
    exact ⟨fun h => by omega, fun h => by omega⟩
  constructor
  · rintro ⟨r, flag⟩ m
    have rc := Caps.le_of_mem_labels m
    cases flag
    · exact (both .X r rc).1 m
    · exact (both .Y r rc).1 m
  · rintro ⟨r, flag⟩ m
    have rc := Caps.le_of_mem_labels m
    cases flag
    · exact (both .X r rc).2 m
    · exact (both .Y r rc).2 m

/-- The grid-part-zero length step at `t = b`: a whole head or slab either receives the
inductively ordered bounds from one genuine shorter child, or is tested on its actual
uncovered window. The two possibilities are selected per piece, not per matrix entry. -/
theorem chart_at_pitch_of_ordered_children (W : WindowData)
    (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (heads : ∀ j, 0 < j → j * W.b + W.ρ < W.N →
      UncoveredHeadTest W.pair.left W.pair.span_left (j * W.b) W.ρ ∨
        Nonempty (OrderedChild W.pair.left W.b W.ρ (j * W.b) (j * W.b + W.ρ)))
    (slabs : ∀ j, 2 ≤ j → (j + 1) * W.b - 1 < W.N →
      UncoveredSlabTest W.pair.left W.pair.span_left (j * W.b) W.b W.ρ ∨
        Nonempty (OrderedChild W.pair.left W.b W.ρ (j * W.b + W.ρ + 1) ((j + 1) * W.b - 1))) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf W.F ∧ χ.period = W.b := by
  obtain ⟨-, hard⟩ := window_at_pitch W Y
  have R := hard W.F (Or.inl rfl)
  have Rt := hard (rotate W.F) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨upper, lower, -⟩ := Y.head_reference
  have bound : Caps.labels W.F (W.N - W.ρ) W.ρ ⊆ Caps.labels W.F 0 W.ρ :=
    lower ▸ upper ▸ inter_subset_left.trans subset_union_left
  have b0 : 0 < W.b := by have := W.two_le; omega
  have span := W.pair.span_left
  have hv : ∀ k r, r < W.b → (k * W.b + r) % W.b = r := fun k r rb => by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rb]
  refine chart_from_piece_flags W Y (fun j fit => ?_) (fun j r cr rb fit => ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [zero_mul]
      exact ⟨bound, Subset.rfl⟩
    rcases fit.lt_or_eq with lt | eq
    · rcases heads j j0 lt with T | haveChild
      · exact uncovered_head_bounds W.pair.left span
          (Nat.mul_pos j0 b0) T.left T.right R.cut_initial Rt.cut_initial T.front T.back
      · obtain ⟨C⟩ := haveChild
        rw [← span]
        refine label_inclusions_of_bounds W.pair.left (by omega) fun ℓ r rc => ?_
        have v := C.bounds_at Y.narrow (k := j * W.b + r) (by omega) (by omega) ℓ
        rwa [hv _ _ (rc.trans_lt Y.narrow)] at v
    · rw [show j * W.b = W.N - W.ρ by omega]
      exact ⟨Subset.rfl, bound⟩
  · rcases j with _ | j
    · simp
    rcases j with _ | j
    · simpa only [Nat.zero_add, Nat.one_mul] using R.post r cr rb
    have rem := Nat.div_add_mod' W.N W.b
    rw [← W.rem] at rem
    have jt : j + 1 + 1 < W.N / W.b := by
      by_contra no
      have le := Nat.mul_le_mul_right W.b (not_lt.mp no)
      omega
    have next : (j + 1 + 1 + 1) * W.b ≤ (W.N / W.b) * W.b :=
      Nat.mul_le_mul_right W.b (by omega)
    rcases slabs (j + 1 + 1) (by omega) (by omega) with T | haveChild
    · exact uncovered_slab_from_post W.pair.left span R Y.narrow T.left T.right
        T.upper r cr rb
    · obtain ⟨C⟩ := haveChild
      have eq : ∀ ℓ, upperEnd W.F ℓ ((j + 1 + 1) * W.b + r) = upperEnd W.F ℓ r := by
        intro ℓ
        have v := C.bounds_at Y.narrow (k := (j + 1 + 1) * W.b + r) (by omega)
          (by
            rw [show (j + 1 + 1 + 1) * W.b = (j + 1 + 1) * W.b + W.b by
              rw [Nat.add_mul, one_mul]]
            omega) ℓ
        rw [hv _ _ rb, lowerEnd, ite_eq_right (not_le.mpr cr)] at v
        exact le_antisymm v.2 v.1
      have xx := eq .X
      have yy := eq .Y
      simp only [upperEnd, support] at xx yy
      exact ⟨by omega, yy⟩

/-- Exterior closure when there are no children and the retained comparisons are already paid. -/
theorem chart_at_pitch_of_exterior_tests (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (heads : ∀ j, 0 < j → j * W.b + W.ρ < W.N →
      UncoveredHeadTest W.pair.left W.pair.span_left (j * W.b) W.ρ)
    (slabs : ∀ j, 2 ≤ j → (j + 1) * W.b - 1 < W.N →
      UncoveredSlabTest W.pair.left W.pair.span_left (j * W.b) W.b W.ρ) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf W.F ∧ χ.period = W.b :=
  chart_at_pitch_of_ordered_children W Y (fun j p q => Or.inl (heads j p q))
    (fun j p q => Or.inl (slabs j p q))

end SkewExistenceAyb.ShortReturn
