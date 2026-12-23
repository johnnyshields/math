/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersSigned

/-!
# Normalization of retained border entries

The sign in a sorted minor is independent of its entries. Perturbing the retained
corner therefore identifies the sign of a localized border from its cofactor.
-/

namespace SkewRestorationClock.Windows

open Finset Matrix

variable {R : Type*} [CommRing R]

/-- The sorting sign is common to all arrays indexed by the same two lists. -/
theorem bd_uniform_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Finset ℕ)
    (rr cc : ι → ℕ) (hr : Function.Injective rr) (hc : Function.Injective cc)
    (hrS : ∀ i, rr i ∈ S) (hcT : ∀ i, cc i ∈ T) (hSc : S.card = Fintype.card ι)
    (hTc : T.card = Fintype.card ι) :
    ∃ s : ℤˣ, ∀ m : ℕ → ℕ → R,
      bd m S T = (s : R) * (Matrix.of fun i j => m (rr i) (cc j)).det := by
  let U : ℕ → ℕ → MvPolynomial (ℕ × ℕ) ℤ := fun i j => MvPolynomial.X (i, j)
  obtain ⟨s, hs⟩ := bd_eq_sign_mul_det U S T rr cc hr hc hrS hcT hSc hTc
  refine ⟨s, fun m => ?_⟩
  let E := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij : ℕ × ℕ => m ij.1 ij.2)
  have h := congrArg E hs
  rw [map_bd, map_mul, RingHom.map_det] at h
  have hE (i j : ℕ) : E (U i j) = m i j := by simp [E, U]
  simp only [map_intCast, RingHom.mapMatrix_apply] at h
  have hm : (Matrix.of fun i j => U (rr i) (cc j)).map E =
      (Matrix.of fun i j => m (rr i) (cc j)) := by
    ext i j
    exact hE _ _
  rw [hm] at h
  simpa only [hE] using h

/-- Add one to a single entry of a letter array. -/
def bump (m : ℕ → ℕ → R) (e a : ℕ) : ℕ → ℕ → R :=
  fun i j => m i j + if i = e ∧ j = a then 1 else 0

private theorem bump_outside (m : ℕ → ℕ → R) (S T : Finset ℕ) (e a : ℕ)
    (h : e ∉ S ∨ a ∉ T) : bd (bump m e a) S T = bd m S T := by
  classical
  by_cases hc : S.card = T.card
  · rw [bd_eq_det _ rfl hc.symm, bd_eq_det _ rfl hc.symm]
    congr 1
    ext i j
    simp only [Matrix.of_apply, bump]
    have hn : ¬ (S.orderEmbOfFin rfl i = e ∧ T.orderEmbOfFin hc.symm j = a) := by
      rintro ⟨he, ha⟩
      exact h.elim (fun h => h (he ▸ Finset.orderEmbOfFin_mem S rfl i))
        (fun h => h (ha ▸ Finset.orderEmbOfFin_mem T hc.symm j))
    rw [ite_eq_right hn, add_zero]
  · rw [bd_of_card_ne _ hc, bd_of_card_ne _ hc]

private theorem det_update_entry {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    (A.updateRow i (A i + Pi.single j 1)).det = A.det +
      (-1) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix i.succAbove j.succAbove).det := by
  classical
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  let B := A.updateRow i (Pi.single j 1)
  change B.det = _
  rw [Matrix.det_succ_row B i, Finset.sum_eq_single j]
  · have hsub : B.submatrix i.succAbove j.succAbove = A.submatrix i.succAbove j.succAbove := by
      ext k l
      simp [B]
    simp [B, hsub]
  · intro k _ hk
    simp [B, Pi.single_eq_of_ne hk]
  · simp

private theorem bd_extreme_det (m : ℕ → ℕ → R) {W W' : Finset ℕ} {n e a : ℕ}
    (hW : W.card = n) (hW' : W'.card = n)
    (he : ∀ w ∈ W, w < e) (ha : ∀ w ∈ W', a < w) :
    bd m (insert e W) (insert a W') = (Matrix.of fun (i j : Fin (n + 1)) =>
      m (Fin.snoc (α := fun _ => ℕ) (W.orderEmbOfFin hW) e i)
        (Fin.cons (α := fun _ => ℕ) a (W'.orderEmbOfFin hW') j)).det := by
  classical
  let rr : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) (W.orderEmbOfFin hW) e
  let cc : Fin (n + 1) → ℕ := Fin.cons (α := fun _ => ℕ) a (W'.orderEmbOfFin hW')
  have hrr : univ.image rr = insert e W := by
    ext w
    change w ∈ (↑(univ.image rr) : Set ℕ) ↔ w ∈ (↑(insert e W) : Set ℕ)
    rw [coe_image, coe_univ, Set.image_univ]
    simp [rr, Fin.range_snoc, Finset.range_orderEmbOfFin]
  have hcc : univ.image cc = insert a W' := by
    ext w
    change w ∈ (↑(univ.image cc) : Set ℕ) ↔ w ∈ (↑(insert a W') : Set ℕ)
    rw [coe_image, coe_univ, Set.image_univ]
    simp [cc, Fin.range_cons, Finset.range_orderEmbOfFin]
  rw [← hrr, ← hcc, bd_of_enum m rr cc]
  · exact strictMono_snoc _ _ (W.orderEmbOfFin hW).strictMono
      (fun i => he _ (Finset.orderEmbOfFin_mem W hW i))
  · exact strictMono_cons _ _ (W'.orderEmbOfFin hW').strictMono
      (fun i => ha _ (Finset.orderEmbOfFin_mem W' hW' i))

/-- The cofactor of a new last row and first column, in the local sorted minor. -/
theorem bd_bump_extreme (m : ℕ → ℕ → R) {W W' : Finset ℕ} {n e a : ℕ}
    (hW : W.card = n) (hW' : W'.card = n)
    (he : ∀ w ∈ W, w < e) (ha : ∀ w ∈ W', a < w) :
    bd (bump m e a) (insert e W) (insert a W') =
      bd m (insert e W) (insert a W') + (-1) ^ n * bd m W W' := by
  classical
  rw [bd_extreme_det _ hW hW' he ha, bd_extreme_det _ hW hW' he ha, bd_eq_det m hW hW']
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j =>
    m (Fin.snoc (α := fun _ => ℕ) (W.orderEmbOfFin hW) e i)
      (Fin.cons (α := fun _ => ℕ) a (W'.orderEmbOfFin hW') j)
  have hA : (Matrix.of fun (i j : Fin (n + 1)) =>
      bump m e a (Fin.snoc (α := fun _ => ℕ) (W.orderEmbOfFin hW) e i)
        (Fin.cons (α := fun _ => ℕ) a (W'.orderEmbOfFin hW') j)) =
        A.updateRow (Fin.last n) (A (Fin.last n) + Pi.single 0 1) := by
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.cases with
      | zero => simp [A, bump]
      | succ j =>
        have hne := ne_of_gt (ha _ (Finset.orderEmbOfFin_mem W' hW' j))
        simp [A, bump, hne]
    | cast i =>
      have hne := ne_of_lt (he _ (Finset.orderEmbOfFin_mem W hW i))
      simp [A, bump, hne, Fin.castSucc_ne_last]
  rw [hA, det_update_entry]
  simp only [Fin.val_last, Fin.val_zero, Nat.add_zero, Fin.succAbove_last, Fin.succAbove_zero]
  have hs : A.submatrix Fin.castSucc Fin.succ = (Matrix.of fun i j =>
      m (W.orderEmbOfFin hW i) (W'.orderEmbOfFin hW' j)) := by
    ext i j
    simp [A]
  rw [hs]

/-- The bordered array with the extra row and column both appended after the eliminated square. -/
noncomputable def appendBorder (m : ℕ → ℕ → R) (Qr Qc : Finset ℕ)
    (hQ : Qr.card = Qc.card) (e a : ℕ) : Matrix (Fin (Qr.card + 1)) (Fin (Qr.card + 1)) R :=
  Matrix.of fun i j =>
    m (Fin.snoc (α := fun _ => ℕ) (Qr.orderEmbOfFin rfl) e i)
      (Fin.snoc (α := fun _ => ℕ) (Qc.orderEmbOfFin hQ.symm) a j)

private theorem snoc_enum_mem {S : Finset ℕ} {n x : ℕ} (hs : S.card = n) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => ℕ) (S.orderEmbOfFin hs) x i ∈ insert x S := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    simpa only [Fin.snoc_castSucc] using mem_insert_of_mem (orderEmbOfFin_mem S hs i)

private theorem snoc_enum_injective {S : Finset ℕ} {n x : ℕ} (hs : S.card = n) (hx : x ∉ S) :
    Function.Injective (Fin.snoc (α := fun _ => ℕ) (S.orderEmbOfFin hs) x) := by
  intro i j h
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact (hx (h ▸ orderEmbOfFin_mem S hs j)).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
      exact (hx (h ▸ orderEmbOfFin_mem S hs i)).elim
    | cast j =>
      simp only [Fin.snoc_castSucc] at h
      rw [(S.orderEmbOfFin hs).injective h]

/-- Reindexing an appended minor changes it by a sign independent of the letter array. -/
theorem bd_append_sign (Qr Qc : Finset ℕ) (hQ : Qr.card = Qc.card) {e a : ℕ}
    (he : e ∉ Qr) (ha : a ∉ Qc) :
    ∃ s : ℤˣ, ∀ m : ℕ → ℕ → R,
      bd m (insert e Qr) (insert a Qc) = (s : R) * (appendBorder m Qr Qc hQ e a).det :=
  bd_uniform_sign _ _ _ _ (snoc_enum_injective rfl he) (snoc_enum_injective hQ.symm ha)
    (snoc_enum_mem rfl) (snoc_enum_mem hQ.symm)
    (by simp [card_insert_of_notMem he]) (by simp [card_insert_of_notMem ha, hQ])

private theorem append_bump (m : ℕ → ℕ → R) (Qr Qc : Finset ℕ)
    (hQ : Qr.card = Qc.card) {e a : ℕ} (he : e ∉ Qr) (ha : a ∉ Qc) :
    (appendBorder (bump m e a) Qr Qc hQ e a).det =
      (appendBorder m Qr Qc hQ e a).det + bd m Qr Qc := by
  classical
  let A := appendBorder m Qr Qc hQ e a
  let j₀ := Fin.last Qr.card
  have hA : appendBorder (bump m e a) Qr Qc hQ e a =
      A.updateRow j₀ (A j₀ + Pi.single j₀ 1) := by
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [appendBorder, A, bump, j₀]
      | cast j =>
        have hn : Qc.orderEmbOfFin hQ.symm j ≠ a :=
          fun h => ha (h ▸ orderEmbOfFin_mem Qc hQ.symm j)
        simp [appendBorder, A, bump, j₀, hn, Fin.castSucc_ne_last]
    | cast i =>
      have hn : Qr.orderEmbOfFin rfl i ≠ e := fun h => he (h ▸ orderEmbOfFin_mem Qr rfl i)
      simp [appendBorder, A, bump, j₀, hn, Fin.castSucc_ne_last]
  rw [hA, det_update_entry, bd_eq_det m rfl hQ.symm]
  have hs : (-1 : R) ^ ((j₀ : ℕ) + (j₀ : ℕ)) = 1 := by rw [← two_mul, pow_mul]; simp
  rw [hs, one_mul]
  have hsub : A.submatrix j₀.succAbove j₀.succAbove = (Matrix.of fun i j =>
      m (Qr.orderEmbOfFin rfl i) (Qc.orderEmbOfFin hQ.symm j)) := by
    ext i j
    simp [A, appendBorder, j₀]
  rw [hsub]

/-- The appended determinant divided by the eliminated determinant is the local
monic, normalized by the cofactor of the local extreme. -/
theorem appended_local_monic [IsDomain R] (m : ℕ → ℕ → R)
    (hm : ∀ i j, i < j → m i j = 0) {Qr Qc : Finset ℕ}
    (hQ : Qr.card = Qc.card) (hq : bd m Qr Qc ≠ 0)
    {a e : ℕ} (hae : a ≤ e) (he : e ∉ Qr) (ha : a ∉ Qc)
    (hba : Bal Qr Qc a) (hbe : Bal Qr Qc (e + 1)) :
    let Wr := window Qr a (e + 1)
    let Wc := window Qc a (e + 1)
    (appendBorder m Qr Qc hQ e a).det * ((-1) ^ Wr.card * bd m Wr Wc) =
      bd m Qr Qc * bd m (insert e Wr) (insert a Wc) := by
  classical
  let Wr := window Qr a (e + 1)
  let Wc := window Qc a (e + 1)
  let P := bd m (below Qr a) (below Qc a)
  let S := bd m (above Qr (e + 1)) (above Qc (e + 1))
  let I := bd m Wr Wc
  let Z := bd m (insert e Wr) (insert a Wc)
  let q := bd m Qr Qc
  let C : R := (-1) ^ Wr.card
  let T := (appendBorder m Qr Qc hQ e a).det
  let m' := bump m e a
  have hcut : a ≤ e + 1 := by omega
  have hcard : (insert e Qr).card = (insert a Qc).card := by
    rw [card_insert_of_notMem he, card_insert_of_notMem ha, hQ]
  have hb1 := BorderData.bal_insert_le hae le_rfl hba
  have hb2 := BorderData.bal_insert_lt (by omega : e < e + 1) (by omega : a < e + 1) he ha hbe
  have hm' : ∀ i j, i < j → m' i j = 0 := by
    intro i j hij
    simp [m', bump, hm i j hij, show ¬ (i = e ∧ j = a) by omega]
  have hW : Wc.card = Wr.card := by
    have h1 := card_below_add_window Qr hcut
    have h2 := card_below_add_window Qc hcut
    unfold Bal at hba hbe
    dsimp [Wr, Wc]
    omega
  have her : ∀ x ∈ Wr, x < e := by
    intro x hx
    simp only [Wr, window, above, mem_filter] at hx
    have hne : x ≠ e := fun h => he (h ▸ hx.1.1)
    omega
  have hac : ∀ x ∈ Wc, a < x := by
    intro x hx
    simp only [Wc, window, above, mem_filter] at hx
    have hne : x ≠ a := fun h => ha (h ▸ hx.1.1)
    omega
  have hcq : q = P * (I * S) := bd_cut3 m hm Qr Qc hcut hQ hba hbe
  have hφ : bd m (insert e Qr) (insert a Qc) = P * (Z * S) := by
    rw [bd_cut3 m hm _ _ hcut hcard hb1 hb2, below_insert_of_le hae,
      below_insert_of_le le_rfl, above_insert_of_lt (by omega : e < e + 1),
      above_insert_of_lt (by omega : a < e + 1), window_insert_row hae, window_insert_col hae]
  have hφ' : bd m' (insert e Qr) (insert a Qc) = P * ((Z + C * I) * S) := by
    rw [bd_cut3 m' hm' _ _ hcut hcard hb1 hb2, below_insert_of_le hae,
      below_insert_of_le le_rfl, above_insert_of_lt (by omega : e < e + 1),
      above_insert_of_lt (by omega : a < e + 1), window_insert_row hae, window_insert_col hae,
      bd_bump_extreme m rfl hW her hac,
      bump_outside m _ _ e a (Or.inl (by simp [below, not_lt.mpr hae])),
      bump_outside m _ _ e a (Or.inl (by simp [above]))]
  obtain ⟨s, hs⟩ := bd_append_sign (R := R) Qr Qc hQ he ha
  rw [hs m] at hφ
  rw [hs m', append_bump m Qr Qc hQ he ha] at hφ'
  change (s : R) * (T + q) = P * ((Z + C * I) * S) at hφ'
  change (s : R) * T = P * (Z * S) at hφ
  have hsign : (s : R) = C := by
    apply mul_right_cancel₀ hq
    change (s : R) * q = C * q
    rw [hcq] at hφ' ⊢
    linear_combination hφ' - hφ
  change T * (C * I) = q * Z
  rw [hsign] at hφ
  rw [hcq]
  linear_combination I * hφ

section Elimination

variable {r : ℕ} {Qr Qc : Finset ℕ} (hQ : Qr.card = Qc.card)
  (b a : Fin (r + 1) → ℕ)

/-- The cleared Schur complement, with a common denominator `bd m Qr Qc`. -/
noncomputable def borderNumerators (m : ℕ → ℕ → R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun i j => (appendBorder m Qr Qc hQ (b i) (a j)).det

private theorem append_fromBlocks (m : ℕ → ℕ → R) (e c : ℕ) :
    (appendBorder m Qr Qc hQ e c).det =
      (fromBlocks (Matrix.of fun i j => m (Qr.orderEmbOfFin rfl i) (Qc.orderEmbOfFin hQ.symm j))
        (Matrix.of fun i (_ : Unit) => m (Qr.orderEmbOfFin rfl i) c)
        (Matrix.of fun (_ : Unit) j => m e (Qc.orderEmbOfFin hQ.symm j))
        (Matrix.of fun (_ : Unit) (_ : Unit) => m e c)).det := by
  let E : (Fin Qr.card ⊕ Unit) ≃ Fin (Qr.card + 1) :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  rw [← Matrix.det_submatrix_equiv_self E]
  congr 1
  have he1 (i : Fin Qr.card) : E (.inl i) = i.castSucc := rfl
  have he2 (i : Unit) : E (.inr i) = Fin.last Qr.card := by
    cases i
    exact Fin.ext (by simp [E, finSumFinEquiv_apply_right])
  apply Matrix.ext
  rintro (i | i) (j | j) <;> simp [appendBorder, he1, he2]

/-- Sylvester reindexing preserves one common sign as the letter array varies. -/
theorem borderNumerators_det [IsDomain R] (hb : Function.Injective b) (ha : Function.Injective a)
    (hbQ : ∀ i, b i ∉ Qr) (haQ : ∀ i, a i ∉ Qc) :
    ∃ σ : ℤˣ, ∀ m : ℕ → ℕ → R, bd m Qr Qc ≠ 0 →
      (σ : R) * (borderNumerators hQ b a m).det =
        (bd m Qr Qc) ^ r * bd m (Qr ∪ univ.image b) (Qc ∪ univ.image a) := by
  classical
  let u := Qr.orderEmbOfFin rfl
  let v := Qc.orderEmbOfFin hQ.symm
  have hu (x) : u x ∈ Qr := orderEmbOfFin_mem Qr rfl x
  have hv (x) : v x ∈ Qc := orderEmbOfFin_mem Qc hQ.symm x
  have hr : Function.Injective (Sum.elim u b) :=
    Function.Injective.sumElim u.injective hb (fun x y h => hbQ y (h ▸ hu x))
  have hc : Function.Injective (Sum.elim v a) :=
    Function.Injective.sumElim v.injective ha (fun x y h => haQ y (h ▸ hv x))
  obtain ⟨σ, hσ⟩ := bd_uniform_sign (R := R) (Qr ∪ univ.image b) (Qc ∪ univ.image a)
    (Sum.elim u b) (Sum.elim v a) hr hc
    (by
      rintro (x | x)
      · exact mem_union_left _ (hu x)
      · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by
      rintro (x | x)
      · exact mem_union_left _ (hv x)
      · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by
      rw [card_union_of_disjoint (disjoint_left.mpr (by
        intro x hx hy; obtain ⟨y, _, rfl⟩ := mem_image.1 hy; exact hbQ y hx)),
        card_image_of_injective _ hb]
      simp)
    (by
      rw [card_union_of_disjoint (disjoint_left.mpr (by
        intro x hx hy; obtain ⟨y, _, rfl⟩ := mem_image.1 hy; exact haQ y hx)),
        card_image_of_injective _ ha]
      simp [hQ])
  refine ⟨σ, fun m hq => ?_⟩
  let Q : Matrix (Fin Qr.card) (Fin Qr.card) R := Matrix.of fun i j => m (u i) (v j)
  let B : Matrix (Fin Qr.card) (Fin (r + 1)) R := Matrix.of fun i j => m (u i) (a j)
  let C : Matrix (Fin (r + 1)) (Fin Qr.card) R := Matrix.of fun i j => m (b i) (v j)
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun i j => m (b i) (a j)
  have hQd : Q.det = bd m Qr Qc := (bd_eq_det _ rfl hQ.symm).symm
  have hT : borderNumerators hQ b a m =
      (Matrix.of fun i j => (fromBlocks Q (Matrix.of fun x (_ : Unit) => B x j)
        (Matrix.of fun (_ : Unit) y => C i y)
        (Matrix.of fun (_ : Unit) (_ : Unit) => D i j)).det) := by
    ext i j
    exact append_fromBlocks hQ m (b i) (a j)
  have hF : (Matrix.of fun i j => m (Sum.elim u b i) (Sum.elim v a j)) =
      fromBlocks Q B C D := by
    ext (i | i) (j | j) <;> rfl
  rw [hT, sylvester_matrix Q B C D (hQd ▸ hq), hQd, hσ m, hF]
  ring

private theorem borderNumerators_corner_bump (m : ℕ → ℕ → R)
    (hb : Function.Injective b) (ha : Function.Injective a)
    (hbQ : ∀ i, b i ∉ Qr) (haQ : ∀ i, a i ∉ Qc) :
    borderNumerators hQ b a (bump m (b (Fin.last r)) (a 0)) =
      (borderNumerators hQ b a m).updateRow (Fin.last r)
        (borderNumerators hQ b a m (Fin.last r) + Pi.single 0 (bd m Qr Qc)) := by
  classical
  let j₀ := Fin.last r
  have hrow (i : Fin (r + 1)) (hi : i ≠ j₀) (j : Fin (r + 1)) :
      appendBorder (bump m (b j₀) (a 0)) Qr Qc hQ (b i) (a j) =
      appendBorder m Qr Qc hQ (b i) (a j) := by
    apply Matrix.ext
    intro k l
    have hn : Fin.snoc (α := fun _ => ℕ) (Qr.orderEmbOfFin rfl) (b i) k ≠ b j₀ := by
      induction k using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact fun hh => hi (hb hh)
      | cast k =>
        rw [Fin.snoc_castSucc]
        exact fun hh => hbQ j₀ (hh ▸ orderEmbOfFin_mem Qr rfl k)
    simp [appendBorder, bump, hn]
  have hcol (i j : Fin (r + 1)) (hj : j ≠ 0) :
      appendBorder (bump m (b j₀) (a 0)) Qr Qc hQ (b i) (a j) =
      appendBorder m Qr Qc hQ (b i) (a j) := by
    apply Matrix.ext
    intro k l
    have hn : Fin.snoc (α := fun _ => ℕ) (Qc.orderEmbOfFin hQ.symm) (a j) l ≠ a 0 := by
      induction l using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact fun hh => hj (ha hh)
      | cast l =>
        rw [Fin.snoc_castSucc]
        exact fun hh => haQ 0 (hh ▸ orderEmbOfFin_mem Qc hQ.symm l)
    simp [appendBorder, bump, hn]
  apply Matrix.ext
  intro i j
  by_cases hi : i = Fin.last r
  · subst i
    by_cases hj : j = 0
    · subst j
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_eq_same]
      exact append_bump m Qr Qc hQ (hbQ _) (haQ _)
    · rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
      exact congrArg Matrix.det (hcol _ _ hj)
  · rw [Matrix.updateRow_ne hi]
    exact congrArg Matrix.det (hrow i hi j)

/-- The retained matrix viewed in a field in which the eliminated determinant is invertible. -/
noncomputable def borderSchur {K : Type*} [Field K] (φ : R →+* K) (m : ℕ → ℕ → R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  (φ (bd m Qr Qc))⁻¹ • (borderNumerators hQ b a m).map φ

/-- Comparison with the parent normalized by its extreme cofactor. The sorting sign of
the parent cancels between the full determinant and its cofactor. -/
theorem border_parent_cleared [IsDomain R] {K : Type*} [Field K] (φ : R →+* K) (m : ℕ → ℕ → R)
    (hq : φ (bd m Qr Qc) ≠ 0) (hb : Function.Injective b) (ha : Function.Injective a)
    (hbQ : ∀ i, b i ∉ Qr) (haQ : ∀ i, a i ∉ Qc) (f : K)
    (hz : ∀ i j : Fin (r + 1), (i : ℕ) + 1 < j → borderSchur hQ b a φ m i j = 0)
    (hf : ∀ i : Fin r, borderSchur hQ b a φ m i.castSucc i.succ = f) :
    let M := bd m (Qr ∪ univ.image b) (Qc ∪ univ.image a)
    let M' := bd (bump m (b (Fin.last r)) (a 0)) (Qr ∪ univ.image b) (Qc ∪ univ.image a)
    (-1) ^ r * (borderSchur hQ b a φ m).det * φ (M' - M) = f ^ r * φ M := by
  classical
  let m' := bump m (b (Fin.last r)) (a 0)
  let q := bd m Qr Qc
  let W := borderSchur hQ b a φ m
  let W' := borderSchur hQ b a φ m'
  have hq' : bd m' Qr Qc = q := bump_outside m Qr Qc _ _ (Or.inl (hbQ _))
  obtain ⟨σ, hσ⟩ := borderNumerators_det (R := R) hQ b a hb ha hbQ haQ
  have hdet (M : ℕ → ℕ → R) (h : bd M Qr Qc = q) :
      φ (bd M (Qr ∪ univ.image b) (Qc ∪ univ.image a)) =
        (σ : K) * φ q * (borderSchur hQ b a φ M).det := by
    have hn : q ≠ 0 := fun he => hq (by rw [show bd m Qr Qc = q from rfl, he, map_zero])
    have hA := congrArg φ (hσ M (h ▸ hn))
    rw [map_mul, map_intCast, RingHom.map_det, RingHom.mapMatrix_apply, map_mul, map_pow, h] at hA
    have hmat : (borderNumerators hQ b a M).map φ =
        φ q • borderSchur hQ b a φ M := by
      rw [borderSchur, h, smul_smul, mul_inv_cancel₀ hq, one_smul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, pow_succ] at hA
    apply mul_left_cancel₀ (pow_ne_zero r hq)
    linear_combination -hA
  have hW' : W' = W.updateRow (Fin.last r) (W (Fin.last r) + Pi.single 0 1) := by
    unfold W' W borderSchur
    rw [hq', borderNumerators_corner_bump hQ b a m hb ha hbQ haQ]
    apply Matrix.ext
    intro i j
    by_cases hi : i = Fin.last r
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [q, hq, mul_add]
      · simp [q, Pi.single_eq_of_ne hj]
    · simp [q, Matrix.updateRow_ne hi]
  have hcof : W'.det = W.det + (-1) ^ r * f ^ r := by
    rw [hW', retained_corner_coefficient W f 1 hz hf, mul_one]
  change (-1) ^ r * W.det *
      φ (bd m' (Qr ∪ univ.image b) (Qc ∪ univ.image a) -
        bd m (Qr ∪ univ.image b) (Qc ∪ univ.image a)) =
    f ^ r * φ (bd m (Qr ∪ univ.image b) (Qc ∪ univ.image a))
  rw [map_sub, hdet m' hq', hdet m rfl, ← show W'.det = _ from rfl, hcof]
  have hsign : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by rw [← mul_pow]; simp
  linear_combination (W.det * (σ : K) * φ q * f ^ r) * hsign

end Elimination

end SkewRestorationClock.Windows
