/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SelectedPlacedCount
import SkewRestorationBash.OrdinaryWindowGate

/-!
# The determinant of the proper board below a square cut is a product of block determinants

The proper indices of a profile whose row (equivalently column) lies below a square cut form a
union of whole interior blocks, so the principal minor of the Jacobi--Trudi matrix on them is the
product of the determinants of those blocks.  A block whose determinant is divisible by the
selected prime has determinant equal to it, so the prime divides the minor to exactly the power
`r` equal to the number of native birth starts below the cut.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The principal minor on the indices below a square cut is a product of block determinants.** -/
theorem principal_det_final_segment {n : ℕ} (P : CornerGluing.Profile n) {L : ℤ}
    (hcut : ∀ k : Fin n, P.xi k.succ < L ↔ P.zeta k.castSucc < L) :
    (((jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).submatrix
      (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n) Subtype.val).det) =
      ∏ a ∈ (Finset.univ.filter fun k : Fin n => P.xi k.succ < L).image (interiorBlock P),
        ((jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).toSquareBlock
          (interiorBlock P) a).det := by
  classical
  set M := jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc) with hM
  set S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => P.xi k.succ < L with hS
  have hSsame : ∀ i j : Fin n, interiorBlock P i = interiorBlock P j → j ∈ S → i ∈ S := by
    intro i j hij hj
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hcut] at hj ⊢
    exact (same_block_same_side P L hcut hij).mpr hj
  have hbt := (interior_polynomial_blockTriangular P).submatrix
    (f := (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n))
  rw [hbt.det]
  have himg : (Finset.univ : Finset {k : Fin n // P.xi k.succ < L}).image
      ((interiorBlock P) ∘ Subtype.val) = S.image (interiorBlock P) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hS,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  rw [himg]
  apply Finset.prod_congr rfl
  intro a ha
  obtain ⟨j, hjS, hja⟩ := Finset.mem_image.mp ha
  let e : {s : {k : Fin n // P.xi k.succ < L} // interiorBlock P s.val = a} ≃
      {i : Fin n // interiorBlock P i = a} :=
    { toFun := fun s => ⟨s.1.1, s.2⟩
      invFun := fun i => ⟨⟨i.1, by
        have := hSsame i.1 j (i.2.trans hja.symm) hjS
        simpa [hS] using this⟩, i.2⟩
      left_inv := fun s => rfl
      right_inv := fun i => rfl }
  have := Matrix.det_submatrix_equiv_self e
    (M.toSquareBlock (interiorBlock P) a)
  rw [← this]
  rfl

section Multiplicity

variable {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}

/-- A block whose determinant the selected prime divides has that determinant equal to the prime. -/
theorem block_det_dvd_eq {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n)
    (h : cellSchur D hD.1 ∣
      ((jtMatrix (fun j : Fin n => P.xi j.succ) (fun j => P.zeta j.castSucc)).toSquareBlock
        (interiorBlock P) (interiorBlock P i)).det) :
    ((jtMatrix (fun j : Fin n => P.xi j.succ) (fun j => P.zeta j.castSucc)).toSquareBlock
      (interiorBlock P) (interiorBlock P i)).det = cellSchur D hD.1 := by
  rcases lt_or_eq_of_le (P.zeta_le_xi_succ i) with hlt | heq
  · rw [originalBlock_det_eq_cellSchur P i hlt]
    exact ((dvd_originalBlock_iff (hD := hD) P i hlt).mp h).symm
  · exact absurd h (not_dvd_originalEmptyBlock (hD := hD) P i heq.symm)

open Classical in
/-- A product of factors each either equal to a prime or not divisible by it is that prime to the
number of its equal factors times a factor not divisible by it. -/
theorem prod_prime_split {α : Type*} {R : Type*} [CommRing R] [IsDomain R]
    {π : R} (hπ : Prime π) (A : Finset α) (d : α → R)
    (hd : ∀ a ∈ A, π ∣ d a → d a = π) :
    ∃ K : R, ∏ a ∈ A, d a = π ^ (A.filter fun a => π ∣ d a).card * K ∧ ¬ π ∣ K := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, by simp, hπ.not_dvd_one⟩
  | insert a A ha ih =>
    obtain ⟨K, hK, hK'⟩ := ih (fun b hb => hd b (Finset.mem_insert_of_mem hb))
    by_cases hda : π ∣ d a
    · have he := hd a (Finset.mem_insert_self _ _) hda
      refine ⟨K, ?_, hK'⟩
      rw [Finset.prod_insert ha, hK, Finset.filter_insert, if_pos hda, Finset.card_insert_of_notMem
        (fun h => ha (Finset.mem_filter.mp h).1), he, pow_succ]
      ring
    · refine ⟨d a * K, ?_, fun h => ?_⟩
      · rw [Finset.prod_insert ha, hK, Finset.filter_insert, if_neg hda]
        ring
      · rcases hπ.dvd_or_dvd h with h1 | h1
        · exact hda h1
        · exact hK' h1

end Multiplicity

theorem interiorBlockLast_eq_of_label_eq {n : ℕ} (P : CornerGluing.Profile n) {i j : Fin n}
    (h : interiorBlock P i = interiorBlock P j) : interiorBlockLast P i = interiorBlockLast P j := by
  unfold interiorBlockLast
  congr 1
  exact interiorBlockFiber_eq_of_label_eq P h

section Count

variable {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}

open Classical in
/-- **The selected blocks below a square cut are counted by the native birth starts below it.** -/
theorem selected_blocks_below_card {n : ℕ} (P : CornerGluing.Profile n) {L : ℤ}
    (hcut : ∀ k : Fin n, P.xi k.succ < L ↔ P.zeta k.castSucc < L) :
    (((Finset.univ.filter fun k : Fin n => P.xi k.succ < L).image (interiorBlock P)).filter
        fun a => cellSchur D hD.1 ∣
          ((jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).toSquareBlock
            (interiorBlock P) a).det).card =
      ((selectedNativeBirthStarts (hD := hD) P).filter fun x => decide (x < L)).length := by
  let U : Finset (OriginalSelectedBlocks (hD := hD) P) :=
    Finset.univ.filter fun b => P.zeta (interiorBlockLast P b.val.val).castSucc < L
  have hnd : ((selectedNativeBirthStarts (hD := hD) P).filter fun x => decide (x < L)).Nodup :=
    (selectedNativeBirthStarts_nodup P).filter _
  have h2 : ((selectedNativeBirthStarts (hD := hD) P).filter fun x => decide (x < L)).length =
      U.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    symm
    refine Finset.card_bij (fun b _ => P.zeta (interiorBlockLast P b.val.val).castSucc) ?_ ?_ ?_
    · intro b hb
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_selectedNativeBirthStarts_iff (hD := hD) P _).mpr ⟨b, rfl⟩, hb⟩
    · intro b _ d _ he
      have h1 : interiorBlockLast P b.val.val = interiorBlockLast P d.val.val :=
        Fin.castSucc_injective _ (P.zeta_strictAnti.injective he)
      apply Subtype.ext
      apply originalBlocks_label_injective P
      have l1 : interiorBlock P (interiorBlockLast P b.val.val) = interiorBlock P b.val.val :=
        (mem_interiorBlockFiber P _ _).mp (interiorBlockLast_mem P _)
      have l2 : interiorBlock P (interiorBlockLast P d.val.val) = interiorBlock P d.val.val :=
        (mem_interiorBlockFiber P _ _).mp (interiorBlockLast_mem P _)
      change interiorBlock P b.val.val = interiorBlock P d.val.val
      rw [← l1, ← l2, h1]
    · intro t ht
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ht
      obtain ⟨b, hb⟩ := (mem_selectedNativeBirthStarts_iff (hD := hD) P t).mp ht.1
      refine ⟨b, ?_, hb⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hb]; exact ht.2
  rw [h2]
  symm
  have lastlab : ∀ i : Fin n, interiorBlock P (interiorBlockLast P i) = interiorBlock P i :=
    fun i => (mem_interiorBlockFiber P _ _).mp (interiorBlockLast_mem P i)
  refine Finset.card_bij (fun b _ => interiorBlock P b.val.val) ?_ ?_ ?_
  · intro b hb
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨interiorBlockLast P b.val.val, (hcut _).mpr hb, lastlab _⟩, b.property⟩
  · intro b _ d _ he
    exact Subtype.ext (originalBlocks_label_injective P he)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨i, hi, rfl⟩, hsel⟩ := ha
    let f : OriginalBlocks P := ⟨interiorBlockFirst P i, interiorBlockFirst_idem P i⟩
    have hf : interiorBlock P f.val = interiorBlock P i :=
      (mem_interiorBlockFiber P _ _).mp (interiorBlockFirst_mem P i)
    have hfsel : originalBlockSelected (hD := hD) P f := by
      unfold originalBlockSelected
      rw [hf]; exact hsel
    refine ⟨⟨f, hfsel⟩, ?_, hf⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have hl : interiorBlockLast P f.val = interiorBlockLast P i :=
      interiorBlockLast_eq_of_label_eq P hf
    show P.zeta (interiorBlockLast P f.val).castSucc < L
    rw [hl]
    have := same_block_same_side P L hcut (i := interiorBlockLast P i) (j := i) (lastlab i)
    exact this.mpr ((hcut i).mp hi)

open Classical in
/-- **The multiplicity of the selected prime in the minor below a square cut.**  The principal
minor of the profile Jacobi--Trudi matrix on the indices below the cut is the selected prime to
the number of native birth starts below the cut times a factor the prime does not divide. -/
theorem cap_minor_multiplicity {n : ℕ} (P : CornerGluing.Profile n) {L : ℤ}
    (hcut : ∀ k : Fin n, P.xi k.succ < L ↔ P.zeta k.castSucc < L) :
    ∃ K : Lambda,
      (((jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).submatrix
        (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n) Subtype.val).det) =
        cellSchur D hD.1 ^
          ((selectedNativeBirthStarts (hD := hD) P).filter fun x => decide (x < L)).length * K ∧
      ¬ cellSchur D hD.1 ∣ K := by
  rw [principal_det_final_segment P hcut]
  obtain ⟨K, hK, hK'⟩ := prod_prime_split (irreducible_cellSchur hD).prime
    ((Finset.univ.filter fun k : Fin n => P.xi k.succ < L).image (interiorBlock P))
    (fun a => ((jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).toSquareBlock
      (interiorBlock P) a).det)
    (fun a ha hd => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact block_det_dvd_eq (hD := hD) P i hd)
  refine ⟨K, ?_, hK'⟩
  rw [hK, selected_blocks_below_card (hD := hD) P hcut]

end Count

end SkewRestorationBash
