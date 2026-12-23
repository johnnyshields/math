/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBlockCorner
import SkewRestorationBash.Exit.OneTailLastComponentBoard

/-!
# The last block of an actual cap

At the last square component \([c,w]\) of an actual cap, the lower-field inverse has no output
below \(c\) at any input at or above \(c\), and its entry at output \(c\) and input \(w\) is a
simple fraction in \(h_{w-c}\) with pole in the field of the other letters.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (colPos rowPos)

local notation "Kphys" => PhysicalCoframeField

namespace BlockCorner

variable {D : Diagram} {w : ℕ}

/-- The row positions of the matched seats of the cap, as integers. -/
noncomputable def rowZ (D : Diagram) (w : ℕ) (i : MarkedCapSeat D w) : ℤ :=
  (rowPos (profileBetaDiagram (cellProfile D).2) i.val : ℤ)

/-- The column positions of the matched seats of the cap, as integers. -/
noncomputable def colZ (D : Diagram) (w : ℕ) (i : MarkedCapSeat D w) : ℤ :=
  (colPos (profileBetaDiagram (cellProfile D).2) i.val : ℤ)

theorem rowZ_injective : Function.Injective (rowZ D w) := fun a b h =>
  Subtype.ext (SkewCoframeRigidity.Coframe.rowPos_injective _ (Int.ofNat_inj.mp h))

theorem colZ_injective : Function.Injective (colZ D w) := fun a b h =>
  Subtype.ext (SkewCoframeRigidity.Coframe.colPos_injective _ (Int.ofNat_inj.mp h))

theorem capMat_eq (D : Diagram) (w : ℕ) :
    capMat w (rowZ D w) (colZ D w) = markedCapLowerMatrix D w := rfl

theorem image_rowZ (A : OneTailActualCap D w) :
    Finset.univ.image (rowZ D w) = (A.rows.map Fin.valEmbedding).map Nat.castEmbedding := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, Fin.valEmbedding_apply,
    Nat.castEmbedding_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(A.rowEquiv i).val.val, ⟨(A.rowEquiv i).val, (A.rowEquiv i).property, rfl⟩,
      by rw [A.row_position]; rfl⟩
  · rintro ⟨n, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨A.rowEquiv.symm ⟨m, hm⟩, ?_⟩
    have := A.row_position (A.rowEquiv.symm ⟨m, hm⟩)
    rw [A.rowEquiv.apply_symm_apply] at this
    simp only [rowZ]
    rw [← this]

theorem image_colZ (A : OneTailActualCap D w) :
    Finset.univ.image (colZ D w) = (A.cols.map Fin.valEmbedding).map Nat.castEmbedding := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, Fin.valEmbedding_apply,
    Nat.castEmbedding_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(A.colEquiv i).val.val, ⟨(A.colEquiv i).val, (A.colEquiv i).property, rfl⟩,
      by rw [A.col_position]; rfl⟩
  · rintro ⟨n, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨A.colEquiv.symm ⟨m, hm⟩, ?_⟩
    have := A.col_position (A.colEquiv.symm ⟨m, hm⟩)
    rw [A.colEquiv.apply_symm_apply] at this
    simp only [colZ]
    rw [← this]

theorem card_filter_map_cast (S : Finset ℕ) (k : ℕ) :
    ((S.map Nat.castEmbedding).filter (fun x : ℤ => (k : ℤ) ≤ x)).card =
      (S.filter (fun x => k ≤ x)).card := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp

theorem rowZ_eq (A : OneTailActualCap D w) (i : MarkedCapSeat D w) :
    rowZ D w i = ((A.rowEquiv i).val.val : ℤ) := by
  have := A.row_position i
  simp only [rowZ]; rw [this]

theorem colZ_eq (A : OneTailActualCap D w) (i : MarkedCapSeat D w) :
    colZ D w i = ((A.colEquiv i).val.val : ℤ) := by
  have := A.col_position i
  simp only [colZ]; rw [this]

/-- **The last block of an actual cap.**  Below the start \(c\) of the last square component the
inverse has no output at an input at or above \(c\); the entry at output \(c\) and input \(w\)
is a simple fraction in \(h_{w-c}\) whose pole lies in the field of the other letters. -/
theorem reader_last_block (A : OneTailActualCap D w) (hw : 0 < w) (c : Fin (w + 1))
    (hc0 : 0 < c.val) (hcw : c.val < w) (hcol : c ∈ A.cols) (hrow : Fin.last w ∈ A.rows)
    (hb0 : LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding)
      c.val = 0)
    (hpos : ∀ k, c.val < k → k ≤ w →
      0 < LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding) k) :
    (∀ (a : ↥A.cols) (r : ↥A.rows), a.val.val < c.val → c.val ≤ r.val.val →
        A.lowerInverse a r = 0) ∧
      ∃ α ∈ othersSubfield w (((w : ℤ) - c.val).toNat),
        A.lowerInverse ⟨c, hcol⟩ ⟨Fin.last w, hrow⟩ =
          (markedCapLowerRaw w ((w : ℤ) - c.val) - α)⁻¹ := by
  classical
  let N := (markedCapLowerMatrix D w)⁻¹
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp (retained_lower_matrix_isUnit D w)
  have h1 : capMat w (rowZ D w) (colZ D w) * N = 1 := by
    rw [capMat_eq]; exact Matrix.mul_nonsing_inv _ hU
  have h2 : N * capMat w (rowZ D w) (colZ D w) = 1 := by
    rw [capMat_eq]; exact Matrix.nonsing_inv_mul _ hU
  have hsq : ((Finset.univ.image (rowZ D w)).filter (fun x : ℤ => (c.val : ℤ) ≤ x)).card =
      ((Finset.univ.image (colZ D w)).filter (fun x : ℤ => (c.val : ℤ) ≤ x)).card := by
    rw [image_rowZ A, image_colZ A, card_filter_map_cast, card_filter_map_cast]
    unfold LastComponent.bal at hb0
    omega
  have hρw : ∀ i, rowZ D w i ≤ w := fun i => by
    rw [rowZ_eq A]; have := (A.rowEquiv i).val.isLt; omega
  have hγw : ∀ j, colZ D w j ≤ w := fun j => by
    rw [colZ_eq A]; have := (A.colEquiv j).val.isLt; omega
  have hγpos : ∀ j, 0 < colZ D w j := fun j =>
    Int.natCast_pos.mpr (SkewCoframeRigidity.Coframe.colPos_pos _ _)
  obtain ⟨i0, hi0⟩ : ∃ i0, rowZ D w i0 = w := by
    refine ⟨A.rowEquiv.symm ⟨Fin.last w, hrow⟩, ?_⟩
    rw [rowZ_eq A, A.rowEquiv.apply_symm_apply]; rfl
  obtain ⟨j0, hj0⟩ : ∃ j0, colZ D w j0 = (c.val : ℤ) := by
    refine ⟨A.colEquiv.symm ⟨c, hcol⟩, ?_⟩
    rw [colZ_eq A, A.colEquiv.apply_symm_apply]
  have hposZ : ∀ k : ℤ, (c.val : ℤ) < k → k ≤ w →
      ((Finset.univ.image (colZ D w)).filter (fun x : ℤ => k ≤ x)).card <
        ((Finset.univ.image (rowZ D w)).filter (fun x : ℤ => k ≤ x)).card := by
    intro k hk1 hk2
    have hk0 : 0 ≤ k := by omega
    have hk : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    have := hpos k.toNat (by omega) (by omega)
    unfold LastComponent.bal at this
    rw [image_rowZ A, image_colZ A, ← hk, card_filter_map_cast, card_filter_map_cast]
    omega
  constructor
  · intro a r har hcr
    have key := BlockInverse.inverse_zero_block (capMat w (rowZ D w) (colZ D w)) N h1 h2
      (fun i => rowZ D w i < c.val) (fun j => colZ D w j < c.val)
      (zero_block hw _ _ _) (lower_card_eq rowZ_injective colZ_injective hsq)
      (A.colEquiv.symm a) (A.rowEquiv.symm r)
      (by rw [colZ_eq A, A.colEquiv.apply_symm_apply]; exact_mod_cast har)
      (by rw [rowZ_eq A, A.rowEquiv.apply_symm_apply]; simp only [not_lt]; exact_mod_cast hcr)
    exact key
  · obtain ⟨i0', j0', hi0', hj0', α, hα, hN⟩ := single_block_corner hw (rowZ D w) (colZ D w)
      rowZ_injective colZ_injective N h1 h2 (c := (c.val : ℤ)) (by exact_mod_cast hc0)
      (by exact_mod_cast hcw) hρw hγpos hγw ⟨i0, hi0⟩ ⟨j0, hj0⟩ hsq hposZ
    refine ⟨α, hα, ?_⟩
    have e1 : A.colEquiv.symm ⟨c, hcol⟩ = j0' :=
      colZ_injective (by rw [colZ_eq A, A.colEquiv.apply_symm_apply, hj0'])
    have e2 : A.rowEquiv.symm ⟨Fin.last w, hrow⟩ = i0' :=
      rowZ_injective (by rw [rowZ_eq A, A.rowEquiv.apply_symm_apply, hi0']; rfl)
    change N (A.colEquiv.symm ⟨c, hcol⟩) (A.rowEquiv.symm ⟨Fin.last w, hrow⟩) = _
    rw [e1, e2]
    exact hN

end BlockCorner

end SkewRestorationBash
