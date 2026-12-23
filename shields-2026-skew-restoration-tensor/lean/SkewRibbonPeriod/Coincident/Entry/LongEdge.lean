-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/LongEdge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/LongEdge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/LongEdge.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SkewRibbonPeriod.Contacts.Lagrange

/-!
# The long edge of a band path

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The long edge for an ordinary clock `λ` contracts to
`∑_{x,y} (x - y - λ) h_{x-y} l_{i+B,x} r_{i,y} = -[J_u(B_i, B_{i+B}) + (λ - u) K_u(B_i, B_{i+B})]`".

A band block has row labels `Jv j` and column labels `Kv k` (injective), entries `h (Jv j - Kv k)`,
the port row `Jv j₀ = u` and the port column `Kv k₀ = 0`, and port ratio `q = (M⁻¹)_{k₀ j₀} ≠ 0`.
Its normalized coframes are the row `k₀` and the column `j₀` of `M⁻¹`, divided by `q` and placed
on the labels (`leftCof`, `rightCof`).

* `block_contactData`: the normalized coframes of two blocks `E`, `F` are contact data at the
  contacts `(u, 0)` in the sense of `lem:contact-lagrange`.
* `self_pairing`: the self-complement `f_E = K(E, E)` is `1 / q_E`.
* `edge_clock`: the long edge `e_{k₀}ᵗ M_F⁻¹ E_λ M_E⁻¹ e_{j₀}`, with
  `E_λ = ((x - y - λ) h_{x-y})` on the rows of `F` and the columns of `E`, is
  `-q_F q_E [J(E, F) + (λ - u) K(E, F)]`, with `J` the balanced current at `(u, 0)` and `K` the
  cross pairing.  `edge_hall` is the Hall line: `E = (h_{x-y})` gives `q_F q_E K(E, F)`.

The scripted check is `scripts/check_long_edge.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Contacts

open Finset Matrix

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

/-- A vector on the indices placed on the labels `Jv`, zero off them. -/
def onLabels (Jv : n → ℤ) (v : n → F) (x : ℤ) : F := ∑ j, if Jv j = x then v j else 0

omit [DecidableEq n] in
theorem onLabels_apply {Jv : n → ℤ} (hJ : Function.Injective Jv) (v : n → F) (j : n) :
    onLabels Jv v (Jv j) = v j := by
  unfold onLabels
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (fun h => hb (hJ h))]) (by simp)]
  simp

omit [DecidableEq n] in
theorem onLabels_off {Jv : n → ℤ} (v : n → F) {x : ℤ} (hx : x ∉ univ.image Jv) :
    onLabels Jv v x = 0 :=
  Finset.sum_eq_zero fun j _ => by
    rw [if_neg]; intro h; exact hx (mem_image.mpr ⟨j, mem_univ _, h⟩)

omit [DecidableEq n] in
theorem sum_image_onLabels {Jv : n → ℤ} (hJ : Function.Injective Jv) (v : n → F) (f : ℤ → F) :
    ∑ x ∈ univ.image Jv, onLabels Jv v x * f x = ∑ j, v j * f (Jv j) := by
  rw [sum_image fun a _ b _ h => hJ h]
  simp only [onLabels_apply hJ]

omit [DecidableEq n] in
theorem sum_image_mul_onLabels {Jv : n → ℤ} (hJ : Function.Injective Jv) (v : n → F)
    (f : ℤ → F) : ∑ x ∈ univ.image Jv, f x * onLabels Jv v x = ∑ j, f (Jv j) * v j := by
  rw [sum_image fun a _ b _ h => hJ h]
  simp only [onLabels_apply hJ]

section Block

variable (h : ℤ → F) (Jv Kv : n → ℤ)

/-- The band block `(h (Jv j - Kv k))`. -/
def blockMat : Matrix n n F := Matrix.of fun j k => h (Jv j - Kv k)

variable (j0 k0 : n)

/-- The port ratio `q = (M⁻¹)_{k₀ j₀}`. -/
noncomputable def portQ : F := (blockMat h Jv Kv)⁻¹ k0 j0

/-- The normalized left coframe: the row `k₀` of `M⁻¹` over `q`, on the row labels. -/
noncomputable def leftCof : ℤ → F :=
  onLabels Jv fun j => (blockMat h Jv Kv)⁻¹ k0 j / portQ h Jv Kv j0 k0

/-- The normalized right coframe: the column `j₀` of `M⁻¹` over `q`, on the column labels. -/
noncomputable def rightCof : ℤ → F :=
  onLabels Kv fun k => (blockMat h Jv Kv)⁻¹ k j0 / portQ h Jv Kv j0 k0

variable {h Jv Kv j0 k0}

theorem leftImage_leftCof (hJ : Function.Injective Jv) (hM : IsUnit (blockMat h Jv Kv).det)
    (k : n) :
    leftImage h (univ.image Jv) (leftCof h Jv Kv j0 k0) (Kv k) =
      (if k0 = k then 1 else 0) / portQ h Jv Kv j0 k0 := by
  unfold leftImage leftCof
  rw [sum_image_onLabels hJ]
  have e := congrFun (congrFun (nonsing_inv_mul _ hM) k0) k
  rw [mul_apply, one_apply] at e
  rw [← e, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [blockMat, of_apply]
  rw [div_eq_mul_inv]
  ring

theorem rightImage_rightCof (hK : Function.Injective Kv) (hM : IsUnit (blockMat h Jv Kv).det)
    (j : n) :
    rightImage h (univ.image Kv) (rightCof h Jv Kv j0 k0) (Jv j) =
      (if j = j0 then 1 else 0) / portQ h Jv Kv j0 k0 := by
  unfold rightImage rightCof
  rw [sum_image_mul_onLabels hK]
  have e := congrFun (congrFun (mul_nonsing_inv _ hM) j) j0
  rw [mul_apply, one_apply] at e
  rw [← e, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp only [blockMat, of_apply]
  rw [div_eq_mul_inv]
  ring

theorem leftCof_port (hJ : Function.Injective Jv) (hq : portQ h Jv Kv j0 k0 ≠ 0) :
    leftCof h Jv Kv j0 k0 (Jv j0) = 1 := by
  unfold leftCof; rw [onLabels_apply hJ]; exact div_self hq

theorem rightCof_port (hK : Function.Injective Kv) (hq : portQ h Jv Kv j0 k0 ≠ 0) :
    rightCof h Jv Kv j0 k0 (Kv k0) = 1 := by
  unfold rightCof; rw [onLabels_apply hK]; exact div_self hq

/-- **The self-complement is the inverse port ratio**: `K(E, E) = 1 / q_E`. -/
theorem self_pairing (hJ : Function.Injective Jv) (hK : Function.Injective Kv)
    (hM : IsUnit (blockMat h Jv Kv).det) :
    pairing h (univ.image Jv) (univ.image Kv) (leftCof h Jv Kv j0 k0) (rightCof h Jv Kv j0 k0) =
      1 / portQ h Jv Kv j0 k0 := by
  rw [pairing_eq_sum_rightImage]
  unfold leftCof
  rw [sum_image_onLabels hJ]
  simp only [rightImage_rightCof hK hM]
  rw [Finset.sum_eq_single j0 (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  unfold portQ
  field_simp

end Block

section Edge

variable {h : ℤ → F} {JE KE JF KF : n → ℤ} {j0E k0E j0F k0F : n} {u : ℤ}

/-- **The two normalized blocks are contact data at `(u, 0)`.** -/
theorem block_contactData (hJE : Function.Injective JE) (hKE : Function.Injective KE)
    (hJF : Function.Injective JF) (hKF : Function.Injective KF)
    (hME : IsUnit (blockMat h JE KE).det) (hMF : IsUnit (blockMat h JF KF).det)
    (hqE : portQ h JE KE j0E k0E ≠ 0) (hqF : portQ h JF KF j0F k0F ≠ 0)
    (huE : JE j0E = u) (huF : JF j0F = u) (h0E : KE k0E = 0) (h0F : KF k0F = 0) :
    ContactData h (univ.image JE) (univ.image JF) (univ.image KE) (univ.image KF) u 0
      (rightCof h JE KE j0E k0E) (leftCof h JE KE j0E k0E)
      (rightCof h JF KF j0F k0F) (leftCof h JF KF j0F k0F) where
  r_mem_E := mem_image.mpr ⟨j0E, mem_univ _, huE⟩
  r_mem_F := mem_image.mpr ⟨j0F, mem_univ _, huF⟩
  t_mem_E := mem_image.mpr ⟨k0E, mem_univ _, h0E⟩
  t_mem_F := mem_image.mpr ⟨k0F, mem_univ _, h0F⟩
  RE_supp := fun _ hj => onLabels_off _ hj
  RF_supp := fun _ hj => onLabels_off _ hj
  LE_supp := fun _ hi => onLabels_off _ hi
  LF_supp := fun _ hi => onLabels_off _ hi
  RE_row := fun i hi hir => by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    rw [rightImage_rightCof hKE hME, if_neg (fun e => hir (by rw [e, huE])), zero_div]
  RF_row := fun i hi hir => by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    rw [rightImage_rightCof hKF hMF, if_neg (fun e => hir (by rw [e, huF])), zero_div]
  LE_col := fun j hj hjt => by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hj
    rw [leftImage_leftCof hJE hME, if_neg (fun e => hjt (by rw [← e, h0E])), zero_div]
  LF_col := fun j hj hjt => by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hj
    rw [leftImage_leftCof hJF hMF, if_neg (fun e => hjt (by rw [← e, h0F])), zero_div]
  RE_t := h0E ▸ rightCof_port hKE hqE
  RF_t := h0F ▸ rightCof_port hKF hqF
  LE_r := huE ▸ leftCof_port hJE hqE
  LF_r := huF ▸ leftCof_port hJF hqF

/-- The long edge as a sum over the labels: the row `k₀` of `M_F⁻¹` and the column `j₀` of
`M_E⁻¹` are `q_F` and `q_E` times the normalized coframes. -/
theorem edge_labels (hJF : Function.Injective JF) (hKE : Function.Injective KE)
    (hqE : portQ h JE KE j0E k0E ≠ 0) (hqF : portQ h JF KF j0F k0F ≠ 0) (w : ℤ → F) :
    ∑ j, ∑ k, (blockMat h JF KF)⁻¹ k0F j * w (JF j - KE k) * (blockMat h JE KE)⁻¹ k j0E =
      portQ h JF KF j0F k0F * portQ h JE KE j0E k0E *
        ∑ x ∈ univ.image JF, ∑ y ∈ univ.image KE,
          leftCof h JF KF j0F k0F x * w (x - y) * rightCof h JE KE j0E k0E y := by
  unfold leftCof
  rw [sum_image fun a _ b _ hab => hJF hab]
  simp only [onLabels_apply hJF]
  unfold rightCof
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_image fun a _ b _ hab => hKE hab, Finset.mul_sum]
  simp only [onLabels_apply hKE]
  refine sum_congr rfl fun k _ => ?_
  field_simp

/-- **The long edge of an ordinary clock `λ`**:
`e_{k₀}ᵗ M_F⁻¹ ((x - y - λ) h_{x-y}) M_E⁻¹ e_{j₀} = -q_F q_E [J(E, F) + (λ - u) K(E, F)]`. -/
theorem edge_clock (hJF : Function.Injective JF) (hKE : Function.Injective KE)
    (hqE : portQ h JE KE j0E k0E ≠ 0) (hqF : portQ h JF KF j0F k0F ≠ 0) (lam : F) :
    ∑ j, ∑ k, (blockMat h JF KF)⁻¹ k0F j *
        ((((JF j - KE k : ℤ) : F) - lam) * h (JF j - KE k)) * (blockMat h JE KE)⁻¹ k j0E =
      -(portQ h JF KF j0F k0F * portQ h JE KE j0E k0E *
        (balanced h (univ.image JF) (univ.image KE) u 0 (leftCof h JF KF j0F k0F)
            (rightCof h JE KE j0E k0E) +
          (lam - u) * pairing h (univ.image JF) (univ.image KE) (leftCof h JF KF j0F k0F)
            (rightCof h JE KE j0E k0E))) := by
  rw [edge_labels (w := fun d => (((d : ℤ) : F) - lam) * h d) hJF hKE hqE hqF]
  unfold balanced pairing
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  push_cast
  ring

/-- **The Hall line of a long edge**: `e_{k₀}ᵗ M_F⁻¹ (h_{x-y}) M_E⁻¹ e_{j₀} = q_F q_E K(E, F)`. -/
theorem edge_hall (hJF : Function.Injective JF) (hKE : Function.Injective KE)
    (hqE : portQ h JE KE j0E k0E ≠ 0) (hqF : portQ h JF KF j0F k0F ≠ 0) :
    ∑ j, ∑ k, (blockMat h JF KF)⁻¹ k0F j * h (JF j - KE k) * (blockMat h JE KE)⁻¹ k j0E =
      portQ h JF KF j0F k0F * portQ h JE KE j0E k0E *
        pairing h (univ.image JF) (univ.image KE) (leftCof h JF KF j0F k0F)
          (rightCof h JE KE j0E k0E) :=
  edge_labels hJF hKE hqE hqF h

end Edge

end SkewRibbonPeriod.Contacts
