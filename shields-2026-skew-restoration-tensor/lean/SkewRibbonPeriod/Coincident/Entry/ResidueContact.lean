-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/ResidueContact.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/ResidueContact.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/ResidueContact.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.StairCongruence

/-!
# The residue congruences as whole identities of contact data

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "On `φ` the common self-complement is zero ... Every
summand and its denominator omits `h_u`, whereas `φ` is affine with nonzero coefficient in `h_u`.
Thus the residue congruences are whole identities in the lower raw field."

Over `F` and `ε` transcendental over `F`, let `h : ℤ → K` be regular at `ε = 0` with residues
`h̄ = Res h`.  Residues commute with the pairings,
`Res (pairing h L R) = pairing h̄ (Res L) (Res R)`, and likewise for the balanced current and the
images (`res_pairing`, `res_balanced`), so contact data over `K` with regular coframes have contact
data over `F` as residues (`ContactData.residue`).  For a block of determinant `ε` the normalized
coframes are regular, and their self pairing `1 / q` has residue zero (`cof_reg`,
`res_self_pairing`).

The contact data at `(u, 0)` see `h` only away from `u`, and the pairing sees `h_u` only through
the term `L(u) R(0)` (`pairing_update`, `balanced_update`).  So for every `h' : ℤ → F` agreeing
with `h̄` off `u` the residue congruences of `StairCongruence` are the vanishing of the graph sums
of shifted currents `J(E, F) + θ (K(E, F) - f_E)` over `F`, with `θ = λ - u`
(`res_edge_clock`, `res_edge_hall`, `stair_clock_shifted`, `stair_hall_shifted`), and the self
kernels `f_E` all equal `h'(u) - h̄(u)` (`self_kernel_eq`).  This is the input
of `shifted_graph_literal`, with `h' = hSeries hr`.

Sorry-free.
-/

namespace SkewRibbonPeriod.PoleOrder

open Matrix Finset Contacts

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ε : K}

/-! ### Residues of the pairings -/

section Pairings

variable (hε : Transcendental F ε)
include hε

/-- **Residues commute with a weighted pairing.** -/
theorem res_wpairing {rows cols : Finset ℤ} {L R : ℤ → K} {w : ℤ → ℤ → K}
    (hL : ∀ i ∈ rows, IsRegAt (F := F) ε (L i)) (hR : ∀ j ∈ cols, IsRegAt (F := F) ε (R j))
    (hw : ∀ i ∈ rows, ∀ j ∈ cols, IsRegAt (F := F) ε (w i j)) :
    IsRegAt (F := F) ε (∑ i ∈ rows, ∑ j ∈ cols, L i * w i j * R j) ∧
      resAt (F := F) ε (∑ i ∈ rows, ∑ j ∈ cols, L i * w i j * R j) =
        ∑ i ∈ rows, ∑ j ∈ cols,
          resAt (F := F) ε (L i) * resAt ε (w i j) * resAt ε (R j) := by
  have hr : ∀ i ∈ rows, ∀ j ∈ cols, IsRegAt (F := F) ε (L i * w i j * R j) :=
    fun i hi j hj => ((hL i hi).mul (hw i hi j hj)).mul (hR j hj)
  refine ⟨isRegAt_sum _ fun i hi => isRegAt_sum _ fun j hj => hr i hi j hj, ?_⟩
  rw [resAt_sum hε _ fun i hi => isRegAt_sum _ fun j hj => hr i hi j hj]
  refine sum_congr rfl fun i hi => ?_
  rw [resAt_sum hε _ fun j hj => hr i hi j hj]
  refine sum_congr rfl fun j hj => ?_
  rw [resAt_mul hε ((hL i hi).mul (hw i hi j hj)) (hR j hj),
    resAt_mul hε (hL i hi) (hw i hi j hj)]

theorem res_pairing {h : ℤ → K} (hh : ∀ d, IsRegAt (F := F) ε (h d)) {rows cols : Finset ℤ}
    {L R : ℤ → K} (hL : ∀ i ∈ rows, IsRegAt (F := F) ε (L i))
    (hR : ∀ j ∈ cols, IsRegAt (F := F) ε (R j)) :
    IsRegAt (F := F) ε (pairing h rows cols L R) ∧
      resAt (F := F) ε (pairing h rows cols L R) =
        pairing (fun d => resAt (F := F) ε (h d)) rows cols (fun i => resAt ε (L i))
          (fun j => resAt ε (R j)) :=
  res_wpairing hε (w := fun i j => h (i - j)) hL hR fun _ _ _ _ => hh _

theorem res_balanced {h : ℤ → K} (hh : ∀ d, IsRegAt (F := F) ε (h d)) {rows cols : Finset ℤ}
    {r t : ℤ} {L R : ℤ → K} (hL : ∀ i ∈ rows, IsRegAt (F := F) ε (L i))
    (hR : ∀ j ∈ cols, IsRegAt (F := F) ε (R j)) :
    IsRegAt (F := F) ε (balanced h rows cols r t L R) ∧
      resAt (F := F) ε (balanced h rows cols r t L R) =
        balanced (fun d => resAt (F := F) ε (h d)) rows cols r t (fun i => resAt ε (L i))
          (fun j => resAt ε (R j)) := by
  have hc : ∀ z : ℤ, (z : K) = algebraMap F K (z : F) := fun z => by simp
  have hw : ∀ i ∈ rows, ∀ j ∈ cols,
      IsRegAt (F := F) ε (((r - t - i + j : ℤ) : K) * h (i - j)) := fun i _ j _ => by
    rw [hc]; exact (isRegAt_algebraMap _).mul (hh _)
  obtain ⟨h1, h2⟩ := res_wpairing hε (w := fun i j => ((r - t - i + j : ℤ) : K) * h (i - j))
    hL hR hw
  refine ⟨h1, ?_⟩
  unfold balanced
  rw [h2]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hc, resAt_mul hε (isRegAt_algebraMap _) (hh _), resAt_algebraMap hε]

theorem res_rightImage {h : ℤ → K} (hh : ∀ d, IsRegAt (F := F) ε (h d)) {cols : Finset ℤ}
    {R : ℤ → K} (hR : ∀ j ∈ cols, IsRegAt (F := F) ε (R j)) (i : ℤ) :
    resAt (F := F) ε (rightImage h cols R i) =
      rightImage (fun d => resAt (F := F) ε (h d)) cols (fun j => resAt ε (R j)) i := by
  unfold rightImage
  rw [resAt_sum hε _ fun j hj => (hh _).mul (hR j hj)]
  exact sum_congr rfl fun j hj => resAt_mul hε (hh _) (hR j hj)

theorem res_leftImage {h : ℤ → K} (hh : ∀ d, IsRegAt (F := F) ε (h d)) {rows : Finset ℤ}
    {L : ℤ → K} (hL : ∀ i ∈ rows, IsRegAt (F := F) ε (L i)) (j : ℤ) :
    resAt (F := F) ε (leftImage h rows L j) =
      leftImage (fun d => resAt (F := F) ε (h d)) rows (fun i => resAt ε (L i)) j := by
  unfold leftImage
  rw [resAt_sum hε _ fun i hi => (hL i hi).mul (hh _)]
  exact sum_congr rfl fun i hi => resAt_mul hε (hL i hi) (hh _)

/-- **Contact data at the residue.**  Contact data over `K` whose coframes are regular have the
residues as contact data over `F`, for the residue generators. -/
theorem ContactData.residue {h : ℤ → K} (hh : ∀ d, IsRegAt (F := F) ε (h d))
    {rowsE rowsF colsE colsF : Finset ℤ} {r t : ℤ} {RE LE RF LF : ℤ → K}
    (c : ContactData h rowsE rowsF colsE colsF r t RE LE RF LF)
    (hRE : ∀ j, IsRegAt (F := F) ε (RE j)) (hLE : ∀ i, IsRegAt (F := F) ε (LE i))
    (hRF : ∀ j, IsRegAt (F := F) ε (RF j)) (hLF : ∀ i, IsRegAt (F := F) ε (LF i)) :
    ContactData (fun d => resAt (F := F) ε (h d)) rowsE rowsF colsE colsF r t
      (fun j => resAt ε (RE j)) (fun i => resAt ε (LE i))
      (fun j => resAt ε (RF j)) (fun i => resAt ε (LF i)) where
  r_mem_E := c.r_mem_E
  r_mem_F := c.r_mem_F
  t_mem_E := c.t_mem_E
  t_mem_F := c.t_mem_F
  RE_supp := fun j hj => by simp only [c.RE_supp j hj, resAt_zero hε]
  RF_supp := fun j hj => by simp only [c.RF_supp j hj, resAt_zero hε]
  LE_supp := fun i hi => by simp only [c.LE_supp i hi, resAt_zero hε]
  LF_supp := fun i hi => by simp only [c.LF_supp i hi, resAt_zero hε]
  RE_row := fun i hi hir => by
    rw [← res_rightImage hε hh fun j _ => hRE j, c.RE_row i hi hir, resAt_zero hε]
  RF_row := fun i hi hir => by
    rw [← res_rightImage hε hh fun j _ => hRF j, c.RF_row i hi hir, resAt_zero hε]
  LE_col := fun j hj hjt => by
    rw [← res_leftImage hε hh fun i _ => hLE i, c.LE_col j hj hjt, resAt_zero hε]
  LF_col := fun j hj hjt => by
    rw [← res_leftImage hε hh fun i _ => hLF i, c.LF_col j hj hjt, resAt_zero hε]
  RE_t := by simp only [c.RE_t, resAt_one hε]
  RF_t := by simp only [c.RF_t, resAt_one hε]
  LE_r := by simp only [c.LE_r, resAt_one hε]
  LF_r := by simp only [c.LF_r, resAt_one hε]

end Pairings

/-! ### Changing the generator at the contact -/

section Update

variable {G : Type*} [Field G]

/-- The pairing sees the generator at `u` only through the contact term `L(u) R(0)`. -/
theorem pairing_update {h h' : ℤ → G} {u : ℤ} (hh : ∀ d, d ≠ u → h' d = h d)
    {rows cols : Finset ℤ} (hrow : ∀ i ∈ rows, i ≤ u) (hcol : ∀ j ∈ cols, 0 ≤ j)
    (hu : u ∈ rows) (h0 : 0 ∈ cols) (L R : ℤ → G) :
    pairing h' rows cols L R = pairing h rows cols L R + (h' u - h u) * (L u * R 0) := by
  unfold pairing
  have e : ∀ i ∈ rows, ∀ j ∈ cols, L i * h' (i - j) * R j =
      L i * h (i - j) * R j + if i = u ∧ j = 0 then (h' u - h u) * (L u * R 0) else 0 :=
    fun i hi j hj => by
      by_cases hij : i = u ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hij; simp only [sub_zero, and_self, if_true]; ring
      · have hi' := hrow i hi
        have hj' := hcol j hj
        rw [if_neg hij, add_zero, hh _ (fun e => hij ⟨by omega, by omega⟩)]
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => e i hi j hj]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single u (fun i _ hi => sum_eq_zero fun j _ => if_neg fun h => hi h.1)
    (fun h => absurd hu h)]
  rw [sum_eq_single 0 (fun j _ hj => if_neg fun h => hj h.2) (fun h => absurd h0 h)]
  simp

/-- The balanced current at the contacts `(u, 0)` does not see the generator at `u`. -/
theorem balanced_update {h h' : ℤ → G} {u : ℤ} (hh : ∀ d, d ≠ u → h' d = h d)
    (rows cols : Finset ℤ) (L R : ℤ → G) :
    balanced h' rows cols u 0 L R = balanced h rows cols u 0 L R := by
  unfold balanced
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i - j = u
  · have e : ((u - 0 - i + j : ℤ) : G) = 0 := by
      rw [show u - 0 - i + j = 0 by omega]; simp
    simp only [e, zero_mul, mul_zero]
  · rw [hh _ hij]

end Update

/-! ### The coframes of a block of determinant `ε` -/

section Block

variable {n : Type*} [Fintype n] [DecidableEq n]
variable (hε : Transcendental F ε)
include hε

variable {h : ℤ → K} {Jv Kv : n → ℤ} {j0 k0 : n}

theorem leftCof_eq (x : ℤ) :
    leftCof h Jv Kv j0 k0 x =
      ∑ j, if Jv j = x then (ε * (blockMat h Jv Kv)⁻¹ k0 j) / (ε * (blockMat h Jv Kv)⁻¹ k0 j0)
        else 0 := by
  unfold leftCof onLabels portQ
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_div_mul_left _ _ hε.ne_zero]
  · rfl

theorem rightCof_eq (x : ℤ) :
    rightCof h Jv Kv j0 k0 x =
      ∑ k, if Kv k = x then (ε * (blockMat h Jv Kv)⁻¹ k j0) / (ε * (blockMat h Jv Kv)⁻¹ k0 j0)
        else 0 := by
  unfold rightCof onLabels portQ
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [mul_div_mul_left _ _ hε.ne_zero]
  · rfl

/-- **The normalized coframes are regular.** -/
theorem cof_reg (hd : (blockMat h Jv Kv).det = ε)
    (hM : ∀ i j, IsRegAt (F := F) ε (blockMat h Jv Kv i j))
    (hρ : resAt (F := F) ε (ε * (blockMat h Jv Kv)⁻¹ k0 j0) ≠ 0) (x : ℤ) :
    IsRegAt (F := F) ε (leftCof h Jv Kv j0 k0 x) ∧
      IsRegAt (F := F) ε (rightCof h Jv Kv j0 k0 x) := by
  have hr := scaled_inv_reg hε hd hM
  rw [leftCof_eq hε, rightCof_eq hε]
  refine ⟨isRegAt_sum _ fun j _ => ?_, isRegAt_sum _ fun k _ => ?_⟩
  · split_ifs
    · exact (resAt_div hε (hr k0 j) (hr k0 j0) hρ).1
    · exact isRegAt_zero
  · split_ifs
    · exact (resAt_div hε (hr k j0) (hr k0 j0) hρ).1
    · exact isRegAt_zero

/-- **The self-complement vanishes on the class prime**: `Res f = Res (1 / q) = 0`. -/
theorem res_self_pairing (hJ : Function.Injective Jv) (hK : Function.Injective Kv)
    (hd : (blockMat h Jv Kv).det = ε)
    (hM : ∀ i j, IsRegAt (F := F) ε (blockMat h Jv Kv i j))
    (hρ : resAt (F := F) ε (ε * (blockMat h Jv Kv)⁻¹ k0 j0) ≠ 0) :
    IsRegAt (F := F) ε
        (pairing h (univ.image Jv) (univ.image Kv) (leftCof h Jv Kv j0 k0)
          (rightCof h Jv Kv j0 k0)) ∧
      resAt (F := F) ε (pairing h (univ.image Jv) (univ.image Kv) (leftCof h Jv Kv j0 k0)
        (rightCof h Jv Kv j0 k0)) = 0 := by
  have hu : IsUnit (blockMat h Jv Kv).det := by rw [hd]; exact isUnit_iff_ne_zero.mpr hε.ne_zero
  rw [self_pairing hJ hK hu]
  have hr := scaled_inv_reg hε hd hM
  have hq : (blockMat h Jv Kv)⁻¹ k0 j0 ≠ 0 := fun h0 => hρ (by rw [h0, mul_zero, resAt_zero hε])
  have e : 1 / portQ h Jv Kv j0 k0 = ε / (ε * (blockMat h Jv Kv)⁻¹ k0 j0) := by
    unfold portQ; rw [div_mul_cancel_left₀ hε.ne_zero, one_div]
  rw [e]
  obtain ⟨h1, h2⟩ := resAt_div hε isRegAt_self (hr k0 j0) hρ
  exact ⟨h1, by rw [h2, resAt_self hε, zero_div]⟩

end Block

/-! ### The graph sums of shifted currents over `F` -/

section Stair

variable {n : Type*} [Fintype n] [DecidableEq n]
variable (hε : Transcendental F ε)
include hε

variable {h : ℤ → K} {Jv Kv : ℕ → n → ℤ} {j0 k0 : n} {L B R : ℕ} {y ρ : F} {u : ℤ}

/-- The residue coframes. -/
noncomputable def resL (ε : K) (h : ℤ → K) (J K' : n → ℤ) (j0 k0 : n) (x : ℤ) : F :=
  resAt (F := F) ε (leftCof h J K' j0 k0 x)

/-- The residue coframes. -/
noncomputable def resR (ε : K) (h : ℤ → K) (J K' : n → ℤ) (j0 k0 : n) (x : ℤ) : F :=
  resAt (F := F) ε (rightCof h J K' j0 k0 x)

/-- **The self kernels agree.**  For every generator `h'` over `F` agreeing with the residue
generator off `u`, every block of determinant `ε` with labels in `[0, u]` has the self kernel
`h'(u) - Res h(u)` on its residue coframes. -/
theorem self_kernel_eq {J K' : n → ℤ} (hJ : Function.Injective J) (hK : Function.Injective K')
    (hJu : ∀ j, J j ≤ u) (hK0 : ∀ k, 0 ≤ K' k) (hj0 : J j0 = u) (hk0 : K' k0 = 0)
    (hh : ∀ d, IsRegAt (F := F) ε (h d))
    (hd : (blockMat h J K').det = ε) (hM : ∀ i j, IsRegAt (F := F) ε (blockMat h J K' i j))
    (hρ : resAt (F := F) ε (ε * (blockMat h J K')⁻¹ k0 j0) ≠ 0)
    {h' : ℤ → F} (hh' : ∀ d, d ≠ u → h' d = resAt (F := F) ε (h d)) :
    pairing h' (univ.image J) (univ.image K') (resL (F := F) ε h J K' j0 k0)
        (resR (F := F) ε h J K' j0 k0) =
      h' u - resAt (F := F) ε (h u) := by
  have hu : IsUnit (blockMat h J K').det := by rw [hd]; exact isUnit_iff_ne_zero.mpr hε.ne_zero
  have hq : portQ h J K' j0 k0 ≠ 0 := fun h0 => hρ (by
    unfold portQ at h0; rw [h0, mul_zero, resAt_zero hε])
  have hcr := cof_reg hε (j0 := j0) (k0 := k0) hd hM hρ
  rw [pairing_update hh' (fun i hi => by obtain ⟨j, -, rfl⟩ := mem_image.mp hi; exact hJu j)
    (fun j hj => by obtain ⟨k, -, rfl⟩ := mem_image.mp hj; exact hK0 k)
    (mem_image.mpr ⟨j0, mem_univ _, hj0⟩) (mem_image.mpr ⟨k0, mem_univ _, hk0⟩)]
  have hres := res_pairing hε hh (rows := univ.image J) (cols := univ.image K')
    (L := leftCof h J K' j0 k0) (R := rightCof h J K' j0 k0) (fun i _ => (hcr i).1)
    (fun j _ => (hcr j).2)
  have hL1 : resL (F := F) ε h J K' j0 k0 u = 1 := by
    unfold resL; rw [← hj0, leftCof_port hJ hq, resAt_one hε]
  have hR1 : resR (F := F) ε h J K' j0 k0 0 = 1 := by
    unfold resR; rw [← hk0, rightCof_port hK hq, resAt_one hε]
  unfold resL resR
  unfold resL at hL1; unfold resR at hR1
  rw [← hres.2, (res_self_pairing hε hJ hK hd hM hρ).2, hL1, hR1]
  ring

/-- The residue of one clock edge, through a generator `h'` agreeing with the residue generator
off `u`: the shifted current `J + (λ - u) (K - f_E)` over `F`. -/
theorem res_edge_clock {JE KE JF KF : n → ℤ} (hJE : Function.Injective JE)
    (hKE : Function.Injective KE) (hJF : Function.Injective JF)
    (hJu : ∀ j, JE j ≤ u ∧ JF j ≤ u) (hK0 : ∀ k, 0 ≤ KE k ∧ 0 ≤ KF k)
    (hj0 : JE j0 = u ∧ JF j0 = u) (hk0 : KE k0 = 0 ∧ KF k0 = 0)
    (hh : ∀ d, IsRegAt (F := F) ε (h d))
    (hdE : (blockMat h JE KE).det = ε) (hdF : (blockMat h JF KF).det = ε)
    (hρE : resAt (F := F) ε (ε * (blockMat h JE KE)⁻¹ k0 j0) ≠ 0)
    (hρF : resAt (F := F) ε (ε * (blockMat h JF KF)⁻¹ k0 j0) ≠ 0)
    {h' : ℤ → F} (hh' : ∀ d, d ≠ u → h' d = resAt (F := F) ε (h d)) (lam : F) :
    resAt (F := F) ε
        (balanced h (univ.image JF) (univ.image KE) u 0 (leftCof h JF KF j0 k0)
            (rightCof h JE KE j0 k0) +
          (algebraMap F K lam - u) * pairing h (univ.image JF) (univ.image KE)
            (leftCof h JF KF j0 k0) (rightCof h JE KE j0 k0)) =
      balanced h' (univ.image JF) (univ.image KE) u 0 (resL (F := F) ε h JF KF j0 k0)
          (resR (F := F) ε h JE KE j0 k0) +
        (lam - u) * (pairing h' (univ.image JF) (univ.image KE) (resL (F := F) ε h JF KF j0 k0)
            (resR (F := F) ε h JE KE j0 k0) -
          pairing h' (univ.image JE) (univ.image KE) (resL (F := F) ε h JE KE j0 k0)
            (resR (F := F) ε h JE KE j0 k0)) := by
  have hME : ∀ i j, IsRegAt (F := F) ε (blockMat h JE KE i j) := fun i j => hh _
  have hMF : ∀ i j, IsRegAt (F := F) ε (blockMat h JF KF i j) := fun i j => hh _
  have hcE := cof_reg hε (j0 := j0) (k0 := k0) hdE hME hρE
  have hcF := cof_reg hε (j0 := j0) (k0 := k0) hdF hMF hρF
  have hrow : ∀ i ∈ univ.image JF, i ≤ u := fun i hi => by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi; exact (hJu j).2
  have hcol : ∀ j ∈ univ.image KE, 0 ≤ j := fun j hj => by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hj; exact (hK0 k).1
  obtain ⟨hb1, hb2⟩ := res_balanced hε hh (rows := univ.image JF) (cols := univ.image KE)
    (r := u) (t := 0) (L := leftCof h JF KF j0 k0) (R := rightCof h JE KE j0 k0)
    (fun i _ => (hcF i).1) (fun j _ => (hcE j).2)
  obtain ⟨hp1, hp2⟩ := res_pairing hε hh (rows := univ.image JF) (cols := univ.image KE)
    (L := leftCof h JF KF j0 k0) (R := rightCof h JE KE j0 k0)
    (fun i _ => (hcF i).1) (fun j _ => (hcE j).2)
  have hc : (algebraMap F K lam - (u : K)) = algebraMap F K (lam - u) := by simp
  rw [hc, resAt_add hε hb1 ((isRegAt_algebraMap _).mul hp1),
    resAt_mul hε (isRegAt_algebraMap _) hp1, resAt_algebraMap hε, hb2, hp2]
  have hqF : portQ h JF KF j0 k0 ≠ 0 := fun h0 => hρF (by
    unfold portQ at h0; rw [h0, mul_zero, resAt_zero hε])
  have hqE : portQ h JE KE j0 k0 ≠ 0 := fun h0 => hρE (by
    unfold portQ at h0; rw [h0, mul_zero, resAt_zero hε])
  have hL1 : resL (F := F) ε h JF KF j0 k0 u = 1 := by
    unfold resL; rw [← hj0.2, leftCof_port hJF hqF, resAt_one hε]
  have hR1 : resR (F := F) ε h JE KE j0 k0 0 = 1 := by
    unfold resR; rw [← hk0.1, rightCof_port hKE hqE, resAt_one hε]
  have hpu := pairing_update hh' hrow hcol (mem_image.mpr ⟨j0, mem_univ _, hj0.2⟩)
    (mem_image.mpr ⟨k0, mem_univ _, hk0.1⟩) (resL (F := F) ε h JF KF j0 k0)
    (resR (F := F) ε h JE KE j0 k0)
  have hbu := balanced_update hh' (univ.image JF) (univ.image KE)
    (resL (F := F) ε h JF KF j0 k0) (resR (F := F) ε h JE KE j0 k0)
  have hself := self_kernel_eq hε hJE hKE (fun j => (hJu j).1) (fun k => (hK0 k).1) hj0.1 hk0.1
    hh hdE hME hρE hh'
  rw [hL1, hR1, mul_one, mul_one] at hpu
  unfold resL resR at hpu hbu hself ⊢
  rw [hbu, hself]
  have : pairing (fun d => resAt (F := F) ε (h d)) (univ.image JF) (univ.image KE)
      (fun i => resAt ε (leftCof h JF KF j0 k0 i)) (fun j => resAt ε (rightCof h JE KE j0 k0 j)) =
      pairing h' (univ.image JF) (univ.image KE)
        (fun x => resAt (F := F) ε (leftCof h JF KF j0 k0 x))
        (fun x => resAt (F := F) ε (rightCof h JE KE j0 k0 x)) -
        (h' u - resAt (F := F) ε (h u)) := by rw [hpu]; ring
  rw [this]

/-- The residue of one Hall edge: `K - f_E` over `F`. -/
theorem res_edge_hall {JE KE JF KF : n → ℤ} (hJE : Function.Injective JE)
    (hKE : Function.Injective KE) (hJF : Function.Injective JF)
    (hJu : ∀ j, JE j ≤ u ∧ JF j ≤ u) (hK0 : ∀ k, 0 ≤ KE k)
    (hj0 : JE j0 = u ∧ JF j0 = u) (hk0 : KE k0 = 0)
    (hh : ∀ d, IsRegAt (F := F) ε (h d))
    (hdE : (blockMat h JE KE).det = ε) (hdF : (blockMat h JF KF).det = ε)
    (hρE : resAt (F := F) ε (ε * (blockMat h JE KE)⁻¹ k0 j0) ≠ 0)
    (hρF : resAt (F := F) ε (ε * (blockMat h JF KF)⁻¹ k0 j0) ≠ 0)
    {h' : ℤ → F} (hh' : ∀ d, d ≠ u → h' d = resAt (F := F) ε (h d)) :
    resAt (F := F) ε (pairing h (univ.image JF) (univ.image KE) (leftCof h JF KF j0 k0)
        (rightCof h JE KE j0 k0)) =
      pairing h' (univ.image JF) (univ.image KE) (resL (F := F) ε h JF KF j0 k0)
          (resR (F := F) ε h JE KE j0 k0) -
        pairing h' (univ.image JE) (univ.image KE) (resL (F := F) ε h JE KE j0 k0)
          (resR (F := F) ε h JE KE j0 k0) := by
  have hME : ∀ i j, IsRegAt (F := F) ε (blockMat h JE KE i j) := fun i j => hh _
  have hMF : ∀ i j, IsRegAt (F := F) ε (blockMat h JF KF i j) := fun i j => hh _
  have hcE := cof_reg hε (j0 := j0) (k0 := k0) hdE hME hρE
  have hcF := cof_reg hε (j0 := j0) (k0 := k0) hdF hMF hρF
  have hrow : ∀ i ∈ univ.image JF, i ≤ u := fun i hi => by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi; exact (hJu j).2
  have hcol : ∀ j ∈ univ.image KE, 0 ≤ j := fun j hj => by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hj; exact hK0 k
  obtain ⟨-, hp2⟩ := res_pairing hε hh (rows := univ.image JF) (cols := univ.image KE)
    (L := leftCof h JF KF j0 k0) (R := rightCof h JE KE j0 k0)
    (fun i _ => (hcF i).1) (fun j _ => (hcE j).2)
  have hqF : portQ h JF KF j0 k0 ≠ 0 := fun h0 => hρF (by
    unfold portQ at h0; rw [h0, mul_zero, resAt_zero hε])
  have hqE : portQ h JE KE j0 k0 ≠ 0 := fun h0 => hρE (by
    unfold portQ at h0; rw [h0, mul_zero, resAt_zero hε])
  have hL1 : resL (F := F) ε h JF KF j0 k0 u = 1 := by
    unfold resL; rw [← hj0.2, leftCof_port hJF hqF, resAt_one hε]
  have hR1 : resR (F := F) ε h JE KE j0 k0 0 = 1 := by
    unfold resR; rw [← hk0, rightCof_port hKE hqE, resAt_one hε]
  have hpu := pairing_update hh' hrow hcol (mem_image.mpr ⟨j0, mem_univ _, hj0.2⟩)
    (mem_image.mpr ⟨k0, mem_univ _, hk0⟩) (resL (F := F) ε h JF KF j0 k0)
    (resR (F := F) ε h JE KE j0 k0)
  have hself := self_kernel_eq hε hJE hKE (fun j => (hJu j).1) hK0 hj0.1 hk0
    hh hdE hME hρE hh'
  rw [hL1, hR1, mul_one, mul_one] at hpu
  unfold resL resR at hpu hself ⊢
  rw [hp2, hself, hpu]
  ring

/-- **The clock congruence over `F`.**  Under the hypotheses of `stair_clock_congruence`, with
labels in `[0, u]` and ports at `u` and `0`, for every generator `h'` over `F` agreeing with the
residue generator off `u` the graph sum of shifted currents `J + (λ - u)(K - f_E)` over the edges
`b → b + B`, `0 ≤ b ≤ R`, vanishes. -/
theorem stair_clock_shifted (hB : 1 ≤ B) (hR : 1 ≤ R) (hRL : R + B = L)
    (hJ : ∀ a, Function.Injective (Jv a)) (hK : ∀ a, Function.Injective (Kv a))
    (hJu : ∀ a j, Jv a j ≤ u) (hK0 : ∀ a k, 0 ≤ Kv a k)
    (hj0 : ∀ a, Jv a j0 = u) (hk0 : ∀ a, Kv a k0 = 0)
    (hh : ∀ d, IsRegAt (F := F) ε (h d))
    (hdet : ∀ a ≤ L, (blockMat h (Jv a) (Kv a)).det = ε)
    (hρa : ∀ a ≤ L, resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 j0) = ρ)
    (hρ : ρ ≠ 0) (hy : y ≠ 0) (lam : F)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) < q.1 + B → E p q = 0) (hEr : ∀ p q, IsRegAt (F := F) ε (E p q))
    (hEe : ∀ (a b : Fin (L + 1)) i j, (a : ℕ) = b + B →
      E (a, i) (b, j) = (((Jv a i - Kv b j : ℤ) : K) - algebraMap F K lam) * h (Jv a i - Kv b j))
    {c r : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (hr : ∀ p, IsRegAt (F := F) ε (r p))
    (hκR : resAt (F := F) ε (ε * ∑ p, r p * (blockMat h (Jv L) (Kv L))⁻¹ p j0) ≠ 0)
    (hκL : resAt (F := F) ε (ε * ∑ q, (blockMat h (Jv 0) (Kv 0))⁻¹ k0 q * c q) ≠ 0)
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hec : ∀ p, (p.1 : ℕ) < B → ec p () = 0) (her : ∀ q, R < (q.1 : ℕ) → er () q = 0)
    (hecr : ∀ p, IsRegAt (F := F) ε (ec p ())) (herr : ∀ q, IsRegAt (F := F) ε (er () q))
    (he00 : IsRegAt (F := F) ε e00)
    (hden : (stairEndRow L r *
      (stairMat L (fun a => blockMat h (Jv a) (Kv a))
        (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))))⁻¹ *
        stairEndCol L c) () () ≠ 0)
    (htr : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L (fun a => blockMat h (Jv a) (Kv a)) (adjX (algebraMap F K y)) j0 k0 c r)⁻¹
          q p = 0)
    {h' : ℤ → F} (hh' : ∀ d, d ≠ u → h' d = resAt (F := F) ε (h d)) :
    ∑ b ∈ range (R + 1),
      (balanced h' (univ.image (Jv (b + B))) (univ.image (Kv b)) u 0
          (resL (F := F) ε h (Jv (b + B)) (Kv (b + B)) j0 k0)
          (resR (F := F) ε h (Jv b) (Kv b) j0 k0) +
        (lam - u) * (pairing h' (univ.image (Jv (b + B))) (univ.image (Kv b))
            (resL (F := F) ε h (Jv (b + B)) (Kv (b + B)) j0 k0)
            (resR (F := F) ε h (Jv b) (Kv b) j0 k0) -
          pairing h' (univ.image (Jv b)) (univ.image (Kv b))
            (resL (F := F) ε h (Jv b) (Kv b) j0 k0) (resR (F := F) ε h (Jv b) (Kv b) j0 k0))) =
      0 := by
  have hreg : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (blockMat h (Jv a) (Kv a) i j) :=
    fun a _ i j => hh _
  have h0 := stair_clock_congruence hε hB hR hRL hJ hK hdet hreg hρa hρ hy lam u E hE hEr hEe hc hr
    hκR hκL ec er e00 hec her hecr herr he00 hden htr
  rw [← h0]
  refine sum_congr rfl fun b hb => ?_
  have hb' := Nat.lt_succ_iff.mp (mem_range.mp hb)
  rw [res_edge_clock hε (hJ b) (hK b) (hJ (b + B))
    (fun j => ⟨hJu b j, hJu (b + B) j⟩) (fun k => ⟨hK0 b k, hK0 (b + B) k⟩)
    ⟨hj0 b, hj0 (b + B)⟩ ⟨hk0 b, hk0 (b + B)⟩ hh (hdet b (by omega)) (hdet (b + B) (by omega))
    (by rw [hρa b (by omega)]; exact hρ) (by rw [hρa (b + B) (by omega)]; exact hρ) hh' lam]

/-- **The Hall congruence over `F`**: the graph sum of `K - f_E` vanishes. -/
theorem stair_hall_shifted (hB : 1 ≤ B) (hR : 1 ≤ R) (hRL : R + B = L)
    (hJ : ∀ a, Function.Injective (Jv a)) (hK : ∀ a, Function.Injective (Kv a))
    (hJu : ∀ a j, Jv a j ≤ u) (hK0 : ∀ a k, 0 ≤ Kv a k)
    (hj0 : ∀ a, Jv a j0 = u) (hk0 : ∀ a, Kv a k0 = 0)
    (hh : ∀ d, IsRegAt (F := F) ε (h d))
    (hdet : ∀ a ≤ L, (blockMat h (Jv a) (Kv a)).det = ε)
    (hρa : ∀ a ≤ L, resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 j0) = ρ)
    (hρ : ρ ≠ 0) (hy : y ≠ 0)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) < q.1 + B → E p q = 0) (hEr : ∀ p q, IsRegAt (F := F) ε (E p q))
    (hEe : ∀ (a b : Fin (L + 1)) i j, (a : ℕ) = b + B →
      E (a, i) (b, j) = h (Jv a i - Kv b j))
    {c r : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (hr : ∀ p, IsRegAt (F := F) ε (r p))
    (hκR : resAt (F := F) ε (ε * ∑ p, r p * (blockMat h (Jv L) (Kv L))⁻¹ p j0) ≠ 0)
    (hκL : resAt (F := F) ε (ε * ∑ q, (blockMat h (Jv 0) (Kv 0))⁻¹ k0 q * c q) ≠ 0)
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hec : ∀ p, (p.1 : ℕ) < B → ec p () = 0) (her : ∀ q, R < (q.1 : ℕ) → er () q = 0)
    (hecr : ∀ p, IsRegAt (F := F) ε (ec p ())) (herr : ∀ q, IsRegAt (F := F) ε (er () q))
    (he00 : IsRegAt (F := F) ε e00)
    (hden : (stairEndRow L r *
      (stairMat L (fun a => blockMat h (Jv a) (Kv a))
        (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))))⁻¹ *
        stairEndCol L c) () () ≠ 0)
    (htr : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L (fun a => blockMat h (Jv a) (Kv a)) (adjX (algebraMap F K y)) j0 k0 c r)⁻¹
          q p = 0)
    {h' : ℤ → F} (hh' : ∀ d, d ≠ u → h' d = resAt (F := F) ε (h d)) :
    ∑ b ∈ range (R + 1),
      (pairing h' (univ.image (Jv (b + B))) (univ.image (Kv b))
          (resL (F := F) ε h (Jv (b + B)) (Kv (b + B)) j0 k0)
          (resR (F := F) ε h (Jv b) (Kv b) j0 k0) -
        pairing h' (univ.image (Jv b)) (univ.image (Kv b))
          (resL (F := F) ε h (Jv b) (Kv b) j0 k0) (resR (F := F) ε h (Jv b) (Kv b) j0 k0)) =
      0 := by
  have hreg : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (blockMat h (Jv a) (Kv a) i j) :=
    fun a _ i j => hh _
  have h0 := stair_hall_congruence hε hB hR hRL hJ hK hdet hreg hρa hρ hy E hE hEr hEe hc hr
    hκR hκL ec er e00 hec her hecr herr he00 hden htr
  rw [← h0]
  refine sum_congr rfl fun b hb => ?_
  have hb' := Nat.lt_succ_iff.mp (mem_range.mp hb)
  rw [res_edge_hall hε (hJ b) (hK b) (hJ (b + B))
    (fun j => ⟨hJu b j, hJu (b + B) j⟩) (hK0 b)
    ⟨hj0 b, hj0 (b + B)⟩ (hk0 b) hh (hdet b (by omega)) (hdet (b + B) (by omega))
    (by rw [hρa b (by omega)]; exact hρ) (by rw [hρa (b + B) (by omega)]; exact hρ) hh']

end Stair

end SkewRibbonPeriod.PoleOrder
