/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Shorter
import SkewExistenceAyb.Forces.TerminalHead

/-!
# The boundary rows of a free head, against the initial head

`initial_rows_vanish`: for a free head of a word and the initial head, `lem:head-rank` on the rows
without the opening row, with the support on `D` and the nested entries, gives that the two heads
agree on all the rows `0 < i < D`.  Hence two free heads agree there (`boundary_rows_agree`).  The
columns `(c - D, c)` are the same statement for the turned word.

The opening row itself is the row which the comparison deletes; nothing is claimed about it.
-/

namespace SkewExistenceAyb.ClosingInternal

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N G c D : ℕ}

private theorem toep_low (f : PowerSeries HField) (i j : Fin (c + 1)) (h : i < j) :
    toep c f i j = 0 := by
  rw [toep, of_apply, ite_eq_right (not_le.2 h)]

private theorem toep_unit {u : PowerSeries HField} (u0 : coeff 0 u = 1) (i : Fin (c + 1)) :
    toep c u⁻¹ i i ≠ 0 := by
  rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
  exact one_ne_zero

/-- **`lem:head-rank` against the initial head**: the initial head minus the head at `G` is a
matrix `M` whose rows without the opening row have the least rank among the completions of their
entries on and above the diagonal. -/
theorem initial_head_minimal (hA : IsConnectedSkew A) (hN : span A = N) (G0 : 0 < G)
    (cut₀ : IsCut A (G - 1)) (cut₁ : IsCut A (G + c)) (h : G + c < N) (cut : IsCut A c) :
    ∃ M : Matrix (Fin (c + 1)) (Fin (c + 1)) HField,
      (∀ i j : Fin (c + 1),
        kernelEntry hA hN (G + i.val) (G + j.val) - kernelEntry hA hN i.val j.val = -M i j) ∧
      ∀ C : Matrix (Fin (c + 1)) (Fin (c + 1)) HField,
        (∀ i j, i ≤ j → C i j = (Matrix.of fun i j => if i = 0 then 0 else M i j) i j) →
          (Matrix.of fun i j => if i = 0 then 0 else M i j).rank ≤ C.rank := by
  have u0 : coeff 0 (uS hA) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have v0 : coeff 0 (uS (isConnectedSkew_rotate hA)) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have nN : c < span A := cut.1
  have mem : vec c (uS hA) ∈ homog (gapS A 0 c) (gapP A 0 c) := (initial_window hA cut).2.1
  have total : (gapS A 0 c).card = (gapP A 0 c).card + 1 := (initial_window hA cut).2.2
  obtain ⟨W, WS, WP, h0⟩ := initial_square total u0 mem
  set I := gapMask hA G0 cut₀ cut₁ with hI
  have data := free_head_data total u0 mem I W WS WP h0
    (E := toep c (uS (isConnectedSkew_rotate hA))⁻¹) (toep_low _) (toep_unit v0)
  set M : Matrix (Fin (c + 1)) (Fin (c + 1)) HField :=
    toep c (uS hA)⁻¹ * I.inverse * toep c (uS (isConnectedSkew_rotate hA))⁻¹
      - toep c (uS hA)⁻¹ * W.inverse * toep c (uS (isConnectedSkew_rotate hA))⁻¹ with hM
  -- the difference of the heads is `-M`
  have diff : ∀ i j : Fin (c + 1),
      kernelEntry hA hN (G + i.val) (G + j.val) - kernelEntry hA hN i.val j.val = -M i j := by
    intro i j
    obtain ⟨L, block, entry⟩ := initial_entry hA hN cut (by omega) j
    have same : L = W.inverse := by
      refine paddedInverse_unique block ?_
      have q := W.isPaddedInverse
      rw [WS, WP] at q
      have e : initialS A c = (gapS A 0 c).erase 0 := by
        ext x
        rw [mem_erase]
        change x ∈ univ.filter _ ↔ x ≠ 0 ∧ x ∈ univ.filter _
        rw [mem_filter, mem_filter, zero_add]
        have : x.val ≠ 0 ↔ x ≠ 0 := by
          rw [Ne, Ne, Fin.ext_iff, Fin.val_zero]
        tauto
      rwa [e]
    have head := head_entry hA hN G0 cut₀ cut₁ h j i
    have init := entry i
    rw [same] at init
    have col_ : ∀ L : Matrix (Fin (c + 1)) (Fin (c + 1)) HField,
        (toep c (uS hA)⁻¹ *ᵥ -(L *ᵥ columnForcing hA c j)) i
          = -(toep c (uS hA)⁻¹ * L * toep c (uS (isConnectedSkew_rotate hA))⁻¹) i j := by
      intro L
      rw [mulVec_neg, Pi.neg_apply, mulVec_mulVec]
      rfl
    rw [col_] at head init
    rw [head, init, hM, Matrix.sub_apply]
    ring
  -- the rows without the opening row have the least rank
  refine ⟨M, diff, ?_⟩
  set W' : Matrix (Fin (c + 1)) (Fin (c + 1)) HField :=
    Matrix.of fun i j => if i = 0 then 0 else M i j with hW'
  obtain ⟨actual, least⟩ := data.head_rank
  intro C hC
  have low : W'.rank ≤ rectRank M ({0} : Finset (Fin (c + 1)))ᶜ (∅ : Finset (Fin (c + 1)))ᶜ := by
    set R := ({0} : Finset (Fin (c + 1)))ᶜ with hR
    set T := (∅ : Finset (Fin (c + 1)))ᶜ with hT
    have allT : ∀ a : Fin (c + 1), a ∈ T := fun a => by simp [hT]
    set P : Matrix (Fin (c + 1)) R HField :=
      Matrix.of fun i k => if i = k.1 then 1 else 0 with hP
    have e : W' = P * (M.submatrix (Subtype.val : R → Fin (c + 1)) id) := by
      ext i j
      rw [mul_apply]
      simp only [hW', hP, of_apply, submatrix_apply, id_eq, ite_mul, one_mul, zero_mul]
      by_cases z : i = 0
      · rw [ite_eq_left z, sum_eq_zero]
        intro k _
        have : (k.1 : Fin (c + 1)) ≠ 0 := fun q =>
          mem_compl.1 k.2 (mem_singleton.2 q)
        exact ite_eq_right fun q => this (q.symm.trans z)
      · have zR : i ∈ R := mem_compl.2 fun q => z (mem_singleton.1 q)
        rw [ite_eq_right z, sum_eq_single (⟨i, zR⟩ : R)]
        · rw [ite_eq_left rfl]
        · intro k _ ne
          exact ite_eq_right fun q => ne (Subtype.ext q.symm)
        · exact fun q => absurd (mem_univ _) q
    rw [e]
    refine (rank_mul_le_right _ _).trans ?_
    exact rank_submatrix_le (M.submatrix (Subtype.val : R → Fin (c + 1))
      (Subtype.val : T → Fin (c + 1))) id fun a => ⟨a, allT a⟩
  refine low.trans (actual.trans_le ((least C fun i j ij iz _ => ?_).trans ?_))
  · have z : i ≠ 0 := fun q => iz (mem_singleton.2 q)
    rw [hC i j ij, hW', of_apply, ite_eq_right z]
  · exact rank_submatrix_le _ _ _

/-- **The rows below `D` of a free head are those of the initial head.** -/
theorem initial_rows_vanish (hA : IsConnectedSkew A) (hN : span A = N) (G0 : 0 < G)
    (cut₀ : IsCut A (G - 1)) (cut₁ : IsCut A (G + c)) (h : G + c < N) (cut : IsCut A c)
    (Dc : D ≤ c)
    (grid : ∀ i j : ℕ, 0 < i → i ≤ j → j < c →
      kernelEntry hA hN (G + i) (G + j) ≠ kernelEntry hA hN i j → D ∣ i ∧ D ∣ c - j)
    (higher : ∀ i j : ℕ, i + c % D < j → j ≤ c →
      kernelEntry hA hN (G + i) (G + j) ≠ kernelEntry hA hN i j → D ∣ i) :
    ∀ i j : ℕ, 0 < i → i < D → j ≤ c →
      kernelEntry hA hN (G + i) (G + j) = kernelEntry hA hN i j := by
  obtain ⟨M, diff, minimal⟩ := initial_head_minimal hA hN G0 cut₀ cut₁ h cut
  set W' : Matrix (Fin (c + 1)) (Fin (c + 1)) HField :=
    Matrix.of fun i j => if i = 0 then 0 else M i j with hW'
  have D0c : ∀ i : ℕ, 0 < i → i < D → 0 < D := fun i a b => a.trans b
  intro i j i0 iD jc
  have D0 := D0c i i0 iD
  set ρ := c % D with hρ
  have ρD : ρ < D := Nat.mod_lt _ D0
  have split := Nat.mod_add_div c D
  rw [← hρ] at split
  have big : ρ + D ≤ c := by
    have : 1 ≤ c / D := (Nat.one_le_div_iff D0).2 Dc
    have := Nat.mul_le_mul_left D this
    omega
  set α : Fin (c + 1) := ⟨i, by omega⟩ with hα
  have α0 : α ≠ 0 := fun q => by
    have := congrArg Fin.val q
    simp only [hα, Fin.val_zero] at this
    omega
  have row : ∀ (t : ℕ) (m : Fin (c + 1)), c - m.val = t → W' α m = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t IH =>
      intro m mt
      by_contra ne
      have mc := m.isLt
      have value : kernelEntry hA hN (G + i) (G + m.val) ≠ kernelEntry hA hN i m.val := by
        intro eq
        refine ne ?_
        have := diff α m
        rw [show α.val = i from rfl, sub_eq_zero.2 eq, eq_comm, neg_eq_zero] at this
        rw [hW', of_apply, ite_eq_right α0, this]
      have near : m.val ≤ i + ρ := by
        by_contra far
        have := Nat.le_of_dvd i0 (higher i m.val (by omega) (by omega) value)
        omega
      -- the column has no visible part
      have zero : ∀ r, r ≤ m → W' r m = 0 := by
        intro r rm
        by_cases z : r = 0
        · rw [hW', of_apply, ite_eq_left z]
        have r0 : 0 < r.val := Nat.pos_of_ne_zero fun q => z (Fin.ext q)
        have rm' : r.val ≤ m.val := rm
        rw [hW', of_apply, ite_eq_right z, ← neg_eq_zero, ← diff r m, sub_eq_zero]
        by_contra nz
        obtain ⟨Dr, Dm⟩ := grid r.val m.val r0 rm' (by omega) nz
        have rD := Nat.le_of_dvd r0 Dr
        have mρ : m.val = ρ := by
          have h1 : D ∣ (c - ρ) - (c - m.val) := by
            refine Nat.dvd_sub ?_ Dm
            rw [show c - ρ = D * (c / D) by omega]
            exact dvd_mul_right _ _
          have h2 : (c - ρ) - (c - m.val) = m.val - ρ := by omega
          have h3 : ρ ≤ m.val := by
            by_contra lt
            have h4 : D ∣ (c - m.val) - (c - ρ) := by
              refine Nat.dvd_sub Dm ?_
              rw [show c - ρ = D * (c / D) by omega]
              exact dvd_mul_right _ _
            have := Nat.le_of_dvd (by omega) h4
            omega
          rw [h2] at h1
          rcases Nat.eq_zero_or_pos (m.val - ρ) with q | q
          · omega
          · have := Nat.le_of_dvd q h1
            omega
        omega
      obtain ⟨m', lt, nz⟩ := later_column W' minimal zero ne
      have : m.val < m'.val := lt
      have := m'.isLt
      exact nz (IH (c - m'.val) (by omega) m' rfl)
  have z := row _ ⟨j, by omega⟩ rfl
  rw [hW', of_apply, ite_eq_right α0] at z
  have := diff α ⟨j, by omega⟩
  rw [z, neg_zero, sub_eq_zero] at this
  exact this

/-- **Two free heads agree on the rows below `D`.** -/
theorem boundary_rows_agree {G' : ℕ} (hA : IsConnectedSkew A) (hN : span A = N) (cut : IsCut A c)
    (Dc : D ≤ c)
    (heads : ∀ H : ℕ, H = G ∨ H = G' →
      0 < H ∧ IsCut A (H - 1) ∧ IsCut A (H + c) ∧ H + c < N ∧
      (∀ i j : ℕ, 0 < i → i ≤ j → j < c →
        kernelEntry hA hN (H + i) (H + j) ≠ kernelEntry hA hN i j → D ∣ i ∧ D ∣ c - j) ∧
      (∀ i j : ℕ, i + c % D < j → j ≤ c →
        kernelEntry hA hN (H + i) (H + j) ≠ kernelEntry hA hN i j → D ∣ i))
    {i j : ℕ} (i0 : 0 < i) (iD : i < D) (jc : j ≤ c) :
    kernelEntry hA hN (G + i) (G + j) = kernelEntry hA hN (G' + i) (G' + j) := by
  obtain ⟨a, b, d, f, g, k⟩ := heads G (Or.inl rfl)
  obtain ⟨a', b', d', f', g', k'⟩ := heads G' (Or.inr rfl)
  rw [initial_rows_vanish hA hN a b d f cut Dc g k i j i0 iD jc,
    initial_rows_vanish hA hN a' b' d' f' cut Dc g' k' i j i0 iD jc]

set_option maxRecDepth 8000 in
/-- The hypotheses of `initial_rows_vanish` are satisfiable: on one row of thirty cells the
individual entries vanish (`c = 7`, `D = 3`, head at `10`). -/
theorem initial_rows_vanish_nonvacuous :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = 30),
      IsCut A (10 - 1) ∧ IsCut A (10 + 7) ∧ IsCut A 7 ∧
      ∀ i j : ℕ, kernelEntry hA hN i j = 0 := by
  have hA : IsConnectedSkew (rowCells 0 30) := isConnectedSkew_rowCells (by norm_num)
  have hN : span (rowCells 0 30) = 30 := by rw [span_rowCells]; omega
  have hY : boundaryY (rowCells 0 30) = {0} := by unfold rowCells; decide
  have cut : ∀ y, y = 9 ∨ y = 17 ∨ y = 7 → IsCut (rowCells 0 30) y := by
    intro y hy
    refine ⟨by rw [hN]; omega, ?_⟩
    rcases hy with rfl | rfl | rfl <;>
    · unfold rowCells heightB wordHeight
      decide
  refine ⟨_, hA, hN, cut _ (by omega), cut _ (by omega), cut _ (by omega), fun i j => ?_⟩
  have C : cM hA hN = 0 := by
    have L0 : lM hA hN = 0 := by
      ext y x
      refine (isProperInv_lM hA hN).row_eq_zero (fun c' => ?_) x
      rw [hY, mem_singleton] at c'
      exact c'.2 c'.1
    rw [cM_eq hA hN, L0, Matrix.mul_zero, Matrix.zero_mul]
    ext
    simp
  unfold kernelEntry SkewExistenceAyb.ent
  rw [C]
  split_ifs <;> rfl

end SkewExistenceAyb.ClosingInternal
