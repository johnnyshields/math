import SkewRestorationBash.GridCoarse
import SkewRestorationBash.SameChildGauge
import SkewRestorationBash.ProfileSolution

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Rational

open PeriodicModule

variable {K : Type*} [Field K]

/-- The grid positions `(k + 1) p`, `k < M'`, as an embedding into the first `(M' + 1) p`
coordinates. -/
def gridPositions {M' p : ℕ} (hp : 0 < p) {d : ℕ} (hdM : d + 1 = (M' + 1) * p) :
    Fin M' ↪ Fin (d + 1) where
  toFun k := ⟨(k.val + 1) * p, by
    rw [hdM]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp⟩
  inj' := by
    intro a b h
    have := Nat.eq_of_mul_eq_mul_right hp (congrArg Fin.val h)
    exact Fin.ext (by omega)

theorem gridPositions_ne_zero {M' p : ℕ} (hp : 0 < p) {d : ℕ} (hdM : d + 1 = (M' + 1) * p) :
    (0 : Fin (d + 1)) ∉ Set.range (gridPositions hp hdM) := by
  rintro ⟨k, hk⟩
  have h := congrArg Fin.val hk
  simp only [gridPositions, Function.Embedding.coeFn_mk, Fin.val_zero] at h
  have : (k.val + 1) * p = 0 := h
  rcases Nat.mul_eq_zero.mp this with h | h <;> omega

/-- The constant term of the creation column of a profile with no column at zero is one. -/
theorem creation_const_one {d : ℕ} {I' C' : Type*} [Fintype I'] [Fintype C'] [DecidableEq I']
    [DecidableEq C'] (raw : ℕ → K) (r : I' ↪ Fin (d + 1)) (cc : C' ↪ Fin (d + 1))
    (BB : Matrix C' I' K) (hz : 0 ∉ Set.range cc) :
    columnCoefficients (creationColumn (embeddedNegativeInverse r cc BB)
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0 = 1 := by
  have h1 := Contact.embedded_apply_eq_zero r cc BB
    (Shields.toeplitzLower raw (d + 1) *ᵥ (Pi.single 0 1 : Fin (d + 1) → K)) hz
  simp only [columnCoefficients, Nat.zero_lt_succ, dif_pos, creationColumn, Pi.add_apply]
  rw [show (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 from rfl, h1, add_zero]
  simp

/-- The convolution form of a coframe is the gauge acting on the grid quotient column. -/
theorem conv_eq_gauge {M' p d : ℕ} (hp : 0 < p) (hdM : d + 1 = (M' + 1) * p)
    (g₀ g U : ℕ → K) (hU0 : U 0 = 1)
    (hg : ∀ n, n < (M' + 1) * p →
      g n = ∑ k ∈ range (M' + 1), U k * shiftSeq (k * p) g₀ n) (i : Fin (d + 1)) :
    g i.val = (Shields.toeplitzLower g₀ (d + 1) *ᵥ
      gridQuotientColumn (gridPositions hp hdM) (fun k : Fin M' => U (k.val + 1))) i := by
  have hi : i.val < (M' + 1) * p := by rw [← hdM]; exact i.isLt
  rw [hg _ hi, Finset.sum_range_succ', hU0]
  change _ = (Shields.toeplitzLower g₀ (d + 1) *ᵥ (Pi.single 0 1 +
    ∑ j : Fin M', Pi.single (gridPositions hp hdM j) (U (j.val + 1)))) i
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_single, Pi.add_apply,
    Finset.sum_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Pi.smul_apply]
  have h0 : Shields.toeplitzLower g₀ (d + 1) i 0 = g₀ i.val := by
    simp [Shields.toeplitzLower_apply]
  have h1 : shiftSeq (0 * p) g₀ i.val = g₀ i.val := by simp [shiftSeq]
  have h2 : ∀ c : Fin M', Shields.toeplitzLower g₀ (d + 1) i (gridPositions hp hdM c) =
      shiftSeq ((c.val + 1) * p) g₀ i.val := by
    intro c
    simp only [Shields.toeplitzLower_apply, shiftSeq]
    rfl
  rw [h0, h1, mul_one, one_mul]
  simp only [h2]
  rw [add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => U (k + 1) * shiftSeq ((k + 1) * p) g₀ i.val) M']
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end Rational

section Reference

open Rational PeriodicModule SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **General-mark reference action.**  The narrow theorem `native_profile_reference_action_in_residue`
(attachment (a), width at most one) holds for every legal mark once the probe is a unit solution of
the directional equations and the grid unknowns of the coframe are constants of the derivation.  The
profile has exactly `M' + 1` complete periods (a complete native proper cutoff) and the shape
required by the periodic module; `hcF` and `hdF` are the coarse-only values of the probe's contact
functionals. -/
theorem general_mark_reference_action
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {d M' p : ℕ} (hp : 0 < p) (hdM : d + 1 = (M' + 1) * p) {I C : Finset ℕ}
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p)
    (hA : Invertible' (K := OtherField c.top) I C (residuePhysicalLetters c))
    {I' C' I₀ C₀ : Type*} [Fintype I'] [Fintype C'] [Fintype I₀] [Fintype C₀]
    [DecidableEq I'] [DecidableEq C'] [DecidableEq I₀] [DecidableEq C₀]
    (rows : I' ↪ Fin (d + 1)) (cols : C' ↪ Fin (d + 1)) (B : Matrix C' I' (OtherField c.top))
    (rows₀ : I₀ ↪ Fin (d + 1)) (cols₀ : C₀ ↪ Fin (d + 1)) (B₀ : Matrix C₀ I₀ (OtherField c.top))
    (hzero : 0 ∉ Set.range cols) (hzero₀ : 0 ∉ Set.range cols₀)
    (hcol : ∀ k : Fin (d + 1), k ∈ Set.range cols → k.val < (M' + 1) * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M' + 1 → ∀ i ∈ I, ∃ r, (rows r).val = j * p + i)
    (hcol₀ : ∀ k : Fin (d + 1), k ∈ Set.range cols₀ → k.val < (M' + 1) * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow₀ : ∀ j, j < M' + 1 → ∀ i ∈ I, ∃ r, (rows₀ r).val = j * p + i)
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hc : ∀ m r, m < M' + 1 → r < p → δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1)) (m * p + r)) = 0)
    (hd : ∀ m r, m < M' + 1 → r < p → δ (rawProdCoeff (residuePhysicalLetters c)
      (columnCoefficients (creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀)
        (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1)))
      (m * p + r)) = 0) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let G := physicalCapGauge H rows cols B hzero
    let G₀ := physicalCapGauge H rows₀ cols₀ B₀ hzero₀
    let P := embeddedNegativeInverse rows cols B
    let P₀ := embeddedNegativeInverse rows₀ cols₀ B₀
    let v : Fin (d + 1) → OtherField c.top := fun k => δ (residuePhysicalLetters c k.val)
    H.submatrix rows cols * B = 1 → B * H.submatrix rows cols = 1 →
    H.submatrix rows₀ cols₀ * B₀ = 1 → B₀ * H.submatrix rows₀ cols₀ = 1 →
    normalizedInverse G P *ᵥ v = normalizedInverse G₀ P₀ *ᵥ v := by
  intro H G G₀ P P₀ v hAB hBA hAB₀ hBA₀
  have hMp : (M' + 1) * p ≤ d + 1 := hdM ▸ le_rfl
  have hg := profile_isSolution (residuePhysicalLetters c) rows cols B hAB hMp hI hcol hrow
  have hg₀ := profile_isSolution (residuePhysicalLetters c) rows₀ cols₀ B₀ hAB₀ hMp hI hcol₀ hrow₀
  have h0 := creation_const_one (residuePhysicalLetters c) rows₀ cols₀ B₀ hzero₀
  have hg0 := creation_const_one (residuePhysicalLetters c) rows cols B hzero
  have hder : IsDer (K := OtherField c.top) (fun x => δ x) :=
    ⟨fun a b => δ.map_add a b, fun a b => by simpa [smul_eq_mul] using δ.leibniz a b⟩
  have hδ0 : δ (columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1)) 0) = 0 := by
    rw [hg0]; exact Derivation.map_one_eq_zero δ
  obtain ⟨U, hU0, hU, hUδ⟩ := grid_unknowns_coarse (K := OtherField c.top) (δ := fun x => δ x) hder (residuePhysicalLetters c) rows cols B hAB hBA
    hp (Nat.succ_pos M') hdM hI hC hA hcol hrow hg₀ h0 hc hd hδ0
  have hx : ∀ k : Fin M', δ ((fun k : Fin M' => U (k.val + 1)) k) = 0 := fun k =>
    hUδ (k.val + 1) (by omega)
  refine residue_reference_action_of_native_factorization c rows cols B rows₀ cols₀ B₀ hzero
    hzero₀ (gridPositions hp hdM) (gridPositions_ne_zero hp hdM) (fun k : Fin M' => U (k.val + 1))
    δ hx hAB hBA hAB₀ hBA₀ ?_
  funext i
  have h := conv_eq_gauge hp hdM _ _ U (hU0.trans hg0) hU i
  have hlhs : creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1) i =
      columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1)) i.val := by
    simp only [columnCoefficients, i.isLt, dif_pos]
    rfl
  rw [hlhs, h]
  rfl

end Reference

end SkewRestorationBash
