-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionEndRecords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionEndRecords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionEndRecords.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionEndNative
import SkewRibbonRecognition.Completion.SourceReductionJTSchur

/-!
# The endpoint records of the native source

Formalizes the end of the "actual source blocks and endpoint records" paragraph of
`shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`): with `e₀ᵀ` and `e_{Mr+v}`
the physical flags at the extreme labels, the contractions `e₀ᵀ U₀ 𝖲⁻¹ = R_W σ₀⁻¹ e_lastᵀ` and
`𝖱⁻¹ V₀ e_{Mr+v} = L_W ρ_M⁻¹ e_first` hold with the one-port values `R_W = u_W(0)`,
`L_W = ℓ_W(v)` read off `JT(B₊, C₊)⁻¹` (`onePortU`, `onePortL`), and the two lifted records of
`rt:four-records` follow from `leftRecord` and `rightRecord`.

The native matrix is indexed ascending by `Fin k`; the physical flag is addressed by its sorted
position `p` (respectively `q`) and "last"/"first" of the paper are the ports of coarse position
`0` and `M`, so no reversal of the lists is needed (`jtDet` is unchanged by it in any case).
A selected endpoint (`t = 0`, respectively `s = v`) is the flag at a port itself, where the
one-port value is `1` and the native seed vanishes (`nativeLeftRecord_selected`,
`nativeRightRecord_selected`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {K : Type*} [Field K]

/-! ### The one-port values -/

section onePort

variable (h : ℤ → K) {Bp Cp : Finset ℤ} (hc : Bp.card = Cp.card)

/-- The native part of the one-port null column `u_W`: `-JT(B₊, C₊)⁻¹ (h_{b-t})_{b ∈ B₊}`, indexed
by the sorted position in `C₊`.  `R_W = u_W(0)` is its coordinate at the label `0`. -/
noncomputable def onePortU (t : ℤ) : Fin Bp.card → K := fun i =>
  -∑ j, (jtMat h Bp Cp rfl hc.symm)⁻¹ i j * h (Bp.orderEmbOfFin rfl j - t)

/-- The native part of the one-port null row `ℓ_W`: `-(h_{s-c})_{c ∈ C₊} JT(B₊, C₊)⁻¹`, indexed
by the sorted position in `B₊`.  `L_W = ℓ_W(v)` is its coordinate at the label `v`. -/
noncomputable def onePortL (s : ℤ) : Fin Bp.card → K := fun j =>
  -∑ i, h (s - Cp.orderEmbOfFin hc.symm i) * (jtMat h Bp Cp rfl hc.symm)⁻¹ i j

end onePort

/-! ### The native source -/

section nativeSource

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The native matrix `N = JT(I_M, C_M)`, ascending. -/
noncomputable def natN (h : ℤ → K) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) : Matrix (Fin k) (Fin k) K :=
  jtMat h _ _ hI hC

/-- The column border `Q₀ = (h (b - r y - t))`. -/
noncomputable def natQ0 (h : ℤ → K) (r : ℤ) (Bp Bm : Finset ℤ) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) (ys : n → ℕ) (t : ℤ) :
    Matrix (Fin k) n K :=
  Matrix.of fun i y => h ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i -
    (r * (ys y : ℤ) + t))

/-- The row border `P = (h (r x + s - c))`. -/
noncomputable def natP (h : ℤ → K) (r : ℤ) (Cp Cm : Finset ℤ) (M : ℕ) {k : ℕ}
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) (xs : n → ℕ) (s : ℤ) :
    Matrix n (Fin k) K :=
  Matrix.of fun x j => h (r * (xs x : ℤ) + s -
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC j)

/-- The corner `H = (h (r x + s - r y - t))`. -/
noncomputable def natH (h : ℤ → K) (r : ℤ) (xs ys : n → ℕ) (s t : ℤ) : Matrix n n K :=
  Matrix.of fun x y => h (r * (xs x : ℤ) + s - (r * (ys y : ℤ) + t))

/-- The coefficient matrix `T = (f_{x-y})`. -/
noncomputable def natT (h : ℤ → K) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (xs ys : n → ℕ) (s t : ℤ) :
    Matrix n n K :=
  Matrix.of fun a b => insF h r Bp Bm Cp Cm s t ((xs a : ℤ) - ys b)

/-- The diagonal factor `𝖱`. -/
noncomputable def natR (h : ℤ → K) (Bp Bm Cp Cm : Finset ℤ) (xs : n → ℕ) : Matrix n n K :=
  diagonal fun a => nativeRho h Bp Bm Cp Cm (xs a)

/-- The diagonal factor `𝖲`. -/
noncomputable def natS (h : ℤ → K) (Bp Bm Cp Cm : Finset ℤ) (ys : n → ℕ) : Matrix n n K :=
  diagonal fun b => nativeSigma h Bp Bm Cp Cm (ys b)

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d hs0 hs hsp ht0 ht htp

/-- `Z = η 𝖱 T 𝖲` for the named objects. -/
theorem nat_schur (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) (xs ys : n → ℕ)
    (hx : ∀ a, xs a ≤ M) (hy : ∀ b, ys b ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (hA : insG h r Bp Bm Cp Cm s t 0 ≠ 0) :
    schurZ (natN h r Bp Bm Cp Cm M hI hC) (natQ0 h r Bp Bm M hI ys t) (natP h r Cp Cm M hC xs s)
        (natH h r xs ys s t) =
      nativeEta h r Bp Bm Cp Cm s t •
        (natR h Bp Bm Cp Cm xs * natT h r Bp Bm Cp Cm xs ys s t * natS h Bp Bm Cp Cm ys) :=
  schurZ_native_factor d hs0 hs hsp ht0 ht htp h hneg M xs ys hx hy hI hC hB hC' hA

omit hs0 hs hsp ht0 ht htp

theorem nat_det_ne (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) :
    (natN h r Bp Bm Cp Cm M hI hC).det ≠ 0 := by
  unfold natN
  rw [det_jtMat, native_det d h hneg M]
  exact mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hC')

theorem natR_det_ne (h : ℤ → K) (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0)
    (xs : n → ℕ) : (natR h Bp Bm Cp Cm xs).det ≠ 0 := by
  unfold natR
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun a _ => nativeRho_ne_zero h hB hC' _

theorem natS_det_ne (h : ℤ → K) (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0)
    (ys : n → ℕ) : (natS h Bp Bm Cp Cm ys).det ≠ 0 := by
  unfold natS
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun a _ => nativeSigma_ne_zero h hB hC' _

theorem natS_inv (h : ℤ → K) (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0)
    (ys : n → ℕ) :
    (natS h Bp Bm Cp Cm ys)⁻¹ = diagonal fun b => (nativeSigma h Bp Bm Cp Cm (ys b))⁻¹ := by
  unfold natS
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (nativeSigma_ne_zero h hB hC' (ys i))]
  · simp [hij]

theorem natR_inv (h : ℤ → K) (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0)
    (xs : n → ℕ) :
    (natR h Bp Bm Cp Cm xs)⁻¹ = diagonal fun a => (nativeRho h Bp Bm Cp Cm (xs a))⁻¹ := by
  unfold natR
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (nativeRho_ne_zero h hB hC' (xs i))]
  · simp [hij]

/-- **`e_pᵀ U₀` through the first block.**  For a sorted position `p` in the first block, the row
`p` of `N⁻¹ Q₀` is `-u_W` at the port of coarse position `0` and vanishes at every other port. -/
theorem nat_inv_Q0_row (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (ys : n → ℕ) (t : ℤ) (ht0 : 0 ≤ t)
    (i0 : Fin Bp.card) (p : Fin k) (hp : (p : ℕ) = i0) (y : n) :
    ((natN h r Bp Bm Cp Cm M hI hC)⁻¹ * natQ0 h r Bp Bm M hI ys t) p y =
      if ys y = 0 then -onePortU h d.hcp t i0 else 0 := by
  obtain ⟨hf1, hf2⟩ := native_first_inv d h hneg M hI hC hB hC'
  have hle := card_le_chain d M hI
  have key : ∀ j : Fin k, (natN h r Bp Bm Cp Cm M hI hC)⁻¹ p j * natQ0 h r Bp Bm M hI ys t j y =
      if hj : (j : ℕ) < Bp.card then
        (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ i0 ⟨j, hj⟩ *
          h (Bp.orderEmbOfFin rfl ⟨j, hj⟩ - (r * (ys y : ℤ) + t)) else 0 := by
    intro j
    by_cases hj : (j : ℕ) < Bp.card
    · rw [dif_pos hj]
      unfold natN
      rw [hf1 p j i0 ⟨j, hj⟩ hp rfl]
      simp only [natQ0, Matrix.of_apply]
      rw [native_emb_first d M hI j ⟨j, hj⟩ rfl]
    · rw [dif_neg hj]
      have := hf2 p j (by omega) (by omega)
      unfold natN
      rw [this, zero_mul]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun j _ => key j, sum_fin_lt hle (fun j : Fin Bp.card =>
    (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ i0 j *
      h (Bp.orderEmbOfFin rfl j - (r * (ys y : ℤ) + t)))]
  by_cases hy : ys y = 0
  · rw [if_pos hy]
    unfold onePortU
    simp [hy]
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 := (d.hp _ (Bp.orderEmbOfFin_mem rfl j)).2
    have h2 : 1 ≤ ys y := Nat.one_le_iff_ne_zero.2 hy
    have h3 : (1 : ℤ) ≤ ys y := by exact_mod_cast h2
    have h4 : r * 1 ≤ r * (ys y : ℤ) := mul_le_mul_of_nonneg_left h3 (by linarith [d.hv, d.hv0])
    rw [hneg _ (by linarith [d.hv]), mul_zero]

/-- **`V₀ e_q` through the last block.**  For a sorted position `q` in the last block, the column
`q` of `P N⁻¹` is `-ℓ_W` at the port of coarse position `M` and vanishes at every other port. -/
theorem nat_P_inv_col (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (xs : n → ℕ) (hx : ∀ a, xs a ≤ M)
    (s : ℤ) (hs : s ≤ v) (q' : Fin Bp.card) (q : Fin k)
    (hq : (q : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + q') (x : n) :
    (natP h r Cp Cm M hC xs s * (natN h r Bp Bm Cp Cm M hI hC)⁻¹) x q =
      if xs x = M then -onePortL h d.hcp s q' else 0 := by
  obtain ⟨hf1, hf2⟩ := native_last_inv d h hneg M hI hC hB hC'
  have hk : k = (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + Bp.card :=
    hI.symm.trans (card_chain_succ d M)
  have key : ∀ c : Fin k, natP h r Cp Cm M hC xs s x c * (natN h r Bp Bm Cp Cm M hI hC)⁻¹ c q =
      if hc : (chainUnion (nativeBlock r Bp Bm) (2 * M)).card ≤ (c : ℕ) then
        h (r * (xs x : ℤ) + s - (Cp.orderEmbOfFin d.hcp.symm
            ⟨c - (chainUnion (nativeBlock r Bp Bm) (2 * M)).card, by omega⟩ + r * M)) *
          (jtMat h Bp Cp rfl d.hcp.symm)⁻¹
            ⟨c - (chainUnion (nativeBlock r Bp Bm) (2 * M)).card, by omega⟩ q' else 0 := by
    intro c
    by_cases hc : (chainUnion (nativeBlock r Bp Bm) (2 * M)).card ≤ (c : ℕ)
    · rw [dif_pos hc]
      set c' : Fin Bp.card := ⟨c - (chainUnion (nativeBlock r Bp Bm) (2 * M)).card, by omega⟩
        with hc'
      have e1 : (natN h r Bp Bm Cp Cm M hI hC)⁻¹ c q = (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ c' q' :=
        hf1 c q c' q' (by simp [hc']; omega) hq
      have e2 := native_emb_last_col d M hC c (Fin.cast d.hcp c')
        (by simp [hc']; omega)
      rw [orderEmb_cast Cp d.hcp.symm c']
      simp only [natP, Matrix.of_apply]
      rw [e1, e2]
    · rw [dif_neg hc]
      have := hf2 c q (by omega) (by omega)
      unfold natN
      rw [this, mul_zero]
  simp only [Matrix.mul_apply]
  subst hk
  rw [Finset.sum_congr rfl fun c _ => key c, sum_fin_ge (a := (chainUnion
    (nativeBlock r Bp Bm) (2 * M)).card) (fun c' : Fin Bp.card =>
    h (r * (xs x : ℤ) + s - (Cp.orderEmbOfFin d.hcp.symm c' + r * M)) *
      (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ c' q')]
  by_cases hxM : xs x = M
  · rw [if_pos hxM]
    unfold onePortL
    rw [hxM, neg_neg]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ring
  · rw [if_neg hxM]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : xs x < M := lt_of_le_of_ne (hx x) hxM
    have h2 : (xs x : ℤ) + 1 ≤ M := by exact_mod_cast h1
    have h3 : 0 ≤ Cp.orderEmbOfFin d.hcp.symm j := (d.hp' _ (Cp.orderEmbOfFin_mem _ j)).1
    have h4 : r * ((xs x : ℤ) + 1) ≤ r * M := mul_le_mul_of_nonneg_left h2 (by linarith [d.hv, d.hv0])
    rw [hneg _ (by nlinarith [d.hv]), zero_mul]

include hs0 hs hsp ht0 ht htp

/-- **The left endpoint record of the native source** (`rt:four-records`, first line).  Let `p` be
a sorted position in the first block of the native list, `i0` its index in `B₊`-order, and let
`y₀` be the port of coarse position `0`.  Then
`e_pᵀ adj 𝐌 = K₀ (R_W σ₀⁻¹ e_{y₀}ᵀ adj T 𝖱⁻¹ V₀ + η det T · p_N)`, with `R_W` the native one-port
value `u_W(label of p)` and `p_N = e_pᵀ E_N`. -/
theorem nativeLeftRecord (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) (xs ys : n → ℕ)
    (hx : ∀ a, xs a ≤ M) (hy : ∀ b, ys b ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (hA : insG h r Bp Bm Cp Cm s t 0 ≠ 0)
    (hn : Nonempty n) (y0 : n) (hy0 : ys y0 = 0) (hinj : Function.Injective ys)
    (i0 : Fin Bp.card) (p : Fin k) (hp : (p : ℕ) = i0) :
    rowSel (R := K) (n := n) (Sum.inl p) *
        adjugate (fromBlocks (natN h r Bp Bm Cp Cm M hI hC) (natQ0 h r Bp Bm M hI ys t)
          (natP h r Cp Cm M hC xs s) (natH h r xs ys s t)) =
      ((natN h r Bp Bm Cp Cm M hI hC).det * nativeEta h r Bp Bm Cp Cm s t ^ (Fintype.card n - 1) *
          (natR h Bp Bm Cp Cm xs).det * (natS h Bp Bm Cp Cm ys).det) •
        ((Matrix.of fun (_ : Unit) (y : n) =>
            if y = y0 then onePortU h d.hcp t i0 * (nativeSigma h Bp Bm Cp Cm 0)⁻¹ else 0) *
            adjugate (natT h r Bp Bm Cp Cm xs ys s t) *
            ((natR h Bp Bm Cp Cm xs)⁻¹ * borderV (natN h r Bp Bm Cp Cm M hI hC)
              (natP h r Cp Cm M hC xs s)) +
          (nativeEta h r Bp Bm Cp Cm s t * (natT h r Bp Bm Cp Cm xs ys s t).det) •
            (rowSel (R := K) (n := n) (Sum.inl p) *
              borderE (natN h r Bp Bm Cp Cm M hI hC) n)) := by
  have hNu : IsUnit (natN h r Bp Bm Cp Cm M hI hC).det :=
    isUnit_iff_ne_zero.2 (nat_det_ne d h hneg M hI hC hB hC')
  have hRu : IsUnit (natR h Bp Bm Cp Cm xs).det :=
    isUnit_iff_ne_zero.2 (natR_det_ne d h hB hC' xs)
  have hSu : IsUnit (natS h Bp Bm Cp Cm ys).det :=
    isUnit_iff_ne_zero.2 (natS_det_ne d h hB hC' ys)
  have hZ := nat_schur d hs0 hs hsp ht0 ht htp h hneg M xs ys hx hy hI hC hB hC' hA
  refine leftRecord hn _ _ _ _ hNu _ _ _ _ hRu hSu hZ _ _ ?_
  ext u y
  rw [natS_inv d h hB hC' ys, Matrix.mul_diagonal, rowSel_mul]
  simp only [borderU, fromRows_apply_inl, Matrix.neg_apply]
  rw [nat_inv_Q0_row d h hneg M hI hC hB hC' ys t ht0 i0 p hp y]
  by_cases hy' : y = y0
  · subst hy'
    simp [hy0]
  · have : ys y ≠ 0 := fun hz => hy' (hinj (hz.trans hy0.symm))
    simp [this, hy']

/-- **The right endpoint record of the native source** (`rt:four-records`, second line).  Let `q`
be a sorted position in the last block, `q'` its index in `B₊`-order, and let `x₀` be the port of
coarse position `M`.  Then `adj 𝐌 e_q = K₀ (E_R adj T · L_W ρ_M⁻¹ e_{x₀} + η det T · q_N)`. -/
theorem nativeRightRecord (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) (xs ys : n → ℕ)
    (hx : ∀ a, xs a ≤ M) (hy : ∀ b, ys b ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (hA : insG h r Bp Bm Cp Cm s t 0 ≠ 0)
    (hn : Nonempty n) (x0 : n) (hx0 : xs x0 = M) (hinj : Function.Injective xs)
    (q' : Fin Bp.card) (q : Fin k)
    (hq : (q : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + q') :
    adjugate (fromBlocks (natN h r Bp Bm Cp Cm M hI hC) (natQ0 h r Bp Bm M hI ys t)
          (natP h r Cp Cm M hC xs s) (natH h r xs ys s t)) *
        colSel (R := K) (n := n) (Sum.inl q) =
      ((natN h r Bp Bm Cp Cm M hI hC).det * nativeEta h r Bp Bm Cp Cm s t ^ (Fintype.card n - 1) *
          (natR h Bp Bm Cp Cm xs).det * (natS h Bp Bm Cp Cm ys).det) •
        (borderU (natN h r Bp Bm Cp Cm M hI hC) (natQ0 h r Bp Bm M hI ys t) *
            (natS h Bp Bm Cp Cm ys)⁻¹ *
            (adjugate (natT h r Bp Bm Cp Cm xs ys s t) *
              (Matrix.of fun (x : n) (_ : Unit) =>
                if x = x0 then onePortL h d.hcp s q' * (nativeRho h Bp Bm Cp Cm M)⁻¹ else 0)) +
          (nativeEta h r Bp Bm Cp Cm s t * (natT h r Bp Bm Cp Cm xs ys s t).det) •
            (borderE (natN h r Bp Bm Cp Cm M hI hC) n *
              colSel (R := K) (n := n) (Sum.inl q))) := by
  have hNu : IsUnit (natN h r Bp Bm Cp Cm M hI hC).det :=
    isUnit_iff_ne_zero.2 (nat_det_ne d h hneg M hI hC hB hC')
  have hRu : IsUnit (natR h Bp Bm Cp Cm xs).det :=
    isUnit_iff_ne_zero.2 (natR_det_ne d h hB hC' xs)
  have hSu : IsUnit (natS h Bp Bm Cp Cm ys).det :=
    isUnit_iff_ne_zero.2 (natS_det_ne d h hB hC' ys)
  have hZ := nat_schur d hs0 hs hsp ht0 ht htp h hneg M xs ys hx hy hI hC hB hC' hA
  refine rightRecord hn _ _ _ _ hNu _ _ _ _ hRu hSu hZ _ _ ?_
  ext x u
  rw [natR_inv d h hB hC' xs, Matrix.mul_assoc, Matrix.diagonal_mul, mul_colSel]
  simp only [borderV, fromCols_apply_inl, Matrix.neg_apply]
  rw [nat_P_inv_col d h hneg M hI hC hB hC' xs hx s hs q' q hq x]
  by_cases hx' : x = x0
  · subst hx'
    simp [hx0, mul_comm]
  · have : xs x ≠ M := fun hz => hx' (hinj (hz.trans hx0.symm))
    simp [this, hx']

/-- **The left endpoint record at a selected endpoint** (`t = 0`).  The flag `e₀` is the port
`y₀` itself: the one-port value is `1` and the native seed `p_N` vanishes. -/
theorem nativeLeftRecord_selected (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) (xs ys : n → ℕ)
    (hx : ∀ a, xs a ≤ M) (hy : ∀ b, ys b ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (hA : insG h r Bp Bm Cp Cm s t 0 ≠ 0)
    (hn : Nonempty n) (y0 : n) (hy0 : ys y0 = 0) :
    rowSel (R := K) (n := n) (Sum.inr y0) *
        adjugate (fromBlocks (natN h r Bp Bm Cp Cm M hI hC) (natQ0 h r Bp Bm M hI ys t)
          (natP h r Cp Cm M hC xs s) (natH h r xs ys s t)) =
      ((natN h r Bp Bm Cp Cm M hI hC).det * nativeEta h r Bp Bm Cp Cm s t ^ (Fintype.card n - 1) *
          (natR h Bp Bm Cp Cm xs).det * (natS h Bp Bm Cp Cm ys).det) •
        ((Matrix.of fun (_ : Unit) (y : n) =>
            if y = y0 then (nativeSigma h Bp Bm Cp Cm 0)⁻¹ else 0) *
            adjugate (natT h r Bp Bm Cp Cm xs ys s t) *
            ((natR h Bp Bm Cp Cm xs)⁻¹ * borderV (natN h r Bp Bm Cp Cm M hI hC)
              (natP h r Cp Cm M hC xs s))) := by
  have hNu : IsUnit (natN h r Bp Bm Cp Cm M hI hC).det :=
    isUnit_iff_ne_zero.2 (nat_det_ne d h hneg M hI hC hB hC')
  have hRu : IsUnit (natR h Bp Bm Cp Cm xs).det :=
    isUnit_iff_ne_zero.2 (natR_det_ne d h hB hC' xs)
  have hSu : IsUnit (natS h Bp Bm Cp Cm ys).det :=
    isUnit_iff_ne_zero.2 (natS_det_ne d h hB hC' ys)
  have hZ := nat_schur d hs0 hs hsp ht0 ht htp h hneg M xs ys hx hy hI hC hB hC' hA
  have := leftRecord hn _ _ _ _ hNu _ _ _ _ hRu hSu hZ (rowSel (R := K) (n := n) (Sum.inr y0))
    (Matrix.of fun (_ : Unit) (y : n) =>
      if y = y0 then (nativeSigma h Bp Bm Cp Cm 0)⁻¹ else 0) ?_
  · have hE : rowSel (R := K) (n := n) (Sum.inr y0) *
        borderE (natN h r Bp Bm Cp Cm M hI hC) n = (0 : Matrix Unit (Fin k ⊕ n) K) := by
      ext u j
      rw [rowSel_mul]
      rcases j with j | j <;> simp [borderE]
    rw [this, hE, smul_zero, add_zero]
  · ext u y
    rw [natS_inv d h hB hC' ys, Matrix.mul_diagonal, rowSel_mul]
    simp only [borderU, fromRows_apply_inr, Matrix.one_apply]
    by_cases hy' : y0 = y
    · subst hy'
      simp [hy0]
    · simp [hy', Ne.symm hy']

/-- **The right endpoint record at a selected endpoint** (`s = v`).  The flag `e_{Mr+v}` is the
port `x₀` itself: the one-port value is `1` and the native seed `q_N` vanishes. -/
theorem nativeRightRecord_selected (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) (xs ys : n → ℕ)
    (hx : ∀ a, xs a ≤ M) (hy : ∀ b, ys b ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (hA : insG h r Bp Bm Cp Cm s t 0 ≠ 0)
    (hn : Nonempty n) (x0 : n) (hx0 : xs x0 = M) :
    adjugate (fromBlocks (natN h r Bp Bm Cp Cm M hI hC) (natQ0 h r Bp Bm M hI ys t)
          (natP h r Cp Cm M hC xs s) (natH h r xs ys s t)) *
        colSel (R := K) (n := n) (Sum.inr x0) =
      ((natN h r Bp Bm Cp Cm M hI hC).det * nativeEta h r Bp Bm Cp Cm s t ^ (Fintype.card n - 1) *
          (natR h Bp Bm Cp Cm xs).det * (natS h Bp Bm Cp Cm ys).det) •
        (borderU (natN h r Bp Bm Cp Cm M hI hC) (natQ0 h r Bp Bm M hI ys t) *
            (natS h Bp Bm Cp Cm ys)⁻¹ *
            (adjugate (natT h r Bp Bm Cp Cm xs ys s t) *
              (Matrix.of fun (x : n) (_ : Unit) =>
                if x = x0 then (nativeRho h Bp Bm Cp Cm M)⁻¹ else 0))) := by
  have hNu : IsUnit (natN h r Bp Bm Cp Cm M hI hC).det :=
    isUnit_iff_ne_zero.2 (nat_det_ne d h hneg M hI hC hB hC')
  have hRu : IsUnit (natR h Bp Bm Cp Cm xs).det :=
    isUnit_iff_ne_zero.2 (natR_det_ne d h hB hC' xs)
  have hSu : IsUnit (natS h Bp Bm Cp Cm ys).det :=
    isUnit_iff_ne_zero.2 (natS_det_ne d h hB hC' ys)
  have hZ := nat_schur d hs0 hs hsp ht0 ht htp h hneg M xs ys hx hy hI hC hB hC' hA
  have := rightRecord hn _ _ _ _ hNu _ _ _ _ hRu hSu hZ (colSel (R := K) (n := n) (Sum.inr x0))
    (Matrix.of fun (x : n) (_ : Unit) =>
      if x = x0 then (nativeRho h Bp Bm Cp Cm M)⁻¹ else 0) ?_
  · have hE : borderE (natN h r Bp Bm Cp Cm M hI hC) n *
        colSel (R := K) (n := n) (Sum.inr x0) = (0 : Matrix (Fin k ⊕ n) Unit K) := by
      ext i u
      rw [mul_colSel]
      rcases i with i | i <;> simp [borderE]
    rw [this, hE, smul_zero, add_zero]
  · ext x u
    rw [natR_inv d h hB hC' xs, Matrix.mul_assoc, Matrix.diagonal_mul, mul_colSel]
    simp only [borderV, fromCols_apply_inr, Matrix.one_apply]
    by_cases hx' : x = x0
    · subst hx'
      simp [hx0]
    · simp [hx']

omit hs0 hs hsp ht0 ht htp

/-- **The physical flag `e₀` at its sorted position.**  When the label `0` is a native column
(`0 ∈ C₊`, i.e. `t ≠ 0`), it sits at the sorted position `p` of the first block whose index in
`C₊`-order is `i0`, the index used by `onePortU`. -/
theorem native_flag_left (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) (h0 : (0 : ℤ) ∈ Cp) :
    ∃ (i0 : Fin Bp.card) (p : Fin k), (p : ℕ) = i0 ∧ Cp.orderEmbOfFin d.hcp.symm i0 = 0 ∧
      (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC p = 0 := by
  have : (0 : ℤ) ∈ Set.range (Cp.orderEmbOfFin d.hcp.symm) := by
    rw [Finset.range_orderEmbOfFin]; exact_mod_cast h0
  obtain ⟨i0, hi0⟩ := this
  have hle := card_le_chain d M hI
  refine ⟨i0, ⟨i0, by omega⟩, rfl, hi0, ?_⟩
  rw [native_emb_first_col d M hC _ (Fin.cast d.hcp i0) rfl, ← orderEmb_cast Cp d.hcp.symm i0]
  exact hi0

/-- **The physical flag `e_{Mr+v}` at its sorted position.**  When the label `Mr + v` is a native
row (`v ∈ B₊`, i.e. `s ≠ v`), it sits at the sorted position `q` of the last block whose index
in `B₊`-order is `q'`, the index used by `onePortL`. -/
theorem native_flag_right (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) (hv : v ∈ Bp) :
    ∃ (q' : Fin Bp.card) (q : Fin k),
      (q : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * M)).card + q' ∧
        Bp.orderEmbOfFin rfl q' = v ∧
        (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI q = r * M + v := by
  have : v ∈ Set.range (Bp.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact_mod_cast hv
  obtain ⟨q', hq'⟩ := this
  have hk := card_chain_succ d M
  refine ⟨q', ⟨(chainUnion (nativeBlock r Bp Bm) (2 * M)).card + q', by omega⟩, rfl, hq', ?_⟩
  rw [native_emb_last d M hI _ q' rfl, hq']
  ring

/-- The seed `p_N = e_pᵀ E_N` is supported on the first diagonal block. -/
theorem nativeSeedLeft_support (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (p c : Fin k)
    (hp : (p : ℕ) < Bp.card) (hc : Bp.card ≤ (c : ℕ)) :
    (rowSel (R := K) (n := n) (Sum.inl p) * borderE (natN h r Bp Bm Cp Cm M hI hC) n) ()
        (Sum.inl c) = 0 := by
  rw [rowSel_borderE]
  simp only [Sum.elim_inl]
  exact (native_first_inv d h hneg M hI hC hB hC').2 p c hp hc

/-- The seed `q_N = E_N e_q` is supported on the last diagonal block. -/
theorem nativeSeedRight_support (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (q c : Fin k)
    (hq : (chainUnion (nativeBlock r Bp Bm) (2 * M)).card ≤ (q : ℕ))
    (hc : (c : ℕ) < (chainUnion (nativeBlock r Bp Bm) (2 * M)).card) :
    (borderE (natN h r Bp Bm Cp Cm M hI hC) n * colSel (R := K) (n := n) (Sum.inl q))
        (Sum.inl c) () = 0 := by
  rw [borderE_colSel]
  simp only [Sum.elim_inl]
  exact (native_last_inv d h hneg M hI hC hB hC').2 c q hc hq

end nativeSource

end SkewRibbonRecognition
