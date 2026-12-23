/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap
import SkewRestorationBash.OrdinaryLiveChart

/-!
# The actual inverse pencil of an ordinary free head

In `a18twolocal:pencil` the full embedded inverse reads the retained row and column
flags from the diagonals after contraction with the raw matrix. Thus even when an
actual occupied unit is present, a differing flag forces the pencil parameter to
be zero or one. In `rs:asymmetric-two-tail` the first-row gap of the independently
constructed candidate makes the other physical free head lie on that pencil.
-/

open scoped Matrix

namespace SkewRestorationBash

section Pencil

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "Mat" => Matrix ι ι K

private def pencilFlag (S : Finset ι) : S ↪ ι := Function.Embedding.subtype _
private def pencilInclude (S : Finset ι) : Matrix ι S K :=
  (1 : Mat).submatrix id (pencilFlag S)
private def pencilSelect (S : Finset ι) : Matrix S ι K :=
  (1 : Mat).submatrix (pencilFlag S) id

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
-- The rectangular selector uses the ordinary pointwise-field matrix product.
private theorem pencil_mul_include {J : Type*} (S : Finset ι) (A : Matrix J ι K) :
    A * (pencilInclude S : Matrix ι S K) = A.submatrix id (pencilFlag S) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j : ι)]
  · change A i (j : ι) * (1 : Mat) (j : ι) (j : ι) = A i (j : ι)
    rw [Matrix.one_apply_eq, mul_one]
  · intro k _ hk
    change A i k * (1 : Mat) k (j : ι) = 0
    rw [Matrix.one_apply_ne hk, mul_zero]
  · simp

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
private theorem pencil_select_mul {J : Type*} (S : Finset ι) (A : Matrix ι J K) :
    (pencilSelect S : Matrix S ι K) * A = A.submatrix (pencilFlag S) id := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i : ι)]
  · change (1 : Mat) (i : ι) (i : ι) * A (i : ι) j = A (i : ι) j
    rw [Matrix.one_apply_eq, one_mul]
  · intro k _ hk
    change (1 : Mat) (i : ι) k * A k j = 0
    rw [Matrix.one_apply_ne (Ne.symm hk), zero_mul]
  · simp

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
private theorem board_mul_raw_at_col {H : Mat} (B : OrdinaryGapBoard H)
    {j : ι} (hj : j ∈ B.cols) (i : ι) : (B.physicalInverse * H) i j = -(1 : Mat) i j := by
  let U : Matrix ι B.cols K := pencilInclude B.cols
  let S : Matrix B.rows ι K := pencilSelect B.rows
  have hp : B.physicalInverse = -(U * B.inverse * S) := by
    change -((pencilSelect (K := K) B.cols).transpose * B.inverse * S) = _
    have he : (pencilSelect (K := K) B.cols).transpose = U := by
      change ((1 : Mat).submatrix (pencilFlag B.cols) id).transpose =
        (1 : Mat).submatrix id (pencilFlag B.cols)
      rw [Matrix.transpose_submatrix, Matrix.transpose_one]
    rw [he]
  have hraw : B.inverse * H.submatrix (pencilFlag B.rows) (pencilFlag B.cols) =
      (1 : Matrix B.cols B.cols K) := B.inverse_mul_raw
  have h : (B.physicalInverse * H) * U = -U := by
    rw [hp, Matrix.neg_mul, Matrix.neg_mul]
    congr 1
    calc
      _ = U * (B.inverse * ((S * H) * U)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        change U * (B.inverse * ((((pencilSelect B.rows : Matrix B.rows ι K) * H) :
          Matrix B.rows ι K) * (pencilInclude B.cols : Matrix ι B.cols K))) = U
        rw [pencil_select_mul, pencil_mul_include, Matrix.submatrix_submatrix, Function.comp_id,
          Function.id_comp, hraw, Matrix.mul_one]
  change (B.physicalInverse * H) * (pencilInclude B.cols : Matrix ι B.cols K) = -U at h
  rw [pencil_mul_include] at h
  exact congrArg (fun M : Matrix ι B.cols K => M i ⟨j, hj⟩) h

/-- Every retained input row gives `-1` on the raw left contraction's diagonal;
padding at an absent input row gives zero. -/
theorem ordinary_board_row_indicator {H : Mat} (B : OrdinaryGapBoard H) (i : ι) :
    (H * B.physicalInverse) i i = if i ∈ B.rows then -1 else 0 := by
  by_cases hi : i ∈ B.rows
  · rw [ite_eq_left hi, B.row_equation hi i, Matrix.one_apply_eq]
  · rw [ite_eq_right hi, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [B.input_absent hi, mul_zero]

/-- The independent retained output column is read from the raw right contraction.
A coincident row and column produces both indicators, not a discarded position. -/
theorem ordinary_board_col_indicator {H : Mat} (B : OrdinaryGapBoard H) (i : ι) :
    (B.physicalInverse * H) i i = if i ∈ B.cols then -1 else 0 := by
  by_cases hi : i ∈ B.cols
  · rw [ite_eq_left hi, board_mul_raw_at_col B hi i, Matrix.one_apply_eq]
  · rw [ite_eq_right hi, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [B.output_absent hi, zero_mul]

/-- A full physical inverse determines the two literal flag sets. -/
theorem ordinary_board_flags_eq_of_inverse_eq {H : Mat} (A B : OrdinaryGapBoard H)
    (h : A.physicalInverse = B.physicalInverse) : A.rows = B.rows ∧ A.cols = B.cols := by
  constructor
  · ext i
    have hh := congrArg (fun P : Mat => (H * P) i i) h
    simp only [ordinary_board_row_indicator] at hh
    by_cases ha : i ∈ A.rows <;> by_cases hb : i ∈ B.rows <;> simp_all
  · ext i
    have hh := congrArg (fun P : Mat => (P * H) i i) h
    simp only [ordinary_board_col_indicator] at hh
    by_cases ha : i ∈ A.cols <;> by_cases hb : i ∈ B.cols <;> simp_all

private theorem pencil_parameter_of_indicator {a b z τ : K}
    (ha : a = 0 ∨ a = -1) (hb : b = 0 ∨ b = -1) (hz : z = 0 ∨ z = -1)
    (hne : a ≠ b) (h : z = a + τ * (b - a)) : τ = 0 ∨ τ = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hne rfl)
  · have h' : z = -τ := by simpa only [sub_zero, zero_add, mul_neg, mul_one] using h
    rcases hz with rfl | rfl
    · exact Or.inl (neg_eq_zero.mp h'.symm)
    · exact Or.inr (neg_injective h'.symm)
  · have h' : z = -1 + τ := by simpa only [sub_neg_eq_add, zero_add, mul_one] using h
    rcases hz with rfl | rfl
    · right
      calc
        τ = (1 : K) + (-1 + τ) := by ring
        _ = 1 := by rw [← h', add_zero]
    · left
      exact add_left_cancel (h'.symm.trans (add_zero (-1 : K)).symm)
  · exact False.elim (hne rfl)

/-- The complete physical inverse line has no third weak board. The diagonal flag
indicators give the exact `a18twolocal:pencil` conclusion without a terminal-spectrum
classification. If the endpoints have identical flags, the whole line is constant. -/
theorem ordinary_complete_board_pencil {H : Mat} (A B D : OrdinaryGapBoard H) (τ : K)
    (h : D.physicalInverse = A.physicalInverse + τ • (B.physicalInverse - A.physicalInverse)) :
    (D.rows = A.rows ∧ D.cols = A.cols) ∨ (D.rows = B.rows ∧ D.cols = B.cols) := by
  have hparam (ht : τ = 0 ∨ τ = 1) :
      (D.rows = A.rows ∧ D.cols = A.cols) ∨ (D.rows = B.rows ∧ D.cols = B.cols) := by
    rcases ht with h₀ | h₁
    · left
      apply ordinary_board_flags_eq_of_inverse_eq D A
      simpa only [h₀, zero_smul, add_zero] using h
    · right
      apply ordinary_board_flags_eq_of_inverse_eq D B
      have h' : D.physicalInverse =
          A.physicalInverse + (B.physicalInverse - A.physicalInverse) := by
        simpa only [h₁, one_smul] using h
      exact h'.trans (by abel)
  by_cases hr : A.rows = B.rows
  · by_cases hc : A.cols = B.cols
    · have hAB : A.physicalInverse = B.physicalInverse := by
        apply A.solve_unique
        · exact fun _ hi _ => A.output_absent hi
        · exact fun _ hi _ => B.output_absent (hc ▸ hi)
        · intro i hi j
          rw [A.row_equation hi j, B.row_equation (hr ▸ hi) j]
      left
      apply ordinary_board_flags_eq_of_inverse_eq D A
      simpa only [← hAB, sub_self, smul_zero, add_zero] using h
    · have hdiff : ∃ i, ¬ (i ∈ A.cols ↔ i ∈ B.cols) := by
        by_contra! hn
        exact hc (Finset.ext hn)
      obtain ⟨i, hi⟩ := hdiff
      have he := congrArg (fun P : Mat => (P * H) i i) h
      simp only [Matrix.add_mul, Matrix.smul_mul, sub_mul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, ordinary_board_col_indicator] at he
      apply hparam
      apply pencil_parameter_of_indicator _ _ _ ?_ he
      · split_ifs <;> simp
      · split_ifs <;> simp
      · split_ifs <;> simp
      · by_cases ha : i ∈ A.cols <;> by_cases hb : i ∈ B.cols <;> simp_all
  · have hdiff : ∃ i, ¬ (i ∈ A.rows ↔ i ∈ B.rows) := by
      by_contra! hn
      exact hr (Finset.ext hn)
    obtain ⟨i, hi⟩ := hdiff
    have he := congrArg (fun P : Mat => (H * P) i i) h
    simp only [Matrix.mul_add, Matrix.mul_smul, mul_sub, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, ordinary_board_row_indicator] at he
    rw [← mul_sub] at he
    apply hparam
    apply pencil_parameter_of_indicator _ _ _ ?_ he
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs <;> simp
    · by_cases ha : i ∈ A.rows <;> by_cases hb : i ∈ B.rows <;> simp_all

end Pencil

section AsymmetricPair

variable {w : ℕ} {K : Type*} [Field K]
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K

private theorem unnormalize_normalized (G : Matˣ) (P : Mat) :
    normalizedInverse G⁻¹ (normalizedInverse G P) = P := by
  change (↑((G⁻¹)⁻¹) : Mat) * ((↑G⁻¹ : Mat) * P * (↑G : Mat)) * (↑G⁻¹ : Mat) = P
  rw [inv_inv]
  calc
    _ = ((G : Mat) * (↑G⁻¹ : Mat)) * P * ((G : Mat) * (↑G⁻¹ : Mat)) := by
      simp only [Matrix.mul_assoc]
    _ = P := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

private theorem unnormalize_pencil (G : Matˣ) (P₀ P₁ P : Mat) (τ : K)
    (h : normalizedInverse G P =
      normalizedInverse G P₀ + τ • (normalizedInverse G P₁ - normalizedInverse G P₀)) :
    P = P₀ + τ • (P₁ - P₀) := by
  have hh := congrArg (normalizedInverse G⁻¹) h
  have hadd (A B : Mat) : normalizedInverse G⁻¹ (A + B) =
      normalizedInverse G⁻¹ A + normalizedInverse G⁻¹ B := by
    simp only [normalizedInverse, Matrix.mul_add, Matrix.add_mul]
  have hsub (A B : Mat) : normalizedInverse G⁻¹ (A - B) =
      normalizedInverse G⁻¹ A - normalizedInverse G⁻¹ B := by
    simp only [normalizedInverse, mul_sub, sub_mul]
  have hsmul (A : Mat) : normalizedInverse G⁻¹ (τ • A) = τ • normalizedInverse G⁻¹ A := by
    simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul]
  simpa only [hadd, hsub, hsmul, unnormalize_normalized] using hh

/-- Equal literal retained flags give the same embedded inverse in a common actual gauge. -/
theorem normalized_inverse_eq_of_board_flags {H : Mat} (A B : OrdinaryGapBoard H)
    (G : Matˣ) (hr : A.rows = B.rows) (hc : A.cols = B.cols) :
    normalizedInverse G A.physicalInverse = normalizedInverse G B.physicalInverse := by
  apply congrArg (normalizedInverse G)
  apply A.solve_unique
  · exact fun _ hi _ => A.output_absent hi
  · exact fun _ hi _ => B.output_absent (hc ▸ hi)
  · intro i hi j
    rw [A.row_equation hi j, B.row_equation (hr ▸ hi) j]

/-- Subtract the known actual live member from the original full paired sum.
The source and candidate gaps can have different scalars. The actual unknown
lies on the candidate's physical pencil, and the nonzero source gap rules out
the live vertex. The recovered flags are the full candidate flags, including
all occupied units. -/
theorem ordinary_zero_head_of_asymmetric_pair {H Hopp : Mat}
    (Z V L : OrdinaryGapBoard H) (Vopp : OrdinaryGapBoard Hopp)
    (G Gopp : Matˣ) (F : Mat) (B : PS) (hB : PowerSeries.constantCoeff B = 1)
    (cF cU : K) (hF : cF ≠ 0) (hU : cU ≠ 0)
    (hgap : normalizedInverse G V.physicalInverse - normalizedInverse G Z.physicalInverse =
      cU • coframeTensor w 1 B)
    (hsource : F = (normalizedInverse Gopp Vopp.physicalInverse +
      normalizedInverse G V.physicalInverse) - cF • coframeTensor w 1 B)
    (hpair : F = normalizedInverse Gopp Vopp.physicalInverse +
      normalizedInverse G L.physicalInverse) :
    L.rows = Z.rows ∧ L.cols = Z.cols := by
  let T := coframeTensor w (1 : PS) B
  let Q₀ := normalizedInverse G Z.physicalInverse
  let Q₁ := normalizedInverse G V.physicalInverse
  let Q := normalizedInverse G L.physicalInverse
  let Qopp := normalizedInverse Gopp Vopp.physicalInverse
  have hΔ : Q₁ - Q₀ = cU • T := hgap
  have hsum : Qopp + Q = (Qopp + Q₁) - cF • T := hpair.symm.trans hsource
  have hQ : Q = Q₁ - cF • T := by
    exact add_left_cancel (hsum.trans (add_sub_assoc _ _ _))
  have hmul : (cF / cU) * cU = cF := by rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hU, mul_one]
  have hs : ((1 : K) - cF / cU) * cU = cU - cF := by
    rw [sub_mul, one_mul, hmul]
  have hpline : Q = Q₀ + ((1 : K) - cF / cU) • (Q₁ - Q₀) := by
    have hsum' : Q₀ + (cU • T) = Q₁ := by rw [← hΔ]; abel
    calc
      _ = Q₁ - cF • T := hQ
      _ = (Q₀ + cU • T) - cF • T := by rw [hsum']
      _ = Q₀ + (cU - cF) • T := by rw [sub_smul]; abel
      _ = _ := by rw [hΔ, smul_smul, hs]
  have hraw := unnormalize_pencil G Z.physicalInverse V.physicalInverse L.physicalInverse
    ((1 : K) - cF / cU) hpline
  rcases ordinary_complete_board_pencil Z V L _ hraw with hz | hv
  · exact hz
  · have he : Q = Q₁ := normalized_inverse_eq_of_board_flags L V G hv.1 hv.2
    have hc : T 0 (Fin.last w) = 1 := by
      simp only [T, coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.val_zero,
        Fin.rev_last, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, hB, mul_one]
    have hh : Q₁ 0 (Fin.last w) = Q₁ 0 (Fin.last w) - cF := by
      have h := congrArg (fun P : Mat => P 0 (Fin.last w)) (he.symm.trans hQ)
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hc, mul_one] using h
    have hf : cF = 0 := by
      have ht := congrArg (fun a : K => Q₁ 0 (Fin.last w) - a) hh
      convert ht.symm using 1 <;> ring
    exact False.elim (hF hf)

/-- The actual zero head has exactly the chosen row and column deletions.
This records the two compiler slots separately even if their numerical labels coincide. -/
theorem ordinary_zero_head_omissions {H Hopp : Mat}
    (Z V L : OrdinaryGapBoard H) (Vopp : OrdinaryGapBoard Hopp)
    (s t : Seat) (hr : Z.rows = V.rows.erase s) (hc : Z.cols = V.cols.erase t)
    (G Gopp : Matˣ) (F : Mat) (B : PS) (hB : PowerSeries.constantCoeff B = 1)
    (cF cU : K) (hF : cF ≠ 0) (hU : cU ≠ 0)
    (hgap : normalizedInverse G V.physicalInverse - normalizedInverse G Z.physicalInverse =
      cU • coframeTensor w 1 B)
    (hsource : F = (normalizedInverse Gopp Vopp.physicalInverse +
      normalizedInverse G V.physicalInverse) - cF • coframeTensor w 1 B)
    (hpair : F = normalizedInverse Gopp Vopp.physicalInverse +
      normalizedInverse G L.physicalInverse) :
    L.rows = V.rows.erase s ∧ L.cols = V.cols.erase t := by
  obtain ⟨hrows, hcols⟩ :=
    ordinary_zero_head_of_asymmetric_pair Z V L Vopp G Gopp F B hB cF cU hF hU hgap hsource hpair
  exact ⟨hrows.trans hr, hcols.trans hc⟩

end AsymmetricPair

section CandidateGap

variable {w : ℕ} {K : Type*} [Field K]
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K
local notation "e₀" => (Pi.single 0 1 : Seat → K)
local notation "eₜ" => (Pi.single (Fin.last w) 1 : Seat → K)

private theorem pencil_turn_first_row (g h : PSˣ) (r : Seat → K) :
    ordinaryCapFrameTurn g h (Matrix.vecMulVec e₀ r) =
      Matrix.vecMulVec
        (powerSeriesToeplitz w (↑((h * g)⁻¹) : PS) *ᵥ (fun i => r i.rev))
        (coframeRow w ((h : PS) * (g : PS))) := by
  have hflip : ordinaryCapTurn (Matrix.vecMulVec e₀ r) =
      Matrix.vecMulVec (fun i => r i.rev) eₜ := by
    apply Matrix.ext
    intro i j
    change e₀ j.rev * r i.rev = r i.rev * eₜ j
    by_cases hj : j = Fin.last w
    · subst j
      simp
    · have hj' : j.rev ≠ 0 := fun h => hj (Fin.rev_injective (h.trans (Fin.rev_last w).symm))
      rw [Pi.single_eq_of_ne hj', Pi.single_eq_of_ne hj, zero_mul, mul_zero]
  have hlast (q : PS) : eₜ ᵥ* powerSeriesToeplitz w q = coframeRow w q := by
    rw [Matrix.single_one_vecMul]
    funext j
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n q) (w + 1) (Fin.last w) j =
      PowerSeries.coeff j.rev.val q
    have hj : j.val ≤ w := Nat.lt_succ_iff.mp j.isLt
    simp [hj, Fin.val_rev]
  rw [ordinaryCapFrameTurn, hflip, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    hlast, Units.val_mul]

private theorem pencil_coframe_one : coframeColumn w (1 : PS) = e₀ := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [coframeColumn]
  · have hi : i.val ≠ 0 := fun hz => h (Fin.ext hz)
    simp [coframeColumn, PowerSeries.coeff_one, Pi.single_eq_of_ne h, hi]

/-- The actual candidate has a nonzero full rank-one live-to-zero gap for any legal
ordinary allocation, including a spanning zero choice. The two separately computed
cap creation gauges and the actual whole turn fix its row to the common cap product.
The two endpoints differ at a real omitted flag, forcing the coefficient to be nonzero. -/
theorem ordinary_candidate_gap_of_actual_caps {H Hopp : Mat}
    (cap V Z : OrdinaryGapBoard H) (capOpp Vopp Zopp : OrdinaryGapBoard Hopp)
    (g h : PSˣ)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ = creationColumn cap.physicalInverse H e₀)
    (hh : (capSeriesGauge w h : Mat) *ᵥ e₀ = creationColumn capOpp.physicalInverse Hopp e₀)
    (hzero : 0 ∉ cap.cols) (hzeroOpp : 0 ∉ capOpp.cols)
    (hrV : cap.rows ⊆ V.rows) (hrZ : cap.rows ⊆ Z.rows)
    (hcV : V.cols ⊆ insert 0 cap.cols) (hcZ : Z.cols ⊆ insert 0 cap.cols)
    (hrVo : capOpp.rows ⊆ Vopp.rows) (hrZo : capOpp.rows ⊆ Zopp.rows)
    (hcVo : Vopp.cols ⊆ insert 0 capOpp.cols) (hcZo : Zopp.cols ⊆ insert 0 capOpp.cols)
    (hturnV : ordinaryCapTurn Vopp.physicalInverse = V.physicalInverse)
    (hturnZ : ordinaryCapTurn Zopp.physicalInverse = Z.physicalInverse)
    (s : Seat) (hs : s ∈ V.rows) (hsZ : s ∉ Z.rows) :
    ∃ k : K, k ≠ 0 ∧
      normalizedInverse (capSeriesGauge w g) V.physicalInverse -
        normalizedInverse (capSeriesGauge w g) Z.physicalInverse =
        k • coframeTensor w 1 ((h : PS) * (g : PS)) := by
  obtain ⟨r, hr⟩ := ordinary_normalized_gap_first_row cap V Z g hg hzero hrV hrZ hcV hcZ
  obtain ⟨rOpp, hrOpp⟩ := ordinary_normalized_gap_first_row capOpp Vopp Zopp h hh hzeroOpp
    hrVo hrZo hcVo hcZo
  have ht := congrArg (ordinaryCapFrameTurn g h) hrOpp
  have hsub (A B : Mat) : ordinaryCapFrameTurn g h (A - B) =
      ordinaryCapFrameTurn g h A - ordinaryCapFrameTurn g h B := by
    have he : ordinaryCapTurn (A - B) = ordinaryCapTurn A - ordinaryCapTurn B := rfl
    simp only [ordinaryCapFrameTurn, he, mul_sub, sub_mul]
  rw [hsub, ordinary_cap_frame_turn_normalized, ordinary_cap_frame_turn_normalized,
    hturnV, hturnZ, pencil_turn_first_row] at ht
  let v := powerSeriesToeplitz w (↑((h * g)⁻¹) : PS) *ᵥ (fun i => rOpp i.rev)
  let ρ := coframeRow w ((h : PS) * (g : PS))
  have he : Matrix.vecMulVec e₀ r = Matrix.vecMulVec v ρ := hr.symm.trans ht
  have hrow (j : Seat) : r j = v 0 * ρ j := by
    have h' := congrArg (fun M : Mat => M 0 j) he
    simpa only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] using h'
  have hsc : Matrix.vecMulVec e₀ r = v 0 • coframeTensor w 1 ((h : PS) * (g : PS)) := by
    apply Matrix.ext
    intro i j
    simp only [coframeTensor, pencil_coframe_one, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, hrow]
    change e₀ i * (v 0 * ρ j) = v 0 * (e₀ i * ρ j)
    ring
  refine ⟨v 0, ?_, hr.trans hsc⟩
  intro hz
  have hnorm : normalizedInverse (capSeriesGauge w g) V.physicalInverse =
      normalizedInverse (capSeriesGauge w g) Z.physicalInverse := by
    have hn := hr.trans hsc
    rw [hz, zero_smul] at hn
    exact sub_eq_zero.mp hn
  have hp : V.physicalInverse = Z.physicalInverse := by
    have hh' := congrArg (normalizedInverse (capSeriesGauge w g)⁻¹) hnorm
    simpa only [unnormalize_normalized] using hh'
  exact hsZ ((ordinary_board_flags_eq_of_inverse_eq V Z hp).1 ▸ hs)

end CandidateGap

section PinnedWords

open SkewGluing
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw)

private theorem pencil_word_bit_of_flag {x : ℤ} (P : Prop) [Decidable P]
    (hx : x = 0 ∨ x = 1) (h : P ↔ x = 1) : x = if P then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP]
    exact h.mp hP
  · rw [ite_eq_right hP]
    exact hx.resolve_right (fun he => hP (h.mpr he))

/-- A recovered actual free head gives the complete original marked-word
comparison. Flag membership belongs to the actual clipped original board;
transporting its simultaneous flags never removes an occupied scalar unit. -/
theorem free_head_words_of_pencil_flags {H U : Diagram} (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) {w : ℕ} {offs : ℤ}
    (hwidth : span U = w) (hoff : 0 ≤ offs) (hspan : offs + w ≤ (span H : ℤ))
    {K : Type*} [Field K] {raw : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (L V : OrdinaryGapBoard raw) (s t : Fin (w + 1))
    (hs : s ∈ V.rows) (ht : t ∈ V.cols)
    (hL : ∀ c : Fin (w + 1),
      (c ∈ L.rows ↔ offs + (c.val : ℤ) ∈ betaX H) ∧
        (c ∈ L.cols ↔ offs + (c.val : ℤ) ∈ betaY H))
    (hV : ∀ c : Fin (w + 1),
      (c ∈ V.rows ↔ (c.val : ℤ) ∈ betaX U) ∧ (c ∈ V.cols ↔ (c.val : ℤ) ∈ betaY U))
    (hflags : (L.rows = V.rows ∧ L.cols = V.cols) ∨
      (L.rows = V.rows.erase s ∧ L.cols = V.cols.erase t)) :
    ∀ c : Fin (w + 1),
      (Xw H (offs + (c.val : ℤ)) = Xw U c.val ∧
        Yw H (offs + (c.val : ℤ)) = Yw U c.val) ∨
      (Xw H (offs + (c.val : ℤ)) = Xw U c.val - (if c = s then 1 else 0) ∧
        Yw H (offs + (c.val : ℤ)) = Yw U c.val - (if c = t then 1 else 0)) := by
  intro c
  have hc : (c.val : ℤ) ≤ w := by have := c.isLt; omega
  have hd : 0 ≤ (c.val : ℤ) := by omega
  have hbox {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
      (hk : 0 ≤ k) (hk' : k ≤ (span D : ℤ)) :
      (k ∈ betaX D ↔ Xw D k = 1) ∧ (k ∈ betaY D ↔ Yw D k = 1) := by
    constructor
    · rw [mem_betaX_iff_Xw hD]
      by_cases h : k = 0
      · subst k
        simp [Xw_zero]
      · simp [show (1 : ℤ) ≤ k by omega, hk']
    · rw [mem_betaY_iff_Yw hD]
      by_cases h : k = (span D : ℤ)
      · rw [h, Yw_span (SkewGluing.span_pos hD)]
        simp
      · simp [hk, show k < (span D : ℤ) by omega]
  obtain ⟨hX, hY⟩ := hbox hH (by omega : 0 ≤ offs + (c.val : ℤ)) (by omega)
  obtain ⟨hU₁, hU₂⟩ := hbox hU hd (by omega)
  have hx := pencil_word_bit_of_flag (c ∈ L.rows)
    (Xw_bit hH (by omega : 0 ≤ offs + (c.val : ℤ)) (by omega)) ((hL c).1.trans hX)
  have hy := pencil_word_bit_of_flag (c ∈ L.cols)
    (Yw_bit hH (by omega : 0 ≤ offs + (c.val : ℤ)) (by omega)) ((hL c).2.trans hY)
  have hxU := pencil_word_bit_of_flag (c ∈ V.rows) (Xw_bit hU hd (by omega))
    ((hV c).1.trans hU₁)
  have hyU := pencil_word_bit_of_flag (c ∈ V.cols) (Yw_bit hU hd (by omega))
    ((hV c).2.trans hU₂)
  rcases hflags with h | h
  · left
    rw [hx, hy, hxU, hyU, h.1, h.2]
    exact ⟨rfl, rfl⟩
  · right
    rw [hx, hy, hxU, hyU, h.1, h.2]
    simp only [Finset.mem_erase]
    constructor
    · by_cases hcs : c = s
      · subst c
        simp [hs]
      · simp [hcs]
    · by_cases hct : c = t
      · subst c
        simp [ht]
      · simp [hct]

/-- Read all recovered actual free heads in the original integer coordinate
window, in the form consumed by `ordinary_live_pinned_words_of_heads`. -/
theorem ordinary_free_head_words {H U : Diagram} (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) {w M : ℕ} {p : ℤ} (hp : 0 < p)
    (hwidth : span U = w) (hspan : (span H : ℤ) = (M : ℤ) * p + w)
    {K : Type*} [Field K] {raw : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (V : OrdinaryGapBoard raw) (L : ℤ → OrdinaryGapBoard raw)
    (s t : Fin (w + 1)) (hs : s ∈ V.rows) (ht : t ∈ V.cols)
    (hV : ∀ c : Fin (w + 1),
      (c ∈ V.rows ↔ (c.val : ℤ) ∈ betaX U) ∧ (c ∈ V.cols ↔ (c.val : ℤ) ∈ betaY U))
    (hL : ∀ j : ℤ, 0 < j → j < M → ∀ c : Fin (w + 1),
      (c ∈ (L j).rows ↔ j * p + (c.val : ℤ) ∈ betaX H) ∧
        (c ∈ (L j).cols ↔ j * p + (c.val : ℤ) ∈ betaY H))
    (hflags : ∀ j : ℤ, 0 < j → j < M →
      ((L j).rows = V.rows ∧ (L j).cols = V.cols) ∨
        ((L j).rows = V.rows.erase s ∧ (L j).cols = V.cols.erase t)) :
    ∀ j : ℤ, 0 < j → j < M → ∀ c : ℤ, 0 ≤ c → c ≤ w →
      (Xw H (j * p + c) = Xw U c ∧ Yw H (j * p + c) = Yw U c) ∨
      (Xw H (j * p + c) = Xw U c - (if c = (s.val : ℤ) then 1 else 0) ∧
        Yw H (j * p + c) = Yw U c - (if c = (t.val : ℤ) then 1 else 0)) := by
  intro j hj₀ hj c hc₀ hc
  let a : Fin (w + 1) := ⟨c.toNat, by omega⟩
  have ha : (a.val : ℤ) = c := Int.toNat_of_nonneg hc₀
  have hsa : a = s ↔ c = (s.val : ℤ) := by
    rw [← ha]
    exact ⟨fun h => congrArg (fun i : Fin (w + 1) => (i.val : ℤ)) h,
      fun h => Fin.ext (Int.ofNat_inj.mp h)⟩
  have hta : a = t ↔ c = (t.val : ℤ) := by
    rw [← ha]
    exact ⟨fun h => congrArg (fun i : Fin (w + 1) => (i.val : ℤ)) h,
      fun h => Fin.ext (Int.ofNat_inj.mp h)⟩
  have hJ : j * p + w ≤ (span H : ℤ) := by
    rw [hspan]
    exact add_le_add (mul_le_mul_of_nonneg_right hj.le hp.le) le_rfl
  have hh := free_head_words_of_pencil_flags hH hU hwidth (mul_nonneg hj₀.le hp.le)
    hJ (L j) V s t hs ht (hL j hj₀ hj) hV (hflags j hj₀ hj) a
  simpa only [ha, hsa, hta] using hh


private theorem original_marked_word_at_remainder {H U : Diagram} {p w s t : ℤ} {M : ℕ}
    (hp : w < p) (hw : 0 < w) (hspan : (span H : ℤ) = (M : ℤ) * p + w)
    (hlo : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H c = Xw U c - (if c = s then 1 else 0) ∧ Yw H c = Yw U c)
    (hhi : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H ((M : ℤ) * p + c) = Xw U c ∧
        Yw H ((M : ℤ) * p + c) = Yw U c - (if c = t then 1 else 0))
    (hheads : ∀ j : ℤ, 0 < j → j < M → ∀ c : ℤ, 0 ≤ c → c ≤ w →
      (Xw H (j * p + c) = Xw U c ∧ Yw H (j * p + c) = Yw U c) ∨
      (Xw H (j * p + c) = Xw U c - (if c = s then 1 else 0) ∧
        Yw H (j * p + c) = Yw U c - (if c = t then 1 else 0)))
    {k : ℤ} (hk : 0 ≤ k) (hN : k ≤ span H) (hc : k % p ≤ w) :
    (k % p ≠ s → Xw H k = Xw U (k % p)) ∧
      (k % p ≠ t → Yw H k = Yw U (k % p)) := by
  let j := k / p
  let c := k % p
  have hp₀ : 0 < p := by omega
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hk hp₀.le
  have hj : j ≤ M := by
    have he : k / p < (M : ℤ) + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hp₀]
      nlinarith
    change k / p ≤ (M : ℤ)
    omega
  have hc₀ : 0 ≤ c := Int.emod_nonneg _ hp₀.ne'
  have hkc : j * p + c = k := by
    have he : p * j + c = k := Int.mul_ediv_add_emod k p
    rwa [mul_comm] at he
  change (c ≠ s → Xw H k = Xw U c) ∧ (c ≠ t → Yw H k = Yw U c)
  rcases eq_or_lt_of_le hj₀ with hjz | hjp
  · have he : k = c := by rw [← hjz, zero_mul, zero_add] at hkc; exact hkc.symm
    rw [he]
    obtain ⟨hX, hY⟩ := hlo c hc₀ hc
    exact ⟨fun hn => by simpa only [ite_eq_right hn, sub_zero] using hX, fun _ => hY⟩
  · rcases lt_or_eq_of_le hj with hjl | hjm
    · obtain h | h := hheads j hjp hjl c hc₀ hc
      · rw [hkc] at h
        exact ⟨fun _ => h.1, fun _ => h.2⟩
      · rw [hkc] at h
        exact ⟨fun hn => by simpa only [ite_eq_right hn, sub_zero] using h.1,
          fun hn => by simpa only [ite_eq_right hn, sub_zero] using h.2⟩
    · rw [hjm] at hkc
      obtain ⟨hX, hY⟩ := hhi c hc₀ hc
      rw [hkc] at hX hY
      exact ⟨fun _ => hX, fun hn => by simpa only [ite_eq_right hn, sub_zero] using hY⟩

private theorem ordinary_live_read_bounds {p w k : ℤ} {M : ℕ}
    (hp : w < p) (hw : 0 < w) (hM : 1 ≤ M) (hk : 0 ≤ k) (hN : k ≤ (M : ℤ) * p + w) :
    let read := ordinaryLiveReadPosition p ((M : ℤ) * p) (natPos p M k)
    (0 ≤ read ∧ read ≤ (M : ℤ) * p + w) ∧ read % p = k % p := by
  let J : ℤ := M
  let n := J * p
  have hp₀ : 0 < p := by omega
  have hn : p ≤ n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ J by omega) hp₀.le
  let l := natPos p J k
  have hl : 0 ≤ l ∧ l ≤ p + w := by
    by_cases h₀ : k ≤ 0
    · simp [l, natPos, h₀]; omega
    · change 0 ≤ natPos p J k ∧ natPos p J k ≤ p + w
      rw [natPos, ite_eq_right h₀]
      let q := (k - 1) / p
      let c := (k - 1) % p
      have hc₀ : 0 ≤ c := Int.emod_nonneg _ hp₀.ne'
      have hcp : c < p := Int.emod_lt_of_pos _ hp₀
      have he : p * q + c = k - 1 := Int.mul_ediv_add_emod _ _
      change 0 ≤ k - p * min q (J - 1) ∧ k - p * min q (J - 1) ≤ p + w
      by_cases hq : q ≤ J - 1
      · rw [min_eq_left hq]
        omega
      · rw [min_eq_right (by omega : J - 1 ≤ q)]
        have hmul := mul_le_mul_of_nonneg_left (show J - 1 ≤ q by omega) hp₀.le
        have hm : p * (J - 1) = n - p := by dsimp [n]; ring
        change k ≤ n + w at hN
        constructor <;> omega
  have hmod : l % p = k % p := by
    by_cases h₀ : k ≤ 0
    · have he : k = 0 := by omega
      simp [l, he, natPos]
    · change natPos p J k % p = k % p
      rw [natPos, ite_eq_right h₀]
      have hrew : k - p * min ((k - 1) / p) (J - 1) =
          k + (-min ((k - 1) / p) (J - 1)) * p := by ring
      rw [hrew, Int.add_mul_emod_self_right]
  change (0 ≤ ordinaryLiveReadPosition p n l ∧ ordinaryLiveReadPosition p n l ≤ n + w) ∧
    ordinaryLiveReadPosition p n l % p = k % p
  by_cases h : l < p
  · rw [ordinaryLiveReadPosition, ite_eq_left h]
    exact ⟨⟨hl.1, by omega⟩, hmod⟩
  · rw [ordinaryLiveReadPosition, ite_eq_right h]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hrew : n + (l - p) = l + (J - 1) * p := by dsimp [n]; ring
    rw [hrew, Int.add_mul_emod_self_right, hmod]

/-- Once the singly live pairs are allocated by the pencil, the two literal head
choices agree off their own omitted slots. Combined with stationarity of every
actual private flag, this is the pinned original-word premise of the chart decoder. -/
theorem ordinary_live_pinned_words_of_heads {H U : Diagram} {p w s t : ℤ} {M : ℕ}
    (hM : 1 ≤ M) (hp : w < p) (hw : 0 < w)
    (hspan : (span H : ℤ) = (M : ℤ) * p + w)
    (hlo : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H c = Xw U c - (if c = s then 1 else 0) ∧ Yw H c = Yw U c)
    (hhi : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H ((M : ℤ) * p + c) = Xw U c ∧
        Yw H ((M : ℤ) * p + c) = Yw U c - (if c = t then 1 else 0))
    (hheads : ∀ j : ℤ, 0 < j → j < M → ∀ c : ℤ, 0 ≤ c → c ≤ w →
      (Xw H (j * p + c) = Xw U c ∧ Yw H (j * p + c) = Yw U c) ∨
      (Xw H (j * p + c) = Xw U c - (if c = s then 1 else 0) ∧
        Yw H (j * p + c) = Yw U c - (if c = t then 1 else 0)))
    (hprivate : ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) → w < k % p →
      Xw H k = Xw H (k % p) ∧ Yw H k = Yw H (k % p)) :
    ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) →
      let read := ordinaryLiveReadPosition p ((M : ℤ) * p) (natPos p M k)
      (k % p ∉ holesB .a s t → Xw H k = Xw H read) ∧
      (k % p ∉ holesA .a s t → Yw H k = Yw H read) := by
  intro k hk hN
  let read := ordinaryLiveReadPosition p ((M : ℤ) * p) (natPos p M k)
  obtain ⟨⟨hr₀, hr⟩, hrmod⟩ :=
    ordinary_live_read_bounds hp hw hM hk (by omega : k ≤ (M : ℤ) * p + w)
  change (k % p ∉ holesB .a s t → Xw H k = Xw H read) ∧
    (k % p ∉ holesA .a s t → Yw H k = Yw H read)
  have hrN : read ≤ (span H : ℤ) := by omega
  by_cases hc : k % p ≤ w
  · obtain ⟨hX, hY⟩ := original_marked_word_at_remainder hp hw hspan hlo hhi hheads hk hN hc
    obtain ⟨hrX, hrY⟩ := original_marked_word_at_remainder hp hw hspan hlo hhi hheads hr₀ hrN
      (by rwa [hrmod])
    rw [hrmod] at hrX hrY
    simp only [holesB, holesA, Finset.mem_singleton]
    exact ⟨fun h => (hX h).trans (hrX h).symm, fun h => (hY h).trans (hrY h).symm⟩
  · obtain ⟨hX, hY⟩ := hprivate k hk hN (by omega)
    obtain ⟨hrX, hrY⟩ := hprivate read hr₀ hrN (by rw [hrmod]; omega)
    rw [hrmod] at hrX hrY
    exact ⟨fun _ => hX.trans hrX.symm, fun _ => hY.trans hrY.symm⟩

end PinnedWords

end SkewRestorationBash
