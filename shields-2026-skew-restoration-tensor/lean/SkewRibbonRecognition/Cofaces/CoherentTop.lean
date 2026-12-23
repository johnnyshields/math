-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoherentTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoherentTop.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoherentTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoherentCoface
import SkewCoframeRigidity.FixedCap.StageOne

/-!
# The top letter of a coherent coface numerator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:zero-matrix`) over the coherent letter field
`CohField`, in which `H_0 = ϑ` and the letters `H_k`, `k ≥ 1`, are independent of `ϑ`.

For a profile `J` and a value `0 < a < N_J` that is not a row, the numerator coefficient
`P_a = [HG]_a` of the complete right coframe is `±` the coherent Jacobi-Trudi determinant of the
sorted bordered board over that of the retained lower block.  The numerator board is connected
with head `H ≥ a`, every letter of the denominator lies below `H`, and the numerator has degree one
in its top letter `h_H` with the nonzero proper corner as coefficient.  Hence `P_a` lies in no
letter field `ℚ(h_0, …, h_{L-1})` with `L ≤ a`: "a nonzero `Q_A` has an actual connected numerator
with head at least `A > v`, and every denominator factor has smaller ceiling.  It cannot be
mark-only."  The left coframe numerator `Q_A` is the same coefficient on the rotated profile.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap
open scoped Matrix

theorem cohH_mem_letterField {L : ℕ} {e : ℤ} (he : e < L) : cohH e ∈ letterField L :=
  letterOf_mem he

theorem cohH_eq_algebraMap (e : ℤ) :
    cohH e = algebraMap CohRing CohField (letterOf (MvPolynomial.X : ℕ → CohRing) e) := by
  unfold cohH cohLetters
  exact letterOf_map (algebraMap CohRing CohField) (map_zero _) MvPolynomial.X e

/-- **A weakly feasible coherent Jacobi-Trudi determinant is nonzero**, units included. -/
theorem det_jtG_cohH_ne_zero {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) : (jtG cohH ξ ζ).det ≠ 0 := by
  set A : Matrix (Fin k) (Fin k) CohRing :=
    Matrix.of fun i j => letterOf (MvPolynomial.X : ℕ → CohRing) (ξ i - ζ j) with hA
  have hmap : jtG cohH ξ ζ = A.map (algebraMap CohRing CohField) := by
    ext i j; simp [jtG, hA, cohH_eq_algebraMap]
  set φ : CohRing →+* CohRing := (physSpec : CohRing →ₐ[ℚ] CohRing).toRingHom with hφ
  set ψ : CompleteRing →+* CohRing := (physInclude : CompleteRing →ₐ[ℚ] CohRing).toRingHom with hψ
  have hspec : φ.mapMatrix A = ψ.mapMatrix (betaBoard ξ ζ) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hA, Matrix.of_apply, betaBoard, hφ, hψ]
    exact physSpec_letterOf _
  have hAne : A.det ≠ 0 := by
    intro h0
    have h1 := RingHom.map_det φ A
    have h2 := RingHom.map_det ψ (betaBoard ξ ζ)
    rw [hspec, ← h2, h0, map_zero] at h1
    exact betaBoard_det_ne_zero ξ ζ hξ hζ hle
      (physInclude_injective (by rw [map_zero]; exact h1.symm))
  have h3 := RingHom.map_det (algebraMap CohRing CohField) A
  rw [RingHom.mapMatrix_apply] at h3
  rw [hmap, ← h3]
  exact (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).mpr hAne

/-- **The top-letter expansion.**  For strictly decreasing lists with top label
`M = ξ_0 - ζ_last`, the determinant is `h_M` times the signed proper corner plus a remainder, and
the corner and the remainder use only letters below `M`. -/
theorem jtG_top_split {k : ℕ} {ξ ζ : Fin (k + 1) → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    {M : ℕ} (hM : (M : ℤ) = ξ 0 - ζ (Fin.last k)) :
    (jtG cohH (fun i => ξ i.succ) (fun j => ζ j.castSucc)).det ∈ letterField M ∧
      ∃ d ∈ letterField M, (jtG cohH ξ ζ).det =
        cohH M * ((-1) ^ k * (jtG cohH (fun i => ξ i.succ) (fun j => ζ j.castSucc)).det) + d := by
  have hrow : ∀ (i : Fin k) (j : Fin (k + 1)), ξ i.succ - ζ j < M := by
    intro i j
    have h1 : ξ i.succ < ξ 0 := hξ (Fin.succ_pos i)
    have h2 : ζ (Fin.last k) ≤ ζ j := hζ.antitone (Fin.le_last j)
    omega
  have hsub : ∀ x : Fin (k + 1), ((jtG cohH ξ ζ).submatrix Fin.succ x.succAbove).det ∈
      letterField M :=
    fun x => det_mem_subfield _ _ fun i j => cohH_mem_letterField (hrow i _)
  refine ⟨det_mem_subfield _ _ fun i j => cohH_mem_letterField (hrow i _), ?_⟩
  refine ⟨∑ j : Fin k, (-1) ^ (j.castSucc : ℕ) * jtG cohH ξ ζ 0 j.castSucc *
      ((jtG cohH ξ ζ).submatrix Fin.succ j.castSucc.succAbove).det, ?_, ?_⟩
  · refine Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (Subfield.mul_mem _ ?_ ?_) (hsub _)
    · exact Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _
    · refine cohH_mem_letterField ?_
      have : ζ (Fin.last k) < ζ j.castSucc := hζ (Fin.castSucc_lt_last j)
      omega
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
    have hlast : (jtG cohH ξ ζ).submatrix Fin.succ (Fin.last k).succAbove =
        jtG cohH (fun i => ξ i.succ) (fun j => ζ j.castSucc) := by
      ext i j; simp [jtG, Fin.succAbove_last]
    have h0 : jtG cohH ξ ζ 0 (Fin.last k) = cohH M := by
      simp [jtG, hM]
    rw [hlast, h0, Fin.val_last]
    ring

/-- **A quotient whose numerator has a nonzero top-letter coefficient is not in a lower letter
field.** -/
theorem not_mem_letterField_of_top {L M : ℕ} (hLM : L ≤ M) {num den corner d u : CohField}
    (hden : den ∈ letterField M) (hden0 : den ≠ 0) (hcorner : corner ∈ letterField M)
    (hcorner0 : corner ≠ 0) (hd : d ∈ letterField M) (hu : u = 1 ∨ u = -1)
    (hnum : num = cohH M * corner + d) : u * num / den ∉ letterField L := by
  intro hmem
  have hmemM : u * num / den ∈ letterField M := letterField_mono hLM hmem
  have hu' : u ∈ letterField M := by
    rcases hu with rfl | rfl
    · exact Subfield.one_mem _
    · exact Subfield.neg_mem _ (Subfield.one_mem _)
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> norm_num
  have key := tail_letters_independent M M (fun _ => u * corner / den) (u * d / den - u * num / den)
    (fun _ => Subfield.div_mem _ (Subfield.mul_mem _ hu' hcorner) hden)
    (Subfield.sub_mem _ (Subfield.div_mem _ (Subfield.mul_mem _ hu' hd) hden) hmemM) (by
      rw [Finset.Icc_self, Finset.sum_singleton, hnum]
      have hcohH : cohH M = cohLetters M := by
        simp [cohH, letterOf]
      rw [hcohH]
      field_simp
      ring)
  have := key.2 M (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  exact (div_ne_zero (mul_ne_zero hu0 hcorner0) hden0) this

/-- The coefficient `P_a = [HG]_a = H_a - r T⁻¹ b` of the numerator over the coherent letters. -/
noncomputable def cofacePcoh {n : ℕ} (P : Profile n) (a : ℤ) : CohField :=
  cohH a - rowVecG cohH (properCols P) a ⬝ᵥ
    ((jtG cohH (properRows P) (properCols P))⁻¹ *ᵥ zeroColG cohH (properRows P))

/-- The coefficient `Q_A` of the left coframe numerator: the numerator coefficient of the
rotated profile. -/
noncomputable def cofaceQcoh {n : ℕ} (P : Profile n) (A : ℤ) : CohField :=
  cofacePcoh P.rotate A

/-- **`ph:coface-data` over the coherent letters, with the top letter.**  For `0 < a < N_J` not a
row, `P_a = (-1)^e s_S / s_D`, where the numerator `S` is the sorted bordered board, connected, of
head `H ≥ a`, every letter of `D` lies below `H`, and `s_S = h_H κ + d` with the corner `κ ≠ 0`
and `κ`, `d` below `H`. -/
theorem coface_P_coh_actual {n : ℕ} (P : Profile n) (a : ℤ) (ha0 : 0 < a)
    (hne : ∀ i, P.xi i ≠ a) (haN : a < P.xi 0) :
    ∃ (H : ℕ) (num den corner d : CohField), a ≤ H ∧ den ∈ letterField H ∧ den ≠ 0 ∧
      corner ∈ letterField H ∧ corner ≠ 0 ∧ d ∈ letterField H ∧ num = cohH H * corner + d ∧
      cofacePcoh P a =
        (-1) ^ (Finset.univ.filter fun i : Fin n => properRows P i < a).card * num / den := by
  obtain ⟨c, t, hct, htn, hcut, hr, hrow, E1, E2⟩ := exists_insertion_block
    (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P) a
    (fun i => hne i.succ)
  obtain ⟨m, rfl⟩ : ∃ m, n = c + m := ⟨n - c, by omega⟩
  set p : Fin (m + 1) := ⟨t - c, by omega⟩ with hpdef
  have hpv : p.val = t - c := rfl
  set ξ := properRows P with hξdef
  set ζ := properCols P with hζdef
  have hξ : StrictAnti ξ := properRows_strictAnti P
  have hζ : StrictAnti ζ := properCols_strictAnti P
  have hle : ∀ i, ζ i ≤ ξ i := properCols_le_rows P
  set ξC : Fin m → ℤ := fun i => ξ (Fin.natAdd c i) with hξC
  set ζC : Fin m → ℤ := fun j => ζ (Fin.natAdd c j) with hζC
  have hlt : ∀ (i j : Fin m), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
    Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
  have hξC' : StrictAnti ξC := fun i j hij => hξ (hlt i j hij)
  have hζC' : StrictAnti ζC := fun i j hij => hζ (hlt i j hij)
  have hleC : ∀ j, ζC j ≤ ξC j := fun j => hle _
  have hv : ∀ i : Fin m, (Fin.natAdd c i).val = c + i.val := fun i => by simp
  have hp : ∀ i : Fin m, i.val < p.val ↔ a < ξC i := fun i => by
    rw [← hrow]; simp only [hpdef, hv]; omega
  have E1' : ∀ j : Fin m, j.val + 1 = p.val → ζC j ≤ a := fun j hj =>
    E1 _ (by simp) (by simp only [hpdef] at hj; simp; omega)
  have E2' : ∀ j : Fin m, ∀ hj : j.val + 1 < m, j.val + 1 < p.val →
      ζC j ≤ ξC ⟨j.val + 1, hj⟩ := fun j hj hjp => by
    have := E2 (Fin.natAdd c j) (by simp; omega) (by simp) (by simp only [hpdef] at hjp; simp; omega)
    have e : (⟨(Fin.natAdd c j).val + 1, by simp; omega⟩ : Fin (c + m)) =
        Fin.natAdd c ⟨j.val + 1, hj⟩ := Fin.ext (by simp; omega)
    simpa only [e] using this
  let BS := numeratorPairA ξC ζC a p hξC' hζC' (fun j => properCols_pos P _)
    (fun i => P.xi_pos _) ha0 hp (fun i => hne _) hleC E1' E2'
  -- the upper and lower blocks are nonzero
  have hlt'' : ∀ (i j : Fin c), i < j → Fin.castAdd m i < Fin.castAdd m j := fun i j hij =>
    Fin.lt_def.mpr (Fin.lt_def.mp hij)
  have hAdet : (jtG cohH (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j))).det ≠ 0 :=
    det_jtG_cohH_ne_zero (fun i j hij => hξ (hlt'' i j hij)) (fun i j hij => hζ (hlt'' i j hij))
      fun i => hle _
  have hCdet : (lowerBlockG cohH ξ ζ).det ≠ 0 := det_jtG_cohH_ne_zero hξC' hζC' hleC
  have hnum := numerator_coefficient_G cohH cohH_neg hAdet hCdet
    (fun i j => hcut _ _ (by simp) (by simp)) a (fun j => hr _ (by simp))
  have hsort := det_bordered_sorted_G cohH ξC ζC a p
  -- the head of the numerator board
  set H : ℤ := BS.xi 0 with hHdef
  have hBSx : BS.xi = sortedRows ξC a p := rfl
  have hBSz : BS.zeta = borderedCols ζC := rfl
  have hzlast : BS.zeta (Fin.last m) = 0 := BS.zeta_last
  have hHa : a ≤ H := by
    rw [hHdef, hBSx]
    by_cases hp0 : 0 < p.val
    · have hm : 0 < m := by have := p.isLt; omega
      rw [sortedRows_of_lt _ a p 0 (by simpa using hp0) (by simpa using hm)]
      exact ((hp ⟨0, hm⟩).mp hp0).le
    · have hp0' : (0 : Fin (m + 1)) = p := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hp0', sortedRows_self]
  have hH0 : 0 ≤ H := by omega
  obtain ⟨Hn, hHn⟩ : ∃ Hn : ℕ, (Hn : ℤ) = H := ⟨H.toNat, Int.toNat_of_nonneg hH0⟩
  have hMtop : (Hn : ℤ) = BS.xi 0 - BS.zeta (Fin.last m) := by rw [hzlast, hHn]; ring
  obtain ⟨hcornerMem, d, hdMem, hsplit⟩ := jtG_top_split BS.xi_strictAnti BS.zeta_strictAnti hMtop
  have hcorner0 : (jtG cohH (fun i => BS.xi i.succ) (fun j => BS.zeta j.castSucc)).det ≠ 0 :=
    det_jtG_cohH_ne_zero (fun i j hij => BS.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hij))
      (fun i j hij => BS.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hij))
      BS.zeta_le_xi_succ
  -- every letter of the denominator lies below the head
  have hdenMem : (lowerBlockG cohH ξ ζ).det ∈ letterField Hn := by
    refine det_mem_subfield _ _ fun i j => cohH_mem_letterField ?_
    have h1 : ξC i ≤ H := by
      have hx : ξC i ≤ ξC ⟨0, by have := i.isLt; omega⟩ := hξC'.antitone (Fin.mk_le_mk.mpr (by omega))
      rw [hHdef, hBSx]
      have hm : 0 < m := by have := i.isLt; omega
      by_cases hp0 : 0 < p.val
      · rw [sortedRows_of_lt _ a p 0 (by simpa using hp0) (by simpa using hm)]
        exact hx
      · have hp0' : (0 : Fin (m + 1)) = p := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [hp0', sortedRows_self]
        have := (hp ⟨0, hm⟩).not.mp (by simp only []; omega)
        omega
    have h2 : 0 < ζC j := properCols_pos P _
    change ξC i - ζC j < (Hn : ℤ)
    omega
  have hcard : (Finset.univ.filter fun i : Fin (c + m) => properRows P i < a).card =
      m - p.val := by
    have h1 : (Finset.univ.filter fun i : Fin (c + m) => properRows P i < a) =
        Finset.univ.filter fun i : Fin (c + m) => ¬ (i.val < t) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change ξ i < a ↔ ¬ i.val < t
      rw [hrow i]
      have h2 : ξ i ≠ a := hne i.succ
      constructor
      · intro h; omega
      · intro h; exact lt_of_le_of_ne (not_lt.mp h) h2
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (c + m)))) (fun i : Fin (c + m) => i.val < t)
    have h4 : (Finset.univ.filter fun i : Fin (c + m) => i.val < t).card = t := by
      have := Fin.card_filter_val_lt (n := c + m) (m := t)
      rw [this]; omega
    rw [h1]
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    rw [hpv]
    omega
  set corner := (-1 : CohField) ^ m *
    (jtG cohH (fun i => BS.xi i.succ) (fun j => BS.zeta j.castSucc)).det with hcornerdef
  refine ⟨Hn, (jtG cohH BS.xi BS.zeta).det, (lowerBlockG cohH ξ ζ).det, corner, d, by omega,
    hdenMem, hCdet, ?_, ?_, hdMem, hsplit, ?_⟩
  · exact Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _)
      hcornerMem
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hcorner0
  · rw [hcard]
    unfold cofacePcoh
    rw [hnum, hsort, hBSx, hBSz, mul_div_assoc]

/-- **A coherent numerator coefficient at a missing row is not mark-only.**  For `0 < a < N_J` not
a row, `P_a` lies in no letter field `ℚ(h_0, …, h_{L-1})` with `L ≤ a`. -/
theorem cofacePcoh_not_mem_letterField {n : ℕ} (P : Profile n) (a : ℤ) (ha0 : 0 < a)
    (hne : ∀ i, P.xi i ≠ a) (haN : a < P.xi 0) {L : ℕ} (hL : (L : ℤ) ≤ a) :
    cofacePcoh P a ∉ letterField L := by
  obtain ⟨H, num, den, corner, d, hHa, hden, hden0, hc, hc0, hd, hnum, hP⟩ :=
    coface_P_coh_actual P a ha0 hne haN
  rw [hP]
  have hu := neg_one_pow_eq_or CohField
    (Finset.univ.filter fun i : Fin n => properRows P i < a).card
  exact not_mem_letterField_of_top (M := H) (by omega) hden hden0 hc hc0 hd hu hnum

theorem cofacePcoh_ne_zero {n : ℕ} (P : Profile n) (a : ℤ) (ha0 : 0 < a)
    (hne : ∀ i, P.xi i ≠ a) (haN : a < P.xi 0) : cofacePcoh P a ≠ 0 := fun h =>
  cofacePcoh_not_mem_letterField P a ha0 hne haN (L := 0) (by omega) (h ▸ Subfield.zero_mem _)

/-! ### The first closure step at a zero matrix (`ph:zero-matrix`) -/

/-- **The zero-matrix equation at an input `i`**, the paper's `η Q_{N_J+δ-i} = -b_i(ϑ)` with a
mark-only intercept: a nonzero normalizer `η` and an intercept `b`, both in the letter field
`ℚ(h_0, …, h_v)` of the mark. -/
def ZeroMatrixEquation {n : ℕ} (J : Profile n) (v δ i : ℤ) : Prop :=
  ∃ η b : CohField, η ≠ 0 ∧ η ∈ letterField (v.toNat + 1) ∧ b ∈ letterField (v.toNat + 1) ∧
    η * cofaceQcoh J (J.xi 0 + δ - i) = -b

/-- **The first closure step of `ph:zero-matrix`.**  "When `v < A < N_J`, a nonzero `Q_A` has an
actual connected numerator with head at least `A > v`, and every denominator factor has smaller
ceiling.  It cannot be mark-only.  Hence `i ∈ Y_J`, `i > v`, `v < N_J + δ - i < N_J` imply
`i - δ ∈ Y_J`."  The column set `Y_J` is the list `ζ` of the profile. -/
theorem zero_matrix_closure_step {n : ℕ} (J : Profile n) {v δ i : ℤ} (hv : 0 ≤ v)
    (h1 : v < J.xi 0 + δ - i) (h2 : J.xi 0 + δ - i < J.xi 0)
    (heq : ZeroMatrixEquation J v δ i) : ∃ j, J.zeta j = i - δ := by
  obtain ⟨η, b, hη0, hη, hb, hηQ⟩ := heq
  by_contra hno
  push Not at hno
  have hne : ∀ k, J.rotate.xi k ≠ J.xi 0 + δ - i := by
    intro k hk
    rw [Profile.xi_rotate] at hk
    exact hno k.rev (by omega)
  have htop : J.rotate.xi 0 = J.xi 0 := by
    rw [Profile.xi_rotate, Fin.rev_zero, J.zeta_last]; ring
  have hnot := cofacePcoh_not_mem_letterField J.rotate (J.xi 0 + δ - i) (by omega) hne
    (by rw [htop]; exact h2) (L := v.toNat + 1) (by omega)
  apply hnot
  have : cofaceQcoh J (J.xi 0 + δ - i) = -b / η := by
    rw [← hηQ]; field_simp
  unfold cofaceQcoh at this
  rw [this]
  exact Subfield.div_mem _ (Subfield.neg_mem _ hb) hη

end SkewRibbonRecognition
