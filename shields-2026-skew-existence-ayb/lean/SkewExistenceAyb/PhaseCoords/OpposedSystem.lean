/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.PairedInput
import SkewExistenceAyb.Boundary.NativeSupport
import SkewExistenceAyb.PhaseCoords.DirectHeat

/-!
# The weak square of the first period and the opposed phase equations

`subsec:phase-coordinates`: on a common template the opposed signal solves its proper equations
phase by phase.  At `T = 0` the matrix of the system, with the head fixed, is the proper square of
the first period (excess one), hence invertible.  So every phase of the opposed signal is the phase
of the head times a series regular at `T = 0`, which depends only on the first period of the
opposed mask and on the heat.

The truncation `L` is any number of periods inside the span.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino

/-- The heat series `H = ∑ h_k z^k`. -/
noncomputable def heatSeries : HField⟦X⟧ := mk hK

theorem mk_vA_eq {A : Diagram} (hA : IsConnectedSkew A) :
    mk (vA hA) = heatSeries * mk (uA hA) := by
  ext n
  rw [coeff_mk, mul_comm heatSeries, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold vA heat
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [heatSeries, coeff_mk, coeff_mk, mul_comm]

/-- **The first period closed by a fall**: a connected word of span `f` with the letters of `G`
below `f`, when the height of `G` at `f - 1` is one. -/
theorem exists_prefix {G : Diagram} (hG : IsConnectedSkew G) {f : ℕ} (f0 : 0 < f)
    (hf : f ≤ span G) (ht : wordHeight (wordX G) (wordY G) (f - 1) = 1) :
    ∃ P : Diagram, IsConnectedSkew P ∧ span P = f ∧
      ∀ k < f, wordX P k = wordX G k ∧ wordY P k = wordY G k := by
  have cw := closedWord_wordX_wordY hG
  set X' : ℕ → ℤ := fun k => if k < f then wordX G k else 1 with hX'
  set Y' : ℕ → ℤ := fun k => if k < f then wordY G k else 0 with hY'
  have hh : ∀ k < f, wordHeight X' Y' k = wordHeight (wordX G) (wordY G) k := by
    intro k hk
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [hX', hY', ite_eq_left (show i < f by omega)]
  have closed : ClosedWord f X' Y' := by
    refine ⟨f0, ?_, ?_, fun k hk hk2 => ?_, fun k hk => ?_, ?_⟩
    · simp only [hX', hY', ite_eq_left f0]
      exact cw.cap_zero
    · simp only [hX', hY', ite_eq_right (lt_irrefl f), and_self]
    · simp only [hX', hY', ite_eq_left hk2]
      exact cw.binary k hk (by omega)
    · rw [hh k hk]
      exact cw.height_pos k (by omega)
    · have e : wordHeight X' Y' f = wordHeight X' Y' (f - 1) + (Y' f - X' f) := by
        unfold wordHeight
        conv_lhs => rw [show f + 1 = f - 1 + 1 + 1 by omega]
        rw [sum_range_succ, show f - 1 + 1 = f by omega]
      rw [e, hh (f - 1) (by omega), ht]
      simp only [hX', hY', ite_eq_right (lt_irrefl f)]
      ring
  obtain ⟨P, hP, sP, wP, -⟩ := exists_connectedSkew_of_closedWord closed
  refine ⟨P, hP, sP, fun k hk => ?_⟩
  obtain ⟨e1, e2⟩ := wP k hk.le
  exact ⟨e1.trans (ite_eq_left hk), e2.trans (ite_eq_left hk)⟩

/-- A linear system over power series whose matrix is invertible at `T = 0`, solved modulo
`T ^ L`. -/
theorem dvd_sub_of_dvd {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n K⟦X⟧) (h0 : (Q.map (constantCoeff (R := K))).det ≠ 0) (x y : n → K⟦X⟧) (L : ℕ)
    (h : ∀ k, (X : K⟦X⟧) ^ L ∣ (Q *ᵥ x - y) k) : ∀ l, (X : K⟦X⟧) ^ L ∣ x l - (Q⁻¹ *ᵥ y) l := by
  have hQ : IsUnit Q.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]
    exact isUnit_iff_ne_zero.2 h0
  intro l
  have e : x - Q⁻¹ *ᵥ y = Q⁻¹ *ᵥ (Q *ᵥ x - y) := by
    rw [mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec]
  have := congrFun e l
  rw [Pi.sub_apply] at this
  rw [this]
  exact dvd_sum fun k _ => (h k).mul_left _

variable {f : ℕ}

/-- **The opposed phase system and its solution.**  Let `P` be the first period of the opposed word
closed by a fall, `S` its seats.  There are series `Z l`, one for each occupied non-head residue
`S.y l.succ` of the first period, with the following property for **every** connected word `G` with
this first period in which the positions empty in the first period stay empty: modulo `T ^ L`, the
phase of `U_G` at that residue is `Z l` times the phase of `U_G` at the head.  The series `Z` solve
the square system on the test residues, whose matrix is invertible at `T = 0`. -/
theorem exists_opposed_solution {P : Diagram} (hP : IsConnectedSkew P) (sP : span P = f)
    (S : Seats P) :
    let M := phaseMat f (heatSeries)
    let x : Fin S.rows → Fin f := fun k => ⟨S.x k.castSucc, by
      have h := S.x_mono (Fin.castSucc_lt_last k)
      rwa [S.x_last, sP] at h⟩
    let y : Fin S.rows → Fin f := fun l => ⟨S.y l.succ, (S.y_lt _).trans_eq sP⟩
    let Q : Matrix (Fin S.rows) (Fin S.rows) HField⟦X⟧ := Matrix.of fun k l => M (x k) (y l)
    let c : Fin S.rows → HField⟦X⟧ := fun k => M (x k) ⟨0, sP ▸ S.y_zero ▸ S.y_lt 0⟩
    (Q.map (constantCoeff (R := HField))).det ≠ 0 ∧
    (∀ l, constantCoeff ((Q⁻¹ *ᵥ (-c)) l) = uA hP (S.y l.succ)) ∧
    ∀ (G : Diagram) (hG : IsConnectedSkew G) (L : ℕ), L * f ≤ span G →
      (∀ k < f, wordX P k = wordX G k ∧ wordY P k = wordY G k) →
      (∀ j < f, wordX G j = 1 → ∀ a, a * f + j < span G → wordX G (a * f + j) = 1) →
      (∀ r < f, wordY G r = 0 → ∀ a, a * f + r ≤ span G → wordY G (a * f + r) = 0) →
      ∀ l, (X : HField⟦X⟧) ^ L ∣ phase f (mk (uA hG)) (S.y l.succ)
        - (Q⁻¹ *ᵥ (-c)) l * phase f (mk (uA hG)) 0 := by
  intro M x y Q c
  have f0 : 0 < f := by
    have h := S.y_lt 0
    omega
  have hQ0 : Q.map (constantCoeff (R := HField))
      = S.properMatrix.map (algebraMap Lambda HField) := by
    ext k l
    rw [map_apply, map_apply]
    change constantCoeff (phaseMat f heatSeries (x k) (y l)) = _
    rw [constantCoeff_phaseMat]
    change _ = algebraMap Lambda HField (hh ((S.x k.castSucc : ℤ) - S.y l.succ))
    change (if S.y l.succ ≤ S.x k.castSucc then coeff (S.x k.castSucc - S.y l.succ) heatSeries
      else 0) = _
    split_ifs with c
    · rw [heatSeries, coeff_mk, hK, ← Nat.cast_sub c, hh_natCast]
    · rw [hh_of_neg (by omega), map_zero]
  have det0 : (Q.map (constantCoeff (R := HField))).det ≠ 0 := by
    rw [hQ0, ← RingHom.mapMatrix_apply, ← RingHom.map_det, S.det_properMatrix]
    exact S.properDet_map_ne_zero
  have hQ : IsUnit Q.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]
    exact isUnit_iff_ne_zero.2 det0
  -- the proper equations of any word with this first period
  have eqs : ∀ (G : Diagram) (hG : IsConnectedSkew G) (L : ℕ), L * f ≤ span G →
      (∀ k < f, wordX P k = wordX G k ∧ wordY P k = wordY G k) →
      (∀ j < f, wordX G j = 1 → ∀ a, a * f + j < span G → wordX G (a * f + j) = 1) →
      (∀ r < f, wordY G r = 0 → ∀ a, a * f + r ≤ span G → wordY G (a * f + r) = 0) →
      ∀ k, (X : HField⟦X⟧) ^ L ∣ (Q *ᵥ (fun l => phase f (mk (uA hG)) (y l))
        - fun k => -c k * phase f (mk (uA hG)) 0) k := by
    intro G hG L hL pre eX eY k
    set u := mk (uA hG) with hu
    have lt : ∀ a < L, ∀ j < f, a * f + j < span G := by
      intro a ha j hj
      have : (a + 1) * f ≤ L * f := Nat.mul_le_mul_right f ha
      rw [add_mul, one_mul] at this
      omega
    -- the equation at the test residue
    have test : (X : HField⟦X⟧) ^ L ∣ ∑ r : Fin f, M (x k) r * phase f u r := by
      rw [← phase_mul, X_pow_dvd_iff]
      intro a ha
      rw [coeff_phase, heatSeries, hu]
      have hv : heatSeries * mk (uA hG) = mk (vA hG) := (mk_vA_eq hG).symm
      rw [heatSeries] at hv
      rw [hv, coeff_mk]
      have xlt : (x k : ℕ) < f := (x k).isLt
      have xP : wordX P (x k) = 1 := by
        have : (x k : ℕ) ∈ boundaryX P := S.mem_boundaryX.2 ⟨k.castSucc, rfl⟩
        exact (Finset.mem_filter.1 this).2
      have xG : wordX G (x k) = 1 := (pre _ xlt).1 ▸ xP
      have := lt a ha _ xlt
      exact vA_test hG (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), eX _ xlt xG a this⟩)
        (by omega)
    -- only the head and the occupied residues contribute
    have rest : ∀ r : Fin f, (r : ℕ) ∉ boundaryY P →
        (X : HField⟦X⟧) ^ L ∣ M (x k) r * phase f u r := by
      intro r hr
      refine Dvd.dvd.mul_left (X_pow_dvd_iff.2 fun a ha => ?_) _
      rw [coeff_phase, hu, coeff_mk]
      have := lt a ha _ r.isLt
      have rP : wordY P r = 0 := by
        have cw := closedWord_wordX_wordY hP
        refine (cw.binary_le (k := r) (by rw [sP]; exact r.isLt.le)).2.resolve_right fun h => hr ?_
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by rw [sP]; omega), h⟩
      have rG : wordY G r = 0 := (pre _ r.isLt).2 ▸ rP
      refine (isInput_uA hG).support _ fun h => ?_
      have h2 := (Finset.mem_filter.1 h).2
      rw [eY _ r.isLt rG a this.le] at h2
      exact zero_ne_one h2
    have inj : Function.Injective y := by
      intro a b h
      have : S.y a.succ = S.y b.succ := congrArg Fin.val h
      exact Fin.succ_injective _ (S.y_mono.injective this)
    have h0 : (⟨0, f0⟩ : Fin f) ∉ univ.image y := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro l h
      have := S.y_succ_pos l
      have e : S.y l.succ = 0 := congrArg Fin.val h
      omega
    have split : ∑ r : Fin f, M (x k) r * phase f u r
        = M (x k) ⟨0, f0⟩ * phase f u 0 + (∑ l, M (x k) (y l) * phase f u (y l))
          + ∑ r ∈ univ \ insert ⟨0, f0⟩ (univ.image y), M (x k) r * phase f u r := by
      rw [← sum_sdiff (subset_univ (insert ⟨0, f0⟩ (univ.image y))), sum_insert h0,
        sum_image inj.injOn]
      ring
    have others : (X : HField⟦X⟧) ^ L ∣
        ∑ r ∈ univ \ insert ⟨0, f0⟩ (univ.image y), M (x k) r * phase f u r := by
      refine dvd_sum fun r hr => rest r fun h => ?_
      rw [mem_sdiff, mem_insert, mem_image] at hr
      obtain ⟨i, hi⟩ := S.mem_boundaryY.1 h
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩
      · exact hr.2 (.inl (Fin.ext (by rw [← hi, S.y_zero])))
      · exact hr.2 (.inr ⟨l, mem_univ _, Fin.ext hi⟩)
    have := dvd_sub test others
    rw [split, add_sub_cancel_right] at this
    have e : (Q *ᵥ (fun l => phase f u (y l)) - fun k => -c k * phase f u 0) k
        = M (x k) ⟨0, f0⟩ * phase f u 0 + ∑ l, M (x k) (y l) * phase f u (y l) := by
      simp only [Pi.sub_apply, mulVec, dotProduct, Q, c, of_apply]
      ring
    rw [e]
    exact this
  refine ⟨det0, fun l => ?_, fun G hG L hL pre eX eY l => ?_⟩
  swap
  · have := dvd_sub_of_dvd Q det0 _ _ L (eqs G hG L hL pre eX eY) l
    have e : (Q⁻¹ *ᵥ fun k => -c k * phase f (mk (uA hG)) 0) l
        = (Q⁻¹ *ᵥ (-c)) l * phase f (mk (uA hG)) 0 := by
      simp only [mulVec, dotProduct, sum_mul, Pi.neg_apply, mul_assoc]
    rwa [e] at this
  · -- the value at `T = 0` is the input of the first period
    have h1 := eqs P hP 1 (by rw [one_mul, sP]) (fun _ _ => ⟨rfl, rfl⟩)
      (fun j hj h a ha => by
        have : a = 0 := by
          by_contra c
          have : 1 * f ≤ a * f := Nat.mul_le_mul_right f (Nat.pos_of_ne_zero c)
          omega
        rwa [this, zero_mul, zero_add])
      (fun r hr h a ha => by
        rcases Nat.eq_zero_or_pos a with rfl | a0
        · rwa [zero_mul, zero_add]
        have : 1 * f ≤ a * f := Nat.mul_le_mul_right f a0
        have e : a * f + r = span P := by omega
        rw [e]
        exact (closedWord_wordX_wordY hP).cap_span.1 |> fun h => by rwa [sP] at h ⊢)
    have h2 := dvd_sub_of_dvd Q det0 _ _ 1 h1 l
    have e : (Q⁻¹ *ᵥ fun k => -c k * phase f (mk (uA hP)) 0) l
        = (Q⁻¹ *ᵥ (-c)) l * phase f (mk (uA hP)) 0 := by
      simp only [mulVec, dotProduct, sum_mul, Pi.neg_apply, mul_assoc]
    rw [e, pow_one, X_dvd_iff, map_sub, map_mul, sub_eq_zero] at h2
    have c0 : ∀ r : ℕ, constantCoeff (phase f (mk (uA hP)) r) = uA hP r := fun r => by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_phase, zero_mul, zero_add, coeff_mk]
    rw [c0, c0, uA_zero, mul_one] at h2
    exact h2.symm

end SkewExistenceAyb.PhaseCoords
