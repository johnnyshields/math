-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/SourceClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/SourceClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/SourceClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.EndpointClear
import SkewRibbonRecognition.Completion.Principal.CommonScalar
import SkewRibbonRecognition.Completion.Principal.ChartTop

/-!
# Source Clear

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The actual endpoint selectors, the full scalar clearance, and the unit surviving reduction.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing Comparison

set_option quotPrecheck false

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t) (hW : μ.W.Nonempty)

set_option maxHeartbeats 1600000 in
/-- The physical column at zero, with its common local selector. -/
inductive PrincipalLeftFlag (V : Diagram) : Fin (cutBp μ).card ⊕ Unit → Type
  | selected (ht : t = 0) : PrincipalLeftFlag V (.inr ())
  | native (i : Fin (cutBp μ).card) (p : Fin (eIM μ V).card) (hp : (p : ℕ) = i)
      (hf : (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) p = 0) :
      PrincipalLeftFlag V (.inl i)

set_option maxHeartbeats 1600000 in
/-- The physical last row, with its common local selector. -/
inductive PrincipalRightFlag (V : Diagram) : Fin (cutBp μ).card ⊕ Unit → Type
  | selected (hs : s = μ.width) : PrincipalRightFlag V (.inr ())
  | native (i : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
      (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + i)
      (hf : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width) :
      PrincipalRightFlag V (.inl i)

local notation "J" => Fin (cutBp μ).card ⊕ Unit
local notation "dat" => ordinaryNativeData hl hc hph hW
local notation "F" => FractionRing Lambda
local notation "f" => algebraMap Lambda F
local notation "B" => jtDet hh (cutBp μ) (cutCp μ t)
local notation "A" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))

/-- The fixed local column flag of label zero lifts to the physical source. -/
theorem principal_left_flag (V : Diagram) (q : J) (hq : markColLab (dat).hcp t q = 0) :
    Nonempty (PrincipalLeftFlag hl hc hph hW V q) := by
  cases q with
  | inr u => cases u; exact ⟨.selected hq⟩
  | inl i =>
    change (cutCp μ t).orderEmbOfFin (dat).hcp.symm i = 0 at hq
    have h0 : (0 : ℤ) ∈ cutCp μ t := hq ▸ (cutCp μ t).orderEmbOfFin_mem (dat).hcp.symm i
    obtain ⟨i', p, hp, h0', hf⟩ := native_flag_left dat (span V)
      (rfl : (eIM μ V).card = _) (eCM_card hl hc hph hW V) h0
    have he : i' = i := ((cutCp μ t).orderEmbOfFin (dat).hcp.symm).injective (h0'.trans hq.symm)
    subst i'
    exact ⟨.native i p hp hf⟩

include hl hc hph hW in
/-- The fixed local row flag of label `v` lifts to the physical source. -/
theorem principal_right_flag (V : Diagram) (p : J) (hp : markRowLab (Bp := cutBp μ) s p = μ.width) :
    Nonempty (PrincipalRightFlag (μ := μ) (s := s) V p) := by
  cases p with
  | inr u => cases u; exact ⟨.selected hp⟩
  | inl i =>
    change (cutBp μ).orderEmbOfFin rfl i = μ.width at hp
    have hv : (μ.width : ℤ) ∈ cutBp μ := hp ▸ (cutBp μ).orderEmbOfFin_mem rfl i
    obtain ⟨i', q, hq, hv', hf⟩ := native_flag_right dat (span V) (rfl : (eIM μ V).card = _) hv
    have he : i' = i := ((cutBp μ).orderEmbOfFin rfl).injective (hv'.trans hp.symm)
    subst i'
    exact ⟨.native i q hq hf⟩

def principalNativeCount (p q : J) : ℕ :=
  (match p with | .inl _ => 1 | .inr _ => 0) + (match q with | .inl _ => 1 | .inr _ => 0)

noncomputable def principalMainScale (M : ℕ) (p q : J) : Lambda :=
  (-1) ^ (M * ((cutBp μ).card + (cutBm μ).card)) *
    (match q with | .inl i => onePortUNum (dat).hcp t i | .inr _ => 1) *
    (match p with | .inl i => onePortLNum (dat).hcp s i | .inr _ => 1)

variable {V : Diagram}
local notation "L" => PrincipalLeftFlag hl hc hph hW V
local notation "R" => PrincipalRightFlag (μ := μ) (s := s) V
local notation "τ" => ((-1 : Lambda) ^ (span V * ((cutBp μ).card + (cutBm μ).card)))
local notation "ε" => ((-1 : Lambda) ^ (((cutBp μ).filter (· < s)).card + ((cutCp μ t).filter (· < t)).card))
local notation "D" => (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
  (portXs V) (portYs V)).det

/-- The numerator for the applicable clearance, retaining exactly the native
channels supplied by the two physical endpoints. -/
noncomputable def principalSourceX (Q : ℤ) (y x : Fin (betaX V).card) {p q : J}
    (l : L q) (r : R p) : Lambda :=
  match l, r with
  | .selected _, .selected _ => τ * eMainX hl hc hph hW V Q y x
  | .native i p _ _, .selected _ => τ * (onePortUNum (dat).hcp t i * eMainX hl hc hph hW V Q y x +
      ε * D * eNatLeftX hl hc hph hW (V := V) Q x p)
  | .selected _, .native i q _ _ => τ * onePortLNum (dat).hcp s i * eMainX hl hc hph hW V Q y x +
      ε * D * eNatRightX hl hc hph hW (V := V) Q y q
  | .native i p _ _, .native j q _ _ => eTotalX hl hc hph hW (V := V) Q i j y x p q

set_option maxHeartbeats 5400000 in
/-- One common multiplier clears each of the four physically different endpoint cases. -/
theorem principal_source_clear (hV : IsConnectedSkew V) (Q : ℤ) (y x : Fin (betaX V).card)
    (hy : portYs V y = 0) (hx : portXs V x = span V) {p q : J} (l : L q) (r : R p) :
    (f B) ^ principalNativeCount p q * principalSelMult μ s t (span V) (betaX V).card *
      f (diagramGlobalScalar (μ.compose V) Q) = eK0 hl hc hph hW (V := V) ^ 2 *
        f (principalSourceX hl hc hph hW Q y x l r) := by
  cases l with
  | selected ht =>
    cases r with
    | selected hs =>
      have hp : principalNativeCount (μ := μ) (.inr ()) (.inr ()) = 0 := rfl
      rw [hp, pow_zero, one_mul]
      exact principal_selected_clear hl hc hph hW hV hs ht Q y hy x hx
    | native i q hq hf =>
      have h := e_total_clear_right_only hl hc hph hW hV ht Q y hy x hx i q hq hf
      have hfac := principal_clear_factor hl hc hph hW (V := V) 1
      rw [pow_one, pow_one, jtDet_hΛ_eq] at hfac
      rw [hfac] at h
      have hp : principalNativeCount (μ := μ) (.inl i) (.inr ()) = 1 := rfl
      rw [hp, pow_one]
      exact h
  | native i p hp hf =>
    cases r with
    | selected hs =>
      have h := e_total_clear_left_only hl hc hph hW hV hs Q y hy i p hp hf x hx
      have hfac := principal_clear_factor hl hc hph hW (V := V) 1
      rw [pow_one, pow_one, jtDet_hΛ_eq] at hfac
      rw [hfac] at h
      have hp : principalNativeCount (μ := μ) (.inr ()) (.inl i) = 1 := rfl
      rw [hp, pow_one]
      exact h
    | native j q hq hg =>
      have h := e_total_clear hl hc hph hW hV Q y hy i p hp hf x hx j q hq hg
        (eRows_flag_xi (s := s) hl hV q hg) (eCols_flag_zeta hl hc hph hW p hf)
      have hfac := principal_clear_factor hl hc hph hW (V := V) 2
      rw [jtDet_hΛ_eq] at hfac
      rw [hfac] at h
      exact h

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t) (hW : μ.W.Nonempty)

local notation "F" => FractionRing Lambda
local notation "f" => algebraMap Lambda F
local notation "B" => jtDet hh (cutBp μ) (cutCp μ t)
local notation "A" => jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
local notation "O" => localAtPrime A (pivot_A_prime hl hc hph hW)
local notation "E" => NativeData.hcp (ordinaryNativeData hl hc hph hW)
local notation "J" => Fin (Finset.card (cutBp μ)) ⊕ Unit

private theorem main_scale_formula (M : ℕ) (p q : J) :
    f (principalMainScale hl hc hph hW M p q) =
      (-1 : F) ^ (M * ((cutBp μ).card + (cutBm μ).card)) *
        (f B) ^ principalNativeCount p q *
        (markLW E (s := s) p * markRW E (t := t) q) := by
  have hB0 : B ≠ 0 := fun h => eHB hl hc hph hW (by rw [jtDet_hΛ_eq, h, map_zero])
  have hL (p : J) : f (match p with | .inl i => onePortLNum E s i | .inr _ => 1) =
      (f B) ^ (match p with | .inl _ => 1 | .inr _ => 0) * markLW E (s := s) p := by
    cases p with
    | inl i =>
      change _ = (f B)^1 * markLW E (s := s) (.inl i)
      rw [pow_one, markLW_native]
      exact (onePortL_clear E hB0 s i).symm
    | inr u => cases u; simp [markLW_selected]
  have hR (q : J) : f (match q with | .inl i => onePortUNum E t i | .inr _ => 1) =
      (f B) ^ (match q with | .inl _ => 1 | .inr _ => 0) * markRW E (t := t) q := by
    cases q with
    | inl i =>
      change _ = (f B)^1 * markRW E (t := t) (.inl i)
      rw [pow_one, markRW_native]
      exact (onePortU_clear E hB0 t i).symm
    | inr u => cases u; simp [markRW_selected]
  have hLsel (u : Unit) : markLW E (s := s) (.inr u) = 1 := by
    cases u
    exact markLW_selected E
  have hRsel (u : Unit) : markRW E (t := t) (.inr u) = 1 := by
    cases u
    exact markRW_selected E
  have hp := hL p
  have hq := hR q
  cases p <;> cases q <;>
    simp only [principalMainScale, principalNativeCount, map_mul, map_pow, map_neg, map_one,
      pow_add, pow_zero, pow_one, one_mul, hLsel, hRsel] at hp hq ⊢ <;>
    simp only [hp, hq] <;> ring

set_option maxHeartbeats 1900000 in
/-- Choose the two common extreme selectors once for the mark.  The full surviving
multiplier, including the outer numerator at native endpoints, is nonzero and has a local inverse. -/
theorem principal_surviving_selectors (M ℓ d : ℕ) :
    ∃ p q : J, markRowLab (Bp := cutBp μ) s p = μ.width ∧ markColLab E t q = 0 ∧
      let u := f (principalMainScale hl hc hph hW M p q) *
        PrincipalChart.extremeWeight hl hc hph hW M ℓ d p q
      u ≠ 0 ∧ u⁻¹ ∈ O := by
  obtain ⟨p,q,hp,hq,hwr,-⟩ := ordinary_mark_wronskian hl hc hph hW
  refine ⟨p,q,hp,hq,?_⟩
  let W := B * dh (ordWidth hl hc hph hW) A - A * dh (ordWidth hl hc hph hW) B
  let S := f (markSign (cutBp μ) (cutCp μ t) s t)
  let T := markLW E (s := s) p * markRW E (t := t) q
  have hB0 : f B ≠ 0 := by rw [← jtDet_hΛ_eq]; exact eHB hl hc hph hW
  have hB' := alg_inv_mem_localAtPrime (pivot_A_prime hl hc hph hW) (pivot_not_dvd_B hl hc hph hW)
  have hS : S ∈ O := alg_mem_localAtPrime (pivot_A_prime hl hc hph hW) _
  have hSq : S*S = 1 := by
    change f _ * f _ = 1
    rw [← map_mul, markSign_sq, map_one]
  have hS0 : S ≠ 0 := by intro h; rw [h, zero_mul] at hSq; exact zero_ne_one hSq
  obtain ⟨hW0,_,hWinv⟩ := principal_wronskian_unit hl hc hph hW 0
  change f W / f (B ^ (0+2)) ≠ 0 at hW0
  change (f W / f (B ^ (0+2)))⁻¹ ∈ O at hWinv
  simp only [zero_add, map_pow] at hW0 hWinv
  have hSuc : f W / (f B)^2 = S*T := by
    apply (div_eq_iff (pow_ne_zero _ hB0)).2
    dsimp [W]
    simp only [map_sub,map_mul]
    rw [hwr]
    dsimp [S,T]
    ring
  rw [hSuc] at hW0 hWinv
  have hT0 : T ≠ 0 := right_ne_zero_of_mul hW0
  have hTinv : T⁻¹ ∈ O := by
    have e : T⁻¹ = (S*T)⁻¹ * S := by
      symm
      rw [mul_inv, mul_comm S⁻¹ T⁻¹, mul_assoc, inv_mul_cancel₀ hS0, mul_one]
    rw [e]
    exact Subring.mul_mem O hWinv hS
  dsimp only
  rw [main_scale_formula]
  unfold PrincipalChart.extremeWeight
  change (((-1 : F)^_ * (f B)^_ * T) *
    ((-1 : F)^_ * (f B)^ℓ * ((f B)^(M+1))^2 * markLW E (s := s) p * markRW E (t := t) q)) ≠ 0 ∧ _
  have he : ((-1 : F) ^ (M * ((cutBp μ).card + (cutBm μ).card)) * (f B)^principalNativeCount p q * T) *
      ((-1 : F) ^ (d * ((cutBp μ).card + (cutBm μ).card)) * (f B)^ℓ * ((f B)^(M+1))^2 *
        markLW E (s := s) p * markRW E (t := t) q) =
      (-1 : F) ^ ((M+d) * ((cutBp μ).card + (cutBm μ).card)) *
        (f B) ^ (principalNativeCount p q + ℓ + 2*(M+1)) * T^2 := by
    rw [add_mul, pow_add (-1 : F), pow_add (f B), pow_add (f B), pow_mul]
    dsimp [T]
    ring
  rw [he]
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hB0)) (pow_ne_zero _ hT0), ?_⟩
  simp only [mul_inv, ← inv_pow, inv_neg, inv_one]
  exact Subring.mul_mem O (Subring.mul_mem O (Subring.pow_mem O (Subring.neg_mem O (Subring.one_mem O)) _)
    (Subring.pow_mem O hB' _)) (Subring.pow_mem O hTinv _)

end SkewRibbonRecognition
