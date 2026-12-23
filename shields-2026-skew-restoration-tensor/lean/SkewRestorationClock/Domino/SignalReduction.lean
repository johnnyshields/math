/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignalReduction.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SignalLinear
import SkewRestorationClock.Domino.TildeGeneric

/-!
# `SignalInversion` from the coincidence of the two restored seats

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "Restoring both initial units and using the unique proper solve
gives, through `p - 1`, `ũ(𝓗) = v(𝓗⁻¹)`."

For the two strips of a `MixedContrast` (one restoring the input seat `s`, the other the output
seat `r`), the first `p` coefficients of the normalized signals are explicit at `t = 0`:
`e_s - L M e_s` for the input seat and `L e_r` for the output seat.  The selected lists are
complementary, so `signal_in_out` and `signal_out_in` give `ũ = ι(𝓗 u)` through degree `p - 1`
exactly when the in-seat of one strip equals the out-seat of the other (`SeatMatch`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

/-- The restored seat of a strip. -/
def AnyStrip.seat {H : PowerSeries LambdaField} : AnyStrip LambdaField p H → Fin p
  | .inp S => S.s
  | .out S => S.r

/-- **`SeatMatch`**: in a mixed contrast, the seat restored by the input strip is the seat restored
by the output strip. -/
def SeatMatch : Prop :=
  ∀ (p r : ℕ) (PF PG : Profile (r + 1)) (χ χ' : Chart) (S T : AnyStrip LambdaField p jtSeries),
    MixedContrast PF PG χ χ' S T → S.seat = T.seat

theorem IsPaddedInverse.lists_unique {R : Type*} [CommRing R] [Nontrivial R]
    {M L : Matrix (Fin p) (Fin p) R} {C₁ I₁ C₂ I₂ : Finset (Fin p)}
    (h1 : IsPaddedInverse M L C₁ I₁) (h2 : IsPaddedInverse M L C₂ I₂) : C₁ = C₂ := by
  classical
  have key : ∀ {C₁ I₁ C₂ I₂ : Finset (Fin p)}, IsPaddedInverse M L C₁ I₁ →
      IsPaddedInverse M L C₂ I₂ → C₁ ⊆ C₂ := by
    intro C₁ I₁ C₂ I₂ h1 h2 c hc
    by_contra hc2
    have := h1.left c hc c hc
    rw [if_pos rfl] at this
    have h0 : ∑ i ∈ I₁, L c i * M i c = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h2.row_eq_zero c hc2 i, zero_mul]
    rw [h0] at this
    exact zero_ne_one this
  exact Finset.Subset.antisymm (key h1 h2) (key h2 h1)

theorem mixed_complement {r : ℕ} {PF PG : Profile (r + 1)} {χ χ' : Chart}
    {S T : AnyStrip LambdaField p jtSeries} (hC : MixedContrast PF PG χ χ' S T) :
    (∀ x, x ∈ neutralC (cellProfile χ'.parent).2 p ↔ x ∉ neutralI (cellProfile χ.parent).2 p) ∧
    (∀ x, x ∈ neutralI (cellProfile χ'.parent).2 p ↔ x ∉ neutralC (cellProfile χ.parent).2 p) := by
  have hp : 0 < p := by have := hC.p_gt; omega
  have hdiag : ∀ i : Fin p, (projConst S - projConst T) i i ≠ 0 := by
    intro i
    rw [hC.diag i]
    refine mul_ne_zero ?_ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have := hC.kinds_ne
    cases hS : S.isInp <;> cases hT : T.isInp <;> simp_all
  obtain ⟨hCS, hCT⟩ := selection_complement hp S T hC.hS hC.hT hC.lower hdiag
  refine ⟨fun x => by simpa using Set.ext_iff.mp hCT x, fun x => ?_⟩
  have := Set.ext_iff.mp hCS x
  simp only [Finset.mem_coe, Set.mem_compl_iff] at this
  rw [this, not_not]

/-- The coefficient vector through degree `p - 1`. -/
noncomputable def vecOf (p : ℕ) (g : PowerSeries LambdaField) : Fin p → LambdaField :=
  fun j => coeff (j : ℕ) g

theorem vecOf_jt_mul (hp : 0 < p) (g : PowerSeries LambdaField) :
    vecOf p (jtSeries * g) = toep p jtSeries *ᵥ vecOf p g := by
  have key : ∀ (h : PowerSeries LambdaField) (n : Fin p),
      toep p h n ⟨0, hp⟩ = coeff (n : ℕ) h := fun h n => by
    rw [toep, constM_phaseMat, if_pos (Nat.zero_le _)]; simp
  funext n
  change coeff (n : ℕ) (jtSeries * g) = _
  rw [← key (jtSeries * g) n, toep_mul, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [key]; rfl

end SkewRestorationClock.Domino
