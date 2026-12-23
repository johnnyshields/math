-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinEntry4.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinEntry4.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinEntry4.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinConv
import SkewRibbonRecognition.Completion.OrdPinEntry2
import SkewRibbonRecognition.Completion.OrdPinLamGen
import SkewRibbonRecognition.Completion.OrdPinLettersFree

/-!
# The dual coframe sum under a specialization of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:transpose`: step 2
of the per-entry identity.  For a ring map `ψ : Λ → K` with the corner determinant of the rotation
nonzero,
`∑_{x ∈ X†} cf†_x(ψ∘ι∘h) · ψ(ι h_{x-d}) = (-1)^{N-d} gfull_{ψ∘h}(rot)(N-d)` for `0 ≤ d ≤ N`.

* `UpperCoframeOutsideFree`, `NeutralEntryInputs`, `dual_sum_psi`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

/-- An element of the coordinate field is outside-free when every outside derivative kills it. -/
def OutsideFree {L : LandingData} (f : CoordField (LandingCoords L)) : Prop :=
  ∀ o : OutIn L, partialField (inCoord L o) f = 0

/-- Every row `x ≥ r` of the neutral coframe of `J` is outside-free. -/
def UpperCoframeOutsideFree (L : LandingData) (s t : ℕ) : Prop :=
  ∀ x : ℤ, (L.μ.period : ℤ) ≤ x →
    OutsideFree (cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 x)

/-- Every row `x ≥ r` of the dual coframe is killed by the derivations along the outside
denominator coordinates of `L.anti` (the only ones the entry identity differentiates by). -/
def UpperDualCoframeOutsideFree {L : LandingData} (hW : L.μ.W.Nonempty) (s t : ℕ) : Prop :=
  ∀ x : ℤ, (L.μ.period : ℤ) ≤ x → ∀ g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width,
    partialField (landingGC (L.anti hW) g') (dualCf hW s t x) = 0

/-- **The named inputs of the neutral entry identity.** -/
structure NeutralEntryInputs {L : LandingData} (hW : L.μ.W.Nonempty) (s t : ℕ) : Prop
    extends DualDetInputs hW s t where
  hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0
  upper : UpperCoframeOutsideFree L s t
  upperDual : UpperDualCoframeOutsideFree hW s t

section Sum

variable {K : Type*} [Field K] [CharZero K]

theorem sum_Icc_reflect (n : ℕ) (F : ℤ → K) :
    ∑ x ∈ Finset.Icc (1 : ℤ) n, F x = ∑ a ∈ Finset.range n, F ((n : ℤ) - a) := by
  refine Finset.sum_nbij' (fun x => (n - x).toNat) (fun a => (n : ℤ) - a) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
  · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega
  · intro x hx; rw [Finset.mem_Icc] at hx; omega
  · intro a ha; rw [Finset.mem_range] at ha; omega
  · intro x hx; rw [Finset.mem_Icc] at hx
    congr 1; omega

theorem betaX_dual_bounds {J : Diagram} (hJ : IsConnectedSkew J) {x : ℤ}
    (hx : x ∈ betaX (antitranspose J)) : 1 ≤ x ∧ x ≤ (span J : ℤ) := by
  have hD := isConnectedSkew_antitranspose hJ
  obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.1 hx
  have hN : (cellProfile (antitranspose J)).2.xi 0 = (span J : ℤ) := by
    rw [← span_eq_xi_zero hD, span_antitranspose]
  have h1 : (cellProfile (antitranspose J)).2.xi i ≤ (cellProfile (antitranspose J)).2.xi 0 :=
    (cellProfile (antitranspose J)).2.xi_strictAnti.antitone (Fin.zero_le i)
  have h2 := (cellProfile (antitranspose J)).2.xi_sub_zeta i
  have h3 := (cellProfile (antitranspose J)).2.r_pos i
  have h4 : 0 ≤ (cellProfile (antitranspose J)).2.zeta i := by
    have := (cellProfile (antitranspose J)).2.zeta_strictAnti.antitone (Fin.le_last i)
    rw [(cellProfile (antitranspose J)).2.zeta_last] at this; exact this
  omega

/-- **The dual coframe sum under a specialization of `Λ`.** -/
theorem dual_sum_psi {J : Diagram} (hJ : IsConnectedSkew J) (ψ : Lambda →+* K)
    (hR : ψ (SkewGluing.jtMatrix (properRows (cellProfile (SkewGluing.rotate J)).2)
      (properCols (cellProfile (SkewGluing.rotate J)).2)).det ≠ 0)
    (hN0 : cofacePK (fun m => ψ (hh m)) (cellProfile (SkewGluing.rotate J)).2 (span J : ℤ) = 0)
    (d : ℕ) (hd : d ≤ span J) :
    ∑ x ∈ betaX (antitranspose J),
        cfK (fun m => ψ (schurInvolution (hh m))) (cellProfile (antitranspose J)).2 x *
          ψ (schurInvolution (hh (x - d))) =
      (-1) ^ (span J - d) *
        gfullK (fun m => ψ (hh m)) (cellProfile (SkewGluing.rotate J)).2 ((span J - d : ℕ) : ℤ) := by
  classical
  set n := span J with hn
  have hsub : betaX (antitranspose J) ⊆ Finset.Icc (1 : ℤ) n := fun x hx => by
    rw [Finset.mem_Icc]; exact betaX_dual_bounds hJ hx
  have e1 := Finset.sum_subset hsub (f := fun x => cfK (fun m => ψ (schurInvolution (hh m)))
      (cellProfile (antitranspose J)).2 x * ψ (schurInvolution (hh (x - d)))) (fun x _ hx => by
    have : cfK (fun m => ψ (schurInvolution (hh m))) (cellProfile (antitranspose J)).2 x = 0 :=
      cfK_eq_zero_of_not_mem _ _ x (fun i hi => hx (Endpoints.mem_betaX_iff.2 ⟨i, hi⟩))
    simp only [this, zero_mul])
  rw [e1]
  have e2 : ∀ x ∈ Finset.Icc (1 : ℤ) n,
      cfK (fun m => ψ (schurInvolution (hh m))) (cellProfile (antitranspose J)).2 x *
        ψ (schurInvolution (hh (x - d))) =
      (-1) ^ ((n : ℤ) - x).toNat *
        cofacePK (fun m => ψ (hh m)) (cellProfile (SkewGluing.rotate J)).2 (((n : ℤ) - x).toNat : ℤ) *
          ψ (schurInvolution (hh (x - d))) := fun x hx => by
    rw [Finset.mem_Icc] at hx
    rw [cfK_dual_spec_of_omega hJ (omegaDetDual hJ) x (by omega) hx.2 ψ hR]
  rw [Finset.sum_congr rfl e2, sum_Icc_reflect n (fun x => (-1) ^ ((n : ℤ) - x).toNat *
      cofacePK (fun m => ψ (hh m)) (cellProfile (SkewGluing.rotate J)).2 (((n : ℤ) - x).toNat : ℤ) *
        ψ (schurInvolution (hh (x - d))))]
  have hc := conv_gfull ψ (cellProfile (SkewGluing.rotate J)).2 n d hd
  rw [Finset.sum_range_succ] at hc
  simp only [Nat.sub_self, hN0, mul_zero, zero_mul, add_zero] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have e1 : (((n : ℤ) - ((n : ℤ) - a)).toNat) = a := by omega
  have e2 : (n : ℤ) - a - d = (n : ℤ) - d - a := by ring
  rw [e1, e2]

end Sum

end SkewRibbonRecognition
