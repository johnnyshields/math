/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SelectsEvens.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.TildeAtExp
import SkewRestorationClock.Domino.MixedAssembly

/-!
# The trace selects every even column once no odd column is selected

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "No odd column is selected, and the trace now selects every even
positive column."

The `t = 0` projection `A` of a strip has trace `|C|` (`trace_projConst`).  At `exp z` the diagonal
of `A` for an output-restoring strip is `[i even]` (`ParityAt`, and `A_00 = 1`), so `|C| = p/2`.
If no odd positive column is selected, `C` lies in the `p/2` even columns and equals them
(`selectsEvens_of_noOdd`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

theorem trace_projConst (hp : 0 < p) {C I : Finset (Fin p)} (S : AnyStrip LambdaField p jtSeries)
    (hSc : IsPaddedInverse (constM (phaseMat p jtSeries)) (constM S.L) C I) :
    (projConst S).trace = (C.card : LambdaField) := by
  classical
  have hu := S.û_const_ne hp
  have hVP : toep p (jtSeries * S.û) * toep p (S.û⁻¹) = toep p jtSeries := by
    rw [← toep_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one]
  rw [projConst_eq_toep, Matrix.trace_mul_cycle, hVP, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag]
  have : ∀ c : Fin p, (constM S.L * toep p jtSeries) c c = if c ∈ C then 1 else 0 := by
    intro c
    show (constM S.L * constM (phaseMat p jtSeries)) c c = _
    rw [hSc.mul_apply_left]
    by_cases hc : c ∈ C
    · rw [hSc.left c hc c hc, if_pos rfl, if_pos hc]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero fun i _ => by rw [hSc.row_eq_zero c hc i, zero_mul]
  simp only [this, Finset.sum_boole]
  simp

theorem card_even_fin (hp : Even p) :
    (Finset.univ.filter (fun i : Fin p => Even (i : ℕ))).card = p / 2 := by
  obtain ⟨m, rfl⟩ := hp
  have h := Finset.card_nbij' (s := Finset.univ.filter (fun i : Fin (m + m) => Even (i : ℕ)))
    (t := (Finset.univ : Finset (Fin m)))
    (fun i => ⟨(i : ℕ) / 2, by have := i.2; omega⟩)
    (fun j => ⟨2 * (j : ℕ), by have := j.2; omega⟩) (by intro i _; simp) (by intro j _; simp)
    (by
      intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨k, hk⟩ := hi
      apply Fin.ext; simp; omega)
    (by intro j _; apply Fin.ext; simp)
  rw [h]; simp; omega

/-- **The trace selects every even column** once no odd positive column is selected. -/
theorem selectsEvens_of_noOdd (hp : 0 < p) (hpe : Even p) {C I : Finset (Fin p)}
    (S : AnyStrip LambdaField p jtSeries) (hout : S.isInp = false)
    (hSc : IsPaddedInverse (constM (phaseMat p jtSeries)) (constM S.L) C I)
    (hpar : ParityAt (projConst S))
    (hno : ∀ i : Fin p, 0 < (i : ℕ) → Odd (i : ℕ) → i ∉ C) : SelectsEvens C := by
  classical
  have hdiag : ∀ i : Fin p, ∃ r : ℚ, Evaluates (projConst S i i) r ∧
      r = if Even (i : ℕ) then 1 else 0 := by
    intro i
    by_cases h0 : (i : ℕ) = 0
    · have : i = ⟨0, hp⟩ := Fin.ext h0
      subst this
      rw [projConst_zero_zero hp, hout]
      exact ⟨1, by simpa using Evaluates.one, by simp⟩
    · exact ⟨_, hpar.1 i (Nat.pos_of_ne_zero h0), rfl⟩
  choose r hr hrv using hdiag
  have htr : Evaluates (projConst S).trace (∑ i, r i) :=
    Evaluates.sum _ fun i _ => hr i
  rw [trace_projConst hp S hSc] at htr
  have hC := htr.unique (Evaluates.natCast C.card)
  have hsum : (∑ i : Fin p, r i) =
      ((Finset.univ.filter (fun i : Fin p => Even (i : ℕ))).card : ℚ) := by
    simp only [hrv]
    rw [Finset.sum_boole]
  have hcard : C.card = (Finset.univ.filter (fun i : Fin p => Even (i : ℕ))).card := by
    have := hC.symm.trans hsum
    exact_mod_cast this
  have hsub : C ⊆ Finset.univ.filter (fun i : Fin p => Even (i : ℕ)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : (i : ℕ) = 0
    · rw [h0]; exact ⟨0, by simp⟩
    · by_contra hne
      exact hno i (Nat.pos_of_ne_zero h0) (Nat.not_even_iff_odd.mp hne) hi
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  intro i hi
  rw [heq]
  simp

/-- **`NoOddSelected`** (`lem:order-two`, mixed case): "No odd column is selected, and the trace now
selects every even positive column."  For the output-restoring strip `S` (resp. `T`) of a mixed
contrast whose projection satisfies the parity relations `eq:parity` at `exp z`, no odd positive
phase lies in the neutral list `neutralC` of the source (resp. mate) parent.  The paper obtains it
from `u_1 = 0` and the first odd selected column `i`: the last row `y` of its weak component gives
`A_{i,y} ≠ 0`, and `A_{y-1,y-1} = 1` or `A_{i,y-1} ≠ 0`, against the zeros of `eq:parity`.  Proved
in `OddBridge` as `noOddSelected`. -/
def NoOddSelected : Prop :=
  ∀ (p r : ℕ) (PF PG : Profile (r + 1)) (χ χ' : Chart) (S T : AnyStrip LambdaField p jtSeries),
    MixedContrast PF PG χ χ' S T → SignalInversionConcl S T →
      ((S.isInp = false → ParityAt (projConst S)) ∧ (T.isInp = false → ParityAt (projConst T))) →
      (S.isInp = false → ∀ i : Fin p, 0 < (i : ℕ) → Odd (i : ℕ) →
          i ∉ neutralC (cellProfile χ.parent).2 p) ∧
        (T.isInp = false → ∀ i : Fin p, 0 < (i : ℕ) → Odd (i : ℕ) →
          i ∉ neutralC (cellProfile χ'.parent).2 p)

/-- **`OddColumnExclusion` from `NoOddSelected`.** -/
theorem oddColumnExclusion_of_noOdd (h : NoOddSelected) : OddColumnExclusion := by
  intro p r PF PG χ χ' S T hC hSig hpar
  have hp : 0 < p := by have := hC.p_gt; omega
  have hno := h p r PF PG χ χ' S T hC hSig hpar
  exact ⟨fun hS => selectsEvens_of_noOdd hp hC.p_even S hS
      (SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hS) (hpar.1 hS) (hno.1 hS),
    fun hT => selectsEvens_of_noOdd hp hC.p_even T hT
      (SkewRestorationClock.Domino.IsPaddedInverse.constM hC.hT) (hpar.2 hT) (hno.2 hT)⟩

end SkewRestorationClock.Domino
