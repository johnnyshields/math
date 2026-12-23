/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.ZeroResponseClosures
import SkewRibbonRecognition.Children.MixedNativeCurrent

/-!
# Exact occupancies at the mixed zero matrix

Formalizes the residue counts and erased-port occupancy in `ph:zero-matrix`
of `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied Comparison

/-- A full native row residue, identified by its first representative. -/
def mixedRowResidues (J : Diagram) (r g : ℕ) : Finset ℕ :=
  (Finset.range g).filter (· ∈ mixRowSet J r)

/-- A full column residue outside the two ports, identified by its first representative. -/
def mixedForeignResidues (J : Diagram) (r g s t : ℕ) : Finset ℕ :=
  (Finset.range g).filter fun x => x ≠ t % g ∧ x ≠ s % g ∧ x ∈ mixColSet J r t

private theorem mixed_residue_ranks {μ : MarkedInner} {r v s t g : ℕ}
    (h : MixCtx (wordA μ.E) (wordB μ.E) r v s t g) :
    (mixedForeignResidues μ.E r g s t).card = (mixedRowResidues μ.E r g).card - 1 := by
  classical
  let R := mixedRowResidues μ.E r g
  let T := mixedForeignResidues μ.E r g s t
  have ht := Nat.mod_lt t h.g_pos
  have hs := Nat.mod_lt s h.g_pos
  have hne := h.win.1
  have hA (x : ℕ) (hx : x ∈ Finset.range g) :
      mnA (wordA μ.E) x = (if x ∈ T then 1 else 0) +
        (if x = t % g then 1 else 0) + (if x = s % g then 1 else 0) := by
    have hxg := Finset.mem_range.mp hx
    by_cases hx₁ : x = t % g
    · subst x
      have hmem : t % g ∉ T := by simp [T, mixedForeignResidues]
      simp [hmem, hne, h.first.1]
    · by_cases hx₂ : x = s % g
      · subst x
        have hmem : s % g ∉ T := by simp [T, mixedForeignResidues]
        simp [hmem, hne.symm, h.first.2.1]
      · have hxt : x ≠ t := by
          intro e
          apply hx₁
          rw [← e, Nat.mod_eq_of_lt hxg]
        rw [h.w.mnA_eq_mem (hxg.trans h.glt) hxt]
        simp [T, mixedForeignResidues, hx, hx₁, hx₂]
  have hB (x : ℕ) (hx : x ∈ Finset.range g) :
      mnB (wordB μ.E) x = (if x ∈ R then 1 else 0) := by
    rw [h.w.mnB_eq_mem ((Finset.mem_range.mp hx).trans h.glt)]
    simp [R, mixedRowResidues, hx]
  have he := h.first.2.2
  unfold Sg mEps at he
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hA, Finset.sum_congr rfl hB,
    Finset.sum_add_distrib, Finset.sum_add_distrib] at he
  have hsum (U : Finset ℕ) (hU : U ⊆ Finset.range g) :
      (∑ x ∈ Finset.range g, if x ∈ U then (1 : ℤ) else 0) = (U.card : ℤ) := by
    rw [← Finset.sum_filter]
    have e : (Finset.range g).filter (· ∈ U) = U := by aesop
    rw [e]
    simp
  rw [hsum T (Finset.filter_subset _ _), hsum R (Finset.filter_subset _ _)] at he
  simp [Finset.sum_ite_eq', Finset.mem_range, ht, hs] at he
  change T.card = R.card - 1
  omega

private theorem mixed_erased_port_count {μ : MarkedInner} {r v s t g : ℕ}
    (h : MixCtx (wordA μ.E) (wordB μ.E) r v s t g)
    (hports : ∑ j ∈ Finset.range (r / g),
      (mnA (wordA μ.E) (j * g + t % g) + mnA (wordA μ.E) (j * g + s % g)) = (r / g + 1 : ℕ)) :
    (∑ j ∈ Finset.range (r / g),
      ((if j * g + t % g ∈ mixColSet μ.E r t then (1 : ℤ) else 0) +
       (if j * g + s % g ∈ mixColSet μ.E r t then 1 else 0))) = (r / g : ℤ) := by
  classical
  have htr : t < r := by have := h.w.t_lt; have := h.w.s_le; have := h.w.v_lt; omega
  have htj : t / g < r / g := by
    rw [Nat.div_lt_iff_lt_mul h.g_pos, Nat.div_mul_cancel h.gr]
    exact htr
  have hread (x : ℕ) (hx : x < r) :
      mnA (wordA μ.E) x = (if x ∈ mixColSet μ.E r t then 1 else 0) +
        (if x = t then 1 else 0) := by
    by_cases he : x = t
    · subst x
      simp [mixColSet, h.mnA_t]
    · rw [h.w.mnA_eq_mem hx he]
      simp [he]
  have hjr {j u : ℕ} (hj : j < r / g) (hu : u < g) : j * g + u < r := by
    have e := Nat.mul_le_mul_right g (show j + 1 ≤ r / g by omega)
    rw [Nat.div_mul_cancel h.gr, add_mul, one_mul] at e
    omega
  have heq (j : ℕ) : j * g + t % g = t ↔ j = t / g := by
    have e := Nat.div_add_mod' t g
    constructor
    · intro hj
      apply Nat.eq_of_mul_eq_mul_right h.g_pos
      omega
    · rintro rfl
      exact e
  have hneq (j : ℕ) : j * g + s % g ≠ t := by
    intro e
    have he := congrArg (· % g) e
    rw [mod_blk (Nat.mod_lt s h.g_pos)] at he
    exact h.win.1 he.symm
  have e : (∑ j ∈ Finset.range (r / g), if j * g + t % g = t then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single (t / g)]
    · rw [ite_eq_left ((heq _).mpr rfl)]
    · intro j _ hj
      exact ite_eq_right (fun hj' => hj ((heq j).mp hj'))
    · intro hnot
      exact (hnot (Finset.mem_range.mpr htj)).elim
  rw [Finset.sum_congr rfl (fun j hj => by
    have hj' := Finset.mem_range.mp hj
    rw [hread _ (hjr hj' (Nat.mod_lt t h.g_pos)),
      hread _ (hjr hj' (Nat.mod_lt s h.g_pos)), ite_eq_right (hneq j), add_zero]),
    Finset.sum_add_distrib, Finset.sum_add_distrib, e] at hports
  rw [Finset.sum_add_distrib]
  omega

/-- The actual mixed zero matrix gives both complete residue sets, exact port occupancy,
and the exact difference in the number of full row and foreign column classes. -/
theorem mixed_zero_residues_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d) (hw : 0 < L.w)
    (hz : ¬ landingAct L) :
    let r := L.μ.period.toNat
    let g := Int.gcd (r : ℤ) L.δ
    ∃ s t : ℤ, L.μ.IsPhases s t ∧ 2 ≤ g ∧ g < r ∧ g ∣ r ∧
      0 < L.μ.width % g ∧ L.μ.width % g < g ∧
      FullOrEmptyAll (mixRowSet L.μ.E r) g r ∧
      FullOrEmptyOff2 (mixColSet L.μ.E r t.toNat) g r t.toNat s.toNat ∧
      t.toNat % g ≠ s.toNat % g ∧
      (∑ j ∈ Finset.range (r / g),
        ((if j * g + t.toNat % g ∈ mixColSet L.μ.E r t.toNat then (1 : ℤ) else 0) +
         (if j * g + s.toNat % g ∈ mixColSet L.μ.E r t.toNat then 1 else 0))) = (r / g : ℤ) ∧
      (mixedForeignResidues L.μ.E r g s.toNat t.toNat).card =
        (mixedRowResidues L.μ.E r g).card - 1 := by
  intro r g
  obtain ⟨s, t, hp, ha, hag, hB, hC, hne, hports⟩ := mixed_zero_signature_of_current hb hcur hc hw hz
  obtain ⟨_, _, hg2, hglt, _⟩ := mixed_native_rows_of_current hb hcur hc
  have hgr : g ∣ r := by exact_mod_cast Int.gcd_dvd_left (r : ℤ) L.δ
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, nonempty_of_mixed L.legal (Or.inr hc)⟩
  have ctx := SkewGluing.FoldSupplied.IsLegalNonempty.mixCtx hl hc hp hg2 hgr hglt hB hC
  exact ⟨s, t, hp, hg2, hglt, hgr, ha, hag, hB, hC, hne,
    mixed_erased_port_count ctx hports, mixed_residue_ranks ctx⟩

end SkewRibbonRecognition
