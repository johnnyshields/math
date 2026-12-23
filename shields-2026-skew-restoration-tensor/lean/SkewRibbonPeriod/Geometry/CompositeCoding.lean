-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Geometry/CompositeCoding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Geometry/CompositeCoding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Geometry/CompositeCoding.lean (dependency closure of the cell admission)
import SkewGluing.Decoder
import SkewRibbonPeriod.Geometry.PropagationStep

/-!
# The coding table of a composite, in the form `lem:propagation` consumes

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `lem:propagation`) and `prop:local-data`(iv) with its coding table
(`eq:coding`).

For a legal mark `ω` of period `f ≥ 2` and width `w` and a connected outer `A`, the composite
`S = A ∘_ω E` has, at each residue `r < f`: a constant word where `r > w`; and, where `r ≤ w`,
a word that is a fixed function of the outer bits `(A_j, B_j)`, for `1 ≤ j < N_A`.  The diagonals
at the private residues `w` and `f - 1` of block `j` are singletons exactly when the diagonal `j`
of `A` is.  This is `compose_slotFormula`, `compose_constResidue`, `compose_singleton_w` and
`compose_singleton_pred`, from the decoder of the composite.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem natPos_block {f m j r : ℤ} (hf : 0 < f) (hm : 1 ≤ m) (hj0 : 0 ≤ j) (hj : j ≤ m - 1)
    (hr0 : 0 ≤ r) (hrf : r < f) (hpos : 1 ≤ j * f + r) :
    natPos f m (j * f + r) = if r = 0 then f else r := by
  unfold natPos
  rw [if_neg (show ¬ (j * f + r ≤ 0) by omega)]
  by_cases hr : r = 0
  · subst hr
    have hj1 : 1 ≤ j := by nlinarith
    have : (j * f + 0 - 1) / f = j - 1 :=
      ediv_eq_of_bounds hf (by nlinarith) (by nlinarith)
    rw [this, min_eq_left (by omega)]
    simp only [if_true]; ring
  · have hr1 : 1 ≤ r := by omega
    have : (j * f + r - 1) / f = j :=
      ediv_eq_of_bounds hf (by nlinarith) (by nlinarith)
    rw [this, min_eq_left (by omega)]
    simp only [hr, if_false]; ring

theorem hasPhases_bounds {ω : MarkedInner} {s t : ℤ} (h : ω.HasPhases s t) :
    0 ≤ s ∧ s ≤ ω.widthZ ∧ 0 ≤ t ∧ t ≤ ω.widthZ := by
  rcases h with ⟨hW, rfl, rfl⟩ | ⟨hW, hp⟩
  · have : ω.widthZ = 0 := by
      have : ω.width = 0 := by simp [width, span, contents, hW]
      simp [widthZ, this]
    omega
  · obtain ⟨h1, h2, h3, h4, -, -⟩ := hp
    omega

theorem holesA_bounds {ω : MarkedInner} {s t : ℤ} (h : ω.HasPhases s t) {x : ℤ}
    (hx : x ∈ holesA ω.case s t) : 0 ≤ x ∧ x ≤ ω.widthZ := by
  have := hasPhases_bounds h
  cases hc : ω.case <;> simp [holesA, hc] at hx <;> omega

theorem holesB_bounds {ω : MarkedInner} {s t : ℤ} (h : ω.HasPhases s t) {x : ℤ}
    (hx : x ∈ holesB ω.case s t) : 0 ≤ x ∧ x ≤ ω.widthZ := by
  have := hasPhases_bounds h
  cases hc : ω.case <;> simp [holesB, hc] at hx <;> omega

variable {ω : MarkedInner} {A : Diagram} {s t : ℤ}

/-- Away from the variable residues the word of the composite repeats the native word of `E`:
the value at the residue `r` does not depend on the block. -/
theorem compose_nonhole_A (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hf : 2 ≤ ω.period) {r : ℕ} (hr : (r : ℤ) < ω.period)
    (hn : (r : ℤ) ∉ holesA ω.case s t) :
    ∃ c : ℤ, ∀ j : ℕ, j < span A → 1 ≤ j * ω.period + r →
      wordA (ω.compose A) (j * ω.period + r) = c := by
  refine ⟨Yw ω.E (if (r : ℤ) = 0 then ω.period else r), fun j hj hpos => ?_⟩
  have hm := span_pos hA
  have hN := span_compose hA hω
  have hw0 : 0 ≤ ω.widthZ := by unfold widthZ; positivity
  have hk0 : 0 ≤ (j : ℤ) * ω.period + r := by positivity
  have hkN : (j : ℤ) * ω.period + r ≤ span (ω.compose A) := by
    have : ((j : ℤ) + 1) * ω.period ≤ span A * ω.period :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith [hω.2.2.1.2]
  have hmod : ((j : ℤ) * ω.period + r) % ω.period = r := by
    rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hr]
  have := (hω.compose_native hph hf hA ((j : ℤ) * ω.period + r) hk0 hkN).2
    (by rw [hmod]; exact hn)
  rw [natPos_block (by omega) hm (by positivity) (by omega) (by positivity) hr
    (by exact_mod_cast hpos)] at this
  rw [← this]
  have hk1 : 1 ≤ (j : ℤ) * ω.period + r := by exact_mod_cast hpos
  have hk2 : (j : ℤ) * ω.period + r < span (ω.compose A) := by
    have : ((j : ℤ) + 1) * ω.period ≤ span A * ω.period :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith [hω.2.2.1.2]
  rw [Yw_of_mem hk1 hk2]

theorem compose_nonhole_B (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hf : 2 ≤ ω.period) {r : ℕ} (hr : (r : ℤ) < ω.period)
    (hn : (r : ℤ) ∉ holesB ω.case s t) :
    ∃ c : ℤ, ∀ j : ℕ, j < span A → 1 ≤ j * ω.period + r →
      wordB (ω.compose A) (j * ω.period + r) = c := by
  refine ⟨Xw ω.E (if (r : ℤ) = 0 then ω.period else r), fun j hj hpos => ?_⟩
  have hm := span_pos hA
  have hN := span_compose hA hω
  have hw0 : 0 ≤ ω.widthZ := by unfold widthZ; positivity
  have hk0 : 0 ≤ (j : ℤ) * ω.period + r := by positivity
  have hkN : (j : ℤ) * ω.period + r ≤ span (ω.compose A) := by
    have : ((j : ℤ) + 1) * ω.period ≤ span A * ω.period :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith [hω.2.2.1.2]
  have hmod : ((j : ℤ) * ω.period + r) % ω.period = r := by
    rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hr]
  have := (hω.compose_native hph hf hA ((j : ℤ) * ω.period + r) hk0 hkN).1
    (by rw [hmod]; exact hn)
  rw [natPos_block (by omega) hm (by positivity) (by omega) (by positivity) hr
    (by exact_mod_cast hpos)] at this
  rw [← this]
  have hk1 : 1 ≤ (j : ℤ) * ω.period + r := by exact_mod_cast hpos
  have hk2 : (j : ℤ) * ω.period + r < span (ω.compose A) := by
    have : ((j : ℤ) + 1) * ω.period ≤ span A * ω.period :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith [hω.2.2.1.2]
  rw [Xw_of_mem hk1 hk2]


/-- The two variable slots of block `j` read the outer words (`compose_ports`), in terms of the
words `wordA`, `wordB` of the composite. -/
theorem compose_holes (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hf : 2 ≤ ω.period) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < span A) :
    (∀ r : ℤ, r ∈ holesA ω.case s t →
      wordA (ω.compose A) ((j : ℤ) * ω.period + r) =
        if ω.case = .a ∨ (ω.case = .d ∧ r = t) then wordA A j else 1 - wordB A j) ∧
    (∀ r : ℤ, r ∈ holesB ω.case s t →
      wordB (ω.compose A) ((j : ℤ) * ω.period + r) =
        if ω.case = .a ∨ (ω.case = .c ∧ r = s) then wordB A j else 1 - wordA A j) := by
  have hb := hasPhases_bounds hph
  have hm := span_pos hA
  have hN := span_compose hA hω
  have hwq := hω.2.2.1.2
  have hP := hω.compose_ports hph hA j (by positivity) (by exact_mod_cast hj2.le)
  have hXA : Xw A j = wordB A j := Xw_of_mem (by exact_mod_cast hj1) (by exact_mod_cast hj2)
  have hYA : Yw A j = wordA A j := Yw_of_mem (by exact_mod_cast hj1) (by exact_mod_cast hj2)
  have hrng : ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ → 1 ≤ (j : ℤ) * ω.period + x ∧
      (j : ℤ) * ω.period + x < span (ω.compose A) := by
    intro x hx0 hx1
    have : ((j : ℤ) + 1) * ω.period ≤ span A * ω.period :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hwz : ω.widthZ = (ω.width : ℤ) := rfl
    constructor <;> nlinarith
  have hXS : ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ →
      Xw (ω.compose A) ((j : ℤ) * ω.period + x) = wordB (ω.compose A) ((j : ℤ) * ω.period + x) :=
    fun x h0 h1 => Xw_of_mem (hrng x h0 h1).1 (hrng x h0 h1).2
  have hYS : ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ →
      Yw (ω.compose A) ((j : ℤ) * ω.period + x) = wordA (ω.compose A) ((j : ℤ) * ω.period + x) :=
    fun x h0 h1 => Yw_of_mem (hrng x h0 h1).1 (hrng x h0 h1).2
  rw [hXA, hYA] at hP
  have es := hXS s hb.1 hb.2.1
  have et := hXS t hb.2.2.1 hb.2.2.2
  have fs := hYS s hb.1 hb.2.1
  have ft := hYS t hb.2.2.1 hb.2.2.2
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · cases hc : ω.case
    · simp only [holesA, hc, Finset.mem_singleton] at hr
      subst hr
      simp only [hc, portDecode, Prod.mk.injEq] at hP
      simp only [true_or, if_true]
      rw [← ft]; exact hP.2
    · simp only [holesA, hc, Finset.mem_singleton] at hr
      subst hr
      simp only [hc, portDecode, Prod.mk.injEq] at hP
      simp only [reduceCtorEq, false_and, or_self, if_false]
      rw [← fs]; omega
    · simp [holesA, hc] at hr
    · simp only [holesA, hc, Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [hc, portDecode, Prod.mk.injEq] at hP
      rcases hr with rfl | rfl
      · simp only [reduceCtorEq, false_or, and_self, if_true]
        rw [← ft]; exact hP.2
      · by_cases hts : r = t
        · subst hts
          simp only [reduceCtorEq, false_or, and_self, if_true]
          rw [← ft]; exact hP.2
        · simp only [reduceCtorEq, false_or, hts, and_false, if_false]
          rw [← fs]; omega
  · cases hc : ω.case
    · simp only [holesB, hc, Finset.mem_singleton] at hr
      subst hr
      simp only [hc, portDecode, Prod.mk.injEq] at hP
      simp only [true_or, if_true]
      rw [← es]; exact hP.1
    · simp only [holesB, hc, Finset.mem_singleton] at hr
      subst hr
      simp only [hc, portDecode, Prod.mk.injEq] at hP
      simp only [reduceCtorEq, false_and, or_self, if_false]
      rw [← et]; omega
    · simp only [holesB, hc, Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [hc, portDecode, Prod.mk.injEq] at hP
      rcases hr with rfl | rfl
      · by_cases hts : r = s
        · subst hts
          simp only [reduceCtorEq, true_and, or_true, if_true]
          rw [← es]; exact hP.1
        · simp only [reduceCtorEq, false_or, hts, and_false, if_false]
          rw [← et]; omega
      · simp only [reduceCtorEq, false_or, true_and, if_true]
        rw [← es]; exact hP.1
    · simp [holesB, hc] at hr


open scoped Classical in
theorem compose_slotFormula_A (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hf : 2 ≤ ω.period) {r : ℕ} (hr : (r : ℤ) < ω.period) :
    SlotFormula (ω.compose A) A ω.period.toNat wordA r := by
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  by_cases hn : (r : ℤ) ∈ holesA ω.case s t
  · refine ⟨fun x y => if ω.case = .a ∨ (ω.case = .d ∧ (r : ℤ) = t) then x else 1 - y,
      fun j hj1 hj2 => ?_⟩
    have := (compose_holes hω hph hA hf hj1 hj2).1 r hn
    rw [show (((ω.period.toNat * j + r : ℕ)) : ℤ) = (j : ℤ) * ω.period + r by
      push_cast; rw [hd]; ring, this]
  · obtain ⟨c, hc⟩ := compose_nonhole_A hω hph hA hf hr hn
    refine ⟨fun _ _ => c, fun j hj1 hj2 => ?_⟩
    rw [show (((ω.period.toNat * j + r : ℕ)) : ℤ) = (j : ℤ) * ω.period + r by
      push_cast; rw [hd]; ring]
    exact hc j hj2 (by nlinarith)

open scoped Classical in
theorem compose_slotFormula_B (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hf : 2 ≤ ω.period) {r : ℕ} (hr : (r : ℤ) < ω.period) :
    SlotFormula (ω.compose A) A ω.period.toNat wordB r := by
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  by_cases hn : (r : ℤ) ∈ holesB ω.case s t
  · refine ⟨fun x y => if ω.case = .a ∨ (ω.case = .c ∧ (r : ℤ) = s) then y else 1 - x,
      fun j hj1 hj2 => ?_⟩
    have := (compose_holes hω hph hA hf hj1 hj2).2 r hn
    rw [show (((ω.period.toNat * j + r : ℕ)) : ℤ) = (j : ℤ) * ω.period + r by
      push_cast; rw [hd]; ring, this]
  · obtain ⟨c, hc⟩ := compose_nonhole_B hω hph hA hf hr hn
    refine ⟨fun _ _ => c, fun j hj1 hj2 => ?_⟩
    rw [show (((ω.period.toNat * j + r : ℕ)) : ℤ) = (j : ℤ) * ω.period + r by
      push_cast; rw [hd]; ring]
    exact hc j hj2 (by nlinarith)

theorem compose_const_A (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hf : 2 ≤ ω.period) {r : ℕ} (hr : (r : ℤ) < ω.period) (hw : ω.widthZ < r) :
    ConstResidue (ω.compose A) A ω.period.toNat wordA r := by
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hn : (r : ℤ) ∉ holesA ω.case s t := fun h => by
    have := holesA_bounds hph h; omega
  obtain ⟨c, hc⟩ := compose_nonhole_A hω hph hA hf hr hn
  refine ⟨c, fun j hj1 hj2 => ?_⟩
  rw [show (((ω.period.toNat * j + r : ℕ)) : ℤ) = (j : ℤ) * ω.period + r by
    push_cast; rw [hd]; ring]
  have hw0 : 0 ≤ ω.widthZ := by unfold widthZ; positivity
  have h1r : (1 : ℤ) ≤ r := by omega
  have : (0 : ℤ) ≤ (j : ℤ) * ω.period := by positivity
  exact hc j hj1 (by omega)

theorem compose_const_B (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hf : 2 ≤ ω.period) {r : ℕ} (hr : (r : ℤ) < ω.period) (hw : ω.widthZ < r) :
    ConstResidue (ω.compose A) A ω.period.toNat wordB r := by
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hn : (r : ℤ) ∉ holesB ω.case s t := fun h => by
    have := holesB_bounds hph h; omega
  obtain ⟨c, hc⟩ := compose_nonhole_B hω hph hA hf hr hn
  refine ⟨c, fun j hj1 hj2 => ?_⟩
  rw [show (((ω.period.toNat * j + r : ℕ)) : ℤ) = (j : ℤ) * ω.period + r by
    push_cast; rw [hd]; ring]
  have hw0 : 0 ≤ ω.widthZ := by unfold widthZ; positivity
  have h1r : (1 : ℤ) ≤ r := by omega
  have : (0 : ℤ) ≤ (j : ℤ) * ω.period := by positivity
  exact hc j hj1 (by omega)


theorem isSingletonAt_iff_height {X : Diagram} {k : ℤ} :
    IsSingletonAt X k ↔ height X (minContent X + k) = 1 := by
  unfold IsSingletonAt height; omega

/-- The diagonals at the private residues `w` and `f - 1` of block `j` are singletons exactly when
the diagonal `j` of the outer is (`shields-2026-skew-gluing.tex#ge:eq:sample`). -/
theorem compose_singleton (hω : ω.IsLegal) (hA : IsConnectedSkew A) (hf : 2 ≤ ω.period)
    {j : ℕ} (hj : j < span A) :
    (IsSingletonAt (ω.compose A) (((ω.period.toNat * j + ω.width : ℕ)) : ℤ) ↔
      IsSingletonAt A (j : ℤ)) ∧
    (IsSingletonAt (ω.compose A) (((ω.period.toNat * j + (ω.period.toNat - 1) : ℕ)) : ℤ) ↔
      IsSingletonAt A (j : ℤ)) := by
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hC := hω.isConnectedSkew_compose hA
  have hN := span_compose hA hω
  have hwq := hω.2.2.1.2
  have hm := span_pos hA
  have hw0 : 0 ≤ ω.widthZ := by unfold widthZ; positivity
  obtain ⟨h1, h2⟩ := hω.hwd_compose_private hf hA (j := j) (by positivity) (by exact_mod_cast hj)
  have hjf : ((j : ℤ) + 1) * ω.period ≤ span A * ω.period :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by omega)
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hjA : height A (minContent A + j) = hwd A j :=
    (hwd_eq_height hA (by positivity) (by exact_mod_cast hj)).symm
  constructor
  · have e : (((ω.period.toNat * j + ω.width : ℕ)) : ℤ) = (j : ℤ) * ω.period + ω.widthZ := by
      push_cast; rw [hd, hwz]; ring
    rw [e, isSingletonAt_iff_height, isSingletonAt_iff_height,
      ← hwd_eq_height hC (by positivity) (by nlinarith), h1, hjA]
  · have e : (((ω.period.toNat * j + (ω.period.toNat - 1) : ℕ)) : ℤ) =
        (j : ℤ) * ω.period + (ω.period - 1) := by
      have : 1 ≤ ω.period.toNat := by omega
      push_cast [Nat.cast_sub this]; rw [hd]; ring
    rw [e, isSingletonAt_iff_height, isSingletonAt_iff_height,
      ← hwd_eq_height hC (by nlinarith) (by nlinarith), show (j : ℤ) * ω.period + (ω.period - 1) =
        (j : ℤ) * ω.period + ω.period - 1 by ring, h2, hjA]

theorem exists_hasPhases (hω : ω.IsLegal) : ∃ s t, ω.HasPhases s t := by
  by_cases hW : ω.W = ∅
  · exact ⟨0, 0, Or.inl ⟨hW, rfl, rfl⟩⟩
  · obtain ⟨s, t, hp⟩ := (show ω.IsLegalNonempty from
      ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩).exists_phases
    exact ⟨s, t, Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hW, hp⟩⟩

/-- **`lem:propagation`, first clause.**  If `A` has `𝒯(D₁, v₁)` and `ω` is a legal mark of period
`d ≥ 2` and width `v₀`, then `A ∘_ω E` has `𝒯(d D₁, d v₁ + v₀)`. -/
theorem hasT_propagation (hω : ω.IsLegal) (hf : 2 ≤ ω.period) {D₁ v₁ : ℕ}
    (hA : HasT A D₁ v₁) : HasT (ω.compose A) (ω.period.toNat * D₁)
      (ω.period.toNat * v₁ + ω.width) := by
  obtain ⟨s, t, hph⟩ := exists_hasPhases hω
  have hAc := hA.1
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hwq := hω.2.2.1.2
  have hwq' : ω.width < ω.period.toNat := by
    have : (ω.width : ℤ) < ω.period.toNat := by rw [hd]; exact hwq
    exact_mod_cast this
  have hspan : span (ω.compose A) = ω.period.toNat * span A + ω.width := by
    have := span_compose hAc hω
    have : ((span (ω.compose A) : ℕ) : ℤ) = ((ω.period.toNat * span A + ω.width : ℕ) : ℤ) := by
      push_cast; rw [hd, this]; ring
    exact_mod_cast this
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  refine hasT_compose hA (hω.isConnectedSkew_compose hAc) (by omega) hwq' hspan ?_ ?_ ?_ ?_
  · intro r hr
    have hr' : (r : ℤ) < ω.period := by rw [← hd]; exact_mod_cast hr
    exact ⟨fun _ => compose_slotFormula_A hω hph hAc hf hr',
      fun h => compose_const_A hω hph hAc hf hr' (by rw [hwz]; exact_mod_cast h)⟩
  · intro r hr
    have hr' : (r : ℤ) < ω.period := by rw [← hd]; exact_mod_cast hr
    exact ⟨fun _ => compose_slotFormula_B hω hph hAc hf hr',
      fun h => compose_const_B hω hph hAc hf hr' (by rw [hwz]; exact_mod_cast h)⟩
  · intro j hj; exact (compose_singleton hω hAc hf hj).1
  · intro j hj; exact (compose_singleton hω hAc hf hj).2

end SkewRibbonPeriod
