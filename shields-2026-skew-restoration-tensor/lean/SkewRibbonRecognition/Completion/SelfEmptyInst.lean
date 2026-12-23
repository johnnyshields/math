-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyInst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyInst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyInst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyZ
import SkewRibbonRecognition.Completion.SelfEmptyDiagram

/-!
# The symmetry of a self-rotational diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": "after
indexing row `i` by `c = r - i` the matrix is symmetric", the identity `I = r - C` of the beta
lists of a diagram that is a translate of its half-turn.

* `profile_selfrot`, `chartC_of_chartI`, `chartI_of_chartC`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

theorem profile_selfrot {J : Diagram} (hJ : IsConnectedSkew J) {t : ℤ × ℤ}
    (ht : J = translate t (rotate J)) : (cellProfile J).2.rotate = (cellProfile J).2 := by
  have h1 : cellProfile J = cellProfile (rotate J) := by
    conv_lhs => rw [ht]
    exact cellProfile_translate (isConnectedSkew_rotate hJ) t
  have h3 := (cellProfile_rotate hJ).symm.trans h1.symm
  exact eq_of_heq (Sigma.mk.inj h3).2

theorem chartC_of_chartI {J : Diagram} (hJ : IsConnectedSkew J) {t : ℤ × ℤ}
    (ht : J = translate t (rotate J)) :
    ∀ i ∈ chartI J, span J - i ∈ chartC J := by
  intro i hi
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
  have hs := profile_selfrot hJ ht
  have hspan : (span J : ℤ) = (cellProfile J).2.xi 0 := EndpointRec.span_eq hJ
  have hx : (cellProfile J).2.xi a.succ = (cellProfile J).2.xi 0 -
      (cellProfile J).2.zeta (Fin.castSucc a.rev) := by
    have := (cellProfile J).2.xi_rotate a.succ
    rw [hs] at this
    rw [this, Fin.rev_succ]
  refine Finset.mem_image.mpr ⟨a.rev, Finset.mem_univ _, ?_⟩
  have hpos := (EndpointRec.adm (cellProfile J).2).lt a.succ
  have hz2 : (0 : ℤ) ≤ (cellProfile J).2.zeta a.succ := by
    have := (cellProfile J).2.zeta_strictAnti.antitone (Fin.le_last a.succ)
    rw [(cellProfile J).2.zeta_last] at this; exact this
  have hz : (0 : ℤ) ≤ (cellProfile J).2.zeta (Fin.castSucc a.rev) := by
    have := (cellProfile J).2.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc a.rev))
    rw [(cellProfile J).2.zeta_last] at this; exact this
  omega

theorem chartI_of_chartC {J : Diagram} (hJ : IsConnectedSkew J) {t : ℤ × ℤ}
    (ht : J = translate t (rotate J)) :
    ∀ c ∈ chartC J, span J - c ∈ chartI J := by
  intro c hc
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc
  have hs := profile_selfrot hJ ht
  have hspan : (span J : ℤ) = (cellProfile J).2.xi 0 := EndpointRec.span_eq hJ
  have hz : (cellProfile J).2.zeta b.castSucc = (cellProfile J).2.xi 0 -
      (cellProfile J).2.xi b.rev.succ := by
    have := (cellProfile J).2.zeta_rotate b.castSucc
    rw [hs] at this
    rw [this, Fin.rev_castSucc]
  refine Finset.mem_image.mpr ⟨b.rev, Finset.mem_univ _, ?_⟩
  have hlt : (cellProfile J).2.xi b.rev.succ < (cellProfile J).2.xi 0 :=
    (cellProfile J).2.xi_strictAnti (Fin.succ_pos _)
  have hpos : 0 < (cellProfile J).2.zeta b.castSucc := by
    have := (cellProfile J).2.zeta_strictAnti (Fin.castSucc_lt_last b)
    rw [(cellProfile J).2.zeta_last] at this; exact this
  omega

theorem hΛ_eq_Hl : hΛ = Hl (fun n : ℕ => hΛ (n : ℤ)) := by
  funext m
  unfold Hl
  by_cases hm : m < 0
  · rw [if_pos hm, hΛ_of_neg hm]
  · rw [if_neg hm]
    congr 1
    omega

section cuts

variable {μ : MarkedInner} (hW : μ.W = ∅) (hl : μ.IsLegal) (hc : μ.case = .a)

include hW hl hc in
theorem empty_period_eq : (μ.period : ℤ) = (span μ.E : ℤ) := by
  have h1 := period_span hl
  have h2 := MarkedInner.width_eq_zero_of_eq_empty hW
  omega

include hW hl hc in
theorem cutBm_iff (b : ℤ) : b ∈ cutBm μ ↔ ∃ i ∈ chartI μ.E, b = (i : ℤ) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hv := MarkedInner.width_eq_zero_of_eq_empty hW
  have hper := empty_period_eq hW hl hc
  have hspan : (span μ.E : ℤ) = (cellProfile μ.E).2.xi 0 := EndpointRec.span_eq hJ
  have hadm := EndpointRec.adm (cellProfile μ.E).2
  have hzpos : ∀ a, (0 : ℤ) ≤ (cellProfile μ.E).2.zeta a := fun a => by
    have := (cellProfile μ.E).2.zeta_strictAnti.antitone (Fin.le_last a)
    rw [(cellProfile μ.E).2.zeta_last] at this; exact this
  unfold cutBm betaX
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, -, rfl⟩, h1, h2⟩
    rw [hv] at h1
    obtain ⟨a', rfl⟩ : ∃ a' : Fin (cellProfile μ.E).1, a = a'.succ := by
      obtain ⟨y, hy⟩ := Fin.exists_succ_eq.mpr (show a ≠ 0 from fun h0 => by rw [h0] at h2; omega)
      exact ⟨y, hy.symm⟩
    exact ⟨_, Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩, by
      have : (0 : ℤ) ≤ (cellProfile μ.E).2.xi a'.succ := by push_cast at h1; omega
      omega⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    have h1 := hadm.lt a.succ
    have h2 := hzpos a.succ
    have h3 : (cellProfile μ.E).2.xi a.succ < (cellProfile μ.E).2.xi 0 :=
      (cellProfile μ.E).2.xi_strictAnti (Fin.succ_pos _)
    have h4 : (((cellProfile μ.E).2.xi a.succ).toNat : ℤ) = (cellProfile μ.E).2.xi a.succ := by omega
    refine ⟨⟨a.succ, Finset.mem_univ _, h4.symm⟩, ?_, ?_⟩
    · rw [hv, h4]; push_cast; omega
    · rw [h4]; omega

include hW hl hc in
theorem cutCm_iff (b : ℤ) : b ∈ cutCm μ ↔ ∃ c ∈ chartC μ.E, b = (c : ℤ) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hv := MarkedInner.width_eq_zero_of_eq_empty hW
  have hper := empty_period_eq hW hl hc
  have hspan : (span μ.E : ℤ) = (cellProfile μ.E).2.xi 0 := EndpointRec.span_eq hJ
  have hadm := EndpointRec.adm (cellProfile μ.E).2
  have hz0 : ∀ a, (0 : ℤ) ≤ (cellProfile μ.E).2.zeta a := fun a => by
    have := (cellProfile μ.E).2.zeta_strictAnti.antitone (Fin.le_last a)
    rw [(cellProfile μ.E).2.zeta_last] at this; exact this
  have hlt : ∀ a, (cellProfile μ.E).2.zeta a < (cellProfile μ.E).2.xi 0 := fun a => by
    have := hadm.lt a
    have := (cellProfile μ.E).2.xi_strictAnti.antitone (Fin.zero_le a)
    omega
  unfold cutCm betaY
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, -, rfl⟩, h1, h2⟩
    rw [hv] at h1
    obtain ⟨a', rfl⟩ : ∃ a' : Fin (cellProfile μ.E).1, a = a'.castSucc := by
      obtain ⟨y, hy⟩ := Fin.exists_castSucc_eq.mpr (show a ≠ Fin.last _ from fun h0 => by
        rw [h0, (cellProfile μ.E).2.zeta_last] at h1; simp at h1)
      exact ⟨y, hy.symm⟩
    exact ⟨_, Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩, by
      have := hz0 a'.castSucc; omega⟩
  · rintro ⟨c, hc', rfl⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc'
    have h1 := hz0 a.castSucc
    have h2 := (cellProfile μ.E).2.zeta_strictAnti (Fin.castSucc_lt_last a)
    rw [(cellProfile μ.E).2.zeta_last] at h2
    have h4 : (((cellProfile μ.E).2.zeta a.castSucc).toNat : ℤ) =
        (cellProfile μ.E).2.zeta a.castSucc := by omega
    refine ⟨⟨a.castSucc, Finset.mem_univ _, h4.symm⟩, ?_, ?_⟩
    · rw [hv, h4]; push_cast; omega
    · rw [h4]; have := hlt a.castSucc; omega

include hW hl hc in
theorem cutBp_empty : cutBp μ = ∅ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hv := MarkedInner.width_eq_zero_of_eq_empty hW
  have hadm := EndpointRec.adm (cellProfile μ.E).2
  have hzpos : ∀ a, (0 : ℤ) ≤ (cellProfile μ.E).2.zeta a := fun a => by
    have := (cellProfile μ.E).2.zeta_strictAnti.antitone (Fin.le_last a)
    rw [(cellProfile μ.E).2.zeta_last] at this; exact this
  unfold cutBp betaX
  rw [Finset.filter_eq_empty_iff]
  intro b hb
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
  have := hadm.lt a
  have := hzpos a
  rw [hv]; push_cast; omega

include hW hl hc in
theorem cutCp_empty : cutCp μ 0 = ∅ := by
  have hz0 : ∀ a, (0 : ℤ) ≤ (cellProfile μ.E).2.zeta a := fun a => by
    have := (cellProfile μ.E).2.zeta_strictAnti.antitone (Fin.le_last a)
    rw [(cellProfile μ.E).2.zeta_last] at this; exact this
  have hv := MarkedInner.width_eq_zero_of_eq_empty hW
  unfold cutCp betaY
  rw [Finset.filter_eq_empty_iff]
  intro b hb
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
  have := hz0 a
  rw [hv]; push_cast; omega

include hW hl hc in
theorem eIM_iff (V : Diagram) (e : ℤ) :
    e ∈ eIM μ V ↔ ∃ j < span V, ∃ i ∈ chartI μ.E, e = (i : ℤ) + j * μ.period := by
  unfold eIM
  rw [mem_chainUnion_native, cutBp_empty hW hl hc]
  simp only [Finset.notMem_empty, false_and, exists_false, and_false, false_or]
  constructor
  · rintro ⟨q, hq, b, hb, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (cutBm_iff hW hl hc b).mp hb
    exact ⟨q, hq, i, hi, by ring⟩
  · rintro ⟨j, hj, i, hi, rfl⟩
    exact ⟨j, hj, i, (cutBm_iff hW hl hc _).mpr ⟨i, hi, rfl⟩, by ring⟩

include hW hl hc in
theorem eCM_iff (V : Diagram) (e : ℤ) :
    e ∈ eCM μ 0 V ↔ ∃ j < span V, ∃ c ∈ chartC μ.E, e = (c : ℤ) + j * μ.period := by
  unfold eCM
  rw [mem_chainUnion_native, cutCp_empty hW hl hc]
  simp only [Finset.notMem_empty, false_and, exists_false, and_false, false_or]
  constructor
  · rintro ⟨q, hq, b, hb, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (cutCm_iff hW hl hc b).mp hb
    exact ⟨q, hq, i, hi, by ring⟩
  · rintro ⟨j, hj, i, hi, rfl⟩
    exact ⟨j, hj, i, (cutCm_iff hW hl hc _).mpr ⟨i, hi, rfl⟩, by ring⟩

end cuts

/-- The native row equations at the rows of `I`, from the chart recurrence. -/
theorem chartR_I_zero {F : Type} [Field F] [Algebra ℚ F] {r L M : ℕ} (hr : 0 < r)
    {I C D : Finset ℕ} (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hdisj : ∀ i ∈ I, i ∉ D)
    {h φ : ℕ → F} {g q : ℕ → ℕ → F} (hrec : ChartRecurrence r L C D h φ g q) (hM : M ≤ L + 1) :
    ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0 := by
  intro j hj i hi
  obtain ⟨hi0, hir⟩ := hI i hi
  have hb : i + j * r ≤ r * (L + 1) - 1 := by
    have : (j + 1) * r ≤ (L + 1) * r := Nat.mul_le_mul_right r (by omega)
    have : (L + 1) * r = r * (L + 1) := Nat.mul_comm _ _
    have : (j + 1) * r = j * r + r := by ring
    omega
  have := hrec (i + j * r) (by omega) hb
  have hmod : (i + j * r) % r = i := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hir]
  have hq : chartQ r D φ q (i + j * r) = 0 := by
    unfold chartQ
    rw [if_neg (by
      intro hd
      have : (i + j * r) % r = 0 := Nat.mod_eq_zero_of_dvd hd
      omega)]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [if_neg]
    intro h'
    rw [hmod] at h'
    exact hdisj i hi (h' ▸ hd)
  rw [hq] at this
  unfold chartR
  linear_combination this

theorem chartI_bounds {J : Diagram} (hJ : IsConnectedSkew J) :
    ∀ i ∈ chartI J, 0 < i ∧ i < span J := by
  intro i hi
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
  have hspan : (span J : ℤ) = (cellProfile J).2.xi 0 := EndpointRec.span_eq hJ
  have h1 := (EndpointRec.adm (cellProfile J).2).lt a.succ
  have h2 : (0 : ℤ) ≤ (cellProfile J).2.zeta a.succ := by
    have := (cellProfile J).2.zeta_strictAnti.antitone (Fin.le_last a.succ)
    rw [(cellProfile J).2.zeta_last] at this; exact this
  have h3 : (cellProfile J).2.xi a.succ < (cellProfile J).2.xi 0 :=
    (cellProfile J).2.xi_strictAnti (Fin.succ_pos _)
  constructor <;> show _ < _ <;> omega

theorem chartC_bounds {J : Diagram} (hJ : IsConnectedSkew J) :
    ∀ c ∈ chartC J, 0 < c ∧ c < span J := by
  intro c hc
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc
  have hspan : (span J : ℤ) = (cellProfile J).2.xi 0 := EndpointRec.span_eq hJ
  have h1 := (EndpointRec.adm (cellProfile J).2).lt b.castSucc
  have h2 := (cellProfile J).2.zeta_strictAnti (Fin.castSucc_lt_last b)
  rw [(cellProfile J).2.zeta_last] at h2
  have h3 : (cellProfile J).2.xi b.castSucc ≤ (cellProfile J).2.xi 0 :=
    (cellProfile J).2.xi_strictAnti.antitone (Fin.zero_le _)
  constructor <;> show _ < _ <;> omega

end SkewRibbonRecognition
