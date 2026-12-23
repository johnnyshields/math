-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyReader.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyReader.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyReader.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyGlue

/-!
# The two readers of the empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": if neither
reader exists, "`k ∈ I` and `i + k mod r ∈ I ∪ {0}` for every `i ∈ I`" and the reflected column
condition hold, which is `EmptyCyclesData` with `wordB J (r - w) = 1`
(`reader_of_not_noReader`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

theorem mem_chartI_iff {J : Diagram} (hJ : IsConnectedSkew J) (k : ℕ) :
    k ∈ chartI J ↔ 0 < k ∧ k < span J ∧ (k : ℤ) ∈ betaX J := by
  constructor
  · intro hk
    obtain ⟨hk0, hk1⟩ := chartI_bounds hJ k hk
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hk
    have hpos := hk0
    refine ⟨hk0, hk1, ?_⟩
    have h : (((cellProfile J).2.xi a.succ).toNat : ℤ) = (cellProfile J).2.xi a.succ := by omega
    rw [h]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · rintro ⟨hk0, hk1, hk⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hk
    have hspan : (span J : ℤ) = (cellProfile J).2.xi 0 := EndpointRec.span_eq hJ
    obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr (show a ≠ 0 from fun h0 => by
      rw [h0] at ha; omega)
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by rw [hb, ha]; simp⟩

theorem mem_chartC_iff {J : Diagram} (hJ : IsConnectedSkew J) (k : ℕ) :
    k ∈ chartC J ↔ 0 < k ∧ k < span J ∧ (k : ℤ) ∈ betaY J := by
  constructor
  · intro hk
    obtain ⟨hk0, hk1⟩ := chartC_bounds hJ k hk
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hk
    refine ⟨hk0, hk1, ?_⟩
    have h : (((cellProfile J).2.zeta a.castSucc).toNat : ℤ) = (cellProfile J).2.zeta a.castSucc := by
      omega
    rw [h]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · rintro ⟨hk0, hk1, hk⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hk
    obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.mpr (show a ≠ Fin.last _ from fun h0 => by
      rw [h0, (cellProfile J).2.zeta_last] at ha; omega)
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by rw [hb, ha]; simp⟩

theorem reader_of_not_noReader {J : Diagram} (hJ : IsConnectedSkew J) {t : ℤ × ℤ}
    (ht : J = translate t (rotate J)) {w : ℕ} (hw0 : 0 < w) (hw : w < span J)
    (hnot : ¬ (EmptyCycles.EmptyCyclesData J (span J) w ∧
      wordB J (((span J - w : ℕ)) : ℤ) = 1)) :
    span J - w ∈ chartD J ∨ ∃ d ∈ chartD J, ∃ c ∈ chartC J, span J ∣ w + d + c := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnD, hnr⟩ := hcon
  have hCI := chartI_of_chartC hJ ht
  have hIC := chartC_of_chartI hJ ht
  have hwB : ∀ k : ℕ, 0 < k → k < span J → (k ∈ chartI J ↔ wordB J k = 1) := by
    intro k hk0 hk1
    rw [mem_chartI_iff hJ, mem_betaX_iff_Xw hJ, Xw_of_mem (by exact_mod_cast hk0)
      (by exact_mod_cast hk1)]
    constructor
    · rintro ⟨-, -, -, -, h⟩; exact h
    · intro h; exact ⟨hk0, hk1, by exact_mod_cast hk0, by exact_mod_cast hk1.le, h⟩
  have hwA : ∀ k : ℕ, 0 < k → k < span J → (k ∈ chartC J ↔ wordA J k = 1) := by
    intro k hk0 hk1
    rw [mem_chartC_iff hJ, mem_betaY_iff_Yw hJ, Yw_of_mem (by exact_mod_cast hk0)
      (by exact_mod_cast hk1)]
    constructor
    · rintro ⟨-, -, -, -, h⟩; exact h
    · intro h; exact ⟨hk0, hk1, by exact_mod_cast hk0.le, by exact_mod_cast hk1, h⟩
  have hDmem : ∀ k : ℕ, k ∈ chartD J ↔ 0 < k ∧ k < span J ∧ k ∉ chartI J := by
    intro k
    unfold chartD
    rw [Finset.mem_sdiff, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  apply hnot
  refine ⟨⟨hJ, rfl, hw0, hw, ?_, ?_⟩, ?_⟩
  · intro k hk0 hkr hB
    have hkI : k ∈ chartI J := (hwB k hk0 hkr).mpr hB
    by_cases he : (k + span J - w) % span J = 0
    · exact Or.inl he
    · right
      have hepos : 0 < (k + span J - w) % span J := Nat.pos_of_ne_zero he
      have helt : (k + span J - w) % span J < span J := Nat.mod_lt _ (by omega)
      refine ⟨?_, hepos⟩
      rw [← hwB _ hepos helt]
      by_contra hnI
      have hD : (k + span J - w) % span J ∈ chartD J := (hDmem _).mpr ⟨hepos, helt, hnI⟩
      have hc : span J - k ∈ chartC J := hIC k hkI
      apply hnr _ hD _ hc
      have hq := Nat.div_add_mod (k + span J - w) (span J)
      have hq2 : (k + span J - w) / span J < 2 := Nat.div_lt_of_lt_mul (by omega)
      generalize (k + span J - w) / span J = q at hq hq2
      generalize (k + span J - w) % span J = e at hq hD hc ⊢
      have h2 : q = 0 ∨ q = 1 := by omega
      rcases h2 with rfl | rfl
      · exact ⟨2, by omega⟩
      · exact ⟨1, by omega⟩
  · intro k hk0 hkr hA
    have hkC : k ∈ chartC J := (hwA k hk0 hkr).mpr hA
    by_cases he : (k + w) % span J = 0
    · exact Or.inl he
    · right
      have hepos : 0 < (k + w) % span J := Nat.pos_of_ne_zero he
      have helt : (k + w) % span J < span J := Nat.mod_lt _ (by omega)
      refine ⟨?_, hepos⟩
      rw [← hwA _ hepos helt]
      by_contra hnC
      have hnI : span J - (k + w) % span J ∉ chartI J := by
        intro hI
        apply hnC
        have := hIC _ hI
        have h3 : span J - (span J - (k + w) % span J) = (k + w) % span J := by omega
        rwa [h3] at this
      have hD : span J - (k + w) % span J ∈ chartD J :=
        (hDmem _).mpr ⟨by omega, by omega, hnI⟩
      apply hnr _ hD _ hkC
      have hq := Nat.div_add_mod (k + w) (span J)
      have hq2 : (k + w) / span J < 2 := Nat.div_lt_of_lt_mul (by omega)
      generalize (k + w) / span J = q at hq hq2
      generalize (k + w) % span J = e at hq hD hepos helt ⊢
      have h2 : q = 0 ∨ q = 1 := by omega
      rcases h2 with rfl | rfl
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
  · have hmem : span J - w ∈ chartI J := by
      by_contra hnI
      exact hnD ((hDmem _).mpr ⟨by omega, by omega, hnI⟩)
    exact (hwB _ (by omega) (by omega)).mp hmem

end SkewRibbonRecognition
