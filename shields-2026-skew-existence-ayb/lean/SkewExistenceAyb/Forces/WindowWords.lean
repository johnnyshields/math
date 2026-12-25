/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.PrefixSeparation
import SkewExistenceAyb.Forces.Wiring
import SkewExistenceAyb.Boundary.Items

/-!
# The window facts from the words

First-item separation holds for the unit of any word with a cut before `z`, so the `zeroth` fact
of `lem:whole-force` needs no hypothesis; the other fields beyond `top` follow from the lengths
of the touched wholes, which `Forces.Chain` bounds for the gap masks of words.

* `prefix_of_word`: the prefix mask of a word with a cut before `z`.
* `zeroth_of_word`: the `zeroth` fact.
* `windowFacts_of_word`: every window fact from `top` and the stop bounds.
* `forceSetting_of_word`: `ForceSetting`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

/-- **The prefix of a word** before a cut: a positive mask of excess one carrying the unit. -/
theorem prefix_of_word {A : Diagram} (hA : IsConnectedSkew A) {z : ℕ} (z0 : 0 < z)
    (cut : IsCut A (z - 1)) :
    ∃ SU PU : Finset (Fin z), SU.card = PU.card + 1 ∧
      (∀ x : Fin z, x ∉ SU → coeff x.val (uS hA) = 0) ∧
      (∀ p ∈ PU, coeff p.val (hS * uS hA) = 0) ∧
      ∀ k < z, (PU.filter fun x => x.val ≤ k).card < (SU.filter fun x => x.val ≤ k).card := by
  have zN : z - 1 < span A := cut.1
  set SU : Finset (Fin z) := univ.filter fun x => x.val ∈ boundaryY A with hSU
  set PU : Finset (Fin z) := univ.filter fun x => x.val ∈ boundaryX A with hPU
  have count : ∀ (T : Finset ℕ) (k : ℕ), k < z →
      ((univ.filter fun x : Fin z => x.val ∈ T).filter fun x => x.val ≤ k).card
        = (T.filter (· ≤ k)).card := by
    intro T k kz
    refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun a _ b _ q => Fin.ext q)
      fun y hy => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨(mem_filter.1 h1).2, h2⟩
    · obtain ⟨yT, yk⟩ := mem_filter.1 hy
      exact ⟨⟨y, by omega⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, yT⟩, yk⟩, rfl⟩
  have full : ∀ T : Finset (Fin z), (T.filter fun x => x.val ≤ z - 1) = T := fun T =>
    filter_true_of_mem fun x _ => by have := x.isLt; omega
  refine ⟨SU, PU, ?_, fun x hx => ?_, fun p hp => ?_, fun k hk => ?_⟩
  · have e := heightB_eq_card hA zN.le
    rw [cut.2] at e
    have a := count (boundaryY A) (z - 1) (by omega)
    have b := count (boundaryX A) (z - 1) (by omega)
    rw [← hSU, full] at a
    rw [← hPU, full] at b
    omega
  · rw [uS, PowerSeries.coeff_mk]
    exact (isInput_uA hA).support _ fun c => hx (mem_filter.2 ⟨mem_univ _, c⟩)
  · rw [coeff_hS_mul_uS]
    refine vA_test hA (mem_filter.1 hp).2 ?_
    have := p.isLt
    omega
  · have kN : k < span A := by omega
    have e := heightB_eq_card hA kN.le
    have h := (closedWord_wordX_wordY hA).height_pos k kN
    change 0 < heightB A k at h
    rw [hPU, hSU, count _ k hk, count _ k hk]
    omega

variable {M : ℕ} (F : ForceData M)

/-- **The `zeroth` fact** of `lem:whole-force`, for the unit of a word with a cut before `z`. -/
theorem zeroth_of_word {A : Diagram} (hA : IsConnectedSkew A) (unit : F.unit = uS hA)
    (z0 : 0 < F.z) (cut : IsCut A (F.z - 1)) (ψ : psiZero F = 0) :
    (F.gap F.level).inverse 0 = F.slab.inverse 0 := by
  obtain ⟨SU, PU, total, supp, test, pos⟩ := prefix_of_word hA z0 cut
  have u0 : coeff 0 (uS hA) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  refine row_zero_of_psi z0 total (uS hA) u0 supp test pos (F.gap F.level) F.slab ?_
  unfold psiZero at ψ
  rwa [unit] at ψ

/-- **The window facts from `top` and the stop bounds.** -/
theorem windowFacts_of_word {c : ℕ → HField} {m : ℕ} (L : LineFacts F c m) (ha : F.a = F.z)
    {A : Diagram} (hA : IsConnectedSkew A) (unit : F.unit = uS hA)
    (cutA : IsCut A (F.z - 1)) (w : Fin (M + 1)) (δ : ℕ) (δ0 : 0 < δ) (δw : δ ≤ w.val)
    (wz : w.val < F.z) (cut : ∀ y : ℕ+, F.z + δ ≤ (y : ℕ) → dh y (F.α w.val) = 0)
    (top : ∑ h ∈ Icc F.level F.data.k, c h / c F.data.k * ∑ l : Fin (M + 1),
      ((F.gap h).stopPostRow F.unit w (F.α w.val) l
        - F.slab.stopPostRow F.unit w (F.α w.val) l) * postForce F.unit (F.date h) l.val = 0)
    (upper : ∀ h, F.level < h → h ≤ F.data.k → ((F.gap h).stopFrom w).val < m)
    (gap : ((F.gap F.level).stopFrom w).val < F.z + δ)
    (slab : (F.slab.stopFrom w).val < F.z + δ) : WindowFacts F c m w δ :=
  windowFacts_of_stops F L ha w δ δw wz δ0 cut top upper gap slab
    fun ψ => zeroth_of_word F hA unit (by omega) cutA ψ

/-- **`ForceSetting`** from the line facts, the top functional and the stop bounds. -/
theorem forceSetting_of_word {c : ℕ → HField} {m : ℕ} (L : LineFacts F c m) (ha : F.a = F.z)
    {A : Diagram} (hA : IsConnectedSkew A) (unit : F.unit = uS hA)
    (cutA : IsCut A (F.z - 1))
    (window : ∀ (δ : ℕ) (w : Fin (M + 1)), 0 < δ → δ ≤ w.val → w.val < F.z →
      (∀ i, 0 < i → i < δ → F.α i = 0) →
      (∑ h ∈ Icc F.level F.data.k, c h / c F.data.k * ∑ l : Fin (M + 1),
        ((F.gap h).stopPostRow F.unit w (F.α w.val) l
          - F.slab.stopPostRow F.unit w (F.α w.val) l) * postForce F.unit (F.date h) l.val = 0) ∧
      (∀ h, F.level < h → h ≤ F.data.k → ((F.gap h).stopFrom w).val < m) ∧
      ((F.gap F.level).stopFrom w).val < F.z + δ ∧ (F.slab.stopFrom w).val < F.z + δ) :
    ForceSetting F :=
  forceSetting_of_endings F L fun δ w δ0 δw wz zeros cut _ => by
    obtain ⟨top, upper, gap, slab⟩ := window δ w δ0 δw wz zeros
    exact windowFacts_of_word F L ha hA unit cutA w δ δ0 δw wz cut top upper gap slab

end SkewExistenceAyb.Forces
