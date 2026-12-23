-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRotBridgeSets.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRotBridgeSets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRotBridgeSets.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRotDet
import SkewRibbonRecognition.Completion.PosRotSchur
import SkewRibbonRecognition.Completion.PosAssembleTrans
import SkewRibbonRecognition.Completion.SourceReductionBridgeELabels

/-!
# The native lists of the source as lattice windows

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the native row list `I_M` and native column list `C_M` of the source
(`2 M + 1` alternating native blocks) are the windows
`{e : 0 ≤ e ≤ r M + v, e mod r ∈ B₀}` and `{e : 0 ≤ e ≤ r M + v, e mod r ∈ C₀}` of the chart cuts
(`mem_eIM_pos`, `mem_eCM_pos`), the form in which `pos_restore_ports` and `pos_schur_entry` are stated.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

/-- **Windows from blocks.**  For two lists `Bp` in `[0, v]` and `Bm` in `(v, r)`, the first
`2 M + 1` native blocks form the window `{0 ≤ e ≤ r M + v, e mod r ∈ Bp ∪ Bm}`. -/
theorem mem_native_window {r v M : ℕ} (hr : 0 < r) (hv : v < r) {Bp Bm : Finset ℤ}
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Bm, (v : ℤ) < x ∧ x ≤ r - 1) (e : ℤ) :
    e ∈ chainUnion (nativeBlock (r : ℤ) Bp Bm) (2 * M + 1) ↔
      0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ (Bp ∪ Bm).image Int.toNat := by
  rw [mem_chainUnion_native]
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hvr : (v : ℤ) < r := by exact_mod_cast hv
  have hinj : ∀ x ∈ Bp ∪ Bm, ∀ y : ℤ, 0 ≤ x → 0 ≤ y → x.toNat = y.toNat → x = y := by
    intros x _ y hx hy h; omega
  constructor
  · rintro (⟨q, hq, b, hb, rfl⟩ | ⟨q, hq, b, hb, rfl⟩)
    · obtain ⟨h0, h1⟩ := hp b hb
      have hqM : (q : ℤ) ≤ M := by exact_mod_cast hq
      refine ⟨by positivity, ?_, ?_⟩
      · push_cast; nlinarith
      · have : ((q : ℤ) * r + b) % r = b := emod_block r q b h0 (by omega)
        rw [this]
        exact Finset.mem_image.2 ⟨b, Finset.mem_union_left _ hb, rfl⟩
    · obtain ⟨h0, h1⟩ := hm b hb
      have hqM : (q : ℤ) + 1 ≤ M := by exact_mod_cast hq
      refine ⟨by have : (0 : ℤ) ≤ (q : ℤ) * r := by positivity
                 omega, ?_, ?_⟩
      · push_cast; nlinarith
      · have : ((q : ℤ) * r + b) % r = b := emod_block r q b (by omega) (by omega)
        rw [this]
        exact Finset.mem_image.2 ⟨b, Finset.mem_union_right _ hb, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h2
    have hmod0 : 0 ≤ e % r := Int.emod_nonneg _ hr'.ne'
    have hmodr : e % r < r := Int.emod_lt_of_pos _ hr'
    have hbv : b = e % r := by
      have : ((e % r).toNat : ℤ) = e % r := Int.toNat_of_nonneg hmod0
      have hb0 : 0 ≤ b := by
        rcases Finset.mem_union.1 hb with h | h
        · exact (hp b h).1
        · have := (hm b h).1; omega
      omega
    have hq0 : 0 ≤ e / r := Int.ediv_nonneg h0 hr'.le
    have hdecomp : e = (e / r) * r + e % r := by
      have := Int.emod_add_mul_ediv e r; linarith
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hq0
    rw [hq] at hdecomp
    have h1' : e ≤ (r : ℤ) * M + v := by exact_mod_cast h1
    rcases Finset.mem_union.1 hb with hbp | hbm
    · left
      refine ⟨q, ?_, b, hbp, by rw [hdecomp, hbv]⟩
      by_contra hn
      have : (M : ℤ) + 1 ≤ q := by omega
      nlinarith
    · right
      refine ⟨q, ?_, b, hbm, by rw [hdecomp, hbv]⟩
      by_contra hn
      have : (M : ℤ) ≤ q := by omega
      have hbv' := (hm b hbm).1
      nlinarith

section Sets

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

theorem mem_eIM_pos (V : Diagram) (e : ℤ) :
    e ∈ eIM μ V ↔ 0 ≤ e ∧ e ≤ ((μ.period.toNat * span V + μ.width : ℕ) : ℤ) ∧
      (e % μ.period.toNat).toNat ∈ posB0 μ := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hd := ordinaryNativeData hl hc hph hW
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  unfold eIM
  rw [← hrn]
  exact mem_native_window (v := μ.width) (by omega) (by have := hd.hv; omega) hd.hp (fun x hx => by have := hd.hm x hx; rw [hrn]; exact this) e

theorem mem_eCM_pos (V : Diagram) (e : ℤ) :
    e ∈ eCM μ t V ↔ 0 ≤ e ∧ e ≤ ((μ.period.toNat * span V + μ.width : ℕ) : ℤ) ∧
      (e % μ.period.toNat).toNat ∈ posC0 μ t := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hd := ordinaryNativeData hl hc hph hW
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  unfold eCM
  rw [← hrn]
  exact mem_native_window (v := μ.width) (by omega) (by have := hd.hv; omega) hd.hp' (fun x hx => by have := hd.hm' x hx; rw [hrn]; exact this) e

end Sets

end SkewRibbonRecognition
