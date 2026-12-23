/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Decoder.Words
import SkewGluing.FoldSupplied.Areas
import SkewGluing.Local.Injective
import SkewAreaInduction.JointInduction

/-!
# The packed pure-cell orbit after fiber return

The literal packed coarse words in `rs:packed-orbit` are exchanged by reflection. The fiber
argument then consumes literal rigidity of the coarse outer, not literal rigidity of the
inner. The all-ranks singleton implication `a24cap:self-rotation-singleton` is a separate
input to the fiber argument; a chartless strict lower outer also permits the use of terminal
rigidity.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The literal closed words of a packed pure-cell coarse outer (`rs:packed-orbit`). At an
internal coordinate the row word occupies even seats and the column word odd seats. The two
extreme flags are already built into `Xw` and `Yw`. -/
def PackedPureCellWords (D : Diagram) (r : ℕ) : Prop :=
  1 ≤ r ∧ span D = 2 * r + 1 ∧
    ∀ k : ℤ, 1 ≤ k → k < (span D : ℤ) →
      Xw D k = 1 - k % 2 ∧ Yw D k = k % 2

/-- A chain of the actual packed closed cell intervals gives the literal coarse words
(`rs:packed-orbit`). Each span-one component occupies a least column and its following row.
The left margin, steps and right margin are measured on the complete word. -/
theorem packed_pure_cell_words_of_intervals {D : Diagram} {r : ℕ} (a : ℕ → ℤ)
    (left : a 0 = 1) (step : ∀ i < r, a (i + 1) = a i + 2)
    (right : a r + 2 = (span D : ℤ))
    (hX : ∀ i ≤ r, Xw D (a i) = 0 ∧ Xw D (a i + 1) = 1)
    (hY : ∀ i ≤ r, Yw D (a i) = 1 ∧ Yw D (a i + 1) = 0) :
    PackedPureCellWords D (r + 1) := by
  have hstart : ∀ i ≤ r, a i = 2 * (i : ℤ) + 1 := by
    intro i
    induction i with
    | zero => intro _; simpa using left
    | succ i ih =>
      intro hi
      have e := step i (Nat.lt_of_succ_le hi)
      have e' := ih (Nat.le_of_succ_le hi)
      omega
  have hM := hstart r le_rfl
  refine ⟨by omega, by omega, ?_⟩
  intro k hk0 hkM
  have hi0 : 0 ≤ (k - 1) / 2 := by omega
  let i := ((k - 1) / 2).toNat
  have hival : (i : ℤ) = (k - 1) / 2 := Int.toNat_of_nonneg hi0
  have hi : i ≤ r := by omega
  have hei := hstart i hi
  obtain ⟨hx0, hx1⟩ := hX i hi
  obtain ⟨hy0, hy1⟩ := hY i hi
  by_cases hk : k = a i
  · rw [hk, hx0, hy0]
    constructor <;> omega
  · have he : k = a i + 1 := by omega
    rw [he, hx1, hy1]
    constructor <;> omega

/-- Reflection exchanges the literal row and column words of the packed coarse outer,
so its half-turn is a translate (`rs:packed-orbit`). -/
theorem rotate_eq_translate_of_packed_words {D : Diagram} {r : ℕ}
    (hD : IsConnectedSkew D) (hpack : PackedPureCellWords D r) :
    ∃ t : ℤ × ℤ, rotate D = translate t D := by
  obtain ⟨_, hM, hwords⟩ := hpack
  have hMod : (span D : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hM
  refine eq_translate_of_bits hD (SkewGluing.isConnectedSkew_rotate hD) span_rotate.symm ?_ ?_
  · intro k hk0 hkM
    change wordA D (k : ℤ) = wordA (rotate D) (k : ℤ)
    have hk0' : (1 : ℤ) ≤ k := by exact_mod_cast hk0
    have hkM' : (k : ℤ) < span D := by exact_mod_cast hkM
    have hrev0 : 1 ≤ (span D : ℤ) - k := by omega
    have hrevM : (span D : ℤ) - k < span D := by omega
    rw [wordA_rotate hD, ← Yw_of_mem hk0' hkM', ← Xw_of_mem hrev0 hrevM,
      (hwords _ hk0' hkM').2, (hwords _ hrev0 hrevM).1]
    omega
  · intro k hk0 hkM
    change wordB D (k : ℤ) = wordB (rotate D) (k : ℤ)
    have hk0' : (1 : ℤ) ≤ k := by exact_mod_cast hk0
    have hkM' : (k : ℤ) < span D := by exact_mod_cast hkM
    have hrev0 : 1 ≤ (span D : ℤ) - k := by omega
    have hrevM : (span D : ℤ) - k < span D := by omega
    rw [wordB_rotate hD, ← Xw_of_mem hk0' hkM', ← Yw_of_mem hrev0 hrevM,
      (hwords _ hk0' hkM').1, (hwords _ hrev0 hrevM).2]
    omega

/-- If a self-turned outer is literally rigid in its connected Schur class, its actual
marked fiber is exactly the two whole orientations of the source composite, up to
translation (`rs:packed-orbit`). -/
theorem mem_fiber_iff_rotation_mates_of_outer_rigid {D H : Diagram} {ω : MarkedInner}
    (hD : IsConnectedSkew D) (hproper : 2 ≤ D.card)
    (hturn : ∃ t : ℤ × ℤ, rotate D = translate t D)
    (hrigid : ∀ A : Diagram, IsConnectedSkew A → cellSchur A = cellSchur D →
      ∃ u : ℤ × ℤ, A = translate u D) :
    H ∈ fiberClass cellSchur ω (cellSchur D) ↔ RotationMates (ω.compose D) H := by
  obtain ⟨t, ht⟩ := hturn
  have hflip : ω.rotate.compose D =
      translate (-ω.rotate.outerShift t) (rotate (ω.compose D)) := by
    rw [← MarkedInner.rotate_compose hD.2.1 ω, ht,
      MarkedInner.compose_translate_outer t hD.2.1 ω.rotate, SkewGluing.translate_translate]
    simp [SkewGluing.translate_zero]
  constructor
  · rintro ⟨G, ⟨A, hA, _, hs, hG⟩, u, hu⟩
    obtain ⟨v, hv⟩ := hrigid A hA hs
    rcases hG with h | h
    · left
      exact ⟨u + ω.outerShift v, by
        rw [hu, h, hv, MarkedInner.compose_translate_outer v hD.2.1 ω,
          SkewGluing.translate_translate]⟩
    · right
      exact ⟨u + ω.rotate.outerShift v - ω.rotate.outerShift t, by
        rw [hu, h, hv, MarkedInner.compose_translate_outer v hD.2.1 ω.rotate, hflip,
          SkewGluing.translate_translate, SkewGluing.translate_translate, sub_eq_add_neg]⟩
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact ⟨_, ⟨D, hD, hproper, rfl, Or.inl rfl⟩, u, hu⟩
    · refine ⟨_, ⟨D, hD, hproper, rfl, Or.inr rfl⟩, u + ω.rotate.outerShift t, ?_⟩
      calc
        H = translate u (rotate (ω.compose D)) := hu
        _ = translate (u + ω.rotate.outerShift t) (ω.rotate.compose D) := by
          rw [hflip, SkewGluing.translate_translate]
          congr 1
          abel

/-- The `rs:packed-orbit` consumer on the specified source and mate, conditional on the
singleton implication `a24cap:self-rotation-singleton` for the source outer. -/
theorem rotation_mates_of_packed_fiber {F H : Diagram} {χ : Chart} {r : ℕ}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hpack : PackedPureCellWords χ.D r)
    (hsingleton : (∃ t : ℤ × ℤ, rotate χ.D = translate t χ.D) →
      ∀ A : Diagram, IsConnectedSkew A → cellSchur A = cellSchur χ.D →
        ∃ t : ℤ × ℤ, A = translate t χ.D)
    (hH : H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) : RotationMates F H := by
  have hturn := rotate_eq_translate_of_packed_words hχ.1 hpack
  have hm := (mem_fiber_iff_rotation_mates_of_outer_rigid hχ.1 hχ.2.1 hturn
    (hsingleton hturn)).mp hH
  obtain ⟨t, ht⟩ := hF
  change F = translate t (χ.ω.compose χ.D) at ht
  rcases hm with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Or.inl ⟨u - t, by
      rw [hu, ht, SkewGluing.translate_translate, sub_add_cancel]⟩
  · exact Or.inr ⟨u + t, by
      rw [hu, ht, MarkedInner.rotate_translate_diagram, SkewGluing.translate_translate]
      congr 1
      abel⟩

/-- A separate downstream case of `rs:packed-orbit`: if the actual packed outer is chartless,
strict lower terminal rigidity supplies its singleton class without the all-ranks singleton
theorem. The occupied-area bound is derived from the actual source chart. -/
theorem rotation_mates_of_packed_fiber_of_chartless_outer {n : ℕ}
    (hJ : SkewAreaInduction.JointPackage n) {F H : Diagram} {χ : Chart} {r : ℕ}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hn : F.card = n + 1)
    (hpack : PackedPureCellWords χ.D r) (hchartless : ¬ HasProperChart χ.D)
    (hH : H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) : RotationMates F H := by
  have hsmall := hχ.outer_card_lt_of_chartOf hF
  have hle : χ.D.card ≤ n := by omega
  refine rotation_mates_of_packed_fiber hχ hF hpack (fun hturn A hA hs => ?_) hH
  rcases hJ.1 χ.D A hχ.1 hA hs.symm hle hchartless with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact ⟨u, hu⟩
  · obtain ⟨t, ht⟩ := hturn
    exact ⟨u + t, by rw [hu, ht, SkewGluing.translate_translate]⟩

end SkewRestorationBash
