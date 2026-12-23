-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/WindowCompose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/WindowCompose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/WindowCompose.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ResidueCompose

/-!
# The end windows of an empty composite

Formalizes `shields-2026-skew-ribbon-period.tex`, "Whole coframes recover actual end windows"
(`lem:conormal-caps`), at the level of the beta lists.

For a legal empty mark `ω` of period `q` and a connected `D`, the beta lists of `ω ∘ D` strictly
between `0` and `q` are those of `ω.E` (`window_compose_self`), and a window comparison of two
inners `D₁`, `D₂` of the same marked outer passes through `ω ∘ -` (`window_compose_step`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {D D₁ D₂ : Diagram}

/-- Off the multiples of the period, membership in the upper list of an empty composite is read
on the mark. -/
theorem betaX_compose_off (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (h0 : x % ω.period.toNat ≠ 0) :
    (x : ℤ) ∈ betaX (ω.compose D) ↔ wordB ω.E ((x % ω.period.toNat : ℕ) : ℤ) = 1 := by
  have hE : IsConnectedSkew (ω.compose D) := h.1.isConnectedSkew_compose hD
  rw [betaX_iff_word hE]
  constructor
  · rintro (h3 | ⟨-, -, h3⟩)
    · omega
    · rwa [wordB_compose_empty_off h hD h1 h2 h0] at h3
  · intro h3
    exact Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2,
      by rwa [wordB_compose_empty_off h hD h1 h2 h0]⟩

/-- Off the multiples of the period, membership in the lower list of an empty composite is read
on the mark. -/
theorem betaY_compose_off (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (h0 : x % ω.period.toNat ≠ 0) :
    (x : ℤ) ∈ betaY (ω.compose D) ↔ wordA ω.E ((x % ω.period.toNat : ℕ) : ℤ) = 1 := by
  have hE : IsConnectedSkew (ω.compose D) := h.1.isConnectedSkew_compose hD
  rw [betaY_iff_word hE]
  constructor
  · rintro (h3 | ⟨-, -, h3⟩)
    · omega
    · rwa [wordA_compose_empty_off h hD h1 h2 h0] at h3
  · intro h3
    exact Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2,
      by rwa [wordA_compose_empty_off h hD h1 h2 h0]⟩

theorem span_compose_empty_int (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) :
    (span (ω.compose D) : ℤ) = span D * ω.period := by
  rw [span_compose_empty h hD]; push_cast; rw [h.1.period_toNat_cast]

/-- **The end window of an empty composite.**  If the span of `ω.E` is the period `q`, the entries
of the upper list of `ω ∘ D` strictly between `0` and `q` lie in that of `ω.E`, and the lower list
of `ω.E` lies in that of `ω ∘ D`. -/
theorem window_compose_self (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D)
    (hs : (span ω.E : ℤ) = ω.period) :
    (∀ x ∈ betaX (ω.compose D), 0 < x → x < ω.period → x ∈ betaX ω.E) ∧
      (∀ y ∈ betaY ω.E, y ∈ betaY (ω.compose D)) := by
  have hEc : IsConnectedSkew ω.E := h.1.1.1
  have hcE : IsConnectedSkew (ω.compose D) := h.1.isConnectedSkew_compose hD
  have hpc := h.1.period_toNat_cast
  have hp0 := period_toNat_pos_of_empty h
  have hsp := span_compose_empty_int h hD
  have hD1 : 1 ≤ (span D : ℤ) := span_pos hD
  have hper : (0 : ℤ) < ω.period := h.period_pos
  constructor
  · intro x hx h0 hlt
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
    have hnp : n < ω.period.toNat := by omega
    have hmod : n % ω.period.toNat = n := Nat.mod_eq_of_lt hnp
    have hn0 : n % ω.period.toNat ≠ 0 := by rw [hmod]; omega
    have hlt2 : n < span (ω.compose D) := by
      have : (n : ℤ) < span (ω.compose D) := by rw [hsp]; nlinarith
      exact_mod_cast this
    have := (betaX_compose_off h hD (by omega) hlt2 hn0).1 hx
    rw [hmod] at this
    exact (betaX_iff_word hEc _).2 (Or.inr ⟨by omega, by omega, this⟩)
  · intro y hy
    rcases (betaY_iff_word hEc y).1 hy with rfl | ⟨h1, h2, h3⟩
    · exact (betaY_iff_word hcE _).2 (Or.inl rfl)
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ y)
      have hnp : n < ω.period.toNat := by omega
      have hmod : n % ω.period.toNat = n := Nat.mod_eq_of_lt hnp
      have hn0 : n % ω.period.toNat ≠ 0 := by rw [hmod]; omega
      have hlt2 : n < span (ω.compose D) := by
        have : (n : ℤ) < span (ω.compose D) := by rw [hsp]; nlinarith
        exact_mod_cast this
      refine (betaY_compose_off h hD (by omega) hlt2 hn0).2 ?_
      rw [hmod]; exact h3

/-- **A window comparison passes through an empty outer mark.**  If the spans of `D₁`, `D₂` are at
least `q'` and `D₂` has span `q'`, the entries of `X_{D₁}` strictly between `0` and `q'` lie in
`X_{D₂}`, and `Y_{D₂} ⊆ Y_{D₁}`, then the same holds for `ω ∘ D₁`, `ω ∘ D₂` and the window
`(0, q' q)`. -/
theorem window_compose_step (h : ω.IsLegalEmpty) (hD₁ : IsConnectedSkew D₁)
    (hD₂ : IsConnectedSkew D₂) {q' : ℕ} (hs₁ : q' ≤ span D₁)
    (hs₂ : span D₂ = q')
    (hX : ∀ x ∈ betaX D₁, 0 < x → x < q' → x ∈ betaX D₂)
    (hY : ∀ y ∈ betaY D₂, y ∈ betaY D₁) :
    (∀ x ∈ betaX (ω.compose D₁), 0 < x → x < ω.period * q' → x ∈ betaX (ω.compose D₂)) ∧
      (∀ y ∈ betaY (ω.compose D₂), y ∈ betaY (ω.compose D₁)) := by
  have hpc := h.1.period_toNat_cast
  have hp0 := period_toNat_pos_of_empty h
  have hper : (0 : ℤ) < ω.period := h.period_pos
  have hsp₁ := span_compose_empty_int h hD₁
  have hsp₂ := span_compose_empty_int h hD₂
  have hs₁' : (q' : ℤ) ≤ span D₁ := by exact_mod_cast hs₁
  have hs₂' : (span D₂ : ℤ) = q' := by exact_mod_cast hs₂
  constructor
  · intro x hx h0 hlt
    by_cases hd : ω.period ∣ x
    · obtain ⟨x', hx', rfl⟩ := (residue_betaX_compose h hD₁ x).1 ⟨hx, hd⟩
      have hx'0 : 0 < x' := by by_contra hc; nlinarith
      have hx'1 : x' < q' := by by_contra hc; nlinarith
      exact ((residue_betaX_compose h hD₂ _).2 ⟨x', hX x' hx' hx'0 hx'1, rfl⟩).1
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
      have hn0 : n % ω.period.toNat ≠ 0 := by
        intro h1
        apply hd
        have : ω.period.toNat ∣ n := Nat.dvd_of_mod_eq_zero h1
        rw [← hpc]; exact_mod_cast this
      have l1 : n < span (ω.compose D₁) := by
        have : (n : ℤ) < span (ω.compose D₁) := by rw [hsp₁]; nlinarith
        exact_mod_cast this
      have l2 : n < span (ω.compose D₂) := by
        have : (n : ℤ) < span (ω.compose D₂) := by rw [hsp₂, hs₂']; nlinarith
        exact_mod_cast this
      exact (betaX_compose_off h hD₂ (by omega) l2 hn0).2
        ((betaX_compose_off h hD₁ (by omega) l1 hn0).1 hx)
  · intro y hy
    by_cases hd : ω.period ∣ y
    · obtain ⟨y', hy', rfl⟩ := (residue_betaY_compose h hD₂ y).1 ⟨hy, hd⟩
      exact ((residue_betaY_compose h hD₁ _).2 ⟨y', hY y' hy', rfl⟩).1
    · have hcE₂ : IsConnectedSkew (ω.compose D₂) := h.1.isConnectedSkew_compose hD₂
      rcases (betaY_iff_word hcE₂ y).1 hy with rfl | ⟨h1, h2, h3⟩
      · exact absurd (dvd_zero _) hd
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ y)
        have hn0 : n % ω.period.toNat ≠ 0 := by
          intro h1
          apply hd
          have : ω.period.toNat ∣ n := Nat.dvd_of_mod_eq_zero h1
          rw [← hpc]; exact_mod_cast this
        have l1 : n < span (ω.compose D₁) := by
          have : (n : ℤ) < span (ω.compose D₁) := by
            rw [hsp₁]; rw [hsp₂, hs₂'] at h2; nlinarith
          exact_mod_cast this
        have l2 : n < span (ω.compose D₂) := by exact_mod_cast h2
        have h4 := (betaY_compose_off h hD₂ (by omega) l2 hn0).1 hy
        exact (betaY_compose_off h hD₁ (by omega) l1 hn0).2 h4

end SkewRibbonPeriod
