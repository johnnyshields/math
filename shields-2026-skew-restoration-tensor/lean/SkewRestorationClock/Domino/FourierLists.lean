/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/FourierLists.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LeadingTest
import SkewRestorationClock.Domino.SignedStep1

/-!
# Fourier transform of periodic lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): the "Fourier supports" of the periodic lists of `eq:split-leading`.

For a list `F` on `ℤ/pℤ` with values in a field `K` mapping to `K'` with a primitive `p`-th root
`ζ`, `ftz F u = Σ_a F(a) ζ^{u a}`.  `ftz_shift`, `ftz_reflect`: translation and reflection;
`ftz_eq_zero`: a list with vanishing transform is zero;
`reflSpan_disjoint`: lists whose transform supports are disjoint, negation-stable sets have
disjoint translate-reflection spans.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ} [NeZero p] {ζ : K'}

/-- The character `x ↦ ζ^x` of `ℤ/pℤ`. -/
def chr (ζ : K') (x : ZMod p) : K' := ζ ^ x.val

theorem chr_add (hζ : ζ ^ p = 1) (x y : ZMod p) : chr ζ (x + y) = chr ζ x * chr ζ y := by
  unfold chr
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]

theorem chr_zero : chr (p := p) ζ 0 = 1 := by simp [chr]

theorem chr_neg_mul (hζ : ζ ^ p = 1) (x : ZMod p) : chr ζ (-x) * chr ζ x = 1 := by
  rw [← chr_add hζ, neg_add_cancel, chr_zero]

theorem chr_ne_zero (hζ : ζ ^ p = 1) (x : ZMod p) : chr ζ x ≠ 0 := by
  intro h
  have := chr_neg_mul hζ x
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- The transform of a list on `ℤ/pℤ`. -/
noncomputable def ftz (ζ : K') (Fz : ZMod p → K) (u : ZMod p) : K' :=
  ∑ a : ZMod p, algebraMap K K' (Fz a) * chr ζ (u * a)

theorem ftz_add (Fz Gz : ZMod p → K) (u : ZMod p) :
    ftz ζ (fun a => Fz a + Gz a) u = ftz ζ Fz u + ftz ζ Gz u := by
  unfold ftz
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_add]; ring

theorem ftz_smul (c : K) (Fz : ZMod p → K) (u : ZMod p) :
    ftz ζ (fun a => c * Fz a) u = algebraMap K K' c * ftz ζ Fz u := by
  unfold ftz
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]; ring

theorem ftz_shift (hζ : ζ ^ p = 1) (Fz : ZMod p → K) (t u : ZMod p) :
    ftz ζ (fun a => Fz (a + t)) u = chr ζ (-(u * t)) * ftz ζ Fz u := by
  unfold ftz
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun a => ?_)
  have h1 := chr_neg_mul hζ (u * t)
  simp only [Equiv.coe_addRight, mul_add, chr_add hζ]
  linear_combination (-(algebraMap K K' (Fz (a + t)) * chr ζ (u * a))) * h1

theorem ftz_reflect (hζ : ζ ^ p = 1) (Fz : ZMod p → K) (t u : ZMod p) :
    ftz ζ (fun a => Fz (t - a)) u = chr ζ (u * t) * ftz ζ Fz (-u) := by
  unfold ftz
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ (fun a => ?_)
  have h1 := chr_neg_mul hζ (u * t)
  have e : -u * (t - a) = -(u * t) + u * a := by ring
  simp only [Equiv.subLeft_apply, sub_sub_cancel, e, chr_add hζ]
  linear_combination (-(algebraMap K K' (Fz (t - a)) * chr ζ (u * a))) * h1

theorem ftz_eq_zero (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0) (Fz : ZMod p → K)
    (h : ∀ u, ftz ζ Fz u = 0) : ∀ a, Fz a = 0 := by
  intro a
  have key := inversion hζ (fun n => algebraMap K K' (Fz (n : ZMod p))) (r := a.val) (ZMod.val_lt a)
  have hft : ∀ u : ZMod p, fourierCoeff ζ (fun n => algebraMap K K' (Fz (n : ZMod p))) u = 0 := by
    intro u
    have := h u
    unfold ftz at this
    unfold fourierCoeff
    rw [sum_zmod_eq_sum_range] at this
    rw [← this]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.mp hn
    have hζp : ζ ^ p = 1 := hζ.pow_eq_one
    have hv : ((n : ZMod p)).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn']
    have hm : (u * (n : ZMod p)).val = (u.val * n) % p := by
      rw [ZMod.val_mul, hv]
    simp only [chr, hm]
    rw [← pow_eq_pow_mod _ hζp]
  simp only [hft, zero_mul, Finset.sum_const_zero] at key
  have : algebraMap K K' (Fz ((a.val : ℕ) : ZMod p)) = 0 := by
    rcases mul_eq_zero.mp key.symm with h0 | h0
    · exact absurd h0 hpK
    · exact h0
  rw [ZMod.natCast_zmod_val] at this
  exact (map_eq_zero_iff _ (algebraMap K K').injective).mp this

theorem per_zmod {F : ℤ → K} (hF : ∀ y, F (y + p) = F y) (y : ℤ) :
    F y = F (((y : ZMod p).val : ℕ) : ℤ) := by
  refine per_eq_of_modEq hF ?_
  have : ((y : ZMod p)) = ((((y : ZMod p).val : ℕ) : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (ZMod.intCast_eq_intCast_iff y _ p).mp this

theorem span_support (hζ : ζ ^ p = 1) {F : ℤ → K} (hF : ∀ y, F (y + p) = F y) (S : Set (ZMod p))
    (hS : ∀ u, ftz ζ (fun a => F ((a.val : ℕ) : ℤ)) u ≠ 0 → u ∈ S) (hneg : ∀ u ∈ S, -u ∈ S)
    {G : ℤ → K} (hG : G ∈ reflSpan F) :
    (∀ y, G (y + p) = G y) ∧
      ∀ u, u ∉ S → ftz ζ (fun a => G ((a.val : ℕ) : ℤ)) u = 0 := by
  have hFz : ∀ y : ℤ, F y = F ((((y : ZMod p)).val : ℕ) : ℤ) := per_zmod hF
  have hF' : ∀ y, F (y - p) = F y := fun y => by
    have := hF (y - p); rw [sub_add_cancel] at this; exact this.symm
  have hz : ∀ u, u ∉ S → ftz ζ (fun a => F ((a.val : ℕ) : ℤ)) u = 0 := fun u hu => by
    by_contra h; exact hu (hS u h)
  have hcast : ∀ a : ZMod p, (((a.val : ℕ) : ℤ) : ZMod p) = a := fun a => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine Submodule.span_induction (p := fun G _ => (∀ y, G (y + p) = G y) ∧
      ∀ u, u ∉ S → ftz ζ (fun a => G ((a.val : ℕ) : ℤ)) u = 0) ?_ ?_ ?_ ?_ hG
  · rintro G ⟨t, rfl | rfl⟩
    · refine ⟨fun y => by
        change F (t + (y + p)) = F (t + y)
        rw [show t + (y + (p : ℤ)) = (t + y) + p by ring]; exact hF _, fun u hu => ?_⟩
      have e : (fun a : ZMod p => F (t + ((a.val : ℕ) : ℤ))) = fun a => F (((a + (t : ZMod p)).val : ℕ) : ℤ) := by
        funext a
        rw [hFz (t + (a.val : ℤ))]
        congr 2
        push_cast
        rw [add_comm, ZMod.natCast_zmod_val]
      simp only [e]
      rw [ftz_shift hζ (fun a => F ((a.val : ℕ) : ℤ)) (t : ZMod p) u, hz u hu, mul_zero]
    · refine ⟨fun y => by
        change F (t - (y + p)) = F (t - y)
        rw [show t - (y + (p : ℤ)) = (t - y) - p by ring]; exact hF' _, fun u hu => ?_⟩
      have e : (fun a : ZMod p => F (t - ((a.val : ℕ) : ℤ))) =
          fun a => F ((((t : ZMod p) - a).val : ℕ) : ℤ) := by
        funext a
        rw [hFz (t - (a.val : ℤ))]
        congr 2
        push_cast
        rw [ZMod.natCast_zmod_val]
      simp only [e]
      rw [ftz_reflect hζ (fun a => F ((a.val : ℕ) : ℤ)) (t : ZMod p) u,
        hz (-u) (fun h => hu (by simpa using hneg _ h)), mul_zero]
  · refine ⟨fun y => rfl, fun u _ => ?_⟩
    simp [ftz]
  · rintro G H _ _ ⟨hG1, hG2⟩ ⟨hH1, hH2⟩
    refine ⟨fun y => by simp only [Pi.add_apply, hG1, hH1], fun u hu => ?_⟩
    have := ftz_add (ζ := ζ) (fun a => G ((a.val : ℕ) : ℤ)) (fun a => H ((a.val : ℕ) : ℤ)) u
    simp only [Pi.add_apply]
    rw [this, hG2 u hu, hH2 u hu, add_zero]
  · rintro c G _ ⟨hG1, hG2⟩
    refine ⟨fun y => by simp only [Pi.smul_apply, smul_eq_mul, hG1], fun u hu => ?_⟩
    have := ftz_smul (ζ := ζ) c (fun a => G ((a.val : ℕ) : ℤ)) u
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [this, hG2 u hu, mul_zero]

theorem reflSpan_disjoint (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0) {F₁ F₂ : ℤ → K}
    (h₁p : ∀ y, F₁ (y + p) = F₁ y) (h₂p : ∀ y, F₂ (y + p) = F₂ y) (S₁ S₂ : Set (ZMod p))
    (h₁ : ∀ u, ftz ζ (fun a => F₁ ((a.val : ℕ) : ℤ)) u ≠ 0 → u ∈ S₁)
    (h₂ : ∀ u, ftz ζ (fun a => F₂ ((a.val : ℕ) : ℤ)) u ≠ 0 → u ∈ S₂)
    (n₁ : ∀ u ∈ S₁, -u ∈ S₁) (n₂ : ∀ u ∈ S₂, -u ∈ S₂) (hd : Disjoint S₁ S₂) :
    Disjoint (reflSpan F₁) (reflSpan F₂) := by
  rw [Submodule.disjoint_def]
  intro G hG1 hG2
  obtain ⟨hp1, hs1⟩ := span_support hζ.pow_eq_one h₁p S₁ h₁ n₁ hG1
  obtain ⟨hp2, hs2⟩ := span_support hζ.pow_eq_one h₂p S₂ h₂ n₂ hG2
  have hz : ∀ u : ZMod p, ftz ζ (fun a => G ((a.val : ℕ) : ℤ)) u = 0 := by
    intro u
    by_cases hu : u ∈ S₁
    · exact hs2 u (fun h => Set.disjoint_left.mp hd hu h)
    · exact hs1 u hu
  have := ftz_eq_zero hζ hpK (fun a => G ((a.val : ℕ) : ℤ)) hz
  funext y
  rw [per_zmod hp1 y]
  exact this _

end SkewRestorationClock.Domino
