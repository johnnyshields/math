/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedDisjoint.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedAlg

/-!
# Convolution orthogonality gives disjoint Fourier supports

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "The Fourier supports of the two brackets lie in the disjoint supports of
`β, α`", in the form used by `Domino.separate`: the translate-reflection spans are disjoint.

For `q`-periodic skew lists `β` and `φ_a`, `a ∈ s`, with `β ⋆ φ_a = 0` (all residues), every
combination `Ψ = Σ c_a φ_a` has `Disjoint (reflSpan β) (reflSpan Ψ)` (`disjoint_reflSpan_of_orth`).
The proof is in the group algebra `K[ℤ/q]`, which is reduced in characteristic zero
(`Proper.RedAlg`).

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino AddMonoidAlgebra

variable {K : Type*} [Field K] {q : ℕ} [NeZero q]

/-- The restriction of a list on `ℤ` to the residues modulo `q`. -/
def zl (q : ℕ) (F : ℤ → K) : ZMod q → K := fun r => F (r.val : ℤ)

theorem zl_cast {F : ℤ → K} (hF : ∀ x, F (x + q) = F x) (i : ℤ) : zl q F (i : ZMod q) = F i := by
  unfold zl
  refine per_eq_of_modEq hF ?_
  rw [ZMod.val_intCast]
  exact Int.mod_modEq i q

theorem zl_add (F G : ℤ → K) : zl q (fun d => F d + G d) = zl q F + zl q G := rfl

theorem zl_smul (c : K) (F : ℤ → K) : zl q (fun d => c * F d) = c • zl q F := rfl

theorem lst_add (f g : ZMod q → K) : lst (f + g) = lst f + lst g := by
  apply AddMonoidAlgebra.coeff_inj.1
  ext r
  rfl

theorem lst_smul (c : K) (f : ZMod q → K) : lst (c • f) = c • lst f := by
  apply AddMonoidAlgebra.coeff_inj.1
  ext r
  rfl

theorem lst_neg (f : ZMod q → K) : lst (-f) = -lst f := by
  apply AddMonoidAlgebra.coeff_inj.1
  ext r
  rfl

/-- A translate of a `q`-periodic list is a multiple by a monomial. -/
theorem lst_translate {F : ℤ → K} (hF : ∀ x, F (x + q) = F x) (t : ℤ) :
    lst (zl q (fun d => F (t + d))) = AddMonoidAlgebra.single (-(t : ZMod q)) 1 * lst (zl q F) := by
  apply AddMonoidAlgebra.coeff_inj.1
  ext r
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  show F (t + (r.val : ℤ)) = 1 * zl q F (-(-(t : ZMod q)) + r)
  rw [neg_neg, one_mul]
  have := zl_cast hF (t + (r.val : ℤ))
  rw [← this]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem lst_sum {ι : Type*} (s : Finset ι) (c : ι → K) (f : ι → ZMod q → K) :
    lst (fun r => ∑ a ∈ s, c a * f a r) = ∑ a ∈ s, c a • lst (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact lst_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih, ← lst_smul, ← lst_add]
    rfl

/-- **Membership in an ideal is inherited by the translate-reflection span.** -/
theorem reflSpan_mem_ideal {Ψ : ℤ → K} (hΨ : ∀ x, Ψ (x + q) = Ψ x)
    (J : Ideal (AddMonoidAlgebra K (ZMod q)))
    (h1 : ∀ t, lst (zl q (fun d => Ψ (t + d))) ∈ J)
    (h2 : ∀ t, lst (zl q (fun d => Ψ (t - d))) ∈ J) :
    ∀ G ∈ reflSpan Ψ, (∀ x, G (x + q) = G x) ∧ lst (zl q G) ∈ J := by
  intro G hG
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨t, rfl | rfl⟩ := hG
    · refine ⟨fun x => ?_, h1 t⟩
      show Ψ (t + (x + q)) = Ψ (t + x)
      rw [show t + (x + q) = (t + x) + q by ring, hΨ]
    · refine ⟨fun x => ?_, h2 t⟩
      show Ψ (t - (x + q)) = Ψ (t - x)
      rw [show t - (x + q) = (t - x) - q by ring]
      have := hΨ ((t - x) - q)
      rw [sub_add_cancel] at this
      exact this.symm
  | zero =>
    refine ⟨fun x => rfl, ?_⟩
    have : zl q (0 : ℤ → K) = 0 := rfl
    rw [this, lst_zero]; exact J.zero_mem
  | add G₁ G₂ _ _ ih1 ih2 =>
    refine ⟨fun x => by simp only [Pi.add_apply, ih1.1, ih2.1], ?_⟩
    have : zl q (G₁ + G₂) = zl q G₁ + zl q G₂ := rfl
    rw [this, lst_add]; exact J.add_mem ih1.2 ih2.2
  | smul c G _ ih =>
    refine ⟨fun x => by simp only [Pi.smul_apply, ih.1], ?_⟩
    have : zl q (c • G) = c • zl q G := rfl
    rw [this, lst_smul]; exact Submodule.smul_of_tower_mem J c ih.2

/-- A translate or reflection of a skew periodic list is in any ideal containing the list. -/
theorem trans_refl_mem {F : ℤ → K} (hF : ∀ x, F (x + q) = F x) {c : ℤ}
    (hs : ∀ y, F (c - y) = -F y) (J : Ideal (AddMonoidAlgebra K (ZMod q)))
    (hJ : lst (zl q F) ∈ J) (t : ℤ) :
    lst (zl q (fun d => F (t + d))) ∈ J ∧ lst (zl q (fun d => F (t - d))) ∈ J := by
  have h1 : lst (zl q (fun d => F (t + d))) ∈ J := by
    rw [lst_translate hF]; exact J.mul_mem_left _ hJ
  refine ⟨h1, ?_⟩
  have e : (fun d => F (t - d)) = fun d => -F ((c - t) + d) := by
    funext d
    have := hs (c - t + d)
    rw [show c - (c - t + d) = t - d by ring] at this
    exact this
  rw [e]
  have h3 : lst (zl q (fun d => F ((c - t) + d))) ∈ J := by
    rw [lst_translate hF]; exact J.mul_mem_left _ hJ
  have : zl q (fun d => -F ((c - t) + d)) = -zl q (fun d => F ((c - t) + d)) := rfl
  rw [this, lst_neg]
  exact J.neg_mem h3

/-- **Convolution orthogonality gives disjoint translate-reflection spans.**  `β` and the `φ_a` are
`q`-periodic and skew; `β ⋆ φ_a = 0`.  Then `reflSpan β` meets `reflSpan Σ c_a φ_a` trivially. -/
theorem disjoint_reflSpan_of_orth [CharZero K] {β : ℤ → K} (hβ : ∀ x, β (x + q) = β x) {cβ : ℤ}
    (hβs : ∀ y, β (cβ - y) = -β y) {ι : Type*} (s : Finset ι) (φ : ι → ℤ → K)
    (hφ : ∀ a x, φ a (x + q) = φ a x) (cφ : ι → ℤ) (hφs : ∀ a y, φ a (cφ a - y) = -φ a y)
    (horth : ∀ a ∈ s, cv (zl q β) (zl q (φ a)) = 0) (c : ι → K) :
    Disjoint (reflSpan β) (reflSpan (fun d => ∑ a ∈ s, c a * φ a d)) := by
  classical
  rw [Submodule.disjoint_def]
  intro x hxβ hxΨ
  set Jβ : Ideal (AddMonoidAlgebra K (ZMod q)) := Ideal.span {lst (zl q β)} with hJβ
  set Jφ : Ideal (AddMonoidAlgebra K (ZMod q)) :=
    Ideal.span ((fun a => lst (zl q (φ a))) '' (s : Set ι)) with hJφ
  have hmemβ := reflSpan_mem_ideal hβ Jβ
    (fun t => (trans_refl_mem hβ hβs Jβ (Ideal.subset_span rfl) t).1)
    (fun t => (trans_refl_mem hβ hβs Jβ (Ideal.subset_span rfl) t).2) x hxβ
  have hΨper : ∀ x, (fun d => ∑ a ∈ s, c a * φ a d) (x + q) =
      (fun d => ∑ a ∈ s, c a * φ a d) x := fun x => by
    simp only [hφ]
  have hgen : ∀ a ∈ s, lst (zl q (φ a)) ∈ Jφ := fun a ha =>
    Ideal.subset_span ⟨a, ha, rfl⟩
  have hΨmem := reflSpan_mem_ideal hΨper Jφ
    (fun t => by
      have e : zl q (fun d => ∑ a ∈ s, c a * φ a (t + d)) =
          fun r => ∑ a ∈ s, c a * zl q (fun d => φ a (t + d)) r := rfl
      show lst (zl q (fun d => ∑ a ∈ s, c a * φ a (t + d))) ∈ Jφ
      rw [e, lst_sum]
      exact Submodule.sum_mem _ fun a ha =>
        Submodule.smul_of_tower_mem Jφ (c a)
          (trans_refl_mem (hφ a) (hφs a) Jφ (hgen a ha) t).1)
    (fun t => by
      have e : zl q (fun d => ∑ a ∈ s, c a * φ a (t - d)) =
          fun r => ∑ a ∈ s, c a * zl q (fun d => φ a (t - d)) r := rfl
      show lst (zl q (fun d => ∑ a ∈ s, c a * φ a (t - d))) ∈ Jφ
      rw [e, lst_sum]
      exact Submodule.sum_mem _ fun a ha =>
        Submodule.smul_of_tower_mem Jφ (c a)
          (trans_refl_mem (hφ a) (hφs a) Jφ (hgen a ha) t).2) x hxΨ
  -- the annihilation
  have hann : ∀ y ∈ Jφ, lst (zl q β) * y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      rw [lst_mul, horth a ha, lst_zero]
    | zero => exact mul_zero _
    | add y z _ _ h1 h2 => rw [mul_add, h1, h2, add_zero]
    | smul r y _ h => rw [smul_eq_mul, mul_left_comm, h, mul_zero]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmemβ.2
  have hsq : lst (zl q x) * lst (zl q x) = 0 := by
    calc lst (zl q x) * lst (zl q x) = (r * lst (zl q β)) * lst (zl q x) := by rw [hr]
      _ = r * (lst (zl q β) * lst (zl q x)) := by ring
      _ = 0 := by rw [hann _ hΨmem.2, mul_zero]
  have hz : zl q x = 0 := by
    have h1 : cv (zl q x) (zl q x) = 0 := by
      apply lst_inj
      rw [← lst_mul, hsq, lst_zero]
    exact cv_self_eq_zero _ h1
  funext i
  have := zl_cast hmemβ.1 i
  rw [hz] at this
  exact this.symm

end SkewRestorationClock.Proper
