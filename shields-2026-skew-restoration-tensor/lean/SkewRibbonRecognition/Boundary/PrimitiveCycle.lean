-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/PrimitiveCycle.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/PrimitiveCycle.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/PrimitiveCycle.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The primitive ordinary cycle

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The primitive ordinary cycle"
(`sec:boundary`, `ge:primitive-cycle`), the residue argument.

On `ZMod r`, let `δ` be a unit.  A nonfull set `B` containing `s`, closed under `+δ` off `s`, is
an initial segment `{s - i δ : i < ℓ}` of the unique `δ`-cycle (`chain_form`).  If `C` contains
`t` and is closed under `-δ` off `t`, it is `{t + i δ : i < ℓ'}`, and equal cardinalities give
`C = (s + t) - B` (`reflection_of_cycles`).  The height argument that then forces `s + t = v` is
`ordinary_reflection`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {r : ℕ} [NeZero r]

/-- Along the cycle of a unit step, a point of `B` reaches `s` through points of `B`. -/
theorem chain_form {δ s : ZMod r} (hδ : IsUnit δ) {B : Finset (ZMod r)} (hs : s ∈ B)
    (hz : ∃ z, z ∉ B) (hB : ∀ b ∈ B, b ≠ s → b + δ ∈ B) :
    ∃ ℓ, ℓ ≤ r ∧ B = (range ℓ).image (fun i : ℕ => s - (i : ZMod r) * δ) ∧ B.card = ℓ := by
  obtain ⟨u, rfl⟩ := hδ
  set u' : ZMod r := ↑u with hu'
  have reach : ∀ x : ZMod r, ∃ k : ℕ, k < r ∧ x + (k : ZMod r) * u = s := by
    intro x
    refine ⟨((s - x) * ↑u⁻¹ : ZMod r).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val]
    calc x + (s - x) * ↑u⁻¹ * ↑u = x + (s - x) := by rw [mul_assoc, u.inv_mul, mul_one]
      _ = s := by ring
  obtain ⟨z, hz⟩ := hz
  have hex : ∃ i : ℕ, s - (i : ZMod r) * u ∉ B := by
    obtain ⟨k, -, hk⟩ := reach z
    exact ⟨k, by
      have : s - (k : ZMod r) * u = z := by rw [← hk]; ring
      rwa [this]⟩
  classical
  set ℓ := Nat.find hex with hℓ
  have hℓr : ℓ ≤ r := by
    obtain ⟨k, hk, hk2⟩ := reach z
    have : s - (k : ZMod r) * u ∉ B := by
      have : s - (k : ZMod r) * u = z := by rw [← hk2]; ring
      rwa [this]
    exact (Nat.find_min' hex this).trans hk.le
  have hbelow : ∀ i < ℓ, s - (i : ZMod r) * u ∈ B := fun i hi => by
    have := Nat.find_min hex hi
    simpa using this
  have hset : B = (range ℓ).image (fun i : ℕ => s - (i : ZMod r) * u) := by
    ext b
    simp only [mem_image, mem_range]
    constructor
    · intro hb
      have hr : ∃ k : ℕ, b + (k : ZMod r) * u = s := by
        obtain ⟨k, -, hk⟩ := reach b
        exact ⟨k, hk⟩
      classical
      set k := Nat.find hr with hk
      have hkb : b + (k : ZMod r) * u = s := Nat.find_spec hr
      have chain : ∀ j ≤ k, b + (j : ZMod r) * u ∈ B := by
        intro j
        induction j with
        | zero => intro _; simpa using hb
        | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          have h2 : b + (j : ZMod r) * u ≠ s := Nat.find_min hr (by omega)
          have := hB _ h1 h2
          push_cast
          convert this using 1; ring
      refine ⟨k, ?_, by rw [← hkb]; ring⟩
      by_contra hlt
      push Not at hlt
      have hm := chain (k - ℓ) (by omega)
      have : b + ((k - ℓ : ℕ) : ZMod r) * u = s - (ℓ : ZMod r) * u := by
        rw [← hkb]
        have : ((k : ℕ) : ZMod r) = ((k - ℓ : ℕ) : ZMod r) + ℓ := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [this]; ring
      rw [this] at hm
      exact Nat.find_spec hex hm
    · rintro ⟨i, hi, rfl⟩
      exact hbelow i hi
  refine ⟨ℓ, hℓr, hset, ?_⟩
  rw [hset, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  have h1 : ((i : ZMod r) * (u : ZMod r)) = (j : ZMod r) * (u : ZMod r) := by simpa using hij
  have h2 : (i : ZMod r) = j := by
    have := congrArg (· * ((u⁻¹ : (ZMod r)ˣ) : ZMod r)) h1
    simpa [mul_assoc] using this
  have := (ZMod.natCast_eq_natCast_iff' i j r).1 h2
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- **`ge:primitive-cycle`, residue core.**  Equal-size nonfull sets closed under `+δ` off `s` and
under `-δ` off `t`, with `δ` a unit, are reflections of each other: `C = (s + t) - B`. -/
theorem reflection_of_cycles {δ s t : ZMod r} (hδ : IsUnit δ) {B C : Finset (ZMod r)}
    (hs : s ∈ B) (ht : t ∈ C) (hzB : ∃ z, z ∉ B) (hzC : ∃ z, z ∉ C)
    (hB : ∀ b ∈ B, b ≠ s → b + δ ∈ B) (hC : ∀ c ∈ C, c ≠ t → c - δ ∈ C)
    (hcard : B.card = C.card) : C = B.image (fun b => s + t - b) := by
  obtain ⟨ℓ, -, hBe, hBc⟩ := chain_form hδ hs hzB hB
  obtain ⟨ℓ', -, hCe, hCc⟩ := chain_form hδ.neg ht hzC (by
    intro c hc hct; simpa [sub_eq_add_neg] using hC c hc hct)
  have hl : ℓ = ℓ' := by rw [← hBc, ← hCc, hcard]
  subst hl
  rw [hCe, hBe, Finset.image_image]
  apply Finset.image_congr
  intro i _
  simp only [Function.comp]
  ring

end SkewRibbonRecognition
