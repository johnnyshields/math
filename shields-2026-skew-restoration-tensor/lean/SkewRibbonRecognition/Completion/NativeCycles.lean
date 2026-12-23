-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/NativeCycles.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/NativeCycles.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/NativeCycles.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.BranchInputs
import SkewRibbonRecognition.Boundary.SelfRotation

/-!
# Native residue cycles

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`, "Ordinary and empty finers"): under the
native shift conditions, with `g = gcd(δ, r)`, every native residue class modulo `g` away from its
own returned phase is full or empty.

`fullOrEmptyOff_of_closure` is the combinatorial core: a set of residues modulo `r` closed under a
step `d` off one exceptional residue `ex`, where `d` generates the multiples of `g` and vanishes
modulo `g`, is a union of classes modulo `g` off the class of `ex`.  `nativeCycles` proves the
proposition `NativeCycles` of the assembly, and `primitiveReflection` the proposition
`PrimitiveReflection` (`ge:primitive-cycle`, the full marked reflection at `gcd(δ, r) = 1`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied Finset SkewRibbonRecognition.Comparison

/-- The orbit of a non-exceptional point under a closed step stays in the set. -/
theorem orbit_mem_of_closure {r : ℕ} {T : Finset (ZMod r)} {d e : ZMod r}
    (hcl : ∀ b ∈ T, b ≠ e → b + d ∈ T) {x : ZMod r} (hx : x ∈ T)
    (hne : ∀ k : ℕ, x + k * d ≠ e) : ∀ k : ℕ, x + k * d ∈ T := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := hcl _ ih (hne k)
    push_cast
    rwa [add_one_mul, ← add_assoc]

/-- **Full or empty classes.**  A set `S` of residues below `r`, closed modulo `r` under a step `d`
off the residue `ex`, where some multiple of `d` is `g` and `d` vanishes modulo `g ∣ r`: every class
of `S` modulo `g` other than that of `ex` is full or empty. -/
theorem fullOrEmptyOff_of_closure {r g : ℕ} (hr : 0 < r) (hg : g ∣ r)
    {S : Finset ℕ} (hS : S ⊆ range r) (d : ZMod r) (ha : ∃ a : ZMod r, a * d = g)
    (hd : ZMod.castHom hg (ZMod g) d = 0) (ex : ℕ)
    (hcl : ∀ b ∈ toZMod r S, b ≠ (ex : ZMod r) → b + d ∈ toZMod r S) :
    FullOrEmptyOff S g r ex := by
  have : NeZero r := ⟨hr.ne'⟩
  intro ρ hρ hne
  have hlt : ∀ j, j < r / g → j * g + ρ < r := by
    intro j hj
    have h1 : (j + 1) * g ≤ r / g * g := Nat.mul_le_mul_right _ hj
    have h2 : r / g * g = r := Nat.div_mul_cancel hg
    nlinarith
  by_cases h : ∃ j₀, j₀ < r / g ∧ j₀ * g + ρ ∈ S
  · left
    obtain ⟨j₀, hj₀, hm⟩ := h
    obtain ⟨a, had⟩ := ha
    set x : ZMod r := ((j₀ * g + ρ : ℕ) : ZMod r) with hx
    have hxT : x ∈ toZMod r S := (mem_toZMod hS (hlt j₀ hj₀)).2 hm
    have hne' : ∀ k : ℕ, x + k * d ≠ (ex : ZMod r) := by
      intro k heq
      have := congrArg (ZMod.castHom hg (ZMod g)) heq
      rw [map_add, map_mul, hd, mul_zero, add_zero, hx, map_natCast, map_natCast] at this
      have e := (ZMod.natCast_eq_natCast_iff' _ _ g).1 this
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ] at e
      exact hne e
    have horb := orbit_mem_of_closure hcl hxT hne'
    intro j hj
    set k : ℕ := (a * ((j : ZMod r) - j₀)).val
    have hk : (k : ZMod r) * d = ((j : ZMod r) - j₀) * g := by
      rw [ZMod.natCast_zmod_val, mul_comm a, mul_assoc, had]
    have e : ((j * g + ρ : ℕ) : ZMod r) = x + k * d := by
      rw [hk, hx]; push_cast; ring
    have := horb k
    rw [← e] at this
    exact (mem_toZMod hS (hlt j hj)).1 this
  · right
    push Not at h
    exact h

/-- The step `δ` modulo `r` reaches `gcd(δ, r)`. -/
theorem exists_mul_eq_gcd (δ r : ℕ) :
    ∃ a : ZMod r, a * (δ : ZMod r) = (Nat.gcd δ r : ℕ) := by
  refine ⟨(Nat.gcdA δ r : ZMod r), ?_⟩
  have h := Nat.gcd_eq_gcd_ab δ r
  have := congrArg (fun z : ℤ => (z : ZMod r)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero] at this
  rw [this, mul_comm]

/-- `δ` vanishes modulo `gcd(δ, r)`. -/
theorem castHom_gcd_eq_zero (δ r : ℕ) :
    ZMod.castHom (Nat.gcd_dvd_right δ r) (ZMod (Nat.gcd δ r)) (δ : ZMod r) = 0 := by
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.gcd_dvd_left δ r

/-- **Native cycles**, the proposition `NativeCycles` of the assembly. -/
theorem nativeCycles : NativeCycles := by
  intro L s t hleg hW hca hph hsh hg2
  have hl : L.μ.IsLegalNonempty := ⟨hleg, hW⟩
  set r := L.μ.period.toNat with hr
  set δ := shiftNat L with hδ
  have hr0 : 0 < r := by have := hleg.period_pos; omega
  have hgr := Nat.gcd_dvd_right δ r
  obtain ⟨a, ha⟩ := exists_mul_eq_gcd δ r
  refine ⟨fullOrEmptyOff_of_closure hr0 hgr (nativeRowSet_sub hl hca hph) (δ : ZMod r)
    ⟨a, ha⟩ (castHom_gcd_eq_zero δ r) s.toNat hsh.1, ?_⟩
  refine fullOrEmptyOff_of_closure hr0 hgr (nativeColSet_sub hl hca hph) (-(δ : ZMod r))
    ⟨-a, by rw [neg_mul_neg, ha]⟩ (by rw [map_neg, castHom_gcd_eq_zero, neg_zero]) t.toNat ?_
  intro c hc hne
  rw [← sub_eq_add_neg]
  exact hsh.2 c hc hne

/-- **`ge:primitive-cycle`**, the proposition `PrimitiveReflection` of the assembly. -/
theorem primitiveReflection : PrimitiveReflection := by
  intro L s t hleg hW hca hph hsh hcop
  exact (primitive_cycle_rotation ⟨hleg, hW⟩ hca hph hcop
    (fun b hb hne => by exact_mod_cast hsh.1 b hb hne)
    (fun c hc hne => by exact_mod_cast hsh.2 c hc hne)).2

end SkewRibbonRecognition
