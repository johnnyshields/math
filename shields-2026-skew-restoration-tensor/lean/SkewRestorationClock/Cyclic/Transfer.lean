/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cyclic/Transfer.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cyclic.PiModel
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Factorization.Basic

/-!
# From `ℤ/mℤ` to the product of its prime-power coordinates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`).

The Chinese remainder isomorphism `ZMod.equivPi` identifies `ℤ/mℤ` with the product over the primes
`p ∣ m` of `ℤ/p^{v_p(m)}ℤ`.  A walk statement for a unit-stable set in the product, without units
and with a member that is a unit at each coordinate, gives the walk statement for a generating union
of gcd classes of `ℤ/mℤ` without units (`unitWalk_of_pi`).

Sorry-free.
-/

namespace SkewRestorationClock

section Transfer

variable (m : ℕ) [NeZero m]

/-- The prime-power coordinate ring of the prime `p ∣ m`. -/
abbrev PCoord (p : m.primeFactors) : Type := ZMod ((p : ℕ) ^ m.factorization p)

theorem factorization_pos_of_mem (p : m.primeFactors) : 0 < m.factorization p :=
  (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.2)
    (NeZero.ne m) (Nat.dvd_of_mem_primeFactors p.2))

/-- The coordinate structure of `ℤ/p^kℤ` at the prime `p ∣ m`. -/
def pCoord (p : m.primeFactors) : Coord (PCoord m p) :=
  zmodCoord p _ (Nat.prime_of_mem_primeFactors p.2) (factorization_pos_of_mem m p)

/-- The Chinese remainder isomorphism. -/
noncomputable def crt : ZMod m ≃+* ∀ p : m.primeFactors, PCoord m p :=
  ZMod.equivPi (n := m) (NeZero.ne m)

theorem crt_unit_coord_iff (x : ZMod m) (p : m.primeFactors) :
    IsUnit (crt m x p) ↔
      ((ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)) x) ≠ 0) := by
  rw [(pCoord m p).isUnit_iff]
  have : (pCoord m p).ρ (crt m x p) =
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)) x := by
    have h := RingHom.congr_fun (Subsingleton.elim (((pCoord m p).ρ.comp
      ((Pi.evalRingHom (PCoord m) p).comp (crt m).toRingHom)))
      (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)))) x
    exact h
  rw [this]
  exact Iff.rfl

variable {m}

/-- The set `S` read in the product ring. -/
noncomputable def piSet (S : Set (ZMod m)) : Set (∀ p : m.primeFactors, PCoord m p) :=
  (crt m).symm ⁻¹' S

theorem mem_piSet {S : Set (ZMod m)} {x : ∀ p : m.primeFactors, PCoord m p} :
    x ∈ piSet S ↔ (crt m).symm x ∈ S := Iff.rfl

theorem piSet_uInv {S : Set (ZMod m)} (hS : UInv S) : UInv (piSet S) := by
  intro w hw x hx
  rw [mem_piSet] at hx ⊢
  rw [map_mul]
  exact hS _ (hw.map (crt m).symm) _ hx

theorem piSet_no_units {S : Set (ZMod m)} (hnu : ∀ s ∈ S, ¬ IsUnit s) :
    ∀ s ∈ piSet S, ¬ IsUnit s := by
  intro s hs hu
  exact hnu _ hs (hu.map (crt m).symm)

/-- A generating `S` has, at each prime, a member that is a unit in that coordinate. -/
theorem piSet_gen {S : Set (ZMod m)} (hgen : AddSubgroup.closure S = ⊤)
    (p : m.primeFactors) : ∃ s ∈ piSet S, IsUnit (s p) := by
  by_contra h
  push Not at h
  have hp : Nat.Prime (p : ℕ) := Nat.prime_of_mem_primeFactors p.2
  let ψ : ZMod m →+* ZMod (p : ℕ) := ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) _
  have hS : S ≤ (ψ.toAddMonoidHom.ker : Set (ZMod m)) := by
    intro s hs
    have h1 : ¬ IsUnit (crt m s p) := h (crt m s) (by rw [mem_piSet]; simpa using hs)
    rw [crt_unit_coord_iff, not_not] at h1
    exact h1
  have hle := AddSubgroup.closure_le (ψ.toAddMonoidHom.ker) |>.mpr hS
  rw [hgen] at hle
  have h1 : (1 : ZMod m) ∈ ψ.toAddMonoidHom.ker := hle trivial
  have h0 : ψ 1 = 0 := h1
  rw [map_one] at h0
  have hf : Fact (p : ℕ).Prime := ⟨hp⟩
  exact one_ne_zero h0

theorem walk_of_piSet {S : Set (ZMod m)} {x y : ∀ p : m.primeFactors, PCoord m p}
    (h : Relation.ReflTransGen (WalkStep (piSet S)) x y) :
    Relation.ReflTransGen (WalkStep S) ((crt m).symm x) ((crt m).symm y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hb, hc, s, hs, rfl⟩ := hbc
    exact ih.tail ⟨hb, hc, (crt m).symm s, hs, by rw [map_add]⟩

/-- **From the product to `ℤ/mℤ`.**  A walk statement for unit-stable sets without units, with a
member that is a unit at each coordinate, in the product of the prime-power coordinates, gives the
walk from `1` to `-1` for a generating union of gcd classes of `ℤ/mℤ` without units. -/
theorem unitWalk_of_pi
    (H : ∀ S' : Set (∀ p : m.primeFactors, PCoord m p), UInv S' → (∀ s ∈ S', ¬ IsUnit s) →
      (∀ p, ∃ s ∈ S', IsUnit (s p)) → Relation.ReflTransGen (WalkStep S') 1 (-1))
    {S : Set (ZMod m)} (hS : IsGcdClassUnion S) (hgen : AddSubgroup.closure S = ⊤)
    (hnu : ∀ s ∈ S, ¬ IsUnit s) : Relation.ReflTransGen (WalkStep S) 1 (-1) := by
  have := walk_of_piSet (H (piSet S) (piSet_uInv hS.uInv) (piSet_no_units hnu)
    (piSet_gen hgen))
  simpa using this

end Transfer

end SkewRestorationClock
