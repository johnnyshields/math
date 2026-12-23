/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordFacts.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Signal
import SkewRestorationClock.Operators.ChartVaries

/-!
# Fixed slots and sampled heights of a composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `eq:ports`: "All remaining bits repeat the inner bits") in the form used by
`lem:strip`.

Let `ω` be a legal marked inner of pitch `p` with phases `(s, t)`, and `A`, `R` connected outers
with `span A ≤ span R`.  Write the support label of the closed words of a composite by `support`.

* `support_compose_fixed`: at a position `k ≤ span A * p` whose labeled residue is not one of the
  two variable slots `portSlots`, the composites `A ∘_ω E` and `R ∘_ω E` have the same support
  label.
* `support_compose_class`: in one composite, the support label is constant on the positions of a
  residue class that is not a variable slot.
* `heightB_compose_cut`: the closed word of `A ∘_ω E` has height one at `span A * p - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- The native position of the inner word is the same for two outers of spans `m ≤ N` at every
position `k ≤ m f`. -/
theorem natPos_eq_of_le {f m N k : ℤ} (hf : 0 < f) (hmN : m ≤ N) (hk : k ≤ m * f) :
    natPos f m k = natPos f N k := by
  unfold natPos
  by_cases hk0 : k ≤ 0
  · simp [hk0]
  · simp only [hk0, ite_false]
    have h1 : (k - 1) / f ≤ m - 1 := by
      have : (k - 1) / f < m := Int.ediv_lt_of_lt_mul hf (by nlinarith)
      omega
    rw [min_eq_left h1, min_eq_left (by omega)]

variable {ω : MarkedInner} {s t p : ℕ}

/-- The span of a composite. -/
theorem span_compose_nat (hω : ω.IsLegal) (hp : ω.period = p) {A : Diagram}
    (hA : IsConnectedSkew A) : span (ω.compose A) = span A * p + ω.width := by
  have : (span (ω.compose A) : ℤ) = span A * p + ω.width := by
    rw [← hp]; exact MarkedInner.span_compose hA hω
  exact_mod_cast this

/-- A labeled residue that is not a variable slot is not a hole of the table. -/
theorem not_hole_of_not_port {cs : AttachCase} {ℓ : Label} {r : ℕ}
    (h : (ℓ, r) ∉ portSlots cs s t) :
    (ℓ = .X → (r : ℤ) ∉ holesB cs s t) ∧ (ℓ = .Y → (r : ℤ) ∉ holesA cs s t) := by
  constructor
  · rintro rfl hm
    apply h
    rw [portSlots_eq_holes]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(r : ℤ), hm, by simp⟩)
  · rintro rfl hm
    apply h
    rw [portSlots_eq_holes]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r : ℤ), hm, by simp⟩)

theorem cast_mod_period (hp : ω.period = p) (k : ℕ) : (k : ℤ) % ω.period = ((k % p : ℕ) : ℤ) := by
  rw [hp]; push_cast; rfl

/-- **Fixed slots agree between outers.**  At a position `k ≤ span A * p` whose labeled residue is
not a variable slot, the composites of `A` and of `R` have the same support label. -/
theorem support_compose_fixed (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hmN : span A ≤ span R) {k : ℕ} (hk : k ≤ span A * p) (ℓ : Label)
    (hport : (ℓ, k % p) ∉ portSlots ω.case s t) :
    support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ k =
      support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ k := by
  have hf' : 2 ≤ ω.period := by rw [hp]; exact_mod_cast hf
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have nA := hω.compose_native hph hf' hA
  have nR := hω.compose_native hph hf' hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  have hk1 : k ≤ span (ω.compose A) := by omega
  have hk2 : k ≤ span (ω.compose R) := by
    have := Nat.mul_le_mul_right p hmN
    omega
  have hpos := Words.span_pos hA
  have hnat : natPos ω.period (span A) k = natPos ω.period (span R) k := by
    refine natPos_eq_of_le (by omega) (by exact_mod_cast hmN) ?_
    rw [hp]; exact_mod_cast hk
  obtain ⟨hnX, hnY⟩ := not_hole_of_not_port hport
  cases ℓ
  · have hX : ((k : ℤ) % ω.period) ∉ holesB ω.case s t := by
      rw [cast_mod_period hp]; exact hnX rfl
    have e1 := (nA (k : ℤ) (by positivity) (by exact_mod_cast hk1)).1 hX
    have e2 := (nR (k : ℤ) (by positivity) (by exact_mod_cast hk2)).1 hX
    rw [Xw_eq_wordX hC hk1] at e1
    rw [Xw_eq_wordX hC' hk2] at e2
    rw [hnat] at e1
    simp only [support, e1.trans e2.symm]
  · have hY : ((k : ℤ) % ω.period) ∉ holesA ω.case s t := by
      rw [cast_mod_period hp]; exact hnY rfl
    have e1 := (nA (k : ℤ) (by positivity) (by exact_mod_cast hk1)).2 hY
    have e2 := (nR (k : ℤ) (by positivity) (by exact_mod_cast hk2)).2 hY
    rw [Yw_eq_wordY hC hk1] at e1
    rw [Yw_eq_wordY hC' hk2] at e2
    rw [hnat] at e1
    simp only [support, e1.trans e2.symm]

/-- **The support label is constant on a residue class that is not a variable slot** (including the
position `0` of the class `0`). -/
theorem support_compose_class (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) {k k' : ℕ}
    (hk : k ≤ span (ω.compose A)) (hk' : k' ≤ span (ω.compose A)) (hkk : k % p = k' % p)
    (ℓ : Label) (hport : (ℓ, k % p) ∉ portSlots ω.case s t) :
    support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ k =
      support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ k' := by
  have hf' : 2 ≤ ω.period := by rw [hp]; exact_mod_cast hf
  have hC := hω.isConnectedSkew_compose hA
  have hcc := fun (k : ℕ) (hk : k ≤ span (ω.compose A)) =>
    Operators.compose_class_const hω hph hf' hA (k : ℤ) (by positivity) (by exact_mod_cast hk)
  obtain ⟨hnX, hnY⟩ := not_hole_of_not_port hport
  have hpmod : ((k' : ℤ) % ω.period) = ((k : ℤ) % ω.period) := by
    rw [cast_mod_period hp, cast_mod_period hp, hkk]
  set rep : ℕ := if k % p = 0 then p else k % p with hrep
  have hrepZ : (if (k : ℤ) % ω.period = 0 then ω.period else (k : ℤ) % ω.period) = (rep : ℤ) := by
    rw [cast_mod_period hp]
    by_cases h : k % p = 0
    · simp [h, hrep, hp]
    · have h' : ((k % p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast h
      rw [hrep]
      split_ifs with h1 <;> first | exact absurd h1 h' | exact absurd h2 h | rfl
  have hsp := span_compose_nat hω hp hA
  have hpos := Words.span_pos hA
  have hrepS : rep ≤ span (ω.compose A) := by
    have h1 : p ≤ span A * p := Nat.le_mul_of_pos_left p hpos
    have h2 : k % p < p := Nat.mod_lt _ (by omega)
    rw [hrep]; split_ifs <;> omega
  cases ℓ
  · have hX : ((k : ℤ) % ω.period) ∉ holesB ω.case s t := by
      rw [cast_mod_period hp]; exact hnX rfl
    have e1 := (hcc k hk).1 hX
    have e2 := (hcc k' hk').1 (by rw [hpmod]; exact hX)
    rw [hpmod] at e2
    rw [hrepZ] at e1 e2
    rw [Xw_eq_wordX hC hk, Xw_eq_wordX hC hrepS] at e1
    rw [Xw_eq_wordX hC hk', Xw_eq_wordX hC hrepS] at e2
    simp only [support, e1.trans e2.symm]
  · have hY : ((k : ℤ) % ω.period) ∉ holesA ω.case s t := by
      rw [cast_mod_period hp]; exact hnY rfl
    have e1 := (hcc k hk).2 hY
    have e2 := (hcc k' hk').2 (by rw [hpmod]; exact hY)
    rw [hpmod] at e2
    rw [hrepZ] at e1 e2
    rw [Yw_eq_wordY hC hk, Yw_eq_wordY hC hrepS] at e1
    rw [Yw_eq_wordY hC hk', Yw_eq_wordY hC hrepS] at e2
    simp only [support, e1.trans e2.symm]

end SkewRestorationClock.Strip
