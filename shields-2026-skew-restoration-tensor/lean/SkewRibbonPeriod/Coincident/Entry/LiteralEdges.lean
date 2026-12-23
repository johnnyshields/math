-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/LiteralEdges.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/LiteralEdges.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/LiteralEdges.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Fold.Cycles
import SkewRibbonPeriod.Response.Limits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# The sign analysis and the fold of the coincident reader

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`; `eq:coincident-leading`, `eq:class-balance`,
`eq:literal-mark-slots`), the steps of the proof that follow the residue congruences.

* `literal_mark_slots` is `eq:literal-mark-slots`: a slot word on `0, …, L` that is `A`-periodic and
  satisfies `B_i = B_{i+B}` on the complete range `0 ≤ i ≤ L - B`, with `gcd (A, B) = 1`, is
  constant.
* `positive_clock_literal`, `negative_clock_literal`, `hall_literal` are the three sign arguments:
  for every edge `i` of the graph sum, take the restored sets `E_i`, `F_i` with differing positions
  in `[1, u - 1]`, the endpoint products `P_i z > 0`, and the class balance `eq:class-balance`.  If
  the sum over the edges of the first coherent coefficient `eq:coincident-leading` vanishes, at the
  shift `θ ≥ 0` (positive clock), at `θ = -R - u` with `R ≥ u - 1` (negative clock), or for the
  Hall graph, then every edge is literal: `E_i = F_i`.
* `literal_slots_of_graph_sum` combines the two: a vanishing graph sum on the complete range
  `0 ≤ i ≤ L - B` and the original `A`-periodicity give `B_0 = ⋯ = B_L`.
* `coface_clock` is the unmasked-scalar step: with `K_c → K_core ≠ 0` and `B_c → 0` at coherent unit
  infinity, `K_c ≠ 0`, and `-B_c + λ K_c ≠ 0` for every nonzero `λ`.

**Differs from the paper's route.**  The leading coefficients `eq:coincident-leading`, the balance
`eq:class-balance`, the residue congruences and the coherent limits of the contact coframe enter
here as the explicit numbers and limits they assert; their derivation from the marked-band quotient
is not formalized in this module.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

section Fold

/-- **`eq:literal-mark-slots`.**  An `A`-periodic word on `0, …, L` with `B_i = B_{i+B}` for every
`0 ≤ i ≤ L - B`, `gcd (A, B) = 1` and `A + B ≤ L + 1`, is constant. -/
theorem literal_mark_slots {α : Type*} (W : ℕ → α) {A B L : ℕ} (hA : 0 < A)
    (hco : Nat.Coprime A B) (hAB : A + B ≤ L + 1)
    (hper : ∀ i, i + A ≤ L → W (i + A) = W i)
    (hedge : ∀ i, i + B ≤ L → W (i + B) = W i) :
    ∀ i, i ≤ L → W i = W 0 := by
  let _ : PartialOrder α :=
    { le := (· = ·), le_refl := fun _ => rfl, le_trans := fun _ _ _ h1 h2 => h1.trans h2,
      le_antisymm := fun _ _ h _ => h }
  have key := cycles (u := fun k : ℤ => W k.toNat) (p := A) (q := B) hA (a := 0)
    (n := ((L + 1 : ℕ) : ℤ)) (by push_cast; omega)
    (fun k hk1 hk2 => by
      have e : (k + (A : ℤ)).toNat = k.toNat + A := by omega
      simp only [e]
      exact hper k.toNat (by omega))
    (Or.inl fun k hk1 hk2 => by
      have e : (k + (B : ℤ)).toNat = k.toNat + B := by omega
      change W (k + (B : ℤ)).toNat = W k.toNat
      rw [e]
      exact hedge k.toNat (by omega))
  rw [hco.gcd_eq_one] at key
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have := key (i : ℤ) (by omega) (by push_cast; omega)
    have e : ((i : ℤ) + ((1 : ℕ) : ℤ)).toNat = i + 1 := by omega
    simp only [e, Int.toNat_natCast] at this
    rw [this, ih (by omega)]

end Fold

section Signs

variable {ι : Type*} (s : Finset ι) (E F : ι → Finset ℤ) (P : ι → ℤ → ℝ) (u : ℤ)

/-- The first coherent coefficient `[ν⁻¹]_∞ J_u^θ(E, F)` of `eq:coincident-leading`. -/
noncomputable def currentLead (θ : ℝ) (i : ι) : ℝ :=
  -(∑ z ∈ E i \ F i, (z : ℝ) * P i z) - ∑ z ∈ F i \ E i, ((u : ℝ) - z + θ) * P i z

/-- The first coherent coefficient `[ν⁻¹]_∞ (K_u(E, F) - f_E)` of `eq:coincident-leading`. -/
noncomputable def hallLead (i : ι) : ℝ := -∑ z ∈ F i \ E i, P i z

variable {s E F P u}

/-- The standing data of the sign analysis: endpoint products positive, differing positions in
`[1, u - 1]`, and the class balance `eq:class-balance`. -/
structure SignData (s : Finset ι) (E F : ι → Finset ℤ) (P : ι → ℤ → ℝ) (u : ℤ) : Prop where
  pos : ∀ i ∈ s, ∀ z ∈ E i \ F i ∪ F i \ E i, 0 < P i z
  range : ∀ i ∈ s, ∀ z ∈ E i \ F i ∪ F i \ E i, 1 ≤ z ∧ z ≤ u - 1
  balance : ∀ i ∈ s, ∑ z ∈ E i \ F i, P i z = ∑ z ∈ F i \ E i, P i z

theorem eq_of_sdiff_empty {X Y : Finset ℤ} (h1 : X \ Y = ∅) (h2 : Y \ X = ∅) : X = Y :=
  le_antisymm (sdiff_eq_empty_iff_subset.mp h1) (sdiff_eq_empty_iff_subset.mp h2)

/-- A nonnegative sum of positive terms vanishes only on the empty set. -/
theorem empty_of_sum_pos_zero {T : Finset ℤ} {f : ℤ → ℝ} (hf : ∀ z ∈ T, 0 < f z)
    (h : ∑ z ∈ T, f z = 0) : T = ∅ := by
  by_contra hne
  have := Finset.sum_pos hf (Finset.nonempty_iff_ne_empty.mpr hne)
  linarith

/-- Termwise: a sum of nonpositive numbers that vanishes has every term zero. -/
theorem each_zero_of_sum_nonpos {a : ι → ℝ} (ha : ∀ i ∈ s, a i ≤ 0) (h : ∑ i ∈ s, a i = 0) :
    ∀ i ∈ s, a i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonpos ha).mp h

/-- **Positive clock** (`θ = r g - u > 0`, or any `θ ≥ 0`): every nonliteral edge of
`eq:coincident-leading` is strictly negative, so a vanishing graph sum makes every edge literal.
The class balance is not used. -/
theorem positive_clock_literal (hpos : ∀ i ∈ s, ∀ z ∈ E i \ F i ∪ F i \ E i, 0 < P i z)
    (hrng : ∀ i ∈ s, ∀ z ∈ E i \ F i ∪ F i \ E i, 1 ≤ z ∧ z ≤ u - 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∑ i ∈ s, currentLead E F P u θ i = 0) : ∀ i ∈ s, E i = F i := by
  have hneg : ∀ i ∈ s, currentLead E F P u θ i ≤ 0 := fun i hi => by
    unfold currentLead
    have h1 : 0 ≤ ∑ z ∈ E i \ F i, (z : ℝ) * P i z := Finset.sum_nonneg fun z hz => by
      have := hrng i hi z (mem_union_left _ hz)
      have := hpos i hi z (mem_union_left _ hz)
      have : (1 : ℝ) ≤ z := by exact_mod_cast (hrng i hi z (mem_union_left _ hz)).1
      positivity
    have h2 : 0 ≤ ∑ z ∈ F i \ E i, ((u : ℝ) - z + θ) * P i z := Finset.sum_nonneg fun z hz => by
      have hr := hrng i hi z (mem_union_right _ hz)
      have := hpos i hi z (mem_union_right _ hz)
      have : (z : ℝ) ≤ u - 1 := by exact_mod_cast hr.2
      have : 0 ≤ (u : ℝ) - z + θ := by linarith
      positivity
    linarith
  have h0 := each_zero_of_sum_nonpos hneg h
  intro i hi
  have hi0 := h0 i hi
  unfold currentLead at hi0
  have h1 : 0 ≤ ∑ z ∈ E i \ F i, (z : ℝ) * P i z := Finset.sum_nonneg fun z hz => by
    have := hpos i hi z (mem_union_left _ hz)
    have : (1 : ℝ) ≤ z := by exact_mod_cast (hrng i hi z (mem_union_left _ hz)).1
    positivity
  have h2 : 0 ≤ ∑ z ∈ F i \ E i, ((u : ℝ) - z + θ) * P i z := Finset.sum_nonneg fun z hz => by
    have hr := hrng i hi z (mem_union_right _ hz)
    have := hpos i hi z (mem_union_right _ hz)
    have : (z : ℝ) ≤ u - 1 := by exact_mod_cast hr.2
    have : 0 ≤ (u : ℝ) - z + θ := by linarith
    positivity
  have e1 : E i \ F i = ∅ := empty_of_sum_pos_zero (f := fun z => (z : ℝ) * P i z)
      (fun z hz => by
        have := hpos i hi z (mem_union_left _ hz)
        have : (1 : ℝ) ≤ z := by exact_mod_cast (hrng i hi z (mem_union_left _ hz)).1
        positivity) (by linarith)
  have e2 : F i \ E i = ∅ :=
    empty_of_sum_pos_zero (f := fun z => ((u : ℝ) - z + θ) * P i z) (fun z hz => by
      have hr := hrng i hi z (mem_union_right _ hz)
      have := hpos i hi z (mem_union_right _ hz)
      have : (z : ℝ) ≤ u - 1 := by exact_mod_cast hr.2
      have : 0 < (u : ℝ) - z + θ := by linarith
      positivity) (by linarith)
  exact eq_of_sdiff_empty e1 e2

/-- **Negative clock** (`θ = -R - u`, `R = r g ≥ u - 1`): by the class balance the first coherent
coefficient of every edge is at least `(R - u + 2) S_{EF} ≥ 0`, strictly positive for a nonliteral
edge, so a vanishing graph sum makes every edge literal. -/
theorem negative_clock_literal (hD : SignData s E F P u) {R : ℝ} (hR : (u : ℝ) - 1 ≤ R)
    (h : ∑ i ∈ s, currentLead E F P u (-R - u) i = 0) : ∀ i ∈ s, E i = F i := by
  -- each edge is at least `(R - u + 2) S`, with `S = ∑_{F \ E} P`
  have hlow : ∀ i ∈ s, (R - u + 2) * ∑ z ∈ F i \ E i, P i z ≤ currentLead E F P u (-R - u) i :=
    fun i hi => by
    unfold currentLead
    have hb := hD.balance i hi
    have h1 : ∑ z ∈ E i \ F i, (z : ℝ) * P i z ≤ ((u : ℝ) - 1) * ∑ z ∈ E i \ F i, P i z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have := hD.pos i hi z (mem_union_left _ hz)
      have : (z : ℝ) ≤ u - 1 := by exact_mod_cast (hD.range i hi z (mem_union_left _ hz)).2
      nlinarith
    have h2 : (1 + R) * ∑ z ∈ F i \ E i, P i z ≤
        ∑ z ∈ F i \ E i, -(((u : ℝ) - z + (-R - u)) * P i z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have := hD.pos i hi z (mem_union_right _ hz)
      have : (1 : ℝ) ≤ z := by exact_mod_cast (hD.range i hi z (mem_union_right _ hz)).1
      nlinarith
    rw [Finset.sum_neg_distrib] at h2
    rw [hb] at h1
    nlinarith
  have hS : ∀ i ∈ s, 0 ≤ ∑ z ∈ F i \ E i, P i z := fun i hi =>
    Finset.sum_nonneg fun z hz => (hD.pos i hi z (mem_union_right _ hz)).le
  have hnn : ∀ i ∈ s, 0 ≤ currentLead E F P u (-R - u) i := fun i hi =>
    le_trans (mul_nonneg (by linarith) (hS i hi)) (hlow i hi)
  have h0 : ∀ i ∈ s, currentLead E F P u (-R - u) i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
  intro i hi
  have hSz : ∑ z ∈ F i \ E i, P i z = 0 := by
    have := hlow i hi
    rw [h0 i hi] at this
    have := hS i hi
    nlinarith
  have e2 : F i \ E i = ∅ :=
    empty_of_sum_pos_zero (fun z hz => hD.pos i hi z (mem_union_right _ hz)) hSz
  have e1 : E i \ F i = ∅ :=
    empty_of_sum_pos_zero (fun z hz => hD.pos i hi z (mem_union_left _ hz))
      (by rw [hD.balance i hi]; exact hSz)
  exact eq_of_sdiff_empty e1 e2

/-- **Hall graph**: every nonliteral edge is strictly negative, the equal row counts entering
through the class balance. -/
theorem hall_literal (hD : SignData s E F P u) (h : ∑ i ∈ s, hallLead E F P i = 0) :
    ∀ i ∈ s, E i = F i := by
  have hneg : ∀ i ∈ s, hallLead E F P i ≤ 0 := fun i hi => by
    unfold hallLead
    have : 0 ≤ ∑ z ∈ F i \ E i, P i z :=
      Finset.sum_nonneg fun z hz => (hD.pos i hi z (mem_union_right _ hz)).le
    linarith
  have h0 := each_zero_of_sum_nonpos hneg h
  intro i hi
  have hSz : ∑ z ∈ F i \ E i, P i z = 0 := by
    have := h0 i hi; unfold hallLead at this; linarith
  have e2 : F i \ E i = ∅ :=
    empty_of_sum_pos_zero (fun z hz => hD.pos i hi z (mem_union_right _ hz)) hSz
  have e1 : E i \ F i = ∅ :=
    empty_of_sum_pos_zero (fun z hz => hD.pos i hi z (mem_union_left _ hz))
      (by rw [hD.balance i hi]; exact hSz)
  exact eq_of_sdiff_empty e1 e2

/-- **`eq:literal-mark-slots` from the graph sums.**  Let the slot word `B_0, …, B_L` be
`A`-periodic, `gcd (A, B) = 1`, `A + B ≤ L + 1`, and let the edges `i → i + B`, `0 ≤ i ≤ L - B`,
carry the sign data.  If one of the three graph sums of `lem:coincident-reader` vanishes at its
first coherent coefficient (positive clock `θ ≥ 0`, negative clock `θ = -R - u` with `R ≥ u - 1`,
or Hall), then the whole slot word is literal: `B_i = B_0` for every `i ≤ L`. -/
theorem literal_slots_of_graph_sum (Bs : ℕ → Finset ℤ) (P : ℕ → ℤ → ℝ) {A B L : ℕ} {u : ℤ}
    (hA : 0 < A) (hco : Nat.Coprime A B) (hAB : A + B ≤ L + 1)
    (hper : ∀ i, i + A ≤ L → Bs (i + A) = Bs i)
    (hD : SignData (Finset.range (L - B + 1)) Bs (fun i => Bs (i + B)) P u)
    (hsum : (∃ θ : ℝ, 0 ≤ θ ∧
        ∑ i ∈ Finset.range (L - B + 1), currentLead Bs (fun i => Bs (i + B)) P u θ i = 0) ∨
      (∃ R : ℝ, (u : ℝ) - 1 ≤ R ∧
        ∑ i ∈ Finset.range (L - B + 1), currentLead Bs (fun i => Bs (i + B)) P u (-R - u) i = 0) ∨
      ∑ i ∈ Finset.range (L - B + 1), hallLead Bs (fun i => Bs (i + B)) P i = 0) :
    ∀ i, i ≤ L → Bs i = Bs 0 := by
  have hlit : ∀ i ∈ Finset.range (L - B + 1), Bs i = Bs (i + B) := by
    rcases hsum with ⟨θ, hθ, h⟩ | ⟨R, hR, h⟩ | h
    · exact positive_clock_literal hD.pos hD.range hθ h
    · exact negative_clock_literal hD hR h
    · exact hall_literal hD h
  refine literal_mark_slots Bs hA hco hAB hper fun i hi => ?_
  exact (hlit i (Finset.mem_range.mpr (by omega))).symm

end Signs

section Coface

open Response HahnSeries

theorem Response.Tends.ne_zero {x : HahnSeries ℤ LamK} {a : LamK} (hx : Tends x a) (ha : a ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  have := hx 0 (by norm_num)
  rw [zero_sub, coeff_neg] at this
  apply ha
  have e : (cK a).coeff 0 = a := by
    change (HahnSeries.C a).coeff 0 = a
    rw [HahnSeries.C_apply, coeff_single_same]
  rw [e] at this
  exact neg_eq_zero.mp this

/-- **The unmasked scalar** of `lem:coincident-reader`.  At coherent unit infinity let the contact
cross kernel satisfy `K_c → K_core ≠ 0` and the balanced contact current `B_c → 0`.  Then the mixed
zero `K_c = 0` is impossible, and so is `-B_c + λ K_c = 0` for every nonzero `λ`; in particular the
negative clock `λ = 2 r g` is excluded. -/
theorem coface_clock {Kc Bc : HahnSeries ℤ LamK} {Kcore : LamK} (hK : Tends Kc Kcore)
    (hK0 : Kcore ≠ 0) (hB : Tends Bc 0) :
    Kc ≠ 0 ∧ ∀ lam : LamK, lam ≠ 0 → -Bc + cK lam * Kc ≠ 0 := by
  refine ⟨hK.ne_zero hK0, fun lam hlam => ?_⟩
  have h := hB.neg.add ((tends_const lam).mul hK)
  rw [neg_zero, zero_add] at h
  exact h.ne_zero (mul_ne_zero hlam hK0)

end Coface

end SkewRibbonPeriod
