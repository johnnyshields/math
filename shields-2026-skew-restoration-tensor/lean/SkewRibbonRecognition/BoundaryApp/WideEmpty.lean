-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/WideEmpty.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/WideEmpty.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/WideEmpty.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.WideMixed
import SkewRibbonRecognition.BoundaryApp.ZeroClass
import SkewRibbonRecognition.BoundaryApp.WideCoprime
import SkewGluing.FoldSupplied.EmptyLift

/-!
# An empty finer under a wide upper mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" (`app:boundary`,
`rt:wide`, horizontal empty finer).

Let `E = V ∘_{EMPTY_H} J` with `J` of span `r`, carrying a legal upper mark of width `w > r` and
period `Q` with `r ∤ Q`, and put `g = gcd (r, Q)`.  The words of `E` have period `r` off the joining
residue `0`, so the upper comparisons make them constant on every nonzero class modulo `g`.  On the
class of zero, the equal sums of the two words of `J` (`zero_class_sum`) leave both words constant
with one common value `λ`, or both carry an upper charge below `r`; two such charges raise the flux
`H_i - H_{Q+i}` from at least `-1` to at least `1` at the singleton diagonal `r - 1`, where it is at
most zero.  Hence the completed words of `J` are `g`-periodic with joining value `λ`
(`empty_class_words`).  At `g ≥ 2` the empty residue fold gives a proper legal empty chart of period
`g`, lifted to `E`; at `g = 1` the inner is a row (`λ = 0`) or a column (`λ = 1`)
(`wide_empty`).

**Differs from the paper's route.**  The paper constructs the period-`g` factors from the channel
counts; here the empty residue fold of the companion gluing paper carries the construction, and
the class of zero is settled by the sum count and the flux.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner SkewGluing.FoldSupplied ResidueCycles

/-- The sum of a constant over the nonzero indices of `[0, R)`. -/
theorem sum_ite_const {R : ℕ} (hR : 1 ≤ R) (c : ℤ) :
    ∑ j ∈ Finset.range R, (if j = 0 then 0 else c) = ((R : ℤ) - 1) * c := by
  have := Finset.sum_range_succ' (fun j => if j = 0 then (0 : ℤ) else c) (R - 1)
  rw [Nat.sub_add_cancel hR] at this
  rw [this]
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, add_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast [Nat.cast_sub hR]; ring

/-- Bits on `[1, R)` summing to `(R - 1) c` with `c ∈ {0, 1}` are all `c`. -/
theorem bits_eq_of_sum {b : ℕ → ℤ} {R : ℕ} (hR1 : 1 ≤ R) {c : ℤ} (hc : c = 0 ∨ c = 1)
    (hb : ∀ j, 1 ≤ j → j < R → b j = 0 ∨ b j = 1)
    (hs : ∑ j ∈ Finset.range R, (if j = 0 then 0 else b j) = ((R : ℤ) - 1) * c) :
    ∀ j, 1 ≤ j → j < R → b j = c := by
  have hR : ∀ j ∈ Finset.range R, (if j = 0 then (0 : ℤ) else b j) ≤ if j = 0 then 0 else 1 := by
    intro j hj; rw [Finset.mem_range] at hj
    split_ifs with h
    · exact le_rfl
    · rcases hb j (by omega) hj with e | e <;> omega
  have hR' : ∀ j ∈ Finset.range R, (if j = 0 then 0 else 0 : ℤ) ≤ if j = 0 then 0 else b j := by
    intro j hj; rw [Finset.mem_range] at hj
    split_ifs with h
    · exact le_rfl
    · rcases hb j (by omega) hj with e | e <;> omega
  have hcount := sum_ite_const hR1 (1 : ℤ)
  have hzero := sum_ite_const hR1 (0 : ℤ)
  intro j hj1 hj2
  rcases hc with rfl | rfl
  · by_contra hne
    have hbj : b j = 1 := by rcases hb j hj1 hj2 with e | e <;> [exact absurd e hne; exact e]
    have hlt : ∑ j ∈ Finset.range R, (if j = 0 then (0 : ℤ) else 0) <
        ∑ j ∈ Finset.range R, (if j = 0 then 0 else b j) :=
      Finset.sum_lt_sum hR' ⟨j, Finset.mem_range.mpr hj2, by simp [show j ≠ 0 by omega, hbj]⟩
    rw [hzero, hs] at hlt; simp at hlt
  · by_contra hne
    have hbj : b j = 0 := by rcases hb j hj1 hj2 with e | e <;> [exact e; exact absurd e hne]
    have hlt : ∑ j ∈ Finset.range R, (if j = 0 then (0 : ℤ) else b j) <
        ∑ j ∈ Finset.range R, (if j = 0 then 0 else 1) :=
      Finset.sum_lt_sum hR ⟨j, Finset.mem_range.mpr hj2, by simp [show j ≠ 0 by omega, hbj]⟩
    rw [hcount, hs] at hlt; simp at hlt

variable {μ ω : MarkedInner} {V : Diagram}

/-- **The completed words of an empty finer.**  The words of `J` are constant on every nonzero
class modulo `g = gcd (r, Q)`, and on the class of zero both take one common value `λ ∈ {0, 1}`. -/
theorem empty_class_words (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hWe : μ.W = ∅)
    (hω : ω.IsLegal) (hE : ω.E = μ.compose V) (hrw : μ.period < ω.width)
    (hnd : ¬ μ.period ∣ ω.period) :
    ∃ lam : ℤ, (lam = 0 ∨ lam = 1) ∧
      (∀ x : ℕ, 1 ≤ x → x < μ.period.toNat → x % Int.gcd μ.period ω.period = 0 →
        wordA μ.E x = lam ∧ wordB μ.E x = lam) ∧
      (∀ x y : ℕ, 1 ≤ x → x < μ.period.toNat → 1 ≤ y → y < μ.period.toNat →
        x % Int.gcd μ.period ω.period = y % Int.gcd μ.period ω.period →
        x % Int.gcd μ.period ω.period ≠ 0 →
        wordA μ.E x = wordA μ.E y ∧ wordB μ.E x = wordB μ.E y) := by
  classical
  have hle : μ.IsLegalEmpty := ⟨hχ.2.2.2, hWe⟩
  have hV : IsConnectedSkew V := hχ.1
  have hJ : IsConnectedSkew μ.E := hle.1.1.1
  set r : ℕ := μ.period.toNat with hrdef
  have hq := hle.period_pos
  have hrc : ((r : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg hq.le
  have hspJ : span μ.E = r := by
    have := hle.span_eq; rw [← hrc] at this; exact_mod_cast this
  have hr2 : 2 ≤ r := by rw [← hspJ]; exact two_le_span_of_two_le_card hJ hχ.2.2.1
  set E := μ.compose V with hEdef
  set Q : ℤ := ω.period with hQdef
  set g : ℕ := Int.gcd μ.period ω.period with hgdef
  have hQpos : 0 < Q := hω.period_pos
  have hωW : ω.W.Nonempty := by
    by_contra hne
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega
  have hωl : ω.IsLegalNonempty := ⟨hω, hωW⟩
  set w : ℤ := ω.widthZ with hwdef
  have hrw' : (r : ℤ) < w := by rw [hrc]; exact hrw
  have hspω : (span E : ℤ) = Q + w := by rw [← hE]; exact hω.1.span_eq
  set L : ℕ := span E - 1 with hLdef
  have hL : (L : ℤ) = Q + w - 1 := by
    have hw1 := hωl.width_pos
    have : 1 ≤ span E := by omega
    rw [hLdef]; push_cast [this]; omega
  have hQw : Q + w - 1 ≤ (L : ℤ) := by omega
  have hEc : IsConnectedSkew E := hle.1.isConnectedSkew_compose hV
  have hr0 : 0 < r := by omega
  have hrL : (r : ℤ) ≤ L := by omega
  -- the words of `E`
  obtain ⟨pA, pB⟩ := hle.periodExcept hV
  change PeriodWords.PeriodExcept L r {0} (wordA E) at pA
  change PeriodWords.PeriodExcept L r {0} (wordB E) at pB
  have pB' : PeriodWords.PeriodExcept L r {0} (fun x => 1 - wordB E x) := by
    intro x hx hs; show 1 - wordB E x = 1 - wordB E (x + r); rw [pB x hx hs]
  have bitA : ∀ x : ℤ, 1 ≤ x → x ≤ L → wordA E x = 0 ∨ wordA E x = 1 :=
    fun x h1 h2 => Lines.wordA_bit hEc h1 (by omega)
  have bitB : ∀ x : ℤ, 1 ≤ x → x ≤ L → wordB E x = 0 ∨ wordB E x = 1 :=
    fun x h1 h2 => Lines.wordB_bit hEc h1 (by omega)
  have bitB' : ∀ x : ℤ, 1 ≤ x → x ≤ L → 1 - wordB E x = 0 ∨ 1 - wordB E x = 1 := by
    intro x h1 h2; rcases bitB x h1 h2 with h | h <;> omega
  have hupA : ∀ i, 1 ≤ i → i ≤ w - 1 → wordA E (i + Q) ≤ wordA E i := by
    intro i h1 h2; rw [← hE]; exact wordA_upper_le hωl h1 h2
  have hupB : ∀ i, 1 ≤ i → i ≤ w - 1 → wordB E i ≤ wordB E (i + Q) := by
    intro i h1 h2; rw [← hE]; exact wordB_upper_le hωl h1 h2
  have hupB' : ∀ i, 1 ≤ i → i ≤ w - 1 → 1 - wordB E (i + Q) ≤ 1 - wordB E i := by
    intro i h1 h2; have := hupB i h1 h2; omega
  have hJA : ∀ k : ℕ, 1 ≤ k → k < r → wordA μ.E k = wordA E k := fun k h1 h2 =>
    (hle.1.wordA_compose_first hV (by exact_mod_cast h1) (by omega)).symm
  have hJB : ∀ k : ℕ, 1 ≤ k → k < r → wordB μ.E k = wordB E k := fun k h1 h2 =>
    (hle.1.wordB_compose_first hV (by exact_mod_cast h1) (by omega)).symm
  have hgr : (g : ℤ) ∣ μ.period := Int.gcd_dvd_left _ _
  have hgr' : g ∣ r := by rw [← hrc] at hgr; exact_mod_cast hgr
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgr' hr0
  have hgc : Int.gcd ((r : ℕ) : ℤ) Q = g := by rw [hrc]
  -- the nonzero classes
  have nzA : ∀ x y : ℤ, 1 ≤ x → x ≤ L → 1 ≤ y → y ≤ L → x % (g : ℤ) = y % g →
      x % (g : ℤ) ≠ 0 → wordA E x = wordA E y := by
    intro x y h1 h2 h3 h4 hxy hx0
    refine eq_of_upper_le hr0 hrw'.le hQpos hQw pA hupA h1 h2 h3 h4 (by rw [hgc]; exact hxy)
      ?_ (Or.inl hrw')
    intro h hh; rw [Finset.mem_singleton] at hh; rw [hh, hgc]; simpa using fun e => hx0 e.symm
  have nzB : ∀ x y : ℤ, 1 ≤ x → x ≤ L → 1 ≤ y → y ≤ L → x % (g : ℤ) = y % g →
      x % (g : ℤ) ≠ 0 → wordB E x = wordB E y := by
    intro x y h1 h2 h3 h4 hxy hx0
    have := eq_of_upper_le hr0 hrw'.le hQpos hQw pB' hupB' h1 h2 h3 h4 (by rw [hgc]; exact hxy)
      (by intro h hh; rw [Finset.mem_singleton] at hh; rw [hh, hgc]
          simpa using fun e => hx0 e.symm) (Or.inl hrw')
    have e : 1 - wordB E x = 1 - wordB E y := this
    omega
  -- the class of zero
  have hglt : Int.gcd ((r : ℕ) : ℤ) Q < r := by
    rw [hgc]
    rcases lt_or_eq_of_le (Nat.le_of_dvd hr0 hgr') with h | h
    · exact h
    · exfalso; apply hnd; rw [← hrc, ← h]; exact Int.gcd_dvd_right _ _
  have hglt' : g < r := by rw [← hgc]; exact hglt
  set R : ℕ := r / g with hRdef
  have hRg : R * g = r := Nat.div_mul_cancel hgr'
  have hR2 : 2 ≤ R := by
    by_contra h
    have : R ≤ 1 := by omega
    have : R * g ≤ 1 * g := Nat.mul_le_mul_right g this
    omega
  -- class positions
  have hxj : ∀ x : ℤ, 1 ≤ x → x < r → x % (g : ℤ) = 0 →
      ∃ j : ℕ, 1 ≤ j ∧ j < R ∧ x = ((j * g : ℕ) : ℤ) := by
    intro x h1 h2 h3
    have e := Int.mul_ediv_add_emod x (g : ℤ)
    rw [h3, add_zero] at e
    have hq0 : 0 ≤ x / (g : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    refine ⟨(x / (g : ℤ)).toNat, ?_, ?_, ?_⟩
    · by_contra h
      have : x / (g : ℤ) = 0 := by omega
      rw [this] at e; omega
    · by_contra h
      push Not at h
      have h' : (R : ℤ) ≤ x / g := by omega
      have : (R : ℤ) * g ≤ x / g * g := by nlinarith
      have hRg' : (R : ℤ) * g = r := by exact_mod_cast hRg
      nlinarith
    · push_cast; rw [Int.toNat_of_nonneg hq0]; linarith
  have hjg : ∀ j : ℕ, 1 ≤ j → j < R → 1 ≤ j * g ∧ j * g < r ∧ ((j * g : ℕ) : ℤ) % (g : ℤ) = 0 := by
    intro j h1 h2
    refine ⟨Nat.mul_pos h1 hg0, ?_, ?_⟩
    · rw [← hRg]; exact Nat.mul_lt_mul_of_pos_right h2 hg0
    · push_cast; exact Int.mul_emod_left _ _
  -- the sum count on the class of zero
  have hbd := isBitData_of_isConnectedSkew hJ
  rw [hspJ] at hbd
  have hsum : ∑ m ∈ Finset.range (R * g - 1),
      ((fun k : ℕ => wordA μ.E k) (m + 1) - (fun k : ℕ => wordB μ.E k) (m + 1)) = 0 := by
    have h1 : 1 + ∑ m ∈ Finset.range (r - 1),
        (wordA μ.E ((m + 1 : ℕ) : ℤ) - wordB μ.E ((m + 1 : ℕ) : ℤ)) = 1 := hbd.2.2.2
    rw [hRg]; linarith
  have hcs := zero_class_sum (a := fun k : ℕ => wordA μ.E k) (b := fun k : ℕ => wordB μ.E k)
    hg0 (by omega) (fun k h1 h2 => (hbd.2.1 k h1 (by omega)).1)
    (fun k h1 h2 => (hbd.2.1 k h1 (by omega)).2) hsum (by
      intro k h1 h2 h3
      have hk : k < r := by omega
      have e1 : ((k - g : ℕ) : ℤ) = (k : ℤ) - g := by push_cast [Nat.cast_sub (by omega : g ≤ k)]; ring
      have hcl : (k : ℤ) % (g : ℤ) = ((k - g : ℕ) : ℤ) % g := by
        rw [e1, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
      have hk0 : (k : ℤ) % (g : ℤ) ≠ 0 := by exact_mod_cast h3
      show wordA μ.E k = wordA μ.E ((k - g : ℕ) : ℤ) ∧ wordB μ.E k = wordB μ.E ((k - g : ℕ) : ℤ)
      rw [hJA k (by omega) hk, hJA (k - g) (by omega) (by omega),
        hJB k (by omega) hk, hJB (k - g) (by omega) (by omega)]
      exact ⟨nzA _ _ (by omega) (by omega) (by omega) (by omega) hcl hk0,
        nzB _ _ (by omega) (by omega) (by omega) (by omega) hcl hk0⟩)
  have hsplit : ∑ j ∈ Finset.range R, (if j = 0 then 0 else
      wordA μ.E ((j * g : ℕ) : ℤ) - wordB μ.E ((j * g : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range R, (if j = 0 then 0 else wordA μ.E ((j * g : ℕ) : ℤ)) -
      ∑ j ∈ Finset.range R, (if j = 0 then 0 else wordB μ.E ((j * g : ℕ) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  rw [hsplit] at hcs
  have sum_const : ∀ (f : ℕ → ℤ) (c : ℤ), (∀ j, 1 ≤ j → j < R → f j = c) →
      ∑ j ∈ Finset.range R, (if j = 0 then 0 else f j) = ((R : ℤ) - 1) * c := by
    intro f c hf
    rw [← sum_ite_const (by omega) c]
    apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
    split_ifs with h
    · rfl
    · exact hf j (by omega) hj
  have bitJA : ∀ j, 1 ≤ j → j < R → wordA μ.E ((j * g : ℕ) : ℤ) = 0 ∨
      wordA μ.E ((j * g : ℕ) : ℤ) = 1 := fun j h1 h2 =>
    (hbd.2.1 (j * g) (hjg j h1 h2).1 (hjg j h1 h2).2.1).1
  have bitJB : ∀ j, 1 ≤ j → j < R → wordB μ.E ((j * g : ℕ) : ℤ) = 0 ∨
      wordB μ.E ((j * g : ℕ) : ℤ) = 1 := fun j h1 h2 =>
    (hbd.2.1 (j * g) (hjg j h1 h2).1 (hjg j h1 h2).2.1).2
  -- the dichotomies
  have dA := zero_class_dichotomy (f := wordA E) hr0 hrw' hQpos hQw pA hupA bitA hglt
  have dB := zero_class_dichotomy (f := fun x => 1 - wordB E x) hr0 hrw' hQpos hQw pB' hupB'
    bitB' hglt
  rw [hgc] at dA dB
  have hg1 : 1 ≤ g := hg0
  -- from constancy on `E` to constancy on `J`
  have toJA : (∀ x : ℤ, 1 ≤ x → x < r → x % (g : ℤ) = 0 → wordA E x = wordA E g) →
      ∀ j, 1 ≤ j → j < R → wordA μ.E ((j * g : ℕ) : ℤ) = wordA E g := by
    intro hc j h1 h2
    obtain ⟨a1, a2, a3⟩ := hjg j h1 h2
    rw [hJA _ a1 a2]; exact hc _ (by exact_mod_cast a1) (by exact_mod_cast a2) a3
  have toJB : (∀ x : ℤ, 1 ≤ x → x < r → x % (g : ℤ) = 0 →
      1 - wordB E x = 1 - wordB E g) →
      ∀ j, 1 ≤ j → j < R → wordB μ.E ((j * g : ℕ) : ℤ) = wordB E g := by
    intro hc j h1 h2
    obtain ⟨a1, a2, a3⟩ := hjg j h1 h2
    rw [hJB _ a1 a2]; have := hc _ (by exact_mod_cast a1) (by exact_mod_cast a2) a3; omega
  have fromJA : ∀ c : ℤ, (∀ j, 1 ≤ j → j < R → wordA μ.E ((j * g : ℕ) : ℤ) = c) →
      ∀ x : ℤ, 1 ≤ x → x < r → x % (g : ℤ) = 0 → wordA E x = wordA E g := by
    intro c hc x h1 h2 h3
    obtain ⟨j, j1, j2, rfl⟩ := hxj x h1 h2 h3
    obtain ⟨a1, a2, -⟩ := hjg j j1 j2
    obtain ⟨b1, b2, -⟩ := hjg 1 le_rfl (by omega)
    rw [Nat.one_mul] at b1 b2
    rw [← hJA _ a1 a2, ← hJA _ b1 b2, hc j j1 j2]
    have := hc 1 le_rfl (by omega); rw [Nat.one_mul] at this; rw [this]
  have fromJB : ∀ c : ℤ, (∀ j, 1 ≤ j → j < R → wordB μ.E ((j * g : ℕ) : ℤ) = c) →
      ∀ x : ℤ, 1 ≤ x → x < r → x % (g : ℤ) = 0 → 1 - wordB E x = 1 - wordB E g := by
    intro c hc x h1 h2 h3
    obtain ⟨j, j1, j2, rfl⟩ := hxj x h1 h2 h3
    obtain ⟨a1, a2, -⟩ := hjg j j1 j2
    obtain ⟨b1, b2, -⟩ := hjg 1 le_rfl (by omega)
    rw [Nat.one_mul] at b1 b2
    rw [← hJB _ a1 a2, ← hJB _ b1 b2, hc j j1 j2]
    have := hc 1 le_rfl (by omega); rw [Nat.one_mul] at this; rw [this]
  have hgE1 : 1 ≤ (g : ℤ) := by exact_mod_cast hg1
  have hgEL : (g : ℤ) ≤ L := by omega
  have bAg := bitA g hgE1 hgEL
  have bBg := bitB g hgE1 hgEL
  -- the zero class takes one common value
  obtain ⟨lam, hlam, hzA, hzB⟩ : ∃ lam : ℤ, (lam = 0 ∨ lam = 1) ∧
      (∀ j, 1 ≤ j → j < R → wordA μ.E ((j * g : ℕ) : ℤ) = lam) ∧
      (∀ j, 1 ≤ j → j < R → wordB μ.E ((j * g : ℕ) : ℤ) = lam) := by
    rcases dA with cA | ⟨ncA, a, ha1, ha2, hfa, hfaQ⟩ <;>
      rcases dB with cB | ⟨ncB, b, hb1, hb2, hfb, hfbQ⟩
    · have eA := toJA cA
      have eB := toJB cB
      rw [sum_const _ _ eA, sum_const _ _ eB] at hcs
      have hR1 : ((R : ℤ) - 1) ≠ 0 := by omega
      have : wordA E g = wordB E g := by
        have := mul_left_cancel₀ hR1 (by linarith : ((R : ℤ) - 1) * wordA E g =
          ((R : ℤ) - 1) * wordB E g)
        exact this
      exact ⟨wordA E g, bAg, eA, fun j h1 h2 => by rw [eB j h1 h2, this]⟩
    · exfalso
      have eA := toJA cA
      rw [sum_const _ _ eA] at hcs
      have hb := bits_eq_of_sum (b := fun j => wordB μ.E ((j * g : ℕ) : ℤ)) (by omega) bAg bitJB
        (by linarith)
      exact ncB (fromJB _ hb)
    · exfalso
      have eB := toJB cB
      rw [sum_const _ _ eB] at hcs
      have ha := bits_eq_of_sum (b := fun j => wordA μ.E ((j * g : ℕ) : ℤ)) (by omega) bBg bitJA
        (by linarith)
      exact ncA (fromJA _ ha)
    · exfalso
      -- two charges below `r` exceed the flux at the singleton diagonal `r - 1`
      have hmL : ∀ x y, 0 ≤ x → x ≤ y → y ≤ w - 1 → ω.dLo x ≤ ω.dLo y :=
        fun x y h0 hxy hy => (dLo_dHi_mono hωl h0 hxy hy).1
      have hmH : ∀ x y, 0 ≤ x → x ≤ y → y ≤ w - 1 → ω.dHi y ≤ ω.dHi x :=
        fun x y h0 hxy hy => (dLo_dHi_mono hωl h0 hxy hy).2
      have jA : ω.dLo a - ω.dLo (a - 1) = 1 := by
        have := dLo_step_eq ω a
        rw [hE] at this
        rw [this]; change wordA E a - wordA E (a + Q) = 1; rw [hfa, hfaQ]; norm_num
      have jB : ω.dHi (b - 1) - ω.dHi b = 1 := by
        have := dHi_step_eq ω b
        rw [hE] at this
        have e1 : 1 - wordB E b = 1 := hfb
        have e2 : 1 - wordB E (b + Q) = 0 := hfbQ
        rw [this]; change wordB E (b + Q) - wordB E b = 1; omega
      have f0 := (flux_ends hωl).1
      have p1 := hmL 0 (a - 1) le_rfl (by omega) (by omega)
      have p2 := hmL a (r - 1) (by omega) (by omega) (by omega)
      have q1 := hmH 0 (b - 1) le_rfl (by omega) (by omega)
      have q2 := hmH b (r - 1) (by omega) (by omega) (by omega)
      -- the singleton diagonal `r - 1`
      have hlast : μ.lo (μ.period - 1) = μ.hi (μ.period - 1) := by
        have := (D_ends hJ).2
        have hsp := span_eq_of_isConnectedSkew hJ
        rw [hspJ, hrc] at hsp
        unfold MarkedInner.lo MarkedInner.hi
        rw [show minContent μ.E + (μ.period - 1) = maxContent μ.E by omega]
        exact this
      have er1 : ω.lo (r - 1) = ω.hi (r - 1) := by
        obtain ⟨d1, d2⟩ := hle.1.diag_compose_first hV (j := μ.period - 1) (by omega) le_rfl
        unfold MarkedInner.lo MarkedInner.hi
        rw [hE, hrc]
        change diagLo E (minContent E + (μ.period - 1)) = diagHi E (minContent E + (μ.period - 1))
        rw [d1, d2]
        unfold MarkedInner.lo MarkedInner.hi at hlast
        rw [hlast]
      have hle' := hωl.lo_le_hi (a := r - 1 + Q) (by omega) (by omega)
      have hF : ω.dLo (r - 1) - ω.dHi (r - 1) ≤ 0 := by
        unfold MarkedInner.dLo MarkedInner.dHi
        change ω.lo (r - 1 + Q) - ω.rowShift - ω.lo (r - 1) -
          (ω.hi (r - 1 + Q) - ω.rowShift - ω.hi (r - 1)) ≤ 0
        omega
      omega
  refine ⟨lam, hlam, ?_, ?_⟩
  · intro x h1 h2 h3
    have hx : ((x : ℕ) : ℤ) % (g : ℤ) = 0 := by exact_mod_cast h3
    obtain ⟨j, j1, j2, hj⟩ := hxj x (by exact_mod_cast h1) (by exact_mod_cast h2) hx
    rw [hj]; exact ⟨hzA j j1 j2, hzB j j1 j2⟩
  · intro x y h1 h2 h3 h4 hxy hx0
    have hcl : ((x : ℕ) : ℤ) % (g : ℤ) = ((y : ℕ) : ℤ) % g := by exact_mod_cast hxy
    have hx0' : ((x : ℕ) : ℤ) % (g : ℤ) ≠ 0 := by exact_mod_cast hx0
    rw [hJA x h1 h2, hJA y h3 h4, hJB x h1 h2, hJB y h3 h4]
    exact ⟨nzA _ _ (by omega) (by omega) (by omega) (by omega) hcl hx0',
      nzB _ _ (by omega) (by omega) (by omega) (by omega) hcl hx0'⟩


/-- **`rt:wide`, horizontal empty finer, `g ≥ 2`.** -/
theorem wide_empty_gcd (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hWe : μ.W = ∅)
    (hω : ω.IsLegal) (hE : ω.E = μ.compose V) (hrw : μ.period < ω.width)
    (hnd : ¬ μ.period ∣ ω.period) (hg2' : 2 ≤ Int.gcd μ.period ω.period) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.period = Int.gcd μ.period ω.period ∧ ψ.ω.width = μ.width % Int.gcd μ.period ω.period ∧
        ψ.score < (⟨V, μ⟩ : Chart).score := by
  classical
  obtain ⟨lam, hlam, hz, hnz⟩ := empty_class_words hχ hWe hω hE hrw hnd
  have hle : μ.IsLegalEmpty := ⟨hχ.2.2.2, hWe⟩
  have hJ : IsConnectedSkew μ.E := hle.1.1.1
  set r : ℕ := μ.period.toNat with hrdef
  have hq := hle.period_pos
  have hrc : ((r : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg hq.le
  have hspJ : span μ.E = r := by
    have := hle.span_eq; rw [← hrc] at this; exact_mod_cast this
  set g : ℕ := Int.gcd μ.period ω.period with hgdef
  have hgr : (g : ℤ) ∣ μ.period := Int.gcd_dvd_left _ _
  have hgr' : g ∣ r := by rw [← hrc] at hgr; exact_mod_cast hgr
  have hr2 : 2 ≤ r := by rw [← hspJ]; exact two_le_span_of_two_le_card hJ hχ.2.2.1
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgr' (by omega)
  have hglt : g < r := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hgr') with h | h
    · exact h
    · exfalso; apply hnd; rw [← hrc, ← h]; exact Int.gcd_dvd_right _ _
  have hg2 : 2 ≤ g := hg2'
  have hA : ∀ k, g ≤ k → k < span μ.E →
      completedA μ.E lam k = completedA μ.E lam (k - g) := by
    intro k hk1 hk2
    rw [hspJ] at hk2
    have hk0 : k ≠ 0 := by omega
    unfold completedA
    rw [if_neg hk0]
    by_cases hm : k % g = 0
    · have hkg : (k - g) % g = 0 := by
        rw [Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_self, hm])]
      rw [(hz k (by omega) hk2 hm).1]
      by_cases hk3 : k - g = 0
      · rw [if_pos hk3]
      · rw [if_neg hk3, (hz (k - g) (by omega) (by omega) hkg).1]
    · have hk3 : k - g ≠ 0 := by
        intro h; apply hm; rw [show k = g by omega, Nat.mod_self]
      have hcl : k % g = (k - g) % g := by
        conv_lhs => rw [show k = (k - g) + g by omega]
        rw [Nat.add_mod_right]
      rw [if_neg hk3]
      exact (hnz k (k - g) (by omega) hk2 (by omega) (by omega) hcl hm).1
  have hB : ∀ k, g ≤ k → k < span μ.E →
      completedB μ.E lam k = completedB μ.E lam (k - g) := by
    intro k hk1 hk2
    rw [hspJ] at hk2
    have hk0 : k ≠ 0 := by omega
    unfold completedB
    rw [if_neg hk0]
    by_cases hm : k % g = 0
    · have hkg : (k - g) % g = 0 := by
        rw [Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_self, hm])]
      rw [(hz k (by omega) hk2 hm).2]
      by_cases hk3 : k - g = 0
      · rw [if_pos hk3]
      · rw [if_neg hk3, (hz (k - g) (by omega) (by omega) hkg).2]
    · have hk3 : k - g ≠ 0 := by
        intro h; apply hm; rw [show k = g by omega, Nat.mod_self]
      have hcl : k % g = (k - g) % g := by
        conv_lhs => rw [show k = (k - g) + g by omega]
        rw [Nat.add_mod_right]
      rw [if_neg hk3]
      exact (hnz k (k - g) (by omega) hk2 (by omega) (by omega) hcl hm).2
  obtain ⟨χ', -, -, -, -, -, -, -, -, -, h1, h2, -, h4, -⟩ := empty_fold_lift (χ := ⟨V, μ⟩)
    (F := μ.compose V) hχ ⟨0, by rw [SkewGluing.translate_zero]; rfl⟩ hWe hg2
    (by rw [hspJ]; exact hglt) (by rw [hspJ]; exact hgr') hlam hA hB
  have hglt' : (g : ℤ) < μ.period := by rw [← hrc]; exact_mod_cast hglt
  obtain ⟨e1, e2⟩ := fold_score hχ h1 h2 h4 hgr hglt'
  exact ⟨χ', h1, h2, h4, e1, e2⟩

/-- **`rt:wide`, horizontal empty finer.** -/
theorem wide_empty (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hWe : μ.W = ∅)
    (hω : ω.IsLegal) (hE : ω.E = μ.compose V) (hrw : μ.period < ω.width)
    (hnd : ¬ μ.period ∣ ω.period) :
    (∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.period = Int.gcd μ.period ω.period ∧ ψ.ω.width = μ.width % Int.gcd μ.period ω.period ∧
        ψ.score < (⟨V, μ⟩ : Chart).score) ∨ LineInner μ := by
  classical
  obtain ⟨lam, hlam, hz, hnz⟩ := empty_class_words hχ hWe hω hE hrw hnd
  have hle : μ.IsLegalEmpty := ⟨hχ.2.2.2, hWe⟩
  have hJ : IsConnectedSkew μ.E := hle.1.1.1
  set r : ℕ := μ.period.toNat with hrdef
  have hq := hle.period_pos
  have hrc : ((r : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg hq.le
  have hspJ : span μ.E = r := by
    have := hle.span_eq; rw [← hrc] at this; exact_mod_cast this
  set g : ℕ := Int.gcd μ.period ω.period with hgdef
  have hgr : (g : ℤ) ∣ μ.period := Int.gcd_dvd_left _ _
  have hgr' : g ∣ r := by rw [← hrc] at hgr; exact_mod_cast hgr
  have hr2 : 2 ≤ r := by rw [← hspJ]; exact two_le_span_of_two_le_card hJ hχ.2.2.1
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgr' (by omega)
  have hglt : g < r := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hgr') with h | h
    · exact h
    · exfalso; apply hnd; rw [← hrc, ← h]; exact Int.gcd_dvd_right _ _
  by_cases hg1 : g = 1
  · right
    have hall : ∀ k : ℤ, k ∈ Finset.Icc (1 : ℤ) ((r : ℤ) - 1) →
        wordA μ.E k = lam ∧ wordB μ.E k = lam := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have := hz k.toNat (by omega) (by omega) (by rw [hg1]; exact Nat.mod_one _)
      rwa [Int.toNat_of_nonneg (by omega)] at this
    rcases hlam with rfl | rfl
    · exact Or.inl (hle.isRowDiagram_of_prefix hrc hall)
    · exact Or.inr (hle.isColumnDiagram_of_prefix hrc hall)
  · exact Or.inl (wide_empty_gcd hχ hWe hω hE hrw hnd (by omega))

/-- **`rt:wide`.** -/
theorem rtWide : RtWide := by
  intro μ ω V hχ hω hE hrw hnd
  by_cases hW : μ.W.Nonempty
  · by_cases hmix : μ.case.IsMixed
    · exact Or.inl (wide_mixed hχ hmix hω hE hrw hnd)
    · exact wide_ordinary hχ hW hmix hω hE hrw.le hnd
  · exact wide_empty hχ (Finset.not_nonempty_iff_eq_empty.mp hW) hω hE hrw hnd

end SkewRibbonRecognition
