/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Formula.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.WordFacts
import SkewRestorationClock.Strip.Grid
import SkewRestorationClock.Words.Signals

/-!
# The coarse-letter strip formula

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`, `eq:strip`): `U_{A ∘ L} = γ_L l(z^p) (mod z^{mp})`.

Setting.  `ω` is a legal marked inner of pitch `p ≥ 2` with phases `(s, t)`, `A` a connected outer
of span `m`, and `R` a row outer of span `N ≥ m` (a connected outer whose column word is supported
at `0`, `hRrow`).  The input of the row strip is `γ_L = U_{R ∘ L}` (`diagU`), and the signals
`diagSignal (ω.compose R)` are the entries `U`, `V` of the row strip.  The *second sequence* of the
row strip is the entry `σ_i` of the signal of label `xPortLabel` at `i p + s`; the coarse letters
are `c_i = σ_i / σ_0` (so `c_0 = 1`), and `H_c = ∑ c_i z^i`.  A coarse input `l` is a series with
`l(0) = 1`, supported on the column flags of `A` (`hlY`), with `H_c l` vanishing at the row flags
of `A` (`hlX`): `l = U_A(c)` when the proper square of `A` is taken at the letters `c`
(`strip_formula_unitU`).

* `trial_zero`: the trial signal `G l(z^p)`, for `G` a signal of the row strip, vanishes at every
  position `1 ≤ k < mp` where the support label of `A ∘_ω E` does.  The residues that are not
  variable slots use the repetition of the inner bits and the vanishing of the row strip; the two
  variable slots read the first sequence `a_0, 0, …` and the second sequence `b_0 c_j`.
* `strip_formula`: `U_{A ∘ L}` and `γ_L l(z^p)` have the same coefficients below `mp`.  The two
  agree by the proper zero conditions and the cut of the closed word at `mp - 1`, where the height
  is that of the last outer position, one.

Not in this file: the value `χ_{A ∘ L} = α_L χ_A(c)`, the correction on the final head, and the
row and column bounds of the second paragraph of `lem:strip`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- The closed word of a composite has height one at `span A * p - 1`. -/
theorem heightB_compose_cut (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) :
    heightB (ω.compose A) (span A * p - 1) = 1 := by
  have hf' : 2 ≤ ω.period := by rw [hp]; exact_mod_cast hf
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have hpos := Words.span_pos hA
  have hmp : 1 ≤ span A * p := Nat.mul_pos hpos (by omega)
  have h1 := (hω.hwd_compose_private hf' hA (j := (span A : ℤ) - 1) (by omega)
    (by omega)).2
  have h2 : hwd A ((span A : ℤ) - 1) = 1 := by
    have := hwd_eq_heightB hA (k := span A - 1) (by omega)
    rw [heightB_pred hA] at this
    rw [← this]
    congr 1
    omega
  rw [h2] at h1
  have h3 : (((span A : ℤ) - 1) * ω.period + ω.period - 1) = ((span A * p - 1 : ℕ) : ℤ) := by
    rw [hp, Nat.cast_sub hmp]
    push_cast
    ring
  rw [h3] at h1
  rw [← hwd_eq_heightB hC (by omega)]
  exact h1

/-- **The trial signal vanishes where the support label of the composite does.**  See the module
header. -/
theorem trial_zero (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {m N : ℕ}
    (hspA : span A = m) (hspR : span R = N) (hmN : m ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l Hc : LambdaField⟦X⟧}
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hlY : ∀ j, 1 ≤ j → j < m → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < m → wordX A j = 1 → coeff j (Hc * l) = 0)
    (ℓ : Label) {k : ℕ} (hk : k < m * p)
    (h : support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ k = 0) :
    coeff k (diagSignal (ω.compose R) ℓ * gridExpand p l) = 0 := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, -, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  have hsw : s < p := by
    have : (s : ℤ) < p := by rw [← hp]; exact lt_of_le_of_lt hs1 hwp
    exact_mod_cast this
  have htw : t < p := by
    have : (t : ℤ) < p := by rw [← hp]; exact lt_of_le_of_lt ht1 hwp
    exact_mod_cast this
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < p ∧ k = j * p + r :=
    ⟨k / p, k % p, Nat.mod_lt _ hp0, by rw [mul_comm]; exact (Nat.div_add_mod k p).symm⟩
  have hmodk : (j * p + r) % p = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hj : j < m := by
    by_contra hjm
    have : m * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hRc : span (ω.compose R) = N * p + ω.width := by rw [hsR, hspR]
  have hSc : span (ω.compose A) = m * p + ω.width := by rw [hsA, hspA]
  by_cases hyp : ℓ = yPortLabel ω.case ∧ r = t
  · obtain ⟨rfl, rfl⟩ := hyp
    have hy := (compose_signals hω hp hph hA (j := j) (by omega)).1
    rw [hy] at h
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact absurd h (by simp [wordY_zero])
      · exact hj0
    rw [coeff_mul_gridExpand_first hp0 _ l j _ hr, hlY j hj1 hj h, mul_zero]
    intro i hi1 hij
    refine diagSignal_eq_zero hC' _ (by have := Nat.mul_pos (by omega : 0 < i) hp0; omega) ?_ ?_
    · have : i * p + r < N * p := by
        have : (i + 1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
        have : m * p ≤ N * p := Nat.mul_le_mul_right p hmN
        nlinarith
      omega
    · have := (compose_signals hω hp hph hR (j := i) (by omega)).1
      rw [this]
      exact hRrow i hi1 (by omega)
  · by_cases hxp : ℓ = xPortLabel ω.case ∧ r = s
    · obtain ⟨rfl, rfl⟩ := hxp
      have hx := (compose_signals hω hp hph hA (j := j) (by omega)).2
      rw [hx] at h
      have hX : wordX A j = 1 := by omega
      rw [coeff_mul_gridExpand_second hp0 _ l Hc j _ hr hσ hHc, hlX j hj hX, mul_zero]
    · have hport : (ℓ, r) ∉ portSlots ω.case s t := by
        rw [portSlots_eq_labels]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun hh => hyp hh, fun hh => hxp hh⟩
      refine coeff_mul_gridExpand_eq_zero hp0 _ l j r hr fun i hi => ?_
      have hk' : i * p + r ≤ m * p := by
        have : (i + 1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
        nlinarith
      have hmod' : (i * p + r) % p = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      have hfix := support_compose_fixed hω hp hf hph hA hR (by omega) (k := i * p + r)
        (by rw [hspA]; exact hk') ℓ (by rw [hmod']; exact hport)
      have hcls := support_compose_class hω hp hf hph hA (k := i * p + r) (k' := j * p + r)
        (by omega) (by omega) (by rw [hmod', hmodk]) ℓ (by rw [hmod']; exact hport)
      have hs0' : support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ (i * p + r) = 0 := by
        rw [← hfix, hcls, h]
      have hpos : 1 ≤ i * p + r := by
        by_contra hno
        have h0 : i * p + r = 0 := by omega
        rw [h0] at hs0'
        cases ℓ <;> simp [support, wordX_zero, wordY_zero] at hs0'
      have hNm := Nat.mul_le_mul_right p hmN
      have hij := Nat.mul_le_mul_right p hi
      exact diagSignal_eq_zero hC' ℓ hpos (by omega) hs0'

/-- **`eq:strip`: the coarse-letter strip formula.**  Let `ω` be a legal marked inner of pitch
`p ≥ 2` and phases `(s, t)`, `A` a connected outer of span `m ≥ 1`, and `R` a row outer of span
`N ≥ m`.  Let `σ_i` be the second sequence of the row strip, the coefficient of the signal of label
`xPortLabel` at `i p + s`, with `σ_0 ≠ 0`, and `H_c = ∑ (σ_i / σ_0) z^i`.  If `l` is a coarse input
(`l(0) = 1`, supported on the column flags of `A`, `H_c l` vanishing on the row flags of `A`), then
the input of `A ∘_ω E` agrees below `m p` with `γ l(z^p)`, `γ` the input of the row strip. -/
theorem strip_formula (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {m N : ℕ}
    (hspA : span A = m) (hspR : span R = N) (hmN : m ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l Hc : LambdaField⟦X⟧}
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1)
    (hlY : ∀ j, 1 ≤ j → j < m → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < m → wordX A j = 1 → coeff j (Hc * l) = 0) :
    ∀ n, n < m * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l) := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hpos := Words.span_pos hA
  have hmp : 1 ≤ m * p := by rw [← hspA]; exact Nat.mul_pos hpos hp0
  have hcut : heightB (ω.compose A) (m * p - 1) = 1 := by
    have := heightB_compose_cut hω hp hf hA
    rwa [hspA] at this
  have hSc : span (ω.compose A) = m * p + ω.width := by rw [hsA, hspA]
  have key := diagU_eq_of_cut hC (q := m * p - 1) (by omega) hcut
    (v := diagU (ω.compose R) * gridExpand p l)
    (by
      have hg : constantCoeff (gridExpand p l) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]; simp [gridExpand, hl0]
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_diagU, hg, one_mul])
    (fun k hk1 hkq hy => by
      have := trial_zero hω hp hf hph hA hR hspA hspR hmN hRrow hσ hHc hlY hlX .Y
        (k := k) (by omega) (by simpa [support] using hy)
      simpa [diagSignal] using this)
    (fun i hiq hx => by
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact absurd hx (by simp [wordX_zero])
        · exact h
      have := trial_zero hω hp hf hph hA hR hspA hspR hmN hRrow hσ hHc hlY hlX .X
        (k := i) (by omega) (by simp [support, hx])
      simpa [diagSignal, mul_assoc] using this)
  intro n hn
  exact key n (by omega)

/-- The coarse input of a proper square: `U = 1 - L_c H_c` has constant term one, is supported on
the column flags, and `H_c U` vanishes on the row flags (words of the profile). -/
theorem unitU_flags {n : ℕ} (P : Profile n) {Hc : LambdaField⟦X⟧}
    {Lc : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span P) Hc) Lc (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P))) :
    coeff 0 (unitU (Prof.span P) Lc Hc) = 1 ∧
      (∀ j, 1 ≤ j → j ≤ Prof.span P → wordY P.cells j = 0 →
        coeff j (unitU (Prof.span P) Lc Hc) = 0) ∧
      (∀ j, j < Prof.span P → wordX P.cells j = 1 →
        coeff j (Hc * unitU (Prof.span P) Lc Hc) = 0) := by
  have hS := isStripSignal_smul_unitU hLc (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_unitU _ _ (hLc.row_eq_zero 0 (Prof.properPadded_zero_notMem P))
  · intro j hj1 hjm hy
    have hjP : j < Prof.span P + 1 := by omega
    have hk0 : (⟨j, hjP⟩ : Fin (Prof.span P + 1)) ≠ 0 := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have hnot : (⟨j, hjP⟩ : Fin (Prof.span P + 1)) ∉ Finset.univ.image (Prof.properCol P) := by
      rw [mem_properCol_iff]
      rintro ⟨h1, -⟩
      have h1' : wordY P.cells j = 1 := h1
      omega
    have := hS.supp _ hk0 hnot
    simpa using this
  · intro j hjm hx
    have hjP : j < Prof.span P + 1 := by omega
    have hmem : (⟨j, hjP⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properRow P) := by
      rw [mem_properRow_iff]
      refine ⟨hx, ?_⟩
      intro e
      have := congrArg Fin.val e
      simp only [Fin.val_last] at this
      omega
    have := hS.vanish _ hmem
    simpa using this

/-- **`eq:strip`, with the coarse input `l = U_A(c)`.**  Take `l` to be the input `1 - L_c H_c` of
the proper square of `A` at the coarse letters, `L_c` a padded inverse of the selection of
`M_{H_c}` at the proper columns and rows of `A`.  Such an `L_c` exists exactly when the coarse
square is invertible at `c`. -/
theorem strip_formula_unitU (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {m N : ℕ} (hspA : span A = m) (hspR : span R = N) (hmN : m ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {Hc : LambdaField⟦X⟧}
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    {Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2))) :
    ∀ n, n < m * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) *
        gridExpand p (unitU (Prof.span (cellProfile A).2) Lc Hc)) := by
  obtain ⟨h0, hY, hX⟩ := unitU_flags (cellProfile A).2 hLc
  have hspan : Prof.span (cellProfile A).2 = m := by rw [span_cellProfile hA, hspA]
  exact strip_formula hω hp hf hph hA hR hspA hspR hmN hRrow hσ hHc h0
    (fun j hj1 hjm hy => hY j hj1 (by omega) (by rw [← wordY_cellProfile hA j]; exact hy))
    (fun j hjm hx => hX j (by omega) (by rw [← wordX_cellProfile hA j]; exact hx))

end SkewRestorationClock.Strip
