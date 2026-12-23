/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateCost2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateCost

/-!
# `lem:two-input`: the cost induction, second case of `eq:private-square`

Formalizes the extension of the reduced bracket equations to the fourth corner of the square in
the proof of `lem:two-input` in `shields-2026-skew-restoration-clock.tex`: "In the second case only
`t = -T` need fail to have period `f`. ... A nonzero increment therefore requires `f ≤ k ≤ m - f`,
`j = k + T - C < m - C`. But `j + l + C > b_* ≥ 2m - 2` requires both columns at least `m - C`. ...
Write `j', l'` for their reductions modulo `f`. The other three corners fit ... Thus
`B(j,l) = B(j',l) + B(j,l') - B(j',l') = 0`."

Here `f = e(T - 1) < m`, `T < f`, `T ≥ 1`, `b ≥ 2m - 2`.

* `brk_eq`: `P(i-k, l) - P(i, l+k)` is the increment of the level `v = i - k - l` by `k`.
* `brk_translate_mul`: levels `v ≤ T - 1` have period `f`, so the bracket is unchanged under
  `(i, l) ↦ (i + f s, l + f s)`.
* `lam_brk_level_T`: the level-`T` term vanishes for `j < f` or `j + C ≥ m`.
* `B1_replace`: the first-order sum is unchanged under `l ↦ l - f s` for such `j`.
* `rowsAt_case2`: the reduced equations on the full square.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem sLevel_neg_zero (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {v : ℤ} {c : ℕ}
    (h : (c : ℤ) + v < 0) : sLevel M v c = 0 := by
  unfold sLevel
  rw [if_neg]
  have : (c % p : ℕ) ≤ c := Nat.mod_le c p
  omega

/-- The bracket is the increment of the level `v = i - k - l` by `k`. -/
theorem brk_eq (hp : 0 < p) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (i k l : ℕ) :
    brk P i k l = sLevel P ((i : ℤ) - k - l) l - sLevel P ((i : ℤ) - k - l) (l + k) := by
  unfold brk
  congr 1
  · split_ifs with h
    · rw [coeff_cycApply_monomial hp]
      congr 1
      push_cast [Nat.cast_sub h]
      ring
    · rw [sLevel_neg_zero]
      omega
  · rw [add_comm k l, coeff_cycApply_monomial hp]
    congr 1
    push_cast
    ring

theorem brk_translate (hp : 0 < p) {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g f : ℕ} {n : ℤ}
    (hgf : g ∣ f) (hJ : PrivJoint g f P n) {i k l : ℕ} (hgk : g ∣ k) (hig : ¬ g ∣ i)
    (hv : (i : ℤ) - k - l ≤ n) : brk P (i + f) k (l + f) = brk P i k l := by
  rw [brk_eq hp, brk_eq hp]
  have hv' : ((i + f : ℕ) : ℤ) - k - ((l + f : ℕ) : ℤ) = (i : ℤ) - k - l := by push_cast; ring
  rw [hv']
  have p1 : ¬ (g : ℤ) ∣ ((l : ℤ) + ((i : ℤ) - k - l)) := by
    rw [show (l : ℤ) + ((i : ℤ) - k - l) = i - k by ring]
    intro h
    apply hig
    have : (g : ℤ) ∣ (i : ℤ) := by
      have h2 := dvd_add h (Int.natCast_dvd_natCast.2 hgk)
      simpa using h2
    exact Int.natCast_dvd_natCast.1 this
  have p2 : ¬ (g : ℤ) ∣ (((l + k : ℕ) : ℤ) + ((i : ℤ) - k - l)) := by
    rw [show (((l + k : ℕ) : ℤ) + ((i : ℤ) - k - l)) = i by push_cast; ring]
    exact fun h => hig (Int.natCast_dvd_natCast.1 h)
  rw [hJ _ l hv p1, show l + f + k = (l + k) + f by ring, hJ _ (l + k) hv p2]

theorem brk_translate_mul (hp : 0 < p) {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g f : ℕ} {n : ℤ}
    (hgf : g ∣ f) (hJ : PrivJoint g f P n) {i k l : ℕ} (hgk : g ∣ k) (hig : ¬ g ∣ i)
    (hv : (i : ℤ) - k - l ≤ n) (s : ℕ) : brk P (i + f * s) k (l + f * s) = brk P i k l := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show i + f * (s + 1) = (i + f * s) + f by ring, show l + f * (s + 1) = (l + f * s) + f by ring]
    have hig' : ¬ g ∣ (i + f * s) := fun h =>
      hig ((Nat.dvd_add_left (dvd_mul_of_dvd_left hgf s)).1 h)
    rw [brk_translate hp hgf hJ hgk hig' (by push_cast; linarith), ih]

/-- `B1 J c i`: the first-order sum of the reduced bracket on row `i`, columns `J` (pulse) and `c`. -/
noncomputable def B1 (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g b T : ℕ) (C : ℤ)
    (J c i : ℕ) : LambdaField :=
  ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k),
    (if (J : ℤ) + C ≤ k + T then lamEnt P Q k J * brk P i k c else 0)

theorem reducedRow_iff {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g b T : ℕ} {C : ℤ}
    {j l i : ℕ} :
    ReducedRow P Q g b T C j l i ↔ B1 P Q g b T C j l i + B1 P Q g b T C l j i = 0 := by
  unfold ReducedRow B1
  rw [Finset.sum_add_distrib]

/-- **The level-`T` term vanishes** for `J < f` or `J + C ≥ m`. -/
theorem lam_brk_level_T {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b f : ℕ}
    (hL : LeastJoint g m T P) (hT1 : 1 ≤ T) (hfe : eLev g P ((T : ℤ) - 1) = f) (hTf : T < f)
    (hfm : f ∣ m) {C : ℤ} (hC : C ≤ T) (hIH : CostIH P Q g m T b C) {J : ℕ} (hJ : J < m)
    (hJc : J < f ∨ (m : ℤ) ≤ J + C) {k : ℕ} (hgk : g ∣ k) (hkb : k ≤ b)
    (hkT : (k : ℤ) + T = J + C) (i c : ℕ) : lamEnt P Q k J * brk P i k c = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [brk_zero_left, mul_zero]
  by_cases hne : lamEnt P Q k J = 0
  · rw [hne, zero_mul]
  exfalso
  have hnef : ∃ c, IsJoint g P ((T : ℤ) - 1) c :=
    ⟨m, hL.1, hL.2.1, privJoint_mono (by omega) hL.2.2.1⟩
  have hfk : f ∣ k := by
    by_contra hfk
    have hnot : ¬ PrivJoint g k P ((T : ℤ) - 1) := fun hJk => by
      have := eLev_dvd hnef (show IsJoint g P ((T : ℤ) - 1) k from ⟨hk0, hgk, hJk⟩)
      rw [hfe] at this
      exact hfk this
    unfold PrivJoint at hnot
    push_neg at hnot
    obtain ⟨v, i', hv, hpriv, hneq⟩ := hnot
    exact hneq (hIH k J v hgk hkb hJ hne (by omega) (by omega) i' hpriv)
  have hkJ : k ≤ J := by omega
  have hkm : k < m := by omega
  rcases hJc with hJf | hJm
  · have := Nat.le_of_dvd hk0 hfk
    omega
  · obtain ⟨q, hq⟩ := hfm
    obtain ⟨r, hr⟩ := hfk
    have hf0 : 0 < f := by omega
    have : k + f ≤ m := by
      have h1 : r < q := by
        by_contra h
        push_neg at h
        have : f * q ≤ f * r := Nat.mul_le_mul_left f h
        omega
      have : f * (r + 1) ≤ f * q := Nat.mul_le_mul_left f h1
      nlinarith
    omega

/-- **Column replacement**: the first-order sum is unchanged under `(i, c) ↦ (i + f s, c + f s)`
(`c ↦ c + f s` with the row `i = C + J + c`), for a pulse `J < f` or `J + C ≥ m`. -/
theorem B1_replace (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b f : ℕ}
    (hL : LeastJoint g m T P) (hT1 : 1 ≤ T) (hfe : eLev g P ((T : ℤ) - 1) = f) (hTf : T < f)
    (hfm : f ∣ m) (hgf : g ∣ f) (hJf : PrivJoint g f P ((T : ℤ) - 1)) {C : ℤ} (hC : C ≤ T)
    (hIH : CostIH P Q g m T b C) {J : ℕ} (hJ : J < m) (hJc : J < f ∨ (m : ℤ) ≤ J + C)
    {c i : ℕ} (hi : (i : ℤ) = C + J + c) (hig : ¬ g ∣ i) (s : ℕ) :
    B1 P Q g b T C J (c + f * s) (i + f * s) = B1 P Q g b T C J c i := by
  unfold B1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_filter.1 hk
  have hkb : k ≤ b := by have := Finset.mem_range.1 hk'.1; omega
  have hgk : g ∣ k := hk'.2
  split_ifs with hcond
  · by_cases heq : (k : ℤ) + T = J + C
    · rw [lam_brk_level_T hL hT1 hfe hTf hfm hC hIH hJ hJc hgk hkb heq,
        lam_brk_level_T hL hT1 hfe hTf hfm hC hIH hJ hJc hgk hkb heq]
    · rw [brk_translate_mul hp hgf hJf hgk hig (by omega) s]
  · rfl

/-- **The reduced equations on the full square, second case of `eq:private-square`**
(`T ≥ 1`, `f = e(T - 1) < m`, `T < f`, `b ≥ 2m - 2`).  On a row beyond `b` both columns are at
least `m - C`; the corners with one column reduced modulo `f` fit below `b`. -/
theorem rowsAt_case2 (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b f : ℕ}
    (hL : LeastJoint g m T P) (hpos : Positioned P Q g b) (hbr : BracketData P Q g b)
    (hT1 : 1 ≤ T) (hfe : eLev g P ((T : ℤ) - 1) = f) (hTf : T < f) (hfm' : f < m)
    (hb : 2 * m - 2 ≤ b) {C : ℤ} (hC : C ≤ T) (hIH : CostIH P Q g m T b C) :
    RowsAt P Q g m T b C := by
  have hnef : ∃ c, IsJoint g P ((T : ℤ) - 1) c :=
    ⟨m, hL.1, hL.2.1, privJoint_mono (by omega) hL.2.2.1⟩
  have hmem := eLev_mem hnef
  rw [hfe] at hmem
  obtain ⟨hf0, hgf, hJf⟩ := hmem
  have hfm : f ∣ m := by
    have := eLev_dvd hnef (show IsJoint g P ((T : ℤ) - 1) m from
      ⟨hL.1, hL.2.1, privJoint_mono (by omega) hL.2.2.1⟩)
    rwa [hfe] at this
  have h2f : 2 * f ≤ m := by
    obtain ⟨q, hq⟩ := hfm
    have hq2 : 2 ≤ q := by
      by_contra h
      push_neg at h
      interval_cases q <;> omega
    nlinarith
  have hdirect : ∀ J L i : ℕ, J < m → L < m → i ≤ b → (i : ℤ) = C + J + L → ¬ g ∣ i →
      ReducedRow P Q g b T C J L i := fun J L i hJ hL' hib hi hig =>
    reduced_row_gen hp hL hpos hbr hgf hf0 hJf (by omega) hC hIH hJ hL' hib (by omega) (by omega)
      hi hig
  intro j l i hjm hlm hi hig
  by_cases hib : i ≤ b
  · exact hdirect j l i hjm hlm hib hi hig
  push_neg at hib
  have hjC : (m : ℤ) ≤ j + C := by omega
  have hlC : (m : ℤ) ≤ l + C := by omega
  obtain ⟨j', sj, hj, hj'f⟩ : ∃ j' sj, j = j' + f * sj ∧ j' < f :=
    ⟨j % f, j / f, (Nat.mod_add_div j f).symm, Nat.mod_lt _ hf0⟩
  obtain ⟨l', sl, hl, hl'f⟩ : ∃ l' sl, l = l' + f * sl ∧ l' < f :=
    ⟨l % f, l / f, (Nat.mod_add_div l f).symm, Nat.mod_lt _ hf0⟩
  obtain ⟨u, hu⟩ : ∃ u, u = f * sj := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = f * sl := ⟨_, rfl⟩
  rw [← hu] at hj
  rw [← hw] at hl
  have hgu : g ∣ u := by rw [hu]; exact dvd_mul_of_dvd_left hgf sj
  have hgw : g ∣ w := by rw [hw]; exact dvd_mul_of_dvd_left hgf sl
  have hC1 : 1 ≤ C := by omega
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ + u = i := ⟨i - u, by omega⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i₂, i₂ + w = i := ⟨i - w, by omega⟩
  obtain ⟨i₃, hi₃⟩ : ∃ i₃, i₃ + w = i₁ := ⟨i₁ - w, by omega⟩
  have hi₃' : i₃ + u = i₂ := by omega
  have hi₁z : (i₁ : ℤ) = C + j' + l := by omega
  have hi₂z : (i₂ : ℤ) = C + j + l' := by omega
  have hi₃z : (i₃ : ℤ) = C + j' + l' := by omega
  have hg1 : ¬ g ∣ i₁ := fun h => hig (by rw [← hi₁]; exact dvd_add h hgu)
  have hg2 : ¬ g ∣ i₂ := fun h => hig (by rw [← hi₂]; exact dvd_add h hgw)
  have hg3 : ¬ g ∣ i₃ := fun h => hg1 (by rw [← hi₃]; exact dvd_add h hgw)
  have R1 := reducedRow_iff.1 (hdirect j' l i₁ (by omega) hlm (by omega) hi₁z hg1)
  have R2 := reducedRow_iff.1 (hdirect j l' i₂ hjm (by omega) (by omega) hi₂z hg2)
  have R3 := reducedRow_iff.1 (hdirect j' l' i₃ (by omega) (by omega) (by omega) hi₃z hg3)
  have e1 := B1_replace hp hL hT1 hfe hTf hfm hgf hJf hC hIH hjm (Or.inr hjC)
    (c := l') (i := i₂) hi₂z hg2 sl
  have e2 := B1_replace hp hL hT1 hfe hTf hfm hgf hJf hC hIH hlm (Or.inr hlC)
    (c := j') (i := i₁) (by omega) hg1 sj
  have e3 := B1_replace hp hL hT1 hfe hTf hfm hgf hJf hC hIH (show j' < m by omega) (Or.inl hj'f)
    (c := l') (i := i₃) hi₃z hg3 sl
  have e4 := B1_replace hp hL hT1 hfe hTf hfm hgf hJf hC hIH (show l' < m by omega) (Or.inl hl'f)
    (c := j') (i := i₃) (by omega) hg3 sj
  rw [← hw, hi₂, ← hl] at e1
  rw [← hu, hi₁, ← hj] at e2
  rw [← hw, hi₃, ← hl] at e3
  rw [← hu, hi₃', ← hj] at e4
  rw [reducedRow_iff]
  rw [e1, e2]
  linear_combination R1 + R2 - R3 - e3 - e4

/-- **The cost induction**, second case of `eq:private-square`. -/
theorem cost_induction_case2 (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g m T b f : ℕ} (hL : LeastJoint g m T P) (hpos : Positioned P Q g b)
    (hbr : BracketData P Q g b) (hT1 : 1 ≤ T) (hfe : eLev g P ((T : ℤ) - 1) = f) (hTf : T < f)
    (hfm' : f < m) (hb : 2 * m - 2 ≤ b) (hstep : CostStep P Q g m T b) :
    CostIH P Q g m T b ((T : ℤ) + 1) :=
  cost_induction_of_rows hL hp
    (fun C hC hIH => rowsAt_case2 hp hL hpos hbr hT1 hfe hTf hfm' hb hC hIH) hstep

/-- The first case of `eq:private-square` for `b_* = d - 2` when `3m ≤ d`. -/
theorem bstar_range_of_three_m {d m T : ℕ} (h3 : 3 * m ≤ d) (hT : T + 2 ≤ m) :
    2 * m - 2 + T ≤ d - 2 := by
  omega

end SkewRestorationClock.Domino
