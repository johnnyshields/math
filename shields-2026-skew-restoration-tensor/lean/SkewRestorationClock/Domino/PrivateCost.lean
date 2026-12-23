/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateCost.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateRows
import SkewRestorationClock.Domino.PrivateLeast

/-!
# `lem:two-input`: the cost induction

Formalizes the frame of the cost induction in the proof of `lem:two-input` in
`shields-2026-skew-restoration-clock.tex`, case `b_* ≥ 2m - 2 + T` of `eq:private-square`.

Notation.  `P(a, c)` is the entry of `P` at output `a`, input `c`; a level `v` is output minus input
(`v = -t`); `Λ(k, j) = P(k, j) - Q_r(k, j)`; `m = e(T)` is the least joint period, a multiple of `g`,
of the private levels `v ≤ T`.  A shift `k` *preserves the level `v`* (`LevelPer`) when
`P_v(i + k) = P_v(i)` for every input `i` whose output `i + v` is off the `g`-grid.  The *cost* of a
coefficient `Λ(k, j)` tested against the level `v` is `(k - j) - t = k - j + v`; this is the paper's
`C = a - t` with `a = k - j`, and equals `i - j - l` on the row `i` and columns `j`, `l` where the
coefficient occurs in `eq:private-bracket` (`t = k + l - i`).

* `CostIH C` is the induction hypothesis "each retained nonzero coefficient `Λ(k, j)` with cost below
  `C` preserves the whole private list it tests" (`0 ≤ k ≤ b`, `g ∣ k`, `j < m`, level `v ≤ T`).
* `lam_zero_of_small`: with `CostIH C`, a coefficient with `0 < k` and `t < -T` (that is
  `k + T < j + C`) vanishes: by least period `m`, `k < j < m` moves some level `v ≤ T`, whose cost
  `k - j + v` is below `C`.
* `reduced_row`: the bracket identity of `bracket_restricted`, summed only over `t ≥ -T`.
* `CostStep` is the one step not proved here: from the reduced bracket equations at cost `C`
  on the full square (the Fourier tensor `eq:private-tensor` and its case analysis), every retained
  nonzero coefficient of cost `C` preserves the level it tests.
* `cost_induction`: `CostStep` gives `CostIH (T + 1)`.
* `lam_zero_of_le`, `lam_preserves`: the two assertions of `lem:two-input`.

Sorry-free; `CostStep` is a hypothesis, not an axiom.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The shift `k` preserves the level `v` of `M` on inputs whose output is off the `g`-grid. -/
def LevelPer (g : ℕ) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (k : ℕ) : Prop :=
  ∀ i : ℕ, ¬ (g : ℤ) ∣ ((i : ℤ) + v) → sLevel M v (i + k) = sLevel M v i

/-- `Λ(k, j) = P(k, j) - Q(k, j)`. -/
noncomputable def lamEnt (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (k j : ℕ) : LambdaField :=
  coeff k (cycApply P (X ^ j) - cycApply Q (X ^ j))

/-- `m` is the least joint period of the levels `v ≤ T` among positive multiples of `g`. -/
def LeastJoint (g m T : ℕ) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  0 < m ∧ g ∣ m ∧ PrivJoint g m P (T : ℤ) ∧
    ∀ c : ℕ, 0 < c → c < m → g ∣ c → ¬ PrivJoint g c P (T : ℤ)

theorem leastJoint_of_eLev {g T : ℕ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hne : ∃ c, IsJoint g P (T : ℤ) c) : LeastJoint g (eLev g P (T : ℤ)) T P := by
  obtain ⟨h0, hg, hJ⟩ := eLev_mem hne
  refine ⟨h0, hg, hJ, fun c hc hcm hgc hJc => ?_⟩
  have := Nat.sInf_le (show c ∈ {c | IsJoint g P (T : ℤ) c} from ⟨hc, hgc, hJc⟩)
  exact absurd hcm (not_lt.2 this)

/-- **The induction hypothesis at cost `C`**: each retained nonzero `Λ(k, j)` with `0 ≤ k ≤ b`,
`g ∣ k`, `j < m` preserves every level `v ≤ T` that it tests at cost `(k - j) + v < C`. -/
def CostIH (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g m T b : ℕ) (C : ℤ) : Prop :=
  ∀ (k j : ℕ) (v : ℤ), g ∣ k → k ≤ b → j < m → lamEnt P Q k j ≠ 0 → v ≤ T →
    (k : ℤ) - j + v < C → LevelPer g P v k

/-- **The conclusion at cost `C`**: each retained nonzero `Λ(k, j)` preserves every level `v ≤ T` it
tests at cost exactly `C`. -/
def CostConcl (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g m T b : ℕ) (C : ℤ) : Prop :=
  ∀ (k j : ℕ) (v : ℤ), g ∣ k → k ≤ b → j < m → lamEnt P Q k j ≠ 0 → v ≤ T →
    (k : ℤ) - j + v = C → LevelPer g P v k

theorem costIH_succ {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ} {C : ℤ}
    (h : CostIH P Q g m T b C) (h' : CostConcl P Q g m T b C) : CostIH P Q g m T b (C + 1) := by
  intro k j v hgk hkb hj hne hv hc
  rcases lt_or_eq_of_le (show (k : ℤ) - j + v ≤ C by omega) with hlt | heq
  · exact h k j v hgk hkb hj hne hv hlt
  · exact h' k j v hgk hkb hj hne hv heq

theorem lam_zero_of_small {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hL : LeastJoint g m T P) {C : ℤ} (hC : C ≤ T) (hIH : CostIH P Q g m T b C)
    {k j : ℕ} (hgk : g ∣ k) (hk0 : 0 < k) (hkb : k ≤ b) (hj : j < m)
    (hlt : (k : ℤ) + T < j + C) : lamEnt P Q k j = 0 := by
  by_contra hne
  have hkm : k < m := by omega
  have hnot := hL.2.2.2 k hk0 hkm hgk
  unfold PrivJoint at hnot
  push_neg at hnot
  obtain ⟨v, i, hv, hpriv, hneq⟩ := hnot
  exact hneq (hIH k j v hgk hkb hj hne hv (by omega) i hpriv)

/-- Below cost `2 - 2m` every level is beyond the upper reach, so the hypothesis is vacuous. -/
theorem costIH_base {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hp : 0 < p) (hL : LeastJoint g m T P) :
    CostIH P Q g m T b (2 - 2 * (m : ℤ)) := by
  intro k j v hgk hkb hj hne hv hc i hpriv
  have hvm : v ≤ 1 - (m : ℤ) := by omega
  have hpriv' : ¬ (g : ℤ) ∣ (((i + k : ℕ) : ℤ) + v) := by
    have := priv_shift hgk hpriv
    rwa [show ((i + k : ℕ) : ℤ) + v = (i : ℤ) + v + k by push_cast; ring]
  rw [priv_reach_zero hL.2.1 hL.1 hL.2.2.1 hvm (by omega) (i + k) hpriv',
    priv_reach_zero hL.2.1 hL.1 hL.2.2.1 hvm (by omega) i hpriv]

/-- The bracket `P(i - k, l) - P(i, l + k)` of `eq:private-bracket`, negative rows zero. -/
noncomputable def brk (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (i k l : ℕ) : LambdaField :=
  (if k ≤ i then coeff (i - k) (cycApply P (X ^ l)) else 0) - coeff i (cycApply P (X ^ (k + l)))

/-- **The bracket equation on row `i` restricted to `t ≥ -T`** (`t = k - j - C`, that is
`j + C ≤ k + T` for the first order and `l + C ≤ k + T` for the second). -/
noncomputable def ReducedRow (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g b T : ℕ) (C : ℤ)
    (j l i : ℕ) : Prop :=
  ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k),
    ((if (j : ℤ) + C ≤ k + T then lamEnt P Q k j * brk P i k l else 0) +
      (if (l : ℤ) + C ≤ k + T then lamEnt P Q k l * brk P i k j else 0)) = 0

/-- The positioned identification `eq:positioned` on the private rows `≤ b`. -/
def Positioned (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g b : ℕ) : Prop :=
  ∀ k i : ℕ, ¬ g ∣ i → i ≤ b → coeff i (cycApply P (X ^ k)) = coeff i (cycApply Q (X ^ k))

/-- **The bracket identity** `[M_{Λ e_j}, P] e_l + [M_{Λ e_l}, P] e_j = 0` on every private row
`i ≤ b`, for all columns `j`, `l` (from `bracket_identity` for a positive pulse and
`bracket_identity_zero` at pulse zero). -/
def BracketData (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g b : ℕ) : Prop :=
  ∀ (j l i : ℕ), i ≤ b → ¬ g ∣ i →
    coeff i ((cycApply P (X ^ j) - cycApply Q (X ^ j)) * cycApply P (X ^ l) -
        cycApply P ((cycApply P (X ^ j) - cycApply Q (X ^ j)) * X ^ l) +
      ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * cycApply P (X ^ j) -
        cycApply P ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * X ^ j))) = 0

/-- `BracketData` from the positioned identification, the motion formula for every positive pulse
(errors invisible at rows `≤ b`), and `motMat P 1 = motMat Q 1 = 0` for the pulse zero. -/
theorem bracketData_of_motion (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g b : ℕ}
    (hpos : Positioned P Q g b)
    (hmot : ∀ j : ℕ, 0 < j → ∃ (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
      (EP EQ : Matrix (Fin p) (Fin p) LambdaField⟦X⟧),
      matD (serDer D) P = motMat P (X ^ j) + EP ∧ matD (serDer D) Q = motMat Q (X ^ j) + EQ ∧
      (∀ i, i ≤ b → ∀ x, coeff i (cycApply EP x) = 0) ∧
      (∀ i, i ≤ b → ∀ x, coeff i (cycApply EQ x) = 0))
    (hP1 : motMat P 1 = 0) (hQ1 : motMat Q 1 = 0) : BracketData P Q g b := by
  intro j l i hib hig
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact bracket_identity_zero hp 0 hP1 hQ1 hpos hib hig
    · obtain ⟨D, EP, EQ, hP, hQ, hEP, hEQ⟩ := hmot l hl
      have := bracket_identity hp D l 0 hP hQ hEP hEQ hpos hib hig
      rw [← this]
      ring_nf
  · obtain ⟨D, EP, EQ, hP, hQ, hEP, hEQ⟩ := hmot j hj
    exact bracket_identity hp D j l hP hQ hEP hEQ hpos hib hig

theorem brk_zero_left (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (i l : ℕ) : brk P i 0 l = 0 := by
  simp [brk]

/-- **Reduction to `t ≥ -T`**, with the upper reach taken from a joint period `c` (a multiple of
`g`) of the levels `v ≤ n`.  With `CostIH C`, `C ≤ T`, the bracket identity of `bracket_restricted`
holds with the sum restricted to `t ≥ -T` on a private row `i = C + j + l`, `j, l < m`, when
`i + c ≤ j + b + 2` and `i + c ≤ l + b + 2`. -/
theorem reduced_row_gen (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b c : ℕ}
    {n : ℤ} (hL : LeastJoint g m T P) (hpos : Positioned P Q g b) (hbr : BracketData P Q g b)
    (hgc : g ∣ c) (hc : 0 < c) (hJ : PrivJoint g c P n) (hn : 1 - (c : ℤ) ≤ n)
    {C : ℤ} (hC : C ≤ T) (hIH : CostIH P Q g m T b C)
    {j l : ℕ} (hj : j < m) (hl : l < m) {i : ℕ} (hib : i ≤ b)
    (hbj : i + c ≤ j + b + 2) (hbl : i + c ≤ l + b + 2)
    (hi : (i : ℤ) = C + j + l) (hig : ¬ g ∣ i) : ReducedRow P Q g b T C j l i := by
  have hsum : ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k),
      (lamEnt P Q k j * brk P i k l + lamEnt P Q k l * brk P i k j) = 0 := by
    exact bracket_restricted hp j l hpos hgc hc hJ hn hib hig hbj hbl (hbr j l i hib hig)
  unfold ReducedRow
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_filter.1 hk
  have hkb : k ≤ b := by have := Finset.mem_range.1 hk'.1; omega
  have hgk : g ∣ k := hk'.2
  have h1 : (if (j : ℤ) + C ≤ k + T then lamEnt P Q k j * brk P i k l else 0) =
      lamEnt P Q k j * brk P i k l := by
    split_ifs with h
    · rfl
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [brk_zero_left, mul_zero]
      · rw [lam_zero_of_small hL hC hIH hgk hk0 hkb hj (by omega), zero_mul]
  have h2 : (if (l : ℤ) + C ≤ k + T then lamEnt P Q k l * brk P i k j else 0) =
      lamEnt P Q k l * brk P i k j := by
    split_ifs with h
    · rfl
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [brk_zero_left, mul_zero]
      · rw [lam_zero_of_small hL hC hIH hgk hk0 hkb hl (by omega), zero_mul]
  rw [h1, h2]

/-- **Reduction to `t ≥ -T`**, case `b ≥ 2m - 2 + T` of `eq:private-square`: the reach comes from the
period `m` itself. -/
theorem reduced_row (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hL : LeastJoint g m T P) (hpos : Positioned P Q g b) (hbr : BracketData P Q g b)
    (hb : 2 * m - 2 + T ≤ b) {C : ℤ} (hC : C ≤ T) (hIH : CostIH P Q g m T b C)
    {j l : ℕ} (hj : j < m) (hl : l < m) {i : ℕ}
    (hi : (i : ℤ) = C + j + l) (hig : ¬ g ∣ i) : ReducedRow P Q g b T C j l i :=
  reduced_row_gen hp hL hpos hbr hL.2.1 hL.1 hL.2.2.1 (by omega) hC hIH hj hl (by omega)
    (by omega) (by omega) hi hig

/-- **The tensor step** (`eq:private-tensor` and the case analysis after it), taken as a hypothesis: at
each cost `C ≤ T`, given `CostIH C` and the reduced bracket equations on the full square
`j, l < m` and every private row `i = C + j + l`, each retained nonzero coefficient of
cost `C` preserves the private level it tests. -/
def CostStep (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g m T b : ℕ) : Prop :=
  ∀ C : ℤ, C ≤ T → CostIH P Q g m T b C →
    (∀ j l i : ℕ, j < m → l < m → (i : ℤ) = C + j + l → ¬ g ∣ i →
      ReducedRow P Q g b T C j l i) → CostConcl P Q g m T b C

/-- The reduced bracket equations on the full square at cost `C`. -/
def RowsAt (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g m T b : ℕ) (C : ℤ) : Prop :=
  ∀ j l i : ℕ, j < m → l < m → (i : ℤ) = C + j + l → ¬ g ∣ i → ReducedRow P Q g b T C j l i

/-- **The cost induction**, with the full-square equations as a hypothesis: the tensor step at every
cost gives `CostIH (T + 1)`. -/
theorem cost_induction_of_rows {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hL : LeastJoint g m T P) (hp : 0 < p)
    (hrows : ∀ C : ℤ, C ≤ T → CostIH P Q g m T b C → RowsAt P Q g m T b C)
    (hstep : CostStep P Q g m T b) : CostIH P Q g m T b ((T : ℤ) + 1) := by
  have key : ∀ n : ℕ, 2 - 2 * (m : ℤ) + n ≤ T + 1 → CostIH P Q g m T b (2 - 2 * (m : ℤ) + n) := by
    intro n
    induction n with
    | zero => intro _; simpa using costIH_base hp hL
    | succ n ih =>
      intro hn
      have hih := ih (by omega)
      have hcl : CostConcl P Q g m T b (2 - 2 * (m : ℤ) + n) :=
        hstep _ (by omega) hih (hrows _ (by omega) hih)
      have := costIH_succ hih hcl
      rwa [show 2 - 2 * (m : ℤ) + n + 1 = 2 - 2 * (m : ℤ) + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hm := hL.1
  have := key ((T : ℤ) + 1 - (2 - 2 * (m : ℤ))).toNat (by omega)
  rwa [show 2 - 2 * (m : ℤ) + (((T : ℤ) + 1 - (2 - 2 * (m : ℤ))).toNat : ℤ) = T + 1 by omega] at this

/-- **The cost induction**, case `b ≥ 2m - 2 + T`. -/
theorem cost_induction (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hL : LeastJoint g m T P) (hpos : Positioned P Q g b) (hbr : BracketData P Q g b)
    (hb : 2 * m - 2 + T ≤ b) (hstep : CostStep P Q g m T b) :
    CostIH P Q g m T b ((T : ℤ) + 1) :=
  cost_induction_of_rows hL hp
    (fun C hC hIH j l i hj hl hi hig => reduced_row hp hL hpos hbr hb hC hIH hj hl hi hig) hstep

/-- **First assertion of `lem:two-input`**: `Λ(k, j) = 0` for `0 < k ≤ j < m`. -/
theorem lam_zero_of_le {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hL : LeastJoint g m T P) (hpos : Positioned P Q g b) (hb : m ≤ b)
    (hIH : CostIH P Q g m T b ((T : ℤ) + 1)) {k j : ℕ} (hk0 : 0 < k) (hkj : k ≤ j) (hj : j < m) :
    lamEnt P Q k j = 0 := by
  have hkb : k ≤ b := by omega
  by_cases hgk : g ∣ k
  · by_contra hne
    refine hL.2.2.2 k hk0 (by omega) hgk fun v i hv hpriv => ?_
    exact hIH k j v hgk hkb hj hne hv (by omega) i hpriv
  · rw [lamEnt, map_sub, hpos j k hgk hkb, sub_self]

/-- **Second assertion of `lem:two-input`**: for `0 < j < m`, a retained nonzero `Λ(k, j)` preserves
every level `v ≤ T` with `k + v ≤ T + 1`. -/
theorem lam_preserves {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b : ℕ}
    (hIH : CostIH P Q g m T b ((T : ℤ) + 1)) {k j : ℕ} (hj0 : 0 < j) (hj : j < m) (hgk : g ∣ k)
    (hkb : k ≤ b) (hne : lamEnt P Q k j ≠ 0) {v : ℤ} (hv : v ≤ T) (hkv : (k : ℤ) + v ≤ T + 1) :
    LevelPer g P v k :=
  hIH k j v hgk hkb hj hne hv (by omega)

end SkewRestorationClock.Domino
