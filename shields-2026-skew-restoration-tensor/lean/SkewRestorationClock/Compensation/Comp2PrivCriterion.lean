/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PrivCriterion.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2PrivPeriods

/-!
# `prop:private-period` and `lem:two-input`: what is proved, and the statements

Formalizes `shields-2026-skew-restoration-clock.tex`, «One-sided periods of a neutral strip»
(`prop:private-period`) and «The two input orders» (`lem:two-input`).

Proved here:

* `exists_least_fixed`: from item (1) (`Cond1`) there is a smallest `g ∣ d ∣ d_*` with `e(d - 2) = d`
  (the choice `eq:private-fixed`, `b_* = d - 2`);
* `trivialReading`, `criterion_trivial`: the setting is non-vacuous (the reading with no selected phase
  inhabits `NeutralReading`), and `PrivatePeriodCriterion` holds on it (`P = 0`, template at `d = 2`).
  The criterion for a general reading is not proved here.

`TwoInputStatement` is `lem:two-input` for two integer-indexed projections `P`, `Q` (`Q = Q_r`, the
projection of the solution starting at `r`) with the positioned identity `eq:positioned` (first line)
and the private bracket identity `eq:private-bracket` (the entry-level consequence of the two motion
identities and the log relation of `eq:positioned`) as named hypotheses; its conclusion is the vanishing
`Λ(k, j) = 0` for `0 < k ≤ j < m` and the invariance of the tested lists.  It is not proved: the proof is
the cost induction with the Fourier tensor argument `eq:private-tensor`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

section Fixed

variable {K : Type*} [Zero K] {p g : ℕ} {P₀ : ℕ → ℕ → K}

theorem dstar_mem_jointPeriods {dstar v : ℕ} (hpos : 0 < dstar) (hgd : g ∣ dstar)
    (h1 : Cond1 p g dstar P₀) (hv : v ≤ dstar - 2) (hd2 : 2 ≤ dstar) :
    dstar ∈ JointPeriods p g P₀ v :=
  ⟨hpos, hgd, fun t ht => h1 t (by omega)⟩

/-- **The choice `eq:private-fixed`.**  From item (1): the least `d` with `g ∣ d ∣ d_*` and
`e(d - 2) = d` exists. -/
theorem exists_least_fixed {dstar : ℕ} (hg : 2 ≤ g) (hgd : g ∣ dstar) (hpos : 0 < dstar)
    (h1 : Cond1 p g dstar P₀) :
    ∃ d, IsLeast {d | g ∣ d ∧ d ∣ dstar ∧ eFun p g P₀ (d - 2) = d} d := by
  have hd2 : 2 ≤ dstar := le_trans hg (Nat.le_of_dvd hpos hgd)
  have hne : ∀ v, v ≤ dstar - 2 → (JointPeriods p g P₀ v).Nonempty := fun v hv =>
    ⟨dstar, dstar_mem_jointPeriods hpos hgd h1 hv hd2⟩
  obtain ⟨d, hd, hfix⟩ := exists_fixed (eFun p g P₀) dstar hd2
    (fun v v' hvv hv' => eFun_dvd_eFun hvv (hne v' hv'))
    (fun v hv => eFun_dvd (hne v hv) (dstar_mem_jointPeriods hpos hgd h1 hv hd2)) hpos
  have hex : ∃ d, g ∣ d ∧ d ∣ dstar ∧ eFun p g P₀ (d - 2) = d := by
    refine ⟨d, ?_, hd, hfix⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
    have hle : d - 2 ≤ dstar - 2 := by have := Nat.le_of_dvd hpos hd; omega
    have := g_dvd_eFun (hne _ hle)
    rwa [hfix] at this
  classical
  exact ⟨Nat.find hex, ⟨(Nat.find_spec hex), fun d hd => Nat.find_min' hex hd⟩⟩

/-- **No proper divisor is a fixed point.**  "No proper divisor `g ∣ c ∣ d` can satisfy
`e(c - 2) ∣ c`, by the same iteration from `c`." -/
theorem least_fixed_no_proper {dstar d c : ℕ} (hg : 2 ≤ g) (hgd : g ∣ dstar) (hpos : 0 < dstar)
    (h1 : Cond1 p g dstar P₀) (hleast : IsLeast {d | g ∣ d ∧ d ∣ dstar ∧ eFun p g P₀ (d - 2) = d} d)
    (hgc : g ∣ c) (hcd : c ∣ d) (hlt : c < d) : ¬ eFun p g P₀ (c - 2) ∣ c := by
  intro hec
  have hd2 : 2 ≤ dstar := le_trans hg (Nat.le_of_dvd hpos hgd)
  have hdd : d ∣ dstar := hleast.1.2.1
  have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_dvd_of_pos hdd hpos)
  have hc2 : 2 ≤ c := le_trans hg (Nat.le_of_dvd hcpos hgc)
  have hcle : c ≤ dstar := le_trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdd hpos) hcd)
    (Nat.le_of_dvd hpos hdd)
  have hne : ∀ v, v ≤ dstar - 2 → (JointPeriods p g P₀ v).Nonempty := fun v hv =>
    ⟨dstar, dstar_mem_jointPeriods hpos hgd h1 hv hd2⟩
  obtain ⟨d', hd'c, hfix⟩ := exists_fixed (eFun p g P₀) c hc2
    (fun v v' hvv hv' => eFun_dvd_eFun hvv (hne v' (by omega)))
    (fun v hv => dvd_trans (eFun_dvd_eFun hv (hne _ (by omega))) hec) hcpos
  have hgd' : g ∣ d' := by
    have hle : d' - 2 ≤ dstar - 2 := by
      have := Nat.le_of_dvd hcpos hd'c; omega
    have := g_dvd_eFun (hne _ hle)
    rwa [hfix] at this
  have hmem : d' ∈ {d | g ∣ d ∧ d ∣ dstar ∧ eFun p g P₀ (d - 2) = d} :=
    ⟨hgd', dvd_trans hd'c (dvd_trans hcd hdd), hfix⟩
  have := hleast.2 hmem
  have := Nat.le_of_dvd hcpos hd'c
  omega

end Fixed

section Counterexample

/-- The reading with no selected phase: `P = 0`. -/
noncomputable def trivialReading : NeutralReading where
  p := 2
  hp := by norm_num
  C := ∅
  I := ∅
  hC := by simp
  hI := by simp
  P := fun _ _ => 0
  spec := fun m _ => by
    refine ⟨0, 1, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · intro i hi hiC; simp [Ne.symm (show (0 : ℕ) ≠ 1 from by omega)]
        rintro rfl; exact absurd rfl hi
      · simp
      · simp
    · intro i j
      simp [projOpOf]

theorem plist_zero {K : Type*} [Zero K] (p : ℕ) (t i : ℤ) : plist p (fun _ _ : ℕ => (0 : K)) t i = 0 := by
  simp [plist, IntExt]

theorem trivialReading_listsPeriodic (g c : ℕ) (R : ℤ → Prop) :
    ListsPeriodic trivialReading.p g c trivialReading.P R := fun t _ i _ => by
  simp only [trivialReading]; rw [plist_zero, plist_zero]

theorem trivialReading_template : Template trivialReading 2 := by
  simp [Template, maskIn, maskOut, trivialReading]
  decide

/-- **The criterion on the reading with no selected phase** (`P = 0`, `p = 2`, `g = d_* = 2`): every
list vanishes, and the template exists at `d = 2` (one input bit, two output bits). -/
theorem criterion_trivial : PrivatePeriodCriterion trivialReading := by
  intro g dstar hg hgd hdp
  have hp : trivialReading.p = 2 := rfl
  rw [hp] at hdp
  have hpos : 0 < dstar := Nat.pos_of_dvd_of_pos hdp (by norm_num)
  have hle : dstar ≤ 2 := Nat.le_of_dvd (by norm_num) hdp
  have hgle : g ≤ dstar := Nat.le_of_dvd hpos hgd
  have hg2 : g = 2 := by omega
  have hd2 : dstar = 2 := by omega
  subst hg2; subst hd2
  have hL := trivialReading_listsPeriodic
  have hJ : IsLeast (JointPeriods trivialReading.p 2 trivialReading.P 0) 2 := by
    refine ⟨⟨by norm_num, dvd_rfl, hL _ _ _⟩, fun c hc => ?_⟩
    exact Nat.le_of_dvd hc.1 hc.2.1
  refine ⟨⟨fun _ => hL _ _ _, fun _ => hL _ _ _⟩, ⟨fun _ => ⟨2, dvd_rfl, dvd_rfl,
    trivialReading_template⟩, fun _ => hL _ _ _⟩, fun _ => ⟨2, ⟨⟨dvd_rfl, dvd_rfl,
    trivialReading_template⟩, fun d hd => ?_⟩, ?_, fun c hc hgc _ => Nat.le_of_dvd hc hgc⟩,
    fun d _ _ _ t i _ => ?_⟩
  · exact Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd.2.1 (by norm_num)) hd.1
  · exact hJ.csInf_eq.symm
  · simp only [trivialReading]; rw [plist_zero, plist_zero]

end Counterexample

section TwoInput

variable {K : Type*} [Field K]

/-- `Λ(k, j) = P(k, j) - Q(k, j)` on integer indices. -/
def LambdaDiff (p : ℕ) (P Q : ℕ → ℕ → K) (k j : ℤ) : K := IntExt p P k j - IntExt p Q k j

/-- **The private bracket identity** `eq:private-bracket`, summed over the outputs `0 ≤ k ≤ b_*` with
`g ∣ k` (the terms with `k > b_*` vanish for the rows `0 ≤ i ≤ b_*` in the proof):
for every private row `0 ≤ i ≤ b_*` and pulses `e_j`, `e_l`,
`Σ_k Λ(k, j) {P(i - k, l) - P(i, l + k)} + Σ_k Λ(k, l) {P(i - k, j) - P(i, j + k)} = 0`.
It is the entry-level form of `[M_{Λ e_j}, P] e_l + [M_{Λ e_l}, P] e_j = 0`, derived from the two
motion identities and the log relation of `eq:positioned`. -/
def PrivateBracket (p g bstar : ℕ) (P Q : ℕ → ℕ → K) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i ≤ bstar → ¬ (g : ℤ) ∣ i → ∀ j l : ℕ,
    ∑ k ∈ (Finset.range (bstar + 1)).filter (g ∣ ·),
        (LambdaDiff p P Q k j * (IntExt p P (i - k) l - IntExt p P i (l + k)) +
          LambdaDiff p P Q k l * (IntExt p P (i - k) j - IntExt p P i (j + k))) = 0

/-- **`lem:two-input`.**  `P` is the projection of a neutral reading and `Q` that of the solution
starting at `r`; they agree on the private rows `0 ≤ i ≤ b_*` and all columns `j ≥ 0`
(`eq:positioned`, first line); `m = e(T)` is the least joint period of the lists at `t ≥ -T`,
`T ≤ m - 2`, `b_* ≥ 2 m - 2`, and either `b_* ≥ 2m - 2 + T` or `0 < T`, `f = e(T - 1) < m`, `T < f`
(`eq:private-square`).  Then `Λ(k, j) = 0` for `0 < k ≤ j < m`, and a nonzero `Λ(k, j)` with `j > 0`,
`0 ≤ k ≤ b_*`, `g ∣ k` has the translation by `k` preserving every private list `p_t`, `t ≥ -T`,
`k - t ≤ T + 1`. -/
def TwoInputStatement (p g : ℕ) (P Q : ℕ → ℕ → K) : Prop :=
  ∀ (m T bstar : ℕ), 0 < m → (JointPeriods p g P T).Nonempty → eFun p g P T = m → T + 2 ≤ m →
    2 * m ≤ bstar + 2 →
    (2 * m + T ≤ bstar + 2 ∨ (0 < T ∧ eFun p g P (T - 1) < m ∧ T < eFun p g P (T - 1))) →
    (∀ i j : ℕ, ¬ g ∣ i → i ≤ bstar → P i j = Q i j) →
    PrivateBracket p g bstar P Q →
    (∀ k j : ℕ, 0 < k → k ≤ j → j < m → LambdaDiff p P Q k j = 0) ∧
    (∀ k j : ℕ, 0 < j → k ≤ bstar → g ∣ k → LambdaDiff p P Q k j ≠ 0 →
      ∀ t : ℤ, -(T : ℤ) ≤ t → (k : ℤ) - t ≤ T + 1 →
        ∀ i : ℤ, ¬ (g : ℤ) ∣ i → plist p P t (i + k) = plist p P t i)

end TwoInput

end SkewRestorationClock.Compensation
