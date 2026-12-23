/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2StripPrivatePeriod
import SkewRestorationClock.Domino.PrivateAssemble

/-!
# A witness of the hypotheses of `lem:two-input` with an interior rise

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two input orders» (`lem:two-input`).

`Domino.strip_lam_zero_sol` assumes a strip `S` with a joint period `d` of the private levels
`v ≤ d - 2` (the multiple `g ∣ d ∣ p`), a permanent rise `r` of the walk of its reduced masks, the
least joint period `M = e(T)` with `T + 2 ≤ M`, and one of the two cases of the square condition.
The rise `r = 0` always exists; here a rise `0 < r < d` exists too.

The strip: `p = 8`, input kind, selected phase `C = {2}`, prohibited phase `I = {2}`, restored seat
`s = 0` (the synthetic strip of `Comp2FixedSynthetic` with `p = 8`).  Its masks modulo `2` are
`A = {0}`, `B = {0, 1}`, a template at `d' = 2`, so the levels have period `2` and (with
`g = 2`) `e(0) = 2`; modulo `d = 4` they are `A = {0, 2}`, `B = {0, 1, 2, 3}`, with excess `2` per
period, and the walk has the rise `r = 2`.  With `T = 0`, `M = 2` the first case of the square
condition reads `2 ≤ d - 2`.

`strip_lam_zero_sol_witness`: all hypotheses of `strip_lam_zero_sol` hold at this strip with
`g = 2`, `d = 4`, `r = 2`, `T = 0`, `M = 2`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

/-- The synthetic domino strip of pitch `8`. -/
theorem exists_synthetic_strip_eight :
    ∃ S : DominoStrip LambdaField 8 jtSeries, S.C = {2} ∧ S.I = {2} ∧ (S.s : ℕ) = 0 := by
  obtain ⟨Lf, hLf⟩ := exists_padded_of_counts (m := 15) ({2, 10} : Finset (Fin 16)) {2, 10} rfl
    (fun x => le_rfl)
  obtain ⟨Lc, hLc⟩ := exists_padded_of_counts (m := 7) ({2} : Finset (Fin 8)) {2} rfl
    (fun x => le_rfl)
  obtain ⟨L, hL⟩ := exists_cyclic_of_finite (m := 7) (g := (jtSeries : LambdaField⟦X⟧))
    (C := {2}) (I := {2}) rfl hLc
  refine ⟨⟨15, by norm_num, Lf, {2, 10}, {2, 10}, hLf, by decide, L, {2}, {2}, hL, 0, by decide,
    by decide, Or.inr rfl, by decide⟩, rfl, rfl, rfl⟩

theorem stepW_nonneg_four (k : ℕ) :
    0 ≤ stepW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ) k := by
  unfold stepW
  have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize k % 4 = a at this
  interval_cases a <;> simp

theorem walk_four_mono (n : ℕ) :
    walkW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ) 3 ≤
      walkW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ) (n + 3) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have e : walkW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ) (n + 1 + 3) =
        walkW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ) (n + 3) +
          stepW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ) (n + 3) :=
      walkW_succ _ _ _ _
    have := stepW_nonneg_four (n + 3)
    rw [e]
    linarith

theorem isRise_two_four : IsRise (walkW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ)) 2 := by
  intro j hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
  have h2 : walkW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ) 2 = 1 := by
    simp [walkW, Finset.sum_range_succ, stepW]
  have h3 : walkW 4 ({0, 2} : Finset ℕ) ({0, 1, 2, 3} : Finset ℕ) 3 = 2 := by
    simp [walkW, Finset.sum_range_succ, stepW]
  have := walk_four_mono n
  omega

/-- **The hypotheses of `strip_lam_zero_sol` are satisfiable with an interior rise**: a strip of
pitch `8` with `g = 2`, `d = 4`, the joint period `d` of the levels `v ≤ 2`, a permanent rise
`r = 2` with `0 < r < d`, and `e(0) = 2`; then `T = 0`, `M = 2` meet `T + 2 ≤ M`, `T ≤ d - 2` and
`2 M - 2 + T ≤ d - 2`. -/
theorem strip_lam_zero_sol_witness :
    ∃ S : AnyStrip LambdaField 8 jtSeries,
      PrivJoint 2 4 (cycProj S.L jtSeries S.û) (((4 : ℕ) : ℤ) - 2) ∧
      IsRise (walkW 4 (StripMasks S 4).1 (StripMasks S 4).2) 2 ∧
      eLev 2 (cycProj S.L jtSeries S.û) ((0 : ℕ) : ℤ) = 2 := by
  obtain ⟨S0, hC, hI, hs⟩ := exists_synthetic_strip_eight
  set S : AnyStrip LambdaField 8 jtSeries := AnyStrip.inp S0 with hS
  have hp : 0 < 8 := by norm_num
  have hT : StripTmpl S 2 := by
    change ((S0.C.image fun k : Fin 8 => (k : ℕ) % 2) ∪ {(S0.s : ℕ) % 2}).card +
      ((Finset.univ.filter fun k : Fin 8 => k ∉ S0.I).image fun k : Fin 8 => (k : ℕ) % 2).card
        = 2 + 1
    rw [hC, hI, hs]
    decide
  have hof := offGrid_of_stripTmpl hp S (by norm_num : 2 ∣ 8) hT (4 : ℤ)
  have hJ2 : PrivJoint 2 2 (cycProj S.L jtSeries S.û) (4 : ℤ) :=
    privJoint_of_offGrid dvd_rfl le_rfl hof
  have hJ4 : PrivJoint 2 (2 * 2) (cycProj S.L jtSeries S.û) (4 : ℤ) := privJoint_mul dvd_rfl hJ2 2
  refine ⟨S, privJoint_mono (by norm_num) hJ4, ?_, ?_⟩
  · have hm : StripMasks S 4 = (({0, 2} : Finset ℕ), ({0, 1, 2, 3} : Finset ℕ)) := by
      change ((S0.C.image fun k : Fin 8 => (k : ℕ) % 4) ∪ {(S0.s : ℕ) % 4},
        (Finset.univ.filter fun k : Fin 8 => k ∉ S0.I).image fun k : Fin 8 => (k : ℕ) % 4) = _
      rw [hC, hI, hs]
      decide
    rw [hm]
    exact isRise_two_four
  · have hj : IsJoint 2 (cycProj S.L jtSeries S.û) ((0 : ℕ) : ℤ) 2 :=
      ⟨by norm_num, dvd_rfl, privJoint_mono (by norm_num) hJ2⟩
    have hne : ∃ c, IsJoint 2 (cycProj S.L jtSeries S.û) ((0 : ℕ) : ℤ) c := ⟨2, hj⟩
    obtain ⟨hpos, hg, -⟩ := eLev_mem hne
    have hle : eLev 2 (cycProj S.L jtSeries S.û) ((0 : ℕ) : ℤ) ≤ 2 := Nat.sInf_le hj
    have h2 : 2 ≤ eLev 2 (cycProj S.L jtSeries S.û) ((0 : ℕ) : ℤ) := Nat.le_of_dvd hpos hg
    omega

/-- **`strip_lam_zero_sol` applied at the witness**: for the strip of pitch `8` with `g = 2`,
`d = 4`, the rise `r = 2` (`0 < r < d`), `T = 0`, `M = 2`, there is a rotated inverse `L'` with
`Λ(1, 1) = 0` (the instance `k = j = 1 < M` of the vanishing). -/
theorem strip_lam_zero_sol_instance :
    ∃ S : AnyStrip LambdaField 8 jtSeries, ∃ L' : Matrix (Fin 8) (Fin 8) LambdaField⟦X⟧,
      lamEnt (cycProj S.L jtSeries S.û)
        (cycProj L' jtSeries (cycSig L' jtSeries ⟨0, by norm_num⟩)) 1 1 = 0 := by
  obtain ⟨S, hJ, hr, hM⟩ := strip_lam_zero_sol_witness
  obtain ⟨L', -, -, h0, -⟩ := strip_lam_zero_sol (m := 7) (by norm_num) S (g := 2) (d := 4)
    (r := 2) (by norm_num) (by norm_num) (by norm_num) hJ hr (T := 0) (M := 2) (by norm_num)
    (by norm_num) hM (Or.inl (by norm_num))
  exact ⟨S, L', h0 1 1 (by norm_num) le_rfl (by norm_num)⟩

end SkewRestorationClock.Compensation
