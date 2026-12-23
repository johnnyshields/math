/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.OrderedFinal

/-!
# A smallest instance of the leading system

`leadData_witness`: a `LeadData ℚ 6 3 3 0 0 3` (`p = 6`, `q = 3`, `w = 3`, `h = 0`, `T = 0`,
`nmax = 3`) with `Θ y = -1, 1, 0` for `y ≡ 0, 3, ±1, ±2` and `z = bl = c = 0`.  The row list has the
one active shift `3`, `Θ` is odd about `(w + h)/2`, regular off the class `w`, and the active shift
with `p` generates `q ℤ/p ℤ`.  It shows the hypotheses of `LeadData` are satisfiable together; the
conclusions of `LeadData.classA`, `classB`, `classC` hold in it trivially.
`leadData_witness_nontrivial` is the same system with `c = Θ ≠ 0`; `c` is not `q`-periodic only on
the simultaneous class `y ≡ w ≡ T`, which the conclusions exclude, so the instance exercises the
leading equations with a nonzero unknown list.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

/-- The row list of the smallest instance: `-1` at `0`, `1` at `3`, `0` elsewhere (mod `6`). -/
def witnessΘ (y : ℤ) : ℚ := if y % 6 = 0 then -1 else if y % 6 = 3 then 1 else 0

theorem witnessΘ_add_six (y : ℤ) : witnessΘ (y + 6) = witnessΘ y := by
  unfold witnessΘ
  have : (y + 6) % 6 = y % 6 := by omega
  rw [this]

theorem leadData_witness :
    LeadData ℚ 6 3 3 0 0 3 witnessΘ (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  hp := by norm_num
  hqp := by norm_num
  hq2 := by norm_num
  hqlt := by norm_num
  hh := by norm_num
  hT := by norm_num
  hw := by norm_num
  hhw := by decide
  hΘp := witnessΘ_add_six
  hzp := fun _ => rfl
  hblp := fun _ => rfl
  hcp := fun _ => rfl
  hΘreg := by
    intro y hy
    have h3 : y % 3 ≠ 0 := by
      intro h
      apply hy
      simp only [Int.ModEq, Nat.cast_ofNat]
      omega
    unfold witnessΘ
    have e1 : (y + 3) % 6 ≠ 0 := by omega
    have e2 : (y + 3) % 6 ≠ 3 := by omega
    have e3 : y % 6 ≠ 0 := by omega
    have e4 : y % 6 ≠ 3 := by omega
    simp [e1, e2, e3, e4]
  hzreg := fun _ _ => rfl
  hblreg := fun _ _ => rfl
  hΘrefl := by
    intro a b hab
    have h1 : (a + b) % 6 = 3 := by
      have := hab
      simp only [Int.ModEq] at this
      omega
    unfold witnessΘ
    split_ifs <;> first | omega | norm_num
  hzrefl := fun _ _ _ => by simp
  hblrefl := fun _ _ _ => by simp
  hΘlow := fun y hy => by omega
  hzlow := fun _ _ => rfl
  hbllow := fun _ _ => rfl
  hclow := fun _ _ => rfl
  hhq := by norm_num
  hqn := by norm_num
  eq := by
    intro n hn hnp
    refine ⟨fun _ => 0, fun _ => rfl, fun j _ => ?_, fun _ _ _ => rfl⟩
    simp [leadExpr]
  gen := by
    classical
    have h3 : (insert 6 ({3} : Finset ℕ)).gcd id = 3 := by decide
    convert h3 using 3
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, _⟩
      omega
    · rintro rfl
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
      simp [witnessΘ]
  shift := by
    intro x hx0 hxp hxq _
    omega
  unav := by
    intro x hx0 hxp hxq _
    omega

/-- The leading expression of the smallest instance with `c = Θ`, `z = bl = 0`. -/
def witnessG (n : ℕ) (j : ℤ) : ℚ :=
  leadExpr witnessΘ (fun _ => 0) (fun _ => 0) witnessΘ ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ)
    (((0 : ℕ) : ℤ) + n) j

/-- **A nontrivial instance** (`c = Θ ≠ 0`, not `q`-periodic on the class `w`): the leading
equations hold with `G` the leading expression itself. -/
theorem leadData_witness_nontrivial :
    LeadData ℚ 6 3 3 0 0 3 witnessΘ (fun _ => 0) (fun _ => 0) witnessΘ where
  hp := by norm_num
  hqp := by norm_num
  hq2 := by norm_num
  hqlt := by norm_num
  hh := by norm_num
  hT := by norm_num
  hw := by norm_num
  hhw := by decide
  hΘp := witnessΘ_add_six
  hzp := fun _ => rfl
  hblp := fun _ => rfl
  hcp := witnessΘ_add_six
  hΘreg := leadData_witness.hΘreg
  hzreg := fun _ _ => rfl
  hblreg := fun _ _ => rfl
  hΘrefl := leadData_witness.hΘrefl
  hzrefl := fun _ _ _ => by simp
  hblrefl := fun _ _ _ => by simp
  hΘlow := fun y hy => by omega
  hzlow := fun _ _ => rfl
  hbllow := fun _ _ => rfl
  hclow := fun y hy => by omega
  hhq := by norm_num
  hqn := by norm_num
  eq := by
    intro n hn hnp
    refine ⟨fun j => witnessG n (j % 6), fun y => by simp only; congr 1; omega, fun j hj => ?_, ?_⟩
    · have : ((j : ℕ) : ℤ) % 6 = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
      simp only [this]; rfl
    · intro j hj1 hj2
      have hj : j % 3 ≠ 0 := by
        intro h0
        apply hj1
        refine ⟨?_, ?_⟩
        · have : (3 : ℤ) ∣ j := Int.dvd_of_emod_eq_zero h0
          have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd j 3).mpr this
          have h3' : (j : ZMod 3) = 0 := by simpa using h3
          rw [h3']
          decide
        · rfl
      simp only
      have hc : j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
      have hn' : n ≤ 3 := hn
      rcases hc with h6 | h6 | h6 | h6 <;>
      · have e : (j + (3 : ℕ)) % 6 = ((j % 6 + 3) % 6) := by omega
        rw [e, h6]
        interval_cases n <;> simp [witnessG, leadExpr, witnessΘ]
  gen := leadData_witness.gen
  shift := leadData_witness.shift
  unav := leadData_witness.unav

end SkewRestorationClock.Domino
