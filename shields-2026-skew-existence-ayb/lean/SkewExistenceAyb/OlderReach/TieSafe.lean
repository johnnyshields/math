/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The safe walk at equal totals (`subsec:timed-leaf`, `eq:tie-safe`)

In units of `q`: `c` is the leading list of the second reading, a function on `ZMod N` with
`N = p / q`, odd, with least period `e = d / q` and a support site `τ` below `e`.  `T` is the
list of a grade on the sites `0 ≤ i < M N`, `M = m / p`.  A site is *safe* when its mirror is not
old active.  If `(c i + c j) T (i + j) = c i T j + c j T i` holds on safe legs, then `T` is constant
on the safe sites (`tie_safe_constant`).  Nothing is asserted at unsafe sites.
-/

namespace SkewExistenceAyb.OlderReach

variable {K : Type*} [Field K] [CharZero K]

/-- **Constancy on the safe sites at a tie** (`subsec:timed-leaf`). -/
theorem tie_safe_constant {N M e τ : ℕ} [NeZero N] (eN : e ∣ N) (M3 : 3 ≤ M)
    (c : ZMod N → K) (T : ℕ → K) (S : ℕ → Prop)
    (odd : ∀ g, c (-g) = -c g)
    (least : ∀ z, (∀ g, c (g + z) = c g) → ZMod.castHom eN (ZMod e) z = 0)
    (gen : AddSubgroup.closure {g : ZMod N | c g ≠ 0} = ⊤)
    (τe : τ < e) (first : c (τ : ZMod N) ≠ 0)
    (S0 : S 0) (safe : ∀ i : ℕ, (i : ZMod N) ≠ 0 → S i)
    (square : ∀ i j : ℕ, i + j < M * N → S i → S j →
      c (i : ZMod N) * (T j - T (i + j)) + c (j : ZMod N) * (T i - T (i + j)) = 0) :
    ∀ i : ℕ, i < M * N → S i → T i = T 0 := by
  have N0 : 0 < N := NeZero.pos N
  have τN : τ < N := lt_of_lt_of_le τe (Nat.le_of_dvd N0 eN)
  have room : 3 * N ≤ M * N := Nat.mul_le_mul_right _ M3
  have c0 : c 0 = 0 := by
    have h := odd 0
    rw [neg_zero] at h
    have : (2 : K) * c 0 = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have off : ∀ i : ℕ, c (i : ZMod N) ≠ 0 → (i : ZMod N) ≠ 0 := fun i ci h => ci (by rw [h, c0])
  -- an active leg against an inactive one
  have adv : ∀ i j : ℕ, i + j < M * N → S j → c (i : ZMod N) ≠ 0 → c (j : ZMod N) = 0 →
      T j = T (i + j) := by
    intro i j hij Sj ci cj
    have h := square i j hij (safe i (off i ci)) Sj
    rw [cj, zero_mul, add_zero] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ci)
  have active : ∀ i : ℕ, i < M * N → c (i : ZMod N) ≠ 0 → T i = T 0 := by
    intro i top ci
    have h := square i 0 (by omega) (safe i (off i ci)) S0
    rw [Nat.cast_zero, c0, zero_mul, add_zero, add_zero] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ci)).symm
  have castN : ∀ y : ℕ, ((y + N : ℕ) : ZMod N) = y := fun y => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have period : ∀ y : ℕ, y < N → (y : ZMod N) ≠ 0 → T (y + N) = T y := by
    intro y yN ny
    by_cases cy : c (y : ZMod N) = 0
    swap
    · rw [active y (by omega) cy, active (y + N) (by omega) (by rwa [castN])]
    have a := adv (τ + N) y (by omega) (safe y ny) (by rwa [castN]) cy
    have b := adv τ (y + N) (by omega) (safe _ (by rwa [castN])) first (by rwa [castN])
    rw [a, b]
    congr 1
    omega
  set B : ZMod N → Prop := fun g => g ≠ 0 ∧ T g.val ≠ T 0 with hB
  have move : ∀ x : ZMod N, c x ≠ 0 → ∀ g, B g → B (g + x) := by
    rintro x cx g ⟨g0, gT⟩
    have vg := g.val_lt
    have vx := x.val_lt
    have rep : ∀ a : ZMod N, ((a.val : ℕ) : ZMod N) = a := ZMod.natCast_zmod_val
    have cg : c g = 0 := by
      by_contra cg
      exact gT (active _ (by omega) (by rwa [rep]))
    have step := adv x.val g.val (by omega) (safe _ (by rwa [rep])) (by rwa [rep]) (by rwa [rep])
    have nz : g + x ≠ 0 := fun h => by
      have : g = -x := eq_neg_of_add_eq_zero_left h
      rw [this, odd, neg_eq_zero] at cg
      exact cx cg
    have val : T (g + x).val = T (x.val + g.val) := by
      rcases lt_or_ge (g.val + x.val) N with h | h
      · rw [ZMod.val_add_of_lt h, add_comm]
      · rw [ZMod.val_add_of_le h]
        have hc : ((g.val + x.val - N : ℕ) : ZMod N) = g + x := by
          rw [Nat.cast_sub h, Nat.cast_add, rep, rep, ZMod.natCast_self, sub_zero]
        have := period (g.val + x.val - N) (by omega) (by rwa [hc])
        rw [← this]
        congr 1
        omega
    exact ⟨nz, by rw [val, ← step]; exact gT⟩
  have level : ∀ g, ¬B g := by
    intro g Bg
    set Z : AddSubmonoid (ZMod N) :=
      { carrier := {z | ∀ g, B g → B (g + z)}
        zero_mem' := fun g hg => by rwa [add_zero]
        add_mem' := fun ha hb g hg => by
          rw [← add_assoc]
          exact hb _ (ha g hg) } with hZ
    set Z' : AddSubgroup (ZMod N) :=
      { Z with
        neg_mem' := fun {z} hz => by
          have e' : -z = (N - 1) • z := by
            rw [neg_eq_iff_add_eq_zero, ← succ_nsmul', show N - 1 + 1 = N by omega,
              nsmul_eq_mul, ZMod.natCast_self, zero_mul]
          rw [e']
          exact Z.nsmul_mem hz _ } with hZ'
    have all : (⊤ : AddSubgroup (ZMod N)) ≤ Z' := by
      rw [← gen, AddSubgroup.closure_le]
      exact fun x cx => move x cx
    have := all (AddSubgroup.mem_top (-g)) g Bg
    rw [add_neg_cancel] at this
    exact this.1 rfl
  have low : ∀ y : ℕ, y < 2 * N → (y : ZMod N) ≠ 0 → T y = T 0 := by
    have one : ∀ y : ℕ, y < N → (y : ZMod N) ≠ 0 → T y = T 0 := by
      intro y yN ny
      by_contra ne
      refine level (y : ZMod N) ⟨ny, ?_⟩
      rwa [ZMod.val_natCast_of_lt yN]
    intro y y2 ny
    rcases lt_or_ge y N with h | h
    · exact one y h ny
    have cyc : ((y - N : ℕ) : ZMod N) = y := by
      rw [Nat.cast_sub h, ZMod.natCast_self, sub_zero]
    have := period (y - N) (by omega) (by rwa [cyc])
    rw [Nat.sub_add_cancel h] at this
    rw [this]
    exact one _ (by omega) (by rwa [cyc])
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro top Si
    by_cases ni : (i : ZMod N) = 0
    · -- a safe multiple of `N` steps by `τ`
      obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff i N).1 ni
      have kM : k < M := by
        rw [mul_comm M N] at top
        exact Nat.lt_of_mul_lt_mul_left top
      have le : N * k + N ≤ M * N := by
        have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt kM)
        rw [Nat.mul_succ, mul_comm N M] at this
        exact this
      have cyc : ((τ + N * k : ℕ) : ZMod N) = τ := by rw [Nat.cast_add, ni, add_zero]
      have h := square τ (N * k) (by omega) (safe τ (off τ first)) Si
      rw [ni, c0, zero_mul, add_zero] at h
      rw [sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left first)]
      exact active _ (by omega) (by rwa [cyc])
    by_cases i2 : i < 2 * N
    · exact low i i2 ni
    by_contra ne
    have ci : c (i : ZMod N) = 0 := by
      by_contra ci
      exact ne (active i top ci)
    have shift : ∀ h : ZMod N, c h ≠ 0 → c (h + i) = c h := by
      intro h ch
      set g : ZMod N := -h with hg
      have cg : c g ≠ 0 := by rw [hg, odd]; exact neg_ne_zero.2 ch
      set j := g.val with hj
      have jN : j < N := g.val_lt
      have jg : (j : ZMod N) = g := ZMod.natCast_zmod_val g
      have ij : ((i - j : ℕ) : ZMod N) = i - g := by rw [Nat.cast_sub (by omega), jg]
      have nij : ((i - j : ℕ) : ZMod N) ≠ 0 := fun hz => by
        rw [ij, sub_eq_zero] at hz
        rw [hz] at ci
        exact cg ci
      have j0 : (j : ZMod N) ≠ 0 := by rw [jg]; exact fun hz => cg (by rw [hz, c0])
      have jpos : 0 < j := Nat.pos_of_ne_zero fun hz => j0 (by rw [hz, Nat.cast_zero])
      have Tj : T j = T 0 := active j (by omega) (by rwa [jg])
      have Tij : T (i - j) = T 0 := IH (i - j) (by omega) (by omega) (safe _ nij)
      have h' := square j (i - j) (by omega) (safe j j0) (safe _ nij)
      rw [show j + (i - j) = i by omega, jg, ij, Tj, Tij] at h'
      have : (c g + c (i - g)) * (T 0 - T i) = 0 := by linear_combination h'
      have sum := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm ne))
      have : c (i - g) = -c g := by linear_combination sum
      rw [hg, sub_neg_eq_add, add_comm, odd, neg_neg] at this
      exact this
    have iper : ∀ h : ZMod N, c (h + i) = c h := by
      intro h
      by_cases ch : c h = 0
      swap
      · exact shift h ch
      by_contra ne'
      rw [ch] at ne'
      have iter : ∀ n : ℕ, c (h + i + n * (i : ZMod N)) = c (h + i) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ, add_one_mul, ← add_assoc, shift _ (by rwa [ih]), ih]
      have := iter (N - 1)
      rw [show h + i + ((N - 1 : ℕ) : ZMod N) * (i : ZMod N) = h by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]; ring, ch] at this
      exact ne' this.symm
    have ei : e ∣ i := by
      have := least _ iper
      rwa [map_natCast, ZMod.natCast_eq_zero_iff] at this
    have iτ : i + τ < M * N := by
      obtain ⟨a, ha⟩ := ei
      obtain ⟨b, hb⟩ : e ∣ M * N := Dvd.dvd.mul_left eN M
      have ab : a < b := by
        rw [ha, hb] at top
        exact Nat.lt_of_mul_lt_mul_left top
      have := Nat.mul_le_mul_left e (Nat.succ_le_of_lt ab)
      rw [Nat.mul_succ] at this
      omega
    have cyc : c ((τ + i : ℕ) : ZMod N) = c (τ : ZMod N) := by rw [Nat.cast_add, iper]
    have h := square τ i (by omega) (safe τ (off τ first)) Si
    rw [ci, zero_mul, add_zero] at h
    apply ne
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left first)]
    exact active _ (by omega) (by rwa [cyc])

/-- The hypotheses of `tie_safe_constant` hold with a nonzero list: `N = e = 5`, `τ = 1`. -/
example : ∃ c : ZMod 5 → ℚ, (∀ g, c (-g) = -c g) ∧ c ((1 : ℕ) : ZMod 5) ≠ 0 ∧
    (∀ z : ZMod 5, (∀ g, c (g + z) = c g) → z = 0) ∧
    AddSubgroup.closure {g : ZMod 5 | c g ≠ 0} = ⊤ := by
  refine ⟨fun g => if g = 1 then 1 else if g = 4 then -1 else 0, ?_, by simp, ?_, ?_⟩
  · intro g
    fin_cases g <;> simp +decide
  · intro z h
    have h1 := h 1
    simp only [ite_true] at h1
    split_ifs at h1 with a b
    · exact add_eq_left.1 a
    · norm_num at h1
    · norm_num at h1
  · rw [eq_top_iff]
    intro x _
    have one : (1 : ZMod 5) ∈ AddSubgroup.closure
        {g : ZMod 5 | (if g = 1 then (1 : ℚ) else if g = 4 then -1 else 0) ≠ 0} :=
      AddSubgroup.subset_closure (by simp)
    have := AddSubgroup.nsmul_mem _ one x.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at this

end SkewExistenceAyb.OlderReach
