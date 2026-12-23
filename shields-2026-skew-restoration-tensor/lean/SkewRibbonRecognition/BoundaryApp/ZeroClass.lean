-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/ZeroClass.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/ZeroClass.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/ZeroClass.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.CoprimeCycle

/-!
# The residue class of the joining positions

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" (`app:boundary`,
`rt:wide`, horizontal empty finer): the joining class of an empty finer under a wide upper mark.

For a word of period `r` off the residue `0`, the class of zero modulo `g = gcd (r, Q)` is one
addition-by-`Q` cycle punctured at `0`, the path `node r Q 0 k`, `1 ≤ k < r / g`
(`node0_ne`, `node0_surj`).  Along it the upper comparisons make the word monotone, so the word is
constant on the class or carries an upper charge there (`zero_class_dichotomy`).
`zero_class_sum` is the height count: for two bit words of equal sums on a period `R g` that repeat
with step `g` off the class of zero, the class of zero carries equal sums as well.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

namespace ResidueCycles

variable {r : ℕ} {Q : ℤ}

theorem node0_ne (hr : 0 < r) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k * Int.gcd r Q < r) :
    node r Q 0 k ≠ 0 := by
  intro h
  unfold node at h
  rw [zero_add] at h
  have h1 : (r : ℤ) ∣ (k : ℤ) * Q := Int.dvd_of_emod_eq_zero h
  have h2 : (r : ℤ) ∣ (k : ℤ) * r := Dvd.intro_left _ rfl
  have h3 := Int.dvd_gcd h1 h2
  rw [Int.gcd_mul_left, Int.gcd_comm] at h3
  simp only [Int.natAbs_natCast] at h3
  have h4 : r ∣ k * Int.gcd r Q := by exact_mod_cast h3
  have h5 : 0 < k * Int.gcd r Q := by
    have : 0 < Int.gcd (r : ℤ) Q := Int.gcd_pos_of_ne_zero_left _ (by omega)
    positivity
  have := Nat.le_of_dvd h5 h4
  omega

theorem node0_surj (hr : 0 < r) {ρ : ℤ} (h1 : 1 ≤ ρ) (h2 : ρ < r)
    (hg : ρ % (Int.gcd r Q : ℤ) = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k * Int.gcd r Q < r ∧ node r Q 0 k = ρ := by
  set g := Int.gcd (r : ℤ) Q with hgdef
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have hgr : (g : ℤ) ∣ r := Int.gcd_dvd_left _ _
  have hgQ : (g : ℤ) ∣ Q := Int.gcd_dvd_right _ _
  have hgr' : g ∣ r := by exact_mod_cast hgr
  obtain ⟨m, hm⟩ := hgr'
  obtain ⟨q', hq'⟩ := hgQ
  obtain ⟨k0, hk0⟩ := exists_steps (Q := Q) (ρ := 0) hr (by omega) h2 (by rw [hg]; simp)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; omega
    · exact h
  refine ⟨k0 % m, ?_, ?_, ?_⟩
  · by_contra hk
    have hk' : k0 % m = 0 := by omega
    have hd : m ∣ k0 := Nat.dvd_of_mod_eq_zero hk'
    obtain ⟨c, hc⟩ := hd
    rw [zero_add, hc] at hk0
    have : ((m * c : ℕ) : ℤ) * Q = r * (c * q') := by
      rw [hq']; push_cast; rw [hm]; push_cast; ring
    rw [this, Int.mul_emod_right] at hk0
    omega
  · have := Nat.mod_lt k0 hm0
    rw [hm]
    have : (k0 % m + 1) * g ≤ m * g := Nat.mul_le_mul_right g this
    nlinarith
  · unfold node
    rw [← hk0, zero_add, zero_add]
    have e : (k0 : ℤ) * Q = ((k0 % m : ℕ) : ℤ) * Q + r * ((k0 / m : ℕ) * q') := by
      have := Nat.mod_add_div k0 m
      have e2 : (k0 : ℤ) = ((k0 % m : ℕ) : ℤ) + (m : ℤ) * ((k0 / m : ℕ) : ℤ) := by
        exact_mod_cast this.symm
      rw [e2, hq', hm]; push_cast; ring
    rw [e, Int.add_mul_emod_self_left]

variable {f : ℤ → ℤ} {L : ℕ}

/-- **The joining class.**  A bit word of period `r` off the residue `0`, with the upper comparisons
`f (i + Q) ≤ f i` on `1 ≤ i < w`, `r < w`, is constant on the positions of `[1, r)` divisible by
`g = gcd (r, Q)`, or carries an upper charge `f a = 1`, `f (a + Q) = 0` at such a position. -/
theorem zero_class_dichotomy {w : ℤ} (hr : 0 < r) (hrw : (r : ℤ) < w) (hQ : 0 < Q)
    (hQw : Q + w - 1 ≤ L) (hp : PeriodWords.PeriodExcept L r {0} f)
    (hup : ∀ i, 1 ≤ i → i ≤ w - 1 → f (i + Q) ≤ f i)
    (hbit : ∀ x : ℤ, 1 ≤ x → x ≤ L → f x = 0 ∨ f x = 1) (hglt : Int.gcd r Q < r) :
    (∀ x : ℤ, 1 ≤ x → x < r → x % (Int.gcd r Q : ℤ) = 0 → f x = f (Int.gcd r Q)) ∨
    ((¬ ∀ x : ℤ, 1 ≤ x → x < r → x % (Int.gcd r Q : ℤ) = 0 → f x = f (Int.gcd r Q)) ∧
      ∃ a : ℤ, 1 ≤ a ∧ a ≤ r - 1 ∧ f a = 1 ∧ f (a + Q) = 0) := by
  classical
  set g := Int.gcd (r : ℤ) Q with hgdef
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have hrL : r ≤ L := by omega
  have gen := eq_generic hr hrL hp
  by_cases hc : ∀ x : ℤ, 1 ≤ x → x < r → x % (g : ℤ) = 0 → f x = f g
  · exact Or.inl hc
  right
  refine ⟨hc, ?_⟩
  push Not at hc
  obtain ⟨x, hx1, hx2, hx3, hxne⟩ := hc
  set m := r / g with hmdef
  have hgr' : g ∣ r := by exact_mod_cast (Int.gcd_dvd_left (r : ℤ) Q)
  have hmg : m * g = r := Nat.div_mul_cancel hgr'
  -- the path values
  set α : ℕ → ℤ := fun k => f (rep r (node r Q 0 k)) with hα
  have nne : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → node r Q 0 k ≠ 0 := fun k h1 h2 =>
    node0_ne (Q := Q) hr h1 (by
      show k * g < r
      have : k * g ≤ (m - 1) * g := Nat.mul_le_mul_right g h2
      have : (m - 1) * g < m * g := Nat.mul_lt_mul_of_pos_right (by
        have : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h] at hmg; omega
          · exact h
        omega) hg0
      omega)
  have hbitα : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → α k = 0 ∨ α k = 1 := by
    intro k _ _
    obtain ⟨n0, n1⟩ := node_bounds (Q := Q) (h := 0) hr k
    obtain ⟨b1, b2⟩ := rep_bounds hr n0 n1
    exact hbit _ b1 (by omega)
  have hmono : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ m - 1 → α (k + 1) ≤ α k := by
    intro k hk1 hk2
    obtain ⟨n0, n1⟩ := node_bounds (Q := Q) (h := 0) hr k
    have hne := nne k hk1 (by omega)
    have hne' := nne (k + 1) (by omega) hk2
    have hrep : rep r (node r Q 0 k) = node r Q 0 k := by unfold rep; rw [if_neg hne]
    have hu := hup (node r Q 0 k) (by omega) (by omega)
    have hs : (node r Q 0 k + Q) % r = node r Q 0 (k + 1) := by
      rw [← node_succ, Int.add_emod (node r Q 0 k) Q, Int.emod_eq_of_lt n0 n1]
    rw [gen (node r Q 0 k + Q) (by omega) (by omega) (by rw [hs]; simpa using hne'), hs] at hu
    simp only [hα, hrep]
    exact hu
  -- `x` and `g` sit on the path
  obtain ⟨kx, kx1, kx2, hkx⟩ := node0_surj (Q := Q) hr hx1 hx2 hx3
  obtain ⟨kg, kg1, kg2, hkg⟩ := node0_surj (Q := Q) (ρ := g) hr (by omega) (by omega)
    (by show ((g : ℕ) : ℤ) % (g : ℤ) = 0; simp)
  change kx * g < r at kx2
  change kg * g < r at kg2
  have hkx' : kx ≤ m - 1 := by
    by_contra h; push Not at h
    have : m * g ≤ kx * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hkg' : kg ≤ m - 1 := by
    by_contra h; push Not at h
    have : m * g ≤ kg * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hax : α kx = f x := by
    simp only [hα, hkx]; unfold rep; rw [if_neg (by omega)]
  have hag : α kg = f g := by
    simp only [hα, hkg]; unfold rep; rw [if_neg (by omega)]
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_descent hbitα hmono kx1 hkx' kg1 hkg'
    (by rw [hax, hag]; exact hxne)
  obtain ⟨n0, n1⟩ := node_bounds (Q := Q) (h := 0) hr j
  have hne := nne j hj1 (by omega)
  have hne' := nne (j + 1) (by omega) hj2
  have hrep : rep r (node r Q 0 j) = node r Q 0 j := by unfold rep; rw [if_neg hne]
  have hs : (node r Q 0 j + Q) % r = node r Q 0 (j + 1) := by
    rw [← node_succ, Int.add_emod (node r Q 0 j) Q, Int.emod_eq_of_lt n0 n1]
  refine ⟨node r Q 0 j, by omega, by omega, ?_, ?_⟩
  · have := hj3; simp only [hα, hrep] at this; exact this
  · rw [gen _ (by omega) (by omega) (by rw [hs]; simpa using hne'), hs]
    exact hj4

/-- **The height count on the joining class.**  Two bit words of equal sums on `[1, R g)`, repeating
with step `g` off the multiples of `g`, have equal sums on the multiples of `g`. -/
theorem zero_class_sum {a b : ℕ → ℤ} {g R : ℕ} (hg : 0 < g) (hR : 1 ≤ R)
    (ha : ∀ k, 1 ≤ k → k < R * g → a k = 0 ∨ a k = 1)
    (hb : ∀ k, 1 ≤ k → k < R * g → b k = 0 ∨ b k = 1)
    (hsum : ∑ m ∈ Finset.range (R * g - 1), (a (m + 1) - b (m + 1)) = 0)
    (hstep : ∀ k, g < k → k < R * g → k % g ≠ 0 → a k = a (k - g) ∧ b k = b (k - g)) :
    ∑ j ∈ Finset.range R, (if j = 0 then 0 else a (j * g) - b (j * g)) = 0 := by
  set F : ℕ → ℤ := fun i => if i = 0 then 0 else a i - b i with hF
  set C : ℤ := ∑ x ∈ Finset.range g, (if x % g = 0 then 0 else F x) with hC
  -- the positions off the multiples of `g` repeat with step `g`
  have hper : ∀ n x, x < g → (n + 1) * g ≤ R * g → x % g ≠ 0 → F (n * g + x) = F x := by
    intro n
    induction n with
    | zero => intro x _ _ _; simp
    | succ n ih =>
      intro x hx hn hx0
      have hx1 : 1 ≤ x := by
        rcases Nat.eq_zero_or_pos x with h | h
        · rw [h] at hx0; simp at hx0
        · exact h
      have hk : (n + 1) * g + x < R * g := by
        have : (n + 1 + 1) * g ≤ R * g := hn
        nlinarith
      have hmod : ((n + 1) * g + x) % g ≠ 0 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact hx0
      have hs := hstep ((n + 1) * g + x) (by nlinarith) hk hmod
      have e : (n + 1) * g + x - g = n * g + x := by
        have : (n + 1) * g = n * g + g := by ring
        omega
      rw [e] at hs
      have hne0 : (n + 1) * g + x ≠ 0 := by omega
      have hne1 : n * g + x ≠ 0 := by omega
      simp only [hF, hne0, hne1, ite_false]
      rw [hs.1, hs.2]
      have := ih x hx (by nlinarith) hx0
      simp only [hF, hne1, ite_false] at this
      exact this
  -- blocks
  have hblock : ∀ n, n ≤ R → ∑ i ∈ Finset.range (n * g), F i =
      n * C + ∑ j ∈ Finset.range n, F (j * g) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Nat.succ_mul, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ]
      have hb : ∑ x ∈ Finset.range g, F (n * g + x) = F (n * g) + C := by
        rw [hC]
        have hsplit : ∑ x ∈ Finset.range g, (if x % g = 0 then 0 else F x) =
            ∑ x ∈ Finset.range (g - 1), F (x + 1) + 0 := by
          have := Finset.sum_range_succ' (fun x => if x % g = 0 then (0 : ℤ) else F x) (g - 1)
          rw [Nat.sub_add_cancel hg] at this
          rw [this]
          simp only [Nat.zero_mod, ite_true]
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mem_range] at hx
          rw [Nat.mod_eq_of_lt (by omega : x + 1 < g)]
          simp
        have hsplit2 : ∑ x ∈ Finset.range g, F (n * g + x) =
            ∑ x ∈ Finset.range (g - 1), F (n * g + (x + 1)) + F (n * g + 0) := by
          have := Finset.sum_range_succ' (fun x => F (n * g + x)) (g - 1)
          rw [Nat.sub_add_cancel hg] at this
          exact this
        rw [hsplit, hsplit2, add_zero, add_zero]
        have : ∑ x ∈ Finset.range (g - 1), F (n * g + (x + 1)) =
            ∑ x ∈ Finset.range (g - 1), F (x + 1) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mem_range] at hx
          exact hper n (x + 1) (by omega) (by nlinarith) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [this]; ring
      rw [hb]; push_cast; ring
  have htot : ∑ i ∈ Finset.range (R * g), F i = 0 := by
    have hpos : R * g - 1 + 1 = R * g := by
      have : 1 ≤ R * g := Nat.mul_pos hR hg
      omega
    rw [← hpos, Finset.sum_range_succ']
    simp only [hF, Nat.add_one_ne_zero, ite_false, ite_true, add_zero]
    exact hsum
  have hmain := hblock R le_rfl
  rw [htot] at hmain
  -- the class sum is divisible by `R` and smaller than `R`
  set D := ∑ j ∈ Finset.range R, F (j * g) with hD
  have hDeq : D = ∑ j ∈ Finset.range R, (if j = 0 then 0 else a (j * g) - b (j * g)) := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h0 : j = 0
    · simp [hF, h0]
    · have : j * g ≠ 0 := Nat.mul_ne_zero h0 (by omega)
      simp [hF, h0, this]
  have hbound : ∀ j ∈ Finset.range R, -1 ≤ F (j * g) ∧ F (j * g) ≤ 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h0 : j * g = 0
    · simp [hF, h0]
    · have h1 : 1 ≤ j * g := by omega
      have h2 : j * g < R * g := Nat.mul_lt_mul_of_pos_right hj hg
      have := ha _ h1 h2
      have := hb _ h1 h2
      simp only [hF, h0, ite_false]
      omega
  have hF0 : F (0 * g) = 0 := by simp [hF]
  have hDb : -((R : ℤ) - 1) ≤ D ∧ D ≤ (R : ℤ) - 1 := by
    have e : D = ∑ j ∈ Finset.range (R - 1), F ((j + 1) * g) + F (0 * g) := by
      rw [hD]
      have := Finset.sum_range_succ' (fun j => F (j * g)) (R - 1)
      rw [Nat.sub_add_cancel hR] at this
      exact this
    rw [e, hF0, add_zero]
    have h1 : ∑ j ∈ Finset.range (R - 1), F ((j + 1) * g) ≤ ∑ j ∈ Finset.range (R - 1), (1 : ℤ) :=
      Finset.sum_le_sum fun j hj => (hbound (j + 1) (by
        rw [Finset.mem_range] at hj ⊢; omega)).2
    have h2 : ∑ j ∈ Finset.range (R - 1), (-1 : ℤ) ≤ ∑ j ∈ Finset.range (R - 1), F ((j + 1) * g) :=
      Finset.sum_le_sum fun j hj => (hbound (j + 1) (by
        rw [Finset.mem_range] at hj ⊢; omega)).1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_neg] at h1 h2
    push_cast [Nat.cast_sub hR] at h1 h2
    constructor <;> linarith
  have hdvd : D = -(R * C) := by linarith
  rw [← hDeq]
  rcases lt_trichotomy C 0 with hc | hc | hc
  · exfalso
    have : (R : ℤ) * C ≤ -R := by nlinarith
    linarith [hDb.2]
  · rw [hdvd, hc]; ring
  · exfalso
    have : (R : ℤ) ≤ R * C := by nlinarith
    linarith [hDb.1]

end ResidueCycles

end SkewRibbonRecognition
