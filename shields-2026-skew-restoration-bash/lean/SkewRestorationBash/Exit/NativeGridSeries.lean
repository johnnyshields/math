/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleRecurrenceRelative

/-!
# The actual period-grid series of an exterior, from its coframe equations

An exterior of period `p` with `k` bands has the baseline board `(I, C)` in band `0` and, in band
`j ≥ 1`, one of the boards of the band spectrum: absent (`L₀`: rows `I`, columns `C`), a deleted
column (`L_q`: columns `(C ∖ {q}) ∪ {0}`) or an added row (`H_q`: rows `I ∪ {q}`, columns
`C ∪ {0}`), the grid column `0` of the band being its seat `jp`.  Its weak coframe `G` has
`G₀ = 1`, vanishes off the columns of the exterior and satisfies the row equation
`∑_c h_{r-c} G_c = 0` at every row `r` of the exterior below `kp`.

`γ` is the weak coframe of the all-baseline exterior and `ρ = H γ`.  The kernel of a band label
`λ` is `C^λ_n = -γ_{np+q}/γ_q` (`L_q`), `-ρ_{np+q}/ρ_q` (`H_q`) and `0` (`L₀`), and the series of
the exterior is `u₀ = 1`, `u_j = ∑_{i<j} C^{λ_j}_{j-i} u_i`.

* `extSeries_isWeakCoframe`: `Ĝ = ∑_m u_m z^{mp} γ` is a weak coframe of the exterior, so by
  uniqueness of the solution of the board equations the actual coframe is `γ · U(z^p)`;
* `ext_coeff_series`: the coefficient of the actual coframe at the grid seat `jp` is `u_j`.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open PowerSeries

variable {F : Type*} [Field F]

/-- The board of a band (relative to its grid position): absent, a deleted column or an added
row. -/
inductive Band
  | absent
  | del (q : ℕ)
  | add (q : ℕ)

/-- The rows of a band, relative to its grid position. -/
def Band.rows (I : Finset ℕ) : Band → Finset ℕ
  | .absent => I
  | .del _ => I
  | .add q => insert q I

/-- The columns of a band, relative to its grid position; the grid column `0` is present exactly
when the band is not absent. -/
def Band.cols (C : Finset ℕ) : Band → Finset ℕ
  | .absent => C
  | .del q => insert 0 (C.erase q)
  | .add _ => insert 0 C

/-- A band is admissible for the baseline `(I, C)` and the period `p`. -/
def Band.Valid (p : ℕ) (I C : Finset ℕ) : Band → Prop
  | .absent => True
  | .del q => q ∈ C
  | .add q => q < p ∧ q ∉ I

/-- The rows of the exterior with the labels `lab` (band `j ≥ 1` has label `lab j`, band `0` is the
baseline), below `k p`. -/
def extRows (p : ℕ) (I : Finset ℕ) (lab : ℕ → Band) (k : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion fun j =>
    ((if j = 0 then Band.absent else lab j).rows I).image fun x => j * p + x

/-- The columns of the exterior; the cap column `0` is always present. -/
def extCols (p : ℕ) (C : Finset ℕ) (lab : ℕ → Band) (k : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range k).biUnion fun j =>
    ((if j = 0 then Band.absent else lab j).cols C).image fun x => j * p + x)

/-- The weak coframe equations of the board `(rows, cols)` below `N`, for the raws `h`. -/
structure IsWeakCoframe (h : ℕ → F) (rows cols : Finset ℕ) (N : ℕ) (g : ℕ → F) : Prop where
  zero : g 0 = 1
  supp : ∀ c, c < N → c ∉ cols → g c = 0
  eqn : ∀ r ∈ rows, r < N → ∑ c ∈ Finset.range (r + 1), h (r - c) * g c = 0

/-- `ρ = H γ`. -/
def rhoOf (h γ : ℕ → F) (r : ℕ) : F := ∑ c ∈ Finset.range (r + 1), h (r - c) * γ c

/-- The kernel of a band label, in grid degree `n`. -/
noncomputable def kern (p : ℕ) (h γ : ℕ → F) : Band → ℕ → F
  | .absent, _ => 0
  | .del q, n => -γ (n * p + q) / γ q
  | .add q, n => -rhoOf h γ (n * p + q) / rhoOf h γ q

/-- The series of the exterior: `u₀ = 1`, `u_j = ∑_{i<j} C^{λ_j}_{j-i} u_i`. -/
noncomputable def gridU (p : ℕ) (h γ : ℕ → F) (lab : ℕ → Band) : ℕ → F
  | 0 => 1
  | (j + 1) => ∑ i : Fin (j + 1), kern p h γ (lab (j + 1)) (j + 1 - i) * gridU p h γ lab i
decreasing_by exact i.isLt

theorem gridU_succ (p : ℕ) (h γ : ℕ → F) (lab : ℕ → Band) (j : ℕ) :
    gridU p h γ lab (j + 1) =
      ∑ i ∈ Finset.range (j + 1), kern p h γ (lab (j + 1)) (j + 1 - i) * gridU p h γ lab i := by
  rw [gridU]
  exact (Finset.sum_range (fun i => kern p h γ (lab (j + 1)) (j + 1 - i) *
    gridU p h γ lab i)).symm

/-- The module series `Ĝ = ∑_m u_m z^{mp} γ`, below `k p`. -/
noncomputable def extSeries (p k : ℕ) (u γ : ℕ → F) (c : ℕ) : F :=
  ∑ m ∈ Finset.range k, if m * p ≤ c then u m * γ (c - m * p) else 0



/-- The band of the exterior at the grid `j`: the baseline at `0`, the label afterwards. -/
def bandOf (lab : ℕ → Band) (j : ℕ) : Band := if j = 0 then Band.absent else lab j

theorem idx_unique {p j y a x : ℕ} (hy : y < p) (hx : x < p) (h : j * p + y = a * p + x) :
    j = a ∧ y = x := by
  have hj : j = a := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right p (show j + 1 ≤ a by omega)
      nlinarith
    · have := Nat.mul_le_mul_right p (show a + 1 ≤ j by omega)
      nlinarith
  subst hj
  omega

theorem mem_extCols {p : ℕ} {C : Finset ℕ} {lab : ℕ → Band} {k c : ℕ} :
    c ∈ extCols p C lab k ↔ c = 0 ∨ ∃ a < k, ∃ y ∈ (bandOf lab a).cols C, a * p + y = c := by
  unfold extCols bandOf
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

theorem mem_extRows {p : ℕ} {I : Finset ℕ} {lab : ℕ → Band} {k r : ℕ} :
    r ∈ extRows p I lab k ↔ ∃ a < k, ∃ y ∈ (bandOf lab a).rows I, a * p + y = r := by
  unfold extRows bandOf
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

theorem extSeries_eq {p k : ℕ} (u γ : ℕ → F) {j x : ℕ} (hj : j < k) (hx : x < p) :
    extSeries p k u γ (j * p + x) = ∑ m ∈ Finset.range (j + 1), u m * γ ((j - m) * p + x) := by
  unfold extSeries
  have hiff : ∀ m, m * p ≤ j * p + x ↔ m ∈ Finset.range (j + 1) := by
    intro m
    rw [Finset.mem_range]
    constructor
    · intro h
      by_contra hn
      have := Nat.mul_le_mul_right p (show j + 1 ≤ m by omega)
      nlinarith
    · intro h
      have := Nat.mul_le_mul_right p (show m ≤ j by omega)
      omega
  have e1 : ∀ m ∈ Finset.range k,
      (if m * p ≤ j * p + x then u m * γ (j * p + x - m * p) else 0) =
        if m ∈ Finset.range (j + 1) then u m * γ ((j - m) * p + x) else 0 := by
    intro m hm
    by_cases h : m ∈ Finset.range (j + 1)
    · rw [ite_eq_left ((hiff m).mpr h), ite_eq_left h]
      have hmj : m ≤ j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using h
      congr 2
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right p hmj
      omega
    · rw [ite_eq_right (fun h' => h ((hiff m).mp h')), ite_eq_right h]
  rw [Finset.sum_congr rfl e1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
  intro m hm
  simp only [Finset.mem_range] at hm ⊢
  omega



/-- The raw convolution of `Ĝ` is the grid sum of the `ρ`. -/
theorem convolution_extSeries {p k : ℕ} (h γ u : ℕ → F) (r : ℕ) :
    ∑ c ∈ Finset.range (r + 1), h (r - c) * extSeries p k u γ c =
      ∑ m ∈ Finset.range k, if m * p ≤ r then u m * rhoOf h γ (r - m * p) else 0 := by
  unfold extSeries rhoOf
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m * p ≤ r
  · rw [if_pos hm]
    obtain ⟨d, rfl⟩ : ∃ d, r = m * p + d := ⟨r - m * p, by omega⟩
    rw [show m * p + d + 1 = m * p + (d + 1) by ring, Finset.sum_range_add]
    have h0 : ∑ c ∈ Finset.range (m * p), h (m * p + d - c) * (if m * p ≤ c then u m * γ (c - m * p)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rw [ite_eq_right (by have := Finset.mem_range.mp hc; omega), mul_zero]
    rw [h0, zero_add, show m * p + d - m * p = d by omega]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ite_eq_left (by omega), show m * p + c - m * p = c by omega,
      show m * p + d - (m * p + c) = d - c by omega]
    ring
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro c hc
    rw [ite_eq_right (by have := Finset.mem_range.mp hc; omega), mul_zero]

theorem decomp {p k c : ℕ} (hp : 0 < p) (hc : c < k * p) : ∃ j < k, ∃ x < p, c = j * p + x := by
  refine ⟨c / p, ?_, c % p, Nat.mod_lt _ hp, (Nat.div_add_mod' c p).symm⟩
  rw [Nat.div_lt_iff_lt_mul hp]
  exact hc

theorem recur_zero {u : ℕ → F} {f : ℕ → F} {d : F} (hd : d ≠ 0) (j : ℕ)
    (hu : u (j + 1) = ∑ i ∈ Finset.range (j + 1), (-f (j + 1 - i) / d) * u i) :
    ∑ m ∈ Finset.range (j + 1), u m * f (j + 1 - m) + u (j + 1) * d = 0 := by
  rw [hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  field_simp
  ring

section Main

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band} {h γ : ℕ → F}

variable (hp : 0 < p)
  (hI : ∀ x ∈ I, x < p) (hC : ∀ x ∈ C, 0 < x ∧ x < p)
  (hγ : IsWeakCoframe h (extRows p I (fun _ => Band.absent) k)
    (extCols p C (fun _ => Band.absent) k) (k * p) γ)
  (hlab : ∀ j, 1 ≤ j → j < k → (lab j).Valid p I C)
  (hγq : ∀ q ∈ C, γ q ≠ 0) (hρq : ∀ q, q < p → q ∉ I → rhoOf h γ q ≠ 0)

variable (hk : 0 < k)

include hp hI hC hγ hlab hγq hρq hk

/-- The baseline coframe vanishes off the baseline columns. -/
theorem gamma_zero {a x : ℕ} (ha : a < k) (hx : x < p) (hxC : x ∉ C) (hn : ¬ (a = 0 ∧ x = 0)) :
    γ (a * p + x) = 0 := by
  apply hγ.supp
  · have := Nat.mul_le_mul_right p (show a + 1 ≤ k by omega)
    nlinarith
  · rw [mem_extCols]
    rintro (h0 | ⟨b, hb, y, hy, hbyx⟩)
    · apply hn
      constructor
      · by_contra hne
        have : 0 < a * p := Nat.mul_pos (Nat.pos_of_ne_zero hne) hp
        omega
      · omega
    · have hyC : y ∈ C := by simpa [bandOf, Band.cols] using hy
      obtain ⟨-, rfl⟩ := idx_unique (hC y hyC).2 hx hbyx
      exact hxC hyC

/-- Rows of the baseline give `ρ = 0`. -/
theorem rho_zero {a x : ℕ} (ha : a < k) (hx : x ∈ I) : rhoOf h γ (a * p + x) = 0 := by
  apply hγ.eqn
  · rw [mem_extRows]
    exact ⟨a, ha, x, by simp [bandOf, Band.rows, hx], rfl⟩
  · have := Nat.mul_le_mul_right p (show a + 1 ≤ k by omega)
    have := hI x hx
    nlinarith



theorem extSeries_isWeakCoframe :
    IsWeakCoframe h (extRows p I lab k) (extCols p C lab k) (k * p)
      (extSeries p k (gridU p h γ lab) γ) := by
  classical
  set u := gridU p h γ lab with hu
  have hmain : ∀ {j x : ℕ}, j < k → x < p → ∀ f : ℕ → F,
      extSeries p k u f (j * p + x) = ∑ m ∈ Finset.range (j + 1), u m * f ((j - m) * p + x) :=
    fun hj hx f => extSeries_eq u f hj hx
  refine ⟨?_, ?_, ?_⟩
  · have := hmain (j := 0) (x := 0) hk hp γ
    rw [show 0 * p + 0 = 0 by simp] at this
    rw [this]
    simp [hu, gridU, hγ.zero]
  · intro c hc hcn
    obtain ⟨j, hj, x, hx, rfl⟩ := decomp hp hc
    rw [hmain hj hx]
    have hnc : ∀ y ∈ (bandOf lab j).cols C, y ≠ x := fun y hy hyx =>
      hcn (mem_extCols.mpr (Or.inr ⟨j, hj, y, hy, by rw [hyx]⟩))
    by_cases hxC : x ∈ C
    · -- the band deletes the column `x`
      have hdel : ∃ j', j = j' + 1 ∧ lab (j' + 1) = Band.del x := by
        by_cases hj0 : j = 0
        · exact absurd rfl (hnc x (by simp [bandOf, hj0, Band.cols, hxC]))
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          refine ⟨j', rfl, ?_⟩
          have hb := hnc x
          simp only [bandOf, Nat.succ_ne_zero, if_false] at hb
          generalize lab (j' + 1) = L at hb ⊢
          cases L with
          | absent => exact absurd rfl (hb (by simp [Band.cols, hxC]))
          | del q =>
            by_cases hqx : q = x
            · rw [hqx]
            · exact absurd rfl (hb (by
                simp only [Band.cols, Finset.mem_insert, Finset.mem_erase]
                right; exact ⟨fun h => hqx h.symm, hxC⟩))
          | add q => exact absurd rfl (hb (by simp [Band.cols, hxC]))
      obtain ⟨j', rfl, hl⟩ := hdel
      rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, zero_add]
      have hrec := recur_zero (u := u) (f := fun n => γ (n * p + x)) (hγq x hxC) j' (by
        rw [hu, gridU_succ, hl]
        simp only [kern])
      simpa using hrec
    · by_cases hx0 : x = 0
      · subst hx0
        by_cases hj0 : j = 0
        · exact absurd (mem_extCols.mpr (Or.inl (by simp [hj0]))) hcn
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          have hlab' : lab (j' + 1) = Band.absent := by
            generalize hl : lab (j' + 1) = L
            cases L with
            | absent => rfl
            | del q =>
              exact absurd (mem_extCols.mpr (Or.inr ⟨j' + 1, hj, 0, by
                simp [bandOf, hl, Band.cols], by simp⟩)) hcn
            | add q =>
              exact absurd (mem_extCols.mpr (Or.inr ⟨j' + 1, hj, 0, by
                simp [bandOf, hl, Band.cols], by simp⟩)) hcn
          rw [Finset.sum_range_succ]
          have h1 : ∑ m ∈ Finset.range (j' + 1), u m * γ ((j' + 1 - m) * p + 0) = 0 := by
            apply Finset.sum_eq_zero
            intro m hm
            have hm' := Finset.mem_range.mp hm
            rw [gamma_zero hp hI hC hγ hlab hγq hρq hk (a := j' + 1 - m) (x := 0) (by omega) hp
              (fun h => by have := hC 0 h; omega) (by omega), mul_zero]
          rw [h1, zero_add, Nat.sub_self, zero_mul, add_zero, hγ.zero, mul_one, hu, gridU_succ, hlab']
          simp [kern]
      · apply Finset.sum_eq_zero
        intro m hm
        have hm' := Finset.mem_range.mp hm
        rw [gamma_zero hp hI hC hγ hlab hγq hρq hk (a := j - m) (x := x) (by omega) hx hxC
          (fun h => hx0 h.2), mul_zero]
  · intro r hr hrN
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_extRows.mp hr
    have hyp : y < p := by
      by_cases ha0 : a = 0
      · simp only [bandOf, ha0, if_true, Band.rows] at hy
        exact hI y hy
      · simp only [bandOf, ha0, if_false] at hy
        rcases hl : lab a with _ | q | q
        · rw [hl] at hy; exact hI y hy
        · rw [hl] at hy; exact hI y hy
        · have hv := hlab a (Nat.pos_of_ne_zero ha0) ha
          rw [hl] at hy hv
          simp only [Band.rows, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact hv.1
          · exact hI y hy
    rw [convolution_extSeries]
    change extSeries p k u (rhoOf h γ) (a * p + y) = 0
    rw [extSeries_eq u _ ha hyp]
    by_cases hyI : y ∈ I
    · apply Finset.sum_eq_zero
      intro m hm
      have hm' := Finset.mem_range.mp hm
      rw [rho_zero hp hI hC hγ hlab hγq hρq hk (a := a - m) (by omega) hyI, mul_zero]
    · have hadd : ∃ a', a = a' + 1 ∧ lab (a' + 1) = Band.add y := by
        by_cases ha0 : a = 0
        · simp only [bandOf, ha0, if_true, Band.rows] at hy
          exact absurd hy hyI
        · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
          refine ⟨a', rfl, ?_⟩
          simp only [bandOf, Nat.succ_ne_zero, if_false] at hy
          rcases hl : lab (a' + 1) with _ | q | q
          · rw [hl] at hy; exact absurd hy hyI
          · rw [hl] at hy; exact absurd hy hyI
          · rw [hl] at hy
            simp only [Band.rows, Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · rfl
            · exact absurd hy hyI
      obtain ⟨a', rfl, hl⟩ := hadd
      rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, zero_add]
      have hrec := recur_zero (u := u) (f := fun n => rhoOf h γ (n * p + y))
        (hρq y hyp hyI) a' (by
          rw [hu, gridU_succ, hl]
          simp only [kern])
      simpa using hrec

end Main

end Recurrence

end SkewRestorationBash
