/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.ColumnOps
import SkewRibbonFourier.Grid.Defs

/-!
# First-order and mixed responses of the prefix series

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:columns`
(`lem:column-comparison`, `eq:four`).

Over a commutative ring `A`, `Bd A = A[ξ, η]/(ξ², η²)` is the nested dual numbers.  The
generators `h` of `eq:slots` are specialized to `h = H + ξ z^u F + η z^v G` (`Cfg.hsp`): `x_j` at
the positions `d j`, `F_j` at `u + d j` with a factor `ξ`, `G_j` at `v + d j` with a factor `η`.
The four coefficient sequences of `bdry (Cfg.hsp c) S` are the series `V` of `eq:ratio`
(`Cfg.Vs`, equal to `rowSeries` by `Cfg.Vs_coeff_rowSeries`), the `ξ`-response `Z` at the
residue `u` (`Cfg.Zs`), the `η`-response `Y` at `v` (`Cfg.Ys`) and the `ξ η`-response `X` at
`u + v < d` (`Cfg.Xs`).  Their supports are residue classes (`Cfg.supp`).  `Cfg.resp_xi`,
`Cfg.resp_eta` and `Cfg.resp_xieta` identify them, through the unique solvability of the column
equation (`pmat_mulVec_unique`), with `P(C)` applied to the source.  `Cfg.marked_rows0`,
`Cfg.marked_rows1` and `Cfg.marked_rows12` are the coefficients of the marked identity read in
rows, below `w^m`.

Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open Finset
open scoped Matrix

/-! ### The nested dual numbers -/

/-- `A[ξ, η]/(ξ², η²)`. -/
abbrev Bd (A : Type) : Type := DualNumber (DualNumber A)

section Dual

variable {A : Type} [CommRing A]

/-- The coefficient of `1`. -/
def c0 (x : Bd A) : A := x.fst.fst

/-- The coefficient of `ξ`. -/
def c1 (x : Bd A) : A := x.fst.snd

/-- The coefficient of `η`. -/
def c2 (x : Bd A) : A := x.snd.fst

/-- The coefficient of `ξ η`. -/
def c12 (x : Bd A) : A := x.snd.snd

/-- The element `a + b ξ + c η + e ξ η`. -/
def mkB (a b c e : A) : Bd A := ((a, b), (c, e))

omit [CommRing A] in
theorem c0_mkB (a b c e : A) : c0 (mkB a b c e) = a := rfl

omit [CommRing A] in
theorem c1_mkB (a b c e : A) : c1 (mkB a b c e) = b := rfl

omit [CommRing A] in
theorem c2_mkB (a b c e : A) : c2 (mkB a b c e) = c := rfl

omit [CommRing A] in
theorem c12_mkB (a b c e : A) : c12 (mkB a b c e) = e := rfl

omit [CommRing A] in
theorem Bd_ext {x y : Bd A} (h0 : c0 x = c0 y) (h1 : c1 x = c1 y) (h2 : c2 x = c2 y)
    (h12 : c12 x = c12 y) : x = y :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h0 h1) (TrivSqZeroExt.ext h2 h12)

theorem c0_mul (x y : Bd A) : c0 (x * y) = c0 x * c0 y := by
  simp [c0]

theorem c1_mul (x y : Bd A) : c1 (x * y) = c0 x * c1 y + c1 x * c0 y := by
  simp [c0, c1]

theorem c2_mul (x y : Bd A) : c2 (x * y) = c0 x * c2 y + c2 x * c0 y := by
  simp [c0, c2]

theorem c12_mul (x y : Bd A) :
    c12 (x * y) = c0 x * c12 y + c1 x * c2 y + c2 x * c1 y + c12 x * c0 y := by
  simp [c0, c1, c2, c12]
  ring

theorem c0_sum {ι : Type*} (s : Finset ι) (f : ι → Bd A) :
    c0 (∑ i ∈ s, f i) = ∑ i ∈ s, c0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c0]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; simp [c0]

theorem c1_sum {ι : Type*} (s : Finset ι) (f : ι → Bd A) :
    c1 (∑ i ∈ s, f i) = ∑ i ∈ s, c1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c1]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; simp [c1]

theorem c2_sum {ι : Type*} (s : Finset ι) (f : ι → Bd A) :
    c2 (∑ i ∈ s, f i) = ∑ i ∈ s, c2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c2]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; simp [c2]

theorem c12_sum {ι : Type*} (s : Finset ι) (f : ι → Bd A) :
    c12 (∑ i ∈ s, f i) = ∑ i ∈ s, c12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c12]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; simp [c12]

end Dual

/-! ### The recursion of `bdry` over `range` -/

theorem Ioc_zero_eq_Ico (p : ℕ) : Ioc 0 p = Ico 1 (p + 1) := by
  ext i; simp only [mem_Ioc, mem_Ico]; omega

/-- `eq:slots` as a convolution over `range (p + 1)`, when `h 0 = 0`. -/
theorem bdry_rec {B : Type*} [CommRing B] (h : ℕ → B) (h0 : h 0 = 0) (S : Finset ℕ) {p : ℕ}
    (hp : 1 ≤ p) :
    bdry h S p = if p ∈ S then ∑ l ∈ range (p + 1), h l * bdry h S (p - l) else 0 := by
  rw [bdry]
  simp only [show p ≠ 0 by omega, ↓reduceIte]
  by_cases hS : p ∈ S
  · simp only [hS, ↓reduceIte]
    rw [Finset.sum_attach (Ioc 0 p) (fun l => h l * bdry h S (p - l)), Ioc_zero_eq_Ico,
      Finset.sum_range_succ', h0, zero_mul, add_zero, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    exact Finset.sum_congr (by congr 1) fun i _ => by rw [add_comm 1 i]
  · simp [hS]

/-! ### Position sequences read in rows -/

section Rows

variable {A : Type} [CommRing A] {d : ℕ}

/-- `g` vanishes off the positions `t + d q`. -/
def Supp (d t : ℕ) (g : ℕ → A) : Prop := ∀ p, g p ≠ 0 → ∃ q, p = t + d * q

/-- A convolution of position sequences, read at the position `a + b + d q`, where the first
factor is supported on the positions `a + d x`, is the convolution of the rows. -/
theorem conv_rows {a b : ℕ} (hd : 0 < d) (hb : b < d) {g1 g2 : ℕ → A} (h1 : Supp d a g1)
    {p q : ℕ} (hp : p = a + b + d * q) :
    ∑ l ∈ range (p + 1), g1 l * g2 (p - l) =
      ∑ x ∈ range (q + 1), g1 (a + d * x) * g2 (b + d * (q - x)) := by
  have himg : (range (q + 1)).image (fun x => a + d * x) ⊆ range (p + 1) := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    have hx' := mem_range.mp hx
    have : d * x ≤ d * q := Nat.mul_le_mul_left d (by omega)
    simp only [mem_range]; omega
  have hz : ∀ l ∈ range (p + 1), l ∉ (range (q + 1)).image (fun x => a + d * x) →
      g1 l * g2 (p - l) = 0 := by
    intro l hl hn
    by_contra hne
    obtain ⟨x, hx⟩ := h1 l (left_ne_zero_of_mul hne)
    apply hn
    rw [mem_image]
    refine ⟨x, ?_, hx.symm⟩
    rw [mem_range]
    by_contra hxq
    have hxq : q + 1 ≤ x := by omega
    have h3 : d * (q + 1) ≤ d * x := Nat.mul_le_mul_left d hxq
    have hl' := mem_range.mp hl
    rw [Nat.mul_add] at h3
    omega
  rw [← Finset.sum_subset himg hz, Finset.sum_image]
  · refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    have h4 : d * x ≤ d * q := Nat.mul_le_mul_left d (by omega)
    have e : p - (a + d * x) = b + d * (q - x) := by
      rw [Nat.mul_sub]; omega
    rw [e]
  · intro x _ y _ hxy
    have : d * x = d * y := by simpa using hxy
    exact Nat.eq_of_mul_eq_mul_left hd this

end Rows

/-! ### The specialization `h = H + ξ z^u F + η z^v G` -/

/-- The data of the specialization: the grid step `d`, the residues `u, v`, the generators
`x_j` of `H` (with `x 0 = 0`), and the series `F`, `G`. -/
structure Cfg (A : Type) [CommRing A] where
  /-- The grid step `d`. -/
  d : ℕ
  /-- The residue `u` of the first perturbation. -/
  u : ℕ
  /-- The residue `v` of the second perturbation. -/
  v : ℕ
  /-- The generators `x_j` of `H`. -/
  x : ℕ → A
  /-- The series `F` multiplying `ξ z^u`. -/
  F : PowerSeries A
  /-- The series `G` multiplying `η z^v`. -/
  G : PowerSeries A

/-- The hypotheses on the data: `0 < u, v < d`, `u ≠ v` and `x 0 = 0`. -/
structure Cfg.Good {A : Type} [CommRing A] (c : Cfg A) : Prop where
  hd : 0 < c.d
  hu0 : 0 < c.u
  hu : c.u < c.d
  hv0 : 0 < c.v
  hv : c.v < c.d
  huv : c.u ≠ c.v
  hx0 : c.x 0 = 0

noncomputable section Spec

variable {A : Type} [CommRing A] (c : Cfg A)

/-- The coefficient of `1` in the generator at the position `p`: `x_{p/d}` on the multiples
of `d`. -/
def Cfg.a0 (p : ℕ) : A := if p % c.d = 0 then c.x (p / c.d) else 0

/-- The coefficient of `ξ`: `F_{(p - u)/d}` at the positions `u + d j`. -/
def Cfg.a1 (p : ℕ) : A := if p % c.d = c.u then PowerSeries.coeff (p / c.d) c.F else 0

/-- The coefficient of `η`: `G_{(p - v)/d}` at the positions `v + d j`. -/
def Cfg.a2 (p : ℕ) : A := if p % c.d = c.v then PowerSeries.coeff (p / c.d) c.G else 0

/-- The specialized generators, `h = H + ξ z^u F + η z^v G`. -/
def Cfg.hsp (p : ℕ) : Bd A := mkB (c.a0 p) (c.a1 p) (c.a2 p) 0

/-- The coefficient of `1` of the prefix series of the cut set `S`. -/
def Cfg.W0 (S : Finset ℕ) (p : ℕ) : A := c0 (bdry c.hsp S p)

/-- The coefficient of `ξ`. -/
def Cfg.W1 (S : Finset ℕ) (p : ℕ) : A := c1 (bdry c.hsp S p)

/-- The coefficient of `η`. -/
def Cfg.W2 (S : Finset ℕ) (p : ℕ) : A := c2 (bdry c.hsp S p)

/-- The coefficient of `ξ η`. -/
def Cfg.W12 (S : Finset ℕ) (p : ℕ) : A := c12 (bdry c.hsp S p)

theorem Cfg.c0_hsp (l : ℕ) : c0 (c.hsp l) = c.a0 l := rfl

theorem Cfg.c1_hsp (l : ℕ) : c1 (c.hsp l) = c.a1 l := rfl

theorem Cfg.c2_hsp (l : ℕ) : c2 (c.hsp l) = c.a2 l := rfl

theorem Cfg.c12_hsp (l : ℕ) : c12 (c.hsp l) = 0 := rfl

theorem Cfg.hsp_zero (hc : c.Good) : c.hsp 0 = 0 := by
  have h1 : c.a0 0 = 0 := by simp [Cfg.a0, hc.hx0]
  have h2 : c.a1 0 = 0 := by simp [Cfg.a1, hc.hu0.ne]
  have h3 : c.a2 0 = 0 := by simp [Cfg.a2, hc.hv0.ne]
  rw [Cfg.hsp, h1, h2, h3]
  rfl

theorem Cfg.W_zero (S : Finset ℕ) :
    c.W0 S 0 = 1 ∧ c.W1 S 0 = 0 ∧ c.W2 S 0 = 0 ∧ c.W12 S 0 = 0 := by
  simp [Cfg.W0, Cfg.W1, Cfg.W2, Cfg.W12, bdry, c0, c1, c2, c12]

section Rec

variable (hc : c.Good) (S : Finset ℕ) {p : ℕ} (hp : 1 ≤ p)
include hc hp

theorem Cfg.W0_rec : c.W0 S p =
    if p ∈ S then ∑ l ∈ range (p + 1), c.a0 l * c.W0 S (p - l) else 0 := by
  unfold Cfg.W0
  rw [bdry_rec _ (c.hsp_zero hc) S hp]
  split_ifs
  · rw [c0_sum]; exact sum_congr rfl fun l _ => by rw [c0_mul, c.c0_hsp]
  · simp [c0]

theorem Cfg.W1_rec : c.W1 S p =
    if p ∈ S then ∑ l ∈ range (p + 1), (c.a0 l * c.W1 S (p - l) + c.a1 l * c.W0 S (p - l))
      else 0 := by
  unfold Cfg.W1 Cfg.W0
  rw [bdry_rec _ (c.hsp_zero hc) S hp]
  split_ifs
  · rw [c1_sum]; exact sum_congr rfl fun l _ => by rw [c1_mul, c.c0_hsp, c.c1_hsp]
  · simp [c1]

theorem Cfg.W2_rec : c.W2 S p =
    if p ∈ S then ∑ l ∈ range (p + 1), (c.a0 l * c.W2 S (p - l) + c.a2 l * c.W0 S (p - l))
      else 0 := by
  unfold Cfg.W2 Cfg.W0
  rw [bdry_rec _ (c.hsp_zero hc) S hp]
  split_ifs
  · rw [c2_sum]; exact sum_congr rfl fun l _ => by rw [c2_mul, c.c0_hsp, c.c2_hsp]
  · simp [c2]

theorem Cfg.W12_rec : c.W12 S p =
    if p ∈ S then ∑ l ∈ range (p + 1), (c.a0 l * c.W12 S (p - l) + c.a1 l * c.W2 S (p - l) +
      c.a2 l * c.W1 S (p - l)) else 0 := by
  unfold Cfg.W12 Cfg.W2 Cfg.W1
  rw [bdry_rec _ (c.hsp_zero hc) S hp]
  split_ifs
  · rw [c12_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [c12_mul, c.c0_hsp, c.c1_hsp, c.c2_hsp, c.c12_hsp]
    simp only [zero_mul, add_zero]
  · simp [c12]

end Rec

/-! ### Supports -/

theorem pos_add {d α β l p q : ℕ} (hl : l ≤ p) (h1 : l % d = α) (h2 : p - l = β + d * q) :
    p = (α + β) + d * (l / d + q) := by
  have := Nat.div_add_mod l d
  rw [Nat.mul_add]
  omega

theorem Cfg.a0_supp : Supp c.d 0 c.a0 := fun p hp => by
  have h : p % c.d = 0 := by
    by_contra h; exact hp (by simp [Cfg.a0, h])
  have := Nat.div_add_mod p c.d
  exact ⟨p / c.d, by omega⟩

theorem Cfg.a1_supp : Supp c.d c.u c.a1 := fun p hp => by
  have h : p % c.d = c.u := by
    by_contra h; exact hp (by simp [Cfg.a1, h])
  have := Nat.div_add_mod p c.d
  exact ⟨p / c.d, by omega⟩

theorem Cfg.a2_supp : Supp c.d c.v c.a2 := fun p hp => by
  have h : p % c.d = c.v := by
    by_contra h; exact hp (by simp [Cfg.a2, h])
  have := Nat.div_add_mod p c.d
  exact ⟨p / c.d, by omega⟩

theorem Cfg.a0_zero (hc : c.Good) : c.a0 0 = 0 := by simp [Cfg.a0, hc.hx0]

theorem Cfg.a1_zero (hc : c.Good) : c.a1 0 = 0 := by simp [Cfg.a1, hc.hu0.ne]

theorem Cfg.a2_zero (hc : c.Good) : c.a2 0 = 0 := by simp [Cfg.a2, hc.hv0.ne]

/-- The four coefficient sequences are supported on the residues `0, u, v, u + v`. -/
theorem Cfg.supp (hc : c.Good) (S : Finset ℕ) (p : ℕ) :
    (c.W0 S p ≠ 0 → ∃ q, p = 0 + c.d * q) ∧ (c.W1 S p ≠ 0 → ∃ q, p = c.u + c.d * q) ∧
      (c.W2 S p ≠ 0 → ∃ q, p = c.v + c.d * q) ∧
      (c.W12 S p ≠ 0 → ∃ q, p = (c.u + c.v) + c.d * q) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨h0, h1, h2, h12⟩ := c.W_zero S
    refine ⟨fun _ => ⟨0, by simp⟩, fun h => absurd h1 h, fun h => absurd h2 h,
      fun h => absurd h12 h⟩
  have hp' : 1 ≤ p := hp
  have ha0 := c.a0_zero hc
  have ha1 := c.a1_zero hc
  have ha2 := c.a2_zero hc
  have key : ∀ (l : ℕ) (hl : l ∈ range (p + 1)), l ≠ 0 → p - l < p :=
    fun l _ hl0 => by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [c.W0_rec hc S hp'] at h
    split_ifs at h with hS
    · obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hl' := mem_range.mp hl
      have ha : c.a0 l ≠ 0 := left_ne_zero_of_mul hne
      have hb : c.W0 S (p - l) ≠ 0 := right_ne_zero_of_mul hne
      have hl0 : l ≠ 0 := fun e => ha (e ▸ ha0)
      obtain ⟨q, hq⟩ := ((ih (p - l) (key l hl hl0)).1) hb
      obtain ⟨x, hx⟩ := c.a0_supp l ha
      refine ⟨l / c.d + q, ?_⟩
      have := Nat.div_add_mod l c.d
      rw [Nat.mul_add]
      have hm : l % c.d = 0 := by
        by_contra hh; exact ha (by simp [Cfg.a0, hh])
      omega
    · exact absurd rfl h
  · intro h
    rw [c.W1_rec hc S hp'] at h
    split_ifs at h with hS
    · obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hl' := mem_range.mp hl
      by_cases h1 : c.a0 l * c.W1 S (p - l) ≠ 0
      · have ha : c.a0 l ≠ 0 := left_ne_zero_of_mul h1
        have hb : c.W1 S (p - l) ≠ 0 := right_ne_zero_of_mul h1
        have hl0 : l ≠ 0 := fun e => ha (e ▸ ha0)
        obtain ⟨q, hq⟩ := ((ih (p - l) (key l hl hl0)).2.1) hb
        have hm : l % c.d = 0 := by
          by_contra hh; exact ha (by simp [Cfg.a0, hh])
        exact ⟨l / c.d + q, by have := pos_add (d := c.d) (by omega) hm hq; simpa using this⟩
      · have h2 : c.a1 l * c.W0 S (p - l) ≠ 0 := by
          intro e; apply hne; rw [not_not.mp h1, zero_add, e]
        have ha : c.a1 l ≠ 0 := left_ne_zero_of_mul h2
        have hb : c.W0 S (p - l) ≠ 0 := right_ne_zero_of_mul h2
        have hl0 : l ≠ 0 := fun e => ha (e ▸ ha1)
        obtain ⟨q, hq⟩ := ((ih (p - l) (key l hl hl0)).1) hb
        have hm : l % c.d = c.u := by
          by_contra hh; exact ha (by simp [Cfg.a1, hh])
        exact ⟨l / c.d + q, by have := pos_add (d := c.d) (by omega) hm hq; simpa using this⟩
    · exact absurd rfl h
  · intro h
    rw [c.W2_rec hc S hp'] at h
    split_ifs at h with hS
    · obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hl' := mem_range.mp hl
      by_cases h1 : c.a0 l * c.W2 S (p - l) ≠ 0
      · have ha : c.a0 l ≠ 0 := left_ne_zero_of_mul h1
        have hb : c.W2 S (p - l) ≠ 0 := right_ne_zero_of_mul h1
        have hl0 : l ≠ 0 := fun e => ha (e ▸ ha0)
        obtain ⟨q, hq⟩ := ((ih (p - l) (key l hl hl0)).2.2.1) hb
        have hm : l % c.d = 0 := by
          by_contra hh; exact ha (by simp [Cfg.a0, hh])
        exact ⟨l / c.d + q, by have := pos_add (d := c.d) (by omega) hm hq; simpa using this⟩
      · have h2 : c.a2 l * c.W0 S (p - l) ≠ 0 := by
          intro e; apply hne; rw [not_not.mp h1, zero_add, e]
        have ha : c.a2 l ≠ 0 := left_ne_zero_of_mul h2
        have hb : c.W0 S (p - l) ≠ 0 := right_ne_zero_of_mul h2
        have hl0 : l ≠ 0 := fun e => ha (e ▸ ha2)
        obtain ⟨q, hq⟩ := ((ih (p - l) (key l hl hl0)).1) hb
        have hm : l % c.d = c.v := by
          by_contra hh; exact ha (by simp [Cfg.a2, hh])
        exact ⟨l / c.d + q, by have := pos_add (d := c.d) (by omega) hm hq; simpa using this⟩
    · exact absurd rfl h
  · intro h
    rw [c.W12_rec hc S hp'] at h
    split_ifs at h with hS
    · obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hl' := mem_range.mp hl
      by_cases h1 : c.a0 l * c.W12 S (p - l) ≠ 0
      · have ha : c.a0 l ≠ 0 := left_ne_zero_of_mul h1
        have hb : c.W12 S (p - l) ≠ 0 := right_ne_zero_of_mul h1
        have hl0 : l ≠ 0 := fun e => ha (e ▸ ha0)
        obtain ⟨q, hq⟩ := ((ih (p - l) (key l hl hl0)).2.2.2) hb
        have hm : l % c.d = 0 := by
          by_contra hh; exact ha (by simp [Cfg.a0, hh])
        exact ⟨l / c.d + q, by have := pos_add (d := c.d) (by omega) hm hq; simpa using this⟩
      · by_cases h2 : c.a1 l * c.W2 S (p - l) ≠ 0
        · have ha : c.a1 l ≠ 0 := left_ne_zero_of_mul h2
          have hb : c.W2 S (p - l) ≠ 0 := right_ne_zero_of_mul h2
          have hl0 : l ≠ 0 := fun e => ha (e ▸ ha1)
          obtain ⟨q, hq⟩ := ((ih (p - l) (key l hl hl0)).2.2.1) hb
          have hm : l % c.d = c.u := by
            by_contra hh; exact ha (by simp [Cfg.a1, hh])
          exact ⟨l / c.d + q, pos_add (d := c.d) (by omega) hm hq⟩
        · have h3 : c.a2 l * c.W1 S (p - l) ≠ 0 := by
            intro e; apply hne; rw [not_not.mp h1, not_not.mp h2, zero_add, zero_add, e]
          have ha : c.a2 l ≠ 0 := left_ne_zero_of_mul h3
          have hb : c.W1 S (p - l) ≠ 0 := right_ne_zero_of_mul h3
          have hl0 : l ≠ 0 := fun e => ha (e ▸ ha2)
          obtain ⟨q, hq⟩ := ((ih (p - l) (key l hl hl0)).2.1) hb
          have hm : l % c.d = c.v := by
            by_contra hh; exact ha (by simp [Cfg.a2, hh])
          refine ⟨l / c.d + q, ?_⟩
          have := pos_add (d := c.d) (by omega) hm hq
          rw [add_comm c.v c.u] at this
          exact this
    · exact absurd rfl h

/-! ### The row equations -/

theorem coeff_mul_range {A : Type*} [CommRing A] (f g : PowerSeries A) (j : ℕ) :
    PowerSeries.coeff j (f * g) =
      ∑ x ∈ range (j + 1), PowerSeries.coeff x f * PowerSeries.coeff (j - x) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The bit of the cut set `S` at the position `t + d j`. -/
def Cfg.cbit (S : Finset ℕ) (t j : ℕ) : A := if t + c.d * j ∈ S then 1 else 0

/-- The series `H = ∑ x_j w^j`. -/
def Cfg.Hs : PowerSeries A := PowerSeries.mk c.x

/-- The series `V` of the rows of the word with cut set `S`. -/
def Cfg.Vs (S : Finset ℕ) : PowerSeries A := PowerSeries.mk fun j => c.W0 S (c.d * j)

/-- The `ξ`-response `Z` at the residue `u`. -/
def Cfg.Zs (S : Finset ℕ) : PowerSeries A := PowerSeries.mk fun j => c.W1 S (c.u + c.d * j)

/-- The `η`-response `Y` at the residue `v`. -/
def Cfg.Ys (S : Finset ℕ) : PowerSeries A := PowerSeries.mk fun j => c.W2 S (c.v + c.d * j)

/-- The `ξ η`-response `X` at the residue `u + v`. -/
def Cfg.Xs (S : Finset ℕ) : PowerSeries A :=
  PowerSeries.mk fun j => c.W12 S (c.u + c.v + c.d * j)

theorem Cfg.a0_row (hc : c.Good) (x : ℕ) : c.a0 (c.d * x) = c.x x := by
  simp [Cfg.a0, Nat.mul_div_cancel_left x hc.hd]

theorem Cfg.a1_row (hc : c.Good) (x : ℕ) : c.a1 (c.u + c.d * x) = PowerSeries.coeff x c.F := by
  have h : (c.u + c.d * x) % c.d = c.u := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc.hu]
  have h' : (c.u + c.d * x) / c.d = x := by
    rw [Nat.add_mul_div_left _ _ hc.hd, Nat.div_eq_of_lt hc.hu, zero_add]
  simp [Cfg.a1, h, h']

theorem Cfg.a2_row (hc : c.Good) (x : ℕ) : c.a2 (c.v + c.d * x) = PowerSeries.coeff x c.G := by
  have h : (c.v + c.d * x) % c.d = c.v := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc.hv]
  have h' : (c.v + c.d * x) / c.d = x := by
    rw [Nat.add_mul_div_left _ _ hc.hd, Nat.div_eq_of_lt hc.hv, zero_add]
  simp [Cfg.a2, h, h']

theorem Cfg.coeff_Hs (j : ℕ) : PowerSeries.coeff j c.Hs = c.x j := by simp [Cfg.Hs]

theorem Cfg.constantCoeff_Hs (hc : c.Good) : PowerSeries.constantCoeff c.Hs = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, c.coeff_Hs, hc.hx0]

/-- The row series `V` of `eq:slots`. -/
theorem Cfg.Vs_eq (hc : c.Good) (S : Finset ℕ) {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.coeff j (c.Vs S) =
      c.cbit S 0 j * PowerSeries.coeff j (c.Hs * c.Vs S) := by
  have hp : 1 ≤ c.d * j := by
    have := Nat.mul_le_mul_left c.d hj
    have := hc.hd; omega
  simp only [Cfg.Vs, PowerSeries.coeff_mk]
  rw [c.W0_rec hc S hp, Cfg.cbit, coeff_mul_range]
  by_cases hS : c.d * j ∈ S
  · simp only [zero_add, hS, ↓reduceIte, one_mul]
    rw [conv_rows (a := 0) (b := 0) hc.hd hc.hd c.a0_supp (q := j) (by omega)]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.zero_add, Nat.zero_add, c.a0_row hc, Cfg.coeff_Hs]
    simp
  · simp [hS]

/-- The column equation for the `ξ`-response `Z` at the residue `u`, in every row. -/
theorem Cfg.Zs_eq (hc : c.Good) (S : Finset ℕ) (j : ℕ) :
    PowerSeries.coeff j (c.Zs S) =
      c.cbit S c.u j * (PowerSeries.coeff j (c.Hs * c.Zs S) +
        PowerSeries.coeff j (c.F * c.Vs S)) := by
  have hp : 1 ≤ c.u + c.d * j := by have := hc.hu0; omega
  simp only [Cfg.Zs, PowerSeries.coeff_mk]
  rw [c.W1_rec hc S hp, Cfg.cbit, coeff_mul_range, coeff_mul_range]
  by_cases hS : c.u + c.d * j ∈ S
  · simp only [hS, ↓reduceIte, one_mul]
    rw [Finset.sum_add_distrib,
      conv_rows (a := 0) (b := c.u) hc.hd hc.hu c.a0_supp (q := j) (by omega),
      conv_rows (a := c.u) (b := 0) hc.hd hc.hd c.a1_supp (q := j) (by omega)]
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      rw [Nat.zero_add, c.a0_row hc, Cfg.coeff_Hs]
      simp
    · refine sum_congr rfl fun x _ => ?_
      rw [c.a1_row hc]
      simp [Cfg.Vs]
  · simp [hS]

/-- The column equation for the `η`-response `Y` at the residue `v`. -/
theorem Cfg.Ys_eq (hc : c.Good) (S : Finset ℕ) (j : ℕ) :
    PowerSeries.coeff j (c.Ys S) =
      c.cbit S c.v j * (PowerSeries.coeff j (c.Hs * c.Ys S) +
        PowerSeries.coeff j (c.G * c.Vs S)) := by
  have hp : 1 ≤ c.v + c.d * j := by have := hc.hv0; omega
  simp only [Cfg.Ys, PowerSeries.coeff_mk]
  rw [c.W2_rec hc S hp, Cfg.cbit, coeff_mul_range, coeff_mul_range]
  by_cases hS : c.v + c.d * j ∈ S
  · simp only [hS, ↓reduceIte, one_mul]
    rw [Finset.sum_add_distrib,
      conv_rows (a := 0) (b := c.v) hc.hd hc.hv c.a0_supp (q := j) (by omega),
      conv_rows (a := c.v) (b := 0) hc.hd hc.hd c.a2_supp (q := j) (by omega)]
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      rw [Nat.zero_add, c.a0_row hc, Cfg.coeff_Hs]
      simp
    · refine sum_congr rfl fun x _ => ?_
      rw [c.a2_row hc]
      simp [Cfg.Vs]
  · simp [hS]

/-- The column equation for the `ξ η`-response `X` at the residue `u + v < d`. -/
theorem Cfg.Xs_eq (hc : c.Good) (huv : c.u + c.v < c.d) (S : Finset ℕ) (j : ℕ) :
    PowerSeries.coeff j (c.Xs S) =
      c.cbit S (c.u + c.v) j * (PowerSeries.coeff j (c.Hs * c.Xs S) +
        PowerSeries.coeff j (c.F * c.Ys S + c.G * c.Zs S)) := by
  have hp : 1 ≤ c.u + c.v + c.d * j := by have := hc.hu0; omega
  simp only [Cfg.Xs, PowerSeries.coeff_mk]
  rw [c.W12_rec hc S hp, Cfg.cbit, map_add, coeff_mul_range, coeff_mul_range, coeff_mul_range]
  by_cases hS : c.u + c.v + c.d * j ∈ S
  · simp only [hS, ↓reduceIte, one_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      conv_rows (a := 0) (b := c.u + c.v) hc.hd huv c.a0_supp (q := j) (by omega),
      conv_rows (a := c.u) (b := c.v) hc.hd hc.hv c.a1_supp (q := j) (by omega),
      conv_rows (a := c.v) (b := c.u) hc.hd hc.hu c.a2_supp (q := j) (by omega)]
    rw [add_assoc]
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      rw [Nat.zero_add, c.a0_row hc, Cfg.coeff_Hs]
      simp
    · congr 1
      · refine sum_congr rfl fun x _ => ?_
        rw [c.a1_row hc]
        simp [Cfg.Ys]
      · refine sum_congr rfl fun x _ => ?_
        rw [c.a2_row hc]
        simp [Cfg.Zs]
  · simp [hS]

end Spec

/-! ### Agreement with `rowSeries` -/

/-- Over `K`, with `x_j = X j` for `j ≥ 1`, the series `V` is `rowSeries` of the grid bits. -/
theorem Cfg.Vs_coeff_rowSeries (c : Cfg K) (hc : c.Good)
    (hx : ∀ j, 1 ≤ j → c.x j = MvPolynomial.X j) (S : Finset ℕ) (j : ℕ) :
    PowerSeries.coeff j (c.Vs S) = rowSeries (gridBit c.d S) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [rowSeries_zero]; simpa [Cfg.Vs] using (c.W_zero S).1
  rw [c.Vs_eq hc S hj, rowSeries, coeff_mul_range]
  simp only [show j ≠ 0 by omega, ↓reduceIte]
  simp only [Cfg.cbit, zero_add]
  by_cases hS : gridBit c.d S j
  · have hS' : c.d * j ∈ S := hS
    simp only [hS, hS', ↓reduceIte, one_mul]
    rw [Finset.sum_attach (Ioc 0 j) (fun l => MvPolynomial.X l * rowSeries (gridBit c.d S) (j - l)),
      Ioc_zero_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [c.coeff_Hs, hc.hx0, zero_mul, zero_add]
    refine sum_congr rfl fun x hxm => ?_
    have hx' := mem_Ico.mp hxm
    rw [c.coeff_Hs, hx x (by omega), ← ih (j - x) (by omega)]
  · have hS' : c.d * j ∉ S := hS
    simp [hS, hS']

/-! ### The responses are `P(C)` -/

section Resp

variable {A : Type} [CommRing A] (c : Cfg A) {m : ℕ}

theorem resp_of_eq {col : ℕ → A} {Z T : PowerSeries A} (hH : PowerSeries.constantCoeff c.Hs = 0)
    (h : ∀ j, PowerSeries.coeff j Z =
      col j * (PowerSeries.coeff j (c.Hs * Z) + PowerSeries.coeff j T)) :
    coeffVec (m := m) Z = pmat col c.Hs *ᵥ coeffVec T := by
  refine pmat_mulVec_unique hH col (coeffVec T) (coeffVec Z) ?_
  ext i
  rw [diagMat, Matrix.mulVec_diagonal, Pi.add_apply, toep_mulVec]
  simp only [coeffVec]
  rw [h i, add_comm]

/-- The `ξ`-response is `P(C) (F V)`. -/
theorem Cfg.resp_xi (hc : c.Good) (S : Finset ℕ) :
    coeffVec (m := m) (c.Zs S) = pmat (c.cbit S c.u) c.Hs *ᵥ coeffVec (c.F * c.Vs S) :=
  resp_of_eq c (c.constantCoeff_Hs hc) (c.Zs_eq hc S)

/-- The `η`-response is `P(C) (G V)`. -/
theorem Cfg.resp_eta (hc : c.Good) (S : Finset ℕ) :
    coeffVec (m := m) (c.Ys S) = pmat (c.cbit S c.v) c.Hs *ᵥ coeffVec (c.G * c.Vs S) :=
  resp_of_eq c (c.constantCoeff_Hs hc) (c.Ys_eq hc S)

/-- The `ξ η`-response is `P(C) (F Y + G Z)`. -/
theorem Cfg.resp_xieta (hc : c.Good) (huv : c.u + c.v < c.d) (S : Finset ℕ) :
    coeffVec (m := m) (c.Xs S) =
      pmat (c.cbit S (c.u + c.v)) c.Hs *ᵥ coeffVec (c.F * c.Ys S + c.G * c.Zs S) :=
  resp_of_eq c (c.constantCoeff_Hs hc) (c.Xs_eq hc huv S)

end Resp

/-! ### The marked identity read in rows -/

section Marked

variable {A : Type} [CommRing A] (c : Cfg A)

/-- A convolution of position sequences at `a + b + d q`, as the coefficient of a product of
row series. -/
theorem conv_comp {a b d : ℕ} (hd : 0 < d) (hb : b < d) {g1 g2 : ℕ → A} (h1 : Supp d a g1)
    {p q : ℕ} (hp : p = a + b + d * q) :
    ∑ l ∈ range (p + 1), g1 l * g2 (p - l) =
      PowerSeries.coeff q (PowerSeries.mk (fun x => g1 (a + d * x)) *
        PowerSeries.mk (fun y => g2 (b + d * y))) := by
  rw [conv_rows hd hb h1 hp, coeff_mul_range]
  simp

/-- `eq:marked` for the words `S₁, S₂, S₃, S₄` and the specialized generators, below `z^N`:
`U₁ U₄ = U₂ U₃`. -/
def Cfg.Marked4 (N : ℕ) (S₁ S₂ S₃ S₄ : Finset ℕ) : Prop :=
  ∀ i < N, ∑ l ∈ range (i + 1), bdry c.hsp S₁ l * bdry c.hsp S₄ (i - l) =
    ∑ l ∈ range (i + 1), bdry c.hsp S₂ l * bdry c.hsp S₃ (i - l)

variable {c} {m N : ℕ} {S₁ S₂ S₃ S₄ : Finset ℕ}

theorem Cfg.Vs_mk (S : Finset ℕ) : c.Vs S = PowerSeries.mk fun x => c.W0 S (0 + c.d * x) := by
  simp [Cfg.Vs]

/-- `V₁ V₄ = V₂ V₃` modulo `w^m`. -/
theorem Cfg.marked_rows0 (hc : c.Good) (hN : N = c.d * m) (hmk : c.Marked4 N S₁ S₂ S₃ S₄)
    {j : ℕ} (hj : j < m) :
    PowerSeries.coeff j (c.Vs S₁ * c.Vs S₄) = PowerSeries.coeff j (c.Vs S₂ * c.Vs S₃) := by
  have hi : c.d * j < N := by
    rw [hN]; exact Nat.mul_lt_mul_of_pos_left hj hc.hd
  have h := congrArg c0 (hmk _ hi)
  rw [c0_sum, c0_sum] at h
  simp only [c0_mul] at h
  have e : ∀ S S' : Finset ℕ, ∑ l ∈ range (c.d * j + 1),
      c0 (bdry c.hsp S l) * c0 (bdry c.hsp S' (c.d * j - l)) =
      PowerSeries.coeff j (c.Vs S * c.Vs S') := fun S S' => by
    rw [Cfg.Vs_mk, Cfg.Vs_mk]
    exact conv_comp (a := 0) (b := 0) hc.hd hc.hd (g1 := c.W0 S) (g2 := c.W0 S')
      (fun p hp => (c.supp hc S p).1 hp) (q := j) (by omega)
  rw [e, e] at h
  exact h

/-- The `ξ`-coefficient of the marked identity at the residue `u`. -/
theorem Cfg.marked_rows1 (hc : c.Good) (hN : N = c.d * m) (hmk : c.Marked4 N S₁ S₂ S₃ S₄)
    {j : ℕ} (hj : j < m) :
    PowerSeries.coeff j (c.Vs S₁ * c.Zs S₄ + c.Zs S₁ * c.Vs S₄) =
      PowerSeries.coeff j (c.Vs S₂ * c.Zs S₃ + c.Zs S₂ * c.Vs S₃) := by
  have hi : c.u + c.d * j < N := by
    have : c.d * (j + 1) ≤ c.d * m := Nat.mul_le_mul_left _ hj
    rw [hN, Nat.mul_add] at *; have := hc.hu; omega
  have h := congrArg c1 (hmk _ hi)
  rw [c1_sum, c1_sum] at h
  simp only [c1_mul, Finset.sum_add_distrib] at h
  have e1 : ∀ S S' : Finset ℕ, ∑ l ∈ range (c.u + c.d * j + 1),
      c0 (bdry c.hsp S l) * c1 (bdry c.hsp S' (c.u + c.d * j - l)) =
      PowerSeries.coeff j (c.Vs S * c.Zs S') := fun S S' => by
    rw [Cfg.Vs_mk]
    exact conv_comp (a := 0) (b := c.u) hc.hd hc.hu (g1 := c.W0 S) (g2 := c.W1 S')
      (fun p hp => (c.supp hc S p).1 hp) (q := j) (by omega)
  have e2 : ∀ S S' : Finset ℕ, ∑ l ∈ range (c.u + c.d * j + 1),
      c1 (bdry c.hsp S l) * c0 (bdry c.hsp S' (c.u + c.d * j - l)) =
      PowerSeries.coeff j (c.Zs S * c.Vs S') := fun S S' => by
    rw [Cfg.Vs_mk]
    exact conv_comp (a := c.u) (b := 0) hc.hd hc.hd (g1 := c.W1 S) (g2 := c.W0 S')
      (fun p hp => (c.supp hc S p).2.1 hp) (q := j) (by omega)
  rw [e1, e1, e2, e2] at h
  simpa only [map_add] using h

/-- The `ξ η`-coefficient of the marked identity at the residue `u + v`. -/
theorem Cfg.marked_rows12 (hc : c.Good) (huv : c.u + c.v < c.d) (hN : N = c.d * m)
    (hmk : c.Marked4 N S₁ S₂ S₃ S₄) {j : ℕ} (hj : j < m) :
    PowerSeries.coeff j (c.Vs S₁ * c.Xs S₄ + c.Zs S₁ * c.Ys S₄ + c.Ys S₁ * c.Zs S₄ +
        c.Xs S₁ * c.Vs S₄) =
      PowerSeries.coeff j (c.Vs S₂ * c.Xs S₃ + c.Zs S₂ * c.Ys S₃ + c.Ys S₂ * c.Zs S₃ +
        c.Xs S₂ * c.Vs S₃) := by
  have hi : c.u + c.v + c.d * j < N := by
    have : c.d * (j + 1) ≤ c.d * m := Nat.mul_le_mul_left _ hj
    rw [hN, Nat.mul_add] at *; omega
  have h := congrArg c12 (hmk _ hi)
  rw [c12_sum, c12_sum] at h
  simp only [c12_mul, Finset.sum_add_distrib] at h
  have eA : ∀ S S' : Finset ℕ, ∑ l ∈ range (c.u + c.v + c.d * j + 1),
      c0 (bdry c.hsp S l) * c12 (bdry c.hsp S' (c.u + c.v + c.d * j - l)) =
      PowerSeries.coeff j (c.Vs S * c.Xs S') := fun S S' => by
    rw [Cfg.Vs_mk]
    exact conv_comp (a := 0) (b := c.u + c.v) hc.hd huv (g1 := c.W0 S) (g2 := c.W12 S')
      (fun p hp => (c.supp hc S p).1 hp) (q := j) (by omega)
  have eB : ∀ S S' : Finset ℕ, ∑ l ∈ range (c.u + c.v + c.d * j + 1),
      c1 (bdry c.hsp S l) * c2 (bdry c.hsp S' (c.u + c.v + c.d * j - l)) =
      PowerSeries.coeff j (c.Zs S * c.Ys S') := fun S S' =>
    conv_comp (a := c.u) (b := c.v) hc.hd hc.hv (g1 := c.W1 S) (g2 := c.W2 S')
      (fun p hp => (c.supp hc S p).2.1 hp) (q := j) (by omega)
  have eC : ∀ S S' : Finset ℕ, ∑ l ∈ range (c.u + c.v + c.d * j + 1),
      c2 (bdry c.hsp S l) * c1 (bdry c.hsp S' (c.u + c.v + c.d * j - l)) =
      PowerSeries.coeff j (c.Ys S * c.Zs S') := fun S S' =>
    conv_comp (a := c.v) (b := c.u) hc.hd hc.hu (g1 := c.W2 S) (g2 := c.W1 S')
      (fun p hp => (c.supp hc S p).2.2.1 hp) (q := j) (by omega)
  have eD : ∀ S S' : Finset ℕ, ∑ l ∈ range (c.u + c.v + c.d * j + 1),
      c12 (bdry c.hsp S l) * c0 (bdry c.hsp S' (c.u + c.v + c.d * j - l)) =
      PowerSeries.coeff j (c.Xs S * c.Vs S') := fun S S' => by
    rw [Cfg.Vs_mk]
    exact conv_comp (a := c.u + c.v) (b := 0) hc.hd hc.hd (g1 := c.W12 S) (g2 := c.W0 S')
      (fun p hp => (c.supp hc S p).2.2.2 hp) (q := j) (by omega)
  rw [eA, eA, eB, eB, eC, eC, eD, eD] at h
  simpa only [map_add] using h

end Marked

end Grid

end SkewRibbonFourier
