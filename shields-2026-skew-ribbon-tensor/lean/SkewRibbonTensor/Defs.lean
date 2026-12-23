/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.RibbonExpansion
import SkewRibbonCoarsenings.LowOrder
import SkewRibbonCoarsenings.Unsigned
import SkewRibbonAYB.Canonical
import SkewRibbonAYB.RibbonWeight
import SkewRibbonClock.Bridge.Boundary
import SkewRibbonTensor.TruncSeries

/-!
# Core definitions and inventory bridge

Formalizes the definitions of `shields-2026-skew-ribbon-tensor.tex`, sections `sec:introduction`,
`sec:orientation` (`eq:inventory`, `eq:profile`, `eq:choice`, `eq:family`, `eq:selector`) and the
sampled boundary series setup of `sec:responses`.

This module defines the cut-bit indicator `cutBit`, the signed ribbon function `signedChi`
(`eq:inventory`), the all-grid and paired agreement hypotheses (`AllGridEq`, `PairedEq`), the
column bits and differences (`colBit`, `colDelta`), triple choices (`IsTripleChoice`, `eq:choice`),
pinned multisets (`Bfamily`, `eq:family`), selectors (`selector`, `eq:selector`), entry agreement
(`EntryEq`), sampled cut sets (`sampleCuts`), the profile record (`ProfileData`), and the boundary
series `uSeries`, `vSeries`, `sampleU`, `sampleV`, `sampleR` over `GridRing := MvPolynomial ℕ ℚ`.
Sorry-free.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset MvPolynomial

/-- The grid polynomial ring `ℚ[x_1, x_2, …]`, where `X j` represents `x_j = h_{d j}`. -/
abbrev GridRing : Type := MvPolynomial ℕ ℚ

/-! ### Cut bits, signed ribbon function and `eq:inventory` -/

/-- The cut bit `c_i ∈ {0, 1}` of a cut set `S`. -/
def cutBit (S : Finset ℕ) (i : ℕ) : ℤ := if i ∈ S then 1 else 0

theorem cutBit_eq_zero_or_one (S : Finset ℕ) (i : ℕ) : cutBit S i = 0 ∨ cutBit S i = 1 := by
  unfold cutBit; split_ifs <;> simp

theorem cutBit_eq_cutInd {N i : ℕ} (hi : i < N) (S : Finset ℕ) :
    cutBit S i = cutInd N S (i : ZMod N) := by
  rw [cutBit, cutInd_natCast hi]

/-- The signed ribbon Schur function `χ_B = (-1)^{#C_B} s_B` (`eq:inventory`). -/
noncomputable def signedChi (N : ℕ) (S : Finset ℕ) : Lam :=
  (-1 : Lam) ^ S.card * ribbon N S

/-- `eq:inventory`: `χ_B = ∑_{T ⊆ C_B} (-1)^{#gaps(T) - 1} h_{gaps(T)}`. -/
theorem signedChi_eq_sum {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : IsCutSet N S) :
    signedChi N S =
      ∑ T ∈ S.powerset, (-1 : Lam) ^ ((gaps N T).card - 1) * ((gaps N T).map hgen).prod := by
  unfold signedChi
  rw [ribbon_expansion hN hS]
  have h1 : (-1 : Lam) ^ S.card * ((-1 : Lam) ^ (S.card + 1) * negH (G N S)) =
      -negH (G N S) := by
    rw [← mul_assoc, ← pow_add, show S.card + (S.card + 1) = 2 * S.card + 1 by ring,
      pow_add, pow_mul]
    norm_num
  rw [h1, G, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ Finset.Ioo 0 N := (Finset.mem_powerset.mp hT).trans hS
  have hpos : ∀ x ∈ gaps N T, 0 < x := fun x hx => gaps_pos hN hTS x hx
  rw [negH_prod_hgen _ hpos, card_gaps hTS]
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-- `eq:inventory`, equivalence of Schur equality, `G`-equality and inventory equality. -/
theorem ribbon_eq_iff_mult_eq {N : ℕ} (hN : 0 < N) {F H : Finset ℕ}
    (hF : IsCutSet N F) (hH : IsCutSet N H) :
    ribbon N F = ribbon N H ↔ ∀ lam : Multiset ℕ, mult N F lam = mult N H lam := by
  rw [schur_eq_iff_G_eq hN hF hH, G_eq_iff_mult hN hF hH]
  constructor
  · intro h lam
    by_cases hvalid : (∀ p ∈ lam, 0 < p) ∧ lam.sum = N
    · exact h ⟨lam, fun hp => hvalid.1 _ hp, hvalid.2⟩
    · have hzero : ∀ S, IsCutSet N S → mult N S lam = 0 := by
        intro S hS
        unfold mult
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro T hT hgap
        have hTS := (Finset.mem_powerset.mp hT).trans hS
        apply hvalid
        rw [← hgap]
        exact ⟨fun p hp => gaps_pos hN hTS p hp, sum_gaps hTS⟩
      rw [hzero F hF, hzero H hH]
  · intro h P
    exact h P.parts

/-- Reversal invariance of the ribbon Schur function (`sec:orientation`). -/
theorem ribbon_revCuts {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : IsCutSet N S) :
    ribbon N (revCuts N S) = ribbon N S := by
  rw [schur_eq_iff_G_eq hN (revCuts_isCutSet hS) hS]
  exact G_revCuts N S hS

/-- `signedChi` agrees with the bordered determinant `chi` of `SkewRibbonAYB`. -/
theorem signedChi_eq_chi {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : IsCutSet N S) :
    signedChi N S = chi hgen (CutList.ofFinset N S hS) := by
  unfold signedChi
  rw [ribbon_eq_chi hN hS, ← mul_assoc, ← mul_pow]
  norm_num

/-! ### Columns, triples, pinned multisets and selectors -/

/-- Entry `(i, j)` of column `i`: the cut bit at `i + d * j`. -/
def colBit (d : ℕ) (S : Finset ℕ) (i j : ℕ) : ℤ := cutBit S (i + d * j)

/-- Column difference `δ_i(j, k) = c_{i + d(j+k)} - c_{i + dj}` (`sec:introduction`). -/
def colDelta (d : ℕ) (S : Finset ℕ) (i j k : ℕ) : ℤ :=
  colBit d S i (j + k) - colBit d S i j

/-- Column `i` is constant across `0 ≤ j < m`. -/
def IsColConst (d m : ℕ) (S : Finset ℕ) (i : ℕ) : Prop :=
  ∀ j₁ < m, ∀ j₂ < m, colBit d S i j₁ = colBit d S i j₂

/-- `L` is a simultaneous cyclic period of all off-grid columns `1 ≤ i < d`. -/
def IsColPeriod (d m : ℕ) (S : Finset ℕ) (L : ℕ) : Prop :=
  0 < L ∧ ∀ i, 0 < i → i < d → ∀ j < m, colBit d S i ((j + L) % m) = colBit d S i j

/-- `eq:choice`: a prescribed triple `(u, v, r)` for a neutral target `r`. -/
def IsTripleChoice (d : ℕ) (γ : ZMod d → ℤ) (u v r : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ u + v = r ∧ r < d ∧ γ (v : ZMod d) ≠ 0 ∧
    (γ (u : ZMod d) = 0 ∨ γ (u : ZMod d) = γ (v : ZMod d))

/-- `eq:family`: the pinned three-part off-grid multiset `B_{r,k,j}`. -/
def Bfamily (N d u v r k j : ℕ) : Multiset ℕ :=
  {u, v + d * j, N - r - d * (j + k)}

/-- `eq:selector`: the integer selector `Λ_{r,k,j} = (1 + |γ_u|) δ_r(j, k) - δ_u(0, k)`. -/
def selector (d : ℕ) (γ : ZMod d → ℤ) (S : Finset ℕ) (u r k j : ℕ) : ℤ :=
  (1 + |γ (u : ZMod d)|) * colDelta d S r j k - colDelta d S u 0 k

/-- Agreement of inventories on all multisets with all parts divisible by `d`
(part (i) of `thm:pinned-test`). -/
def AllGridEq (N d : ℕ) (F G : Finset ℕ) : Prop :=
  ∀ lam : Multiset ℕ, (∀ p ∈ lam, 0 < p ∧ d ∣ p) → lam.sum = N → mult N F lam = mult N G lam

/-- Agreement on the pinned entry in row `j + k`, column `j` for triple `(u, v, r)`
(part (ii) of `thm:pinned-test`). -/
def EntryEq (N d u v r k j : ℕ) (F G : Finset ℕ) : Prop :=
  ∀ ν : Multiset ℕ, (∀ p ∈ ν, 0 < p) → ν.sum = k →
    mult N F (Bfamily N d u v r k j + ν.map (d * ·)) =
      mult N G (Bfamily N d u v r k j + ν.map (d * ·))

/-- The paired hypothesis (`sec:local`): agreement on every multiset of sum `N` with exactly two
off-grid parts, both in residues whose columns in `F` are nonconstant. -/
def PairedEq (N d m : ℕ) (F G : Finset ℕ) : Prop :=
  ∀ lam : Multiset ℕ, (∀ p ∈ lam, 0 < p) → lam.sum = N →
    (lam.filter fun p => ¬ d ∣ p).card = 2 →
    (∀ p ∈ lam, ¬ d ∣ p → ¬ IsColConst d m F (p % d)) →
    mult N F lam = mult N G lam

/-- The sampled cut set `{j ∈ (0, m) : d * j ∈ S}` of weight `m`. -/
def sampleCuts (d m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 m).filter fun j => d * j ∈ S

theorem mem_sampleCuts {d m : ℕ} {S : Finset ℕ} {j : ℕ} :
    j ∈ sampleCuts d m S ↔ 0 < j ∧ j < m ∧ d * j ∈ S := by
  simp [sampleCuts, and_assoc]

theorem sampleCuts_isCutSet (d m : ℕ) (S : Finset ℕ) : IsCutSet m (sampleCuts d m S) :=
  fun _ hj => (Finset.mem_filter.mp hj).1

theorem sampleCuts_revCuts {N d m : ℕ} (hN : N = d * m) {S : Finset ℕ} (hS : IsCutSet N S) :
    sampleCuts d m (revCuts N S) = revCuts m (sampleCuts d m S) := by
  ext j
  simp only [mem_sampleCuts, revCuts, Finset.mem_image]
  constructor
  · rintro ⟨hj0, hjm, x, hxS, hxj⟩
    have hx := Finset.mem_Ioo.mp (hS hxS)
    refine ⟨m - j, ⟨by omega, by omega, ?_⟩, by omega⟩
    have : d * (m - j) = x := by rw [Nat.mul_sub_left_distrib, ← hN]; omega
    rwa [this]
  · rintro ⟨k, ⟨hk0, hkm, hkS⟩, rfl⟩
    refine ⟨by omega, by omega, d * k, hkS, ?_⟩
    rw [hN, ← Nat.mul_sub_left_distrib]

/-- The orientation and spacing data produced by `prop:profile` (`eq:profile`). -/
structure ProfileData (N d m p : ℕ) (F G' : Finset ℕ) (γ : ZMod d → ℤ) : Prop where
  N_eq : N = d * m
  d_dvd_p : d ∣ p
  p_dvd_N : p ∣ N
  three_d : 3 ≤ d
  three_m : 3 ≤ m
  three_Np : 3 ≤ N / p
  hF : IsCutSet N F
  hG' : IsCutSet N G'
  p_eq : p = Nat.gcd N (((Finset.Ioo 0 N).filter (fun i => cutBit F i ≠ cutBit G' i)).gcd id)
  γ_zero : γ 0 = 0
  γ_odd : ∀ x : ZMod d, γ (-x) = -γ x
  γ_ne : ∃ x : ZMod d, γ x ≠ 0
  γ_vals : ∀ x : ZMod d, γ x = -1 ∨ γ x = 0 ∨ γ x = 1
  γ_least_period : ∀ q : ℕ, 0 < q → (∀ x : ZMod d, γ (x + (q : ZMod d)) = γ x) → d ≤ q
  eq_pair : ∀ i : ZMod N, cutInd N F i + cutInd N F (-i) = cutInd N G' i + cutInd N G' (-i)
  eq_signed : ∀ x y : ZMod N,
    let a := fun t => cutInd N F t - cutInd N G' t
    let b := fun t => cutInd N F t - cutInd N G' (-t)
    a x * b y ≠ 0 → a x * b y = a x * b (x + y) + a (x + y) * b y
  off_p_eq : ∀ i, i < N → ¬ p ∣ i → cutBit F i = cutBit G' i
  off_p_diff : ∀ i, i < N → ¬ p ∣ i → cutBit F i - cutBit F (N - i) = γ (i : ZMod d)

/-- Active off-grid columns are constant, and both ribbons share all off-grid columns. -/
theorem ProfileData.colBit_eq {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ) {i j : ℕ} (hi0 : 0 < i) (hid : i < d) (hjm : j < m) :
    colBit d F i j = colBit d G' i j := by
  have hlt : i + d * j < N := by
    rw [h.N_eq]
    have h1 : d * (j + 1) ≤ d * m := Nat.mul_le_mul_left d hjm
    have h2 : d * (j + 1) = d * j + d := Nat.mul_succ d j
    omega
  have hndvd : ¬ p ∣ (i + d * j) := by
    intro hdvd
    have hdi : d ∣ (i + d * j) := dvd_trans h.d_dvd_p hdvd
    have : d ∣ i := (Nat.dvd_add_left (dvd_mul_right d j)).mp hdi
    have := Nat.le_of_dvd hi0 this
    omega
  exact h.off_p_eq (i + d * j) hlt hndvd

theorem ProfileData.colBit_rev {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ) {i j : ℕ} (hi0 : 0 < i) (hid : i < d) (hjm : j < m) :
    colBit d F i j - colBit d F (d - i) (m - 1 - j) = γ (i : ZMod d) := by
  have hlt : i + d * j < N := by
    rw [h.N_eq]
    have h1 : d * (j + 1) ≤ d * m := Nat.mul_le_mul_left d hjm
    have h2 : d * (j + 1) = d * j + d := Nat.mul_succ d j
    omega
  have hndvd : ¬ p ∣ (i + d * j) := by
    intro hdvd
    have hdi : d ∣ (i + d * j) := dvd_trans h.d_dvd_p hdvd
    have : d ∣ i := (Nat.dvd_add_left (dvd_mul_right d j)).mp hdi
    have := Nat.le_of_dvd hi0 this
    omega
  have hsub : N - (i + d * j) = (d - i) + d * (m - 1 - j) := by
    rw [h.N_eq]
    have hm1 : 1 ≤ m := by omega
    have : d * m = d + d * (m - 1) := by
      calc d * m = d * (1 + (m - 1)) := by congr 1; omega
        _ = d + d * (m - 1) := by ring
    have hdj : d * (m - 1 - j) + d * j = d * (m - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  have hdiff := h.off_p_diff (i + d * j) hlt hndvd
  rw [hsub] at hdiff
  have hcast : ((i + d * j : ℕ) : ZMod d) = (i : ZMod d) := by
    push_cast
    simp
  rw [hcast] at hdiff
  exact hdiff

theorem ProfileData.active_colBit {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ) {i j : ℕ} (hi0 : 0 < i) (hid : i < d) (hjm : j < m) :
    (γ (i : ZMod d) = 1 → colBit d F i j = 1) ∧
    (γ (i : ZMod d) = -1 → colBit d F i j = 0) := by
  have hr := h.colBit_rev hi0 hid hjm
  have h1 := cutBit_eq_zero_or_one F (i + d * j)
  have h2 := cutBit_eq_zero_or_one F ((d - i) + d * (m - 1 - j))
  unfold colBit at hr ⊢
  constructor <;> intro hγ <;> omega

/-! ### Sampled boundary series `U, V, R` -/

/-- Generic boundary series `U_S` of `sec:responses`: `U_0 = 1`, `U_i = 0` for `i ∉ S`,
and `[z^i](H U_S) = 0` for `i ∈ S`, where `H = 1 + ∑_{l ≥ 1} h_l z^l`. -/
def uSeries {B : Type*} [CommRing B] (h : ℕ → B) (S : Finset ℕ) (i : ℕ) : B :=
  if i = 0 then 1 else
    if i ∈ S then
      -∑ l ∈ (Finset.Ioc 0 i).attach, h l.1 * uSeries h S (i - l.1)
    else 0
termination_by i
decreasing_by
  have := Finset.mem_Ioc.mp l.2
  omega

/-- Second boundary series `V_S = H U_S` (`sec:responses`). -/
def vSeries {B : Type*} [CommRing B] (h : ℕ → B) (S : Finset ℕ) (i : ℕ) : B :=
  ∑ l ∈ Finset.range (i + 1), (if l = 0 then 1 else h l) * uSeries h S (i - l)

theorem uSeries_zero {B : Type*} [CommRing B] (h : ℕ → B) (S : Finset ℕ) :
    uSeries h S 0 = 1 := by
  rw [uSeries]; simp

theorem uSeries_of_notMem {B : Type*} [CommRing B] (h : ℕ → B) {S : Finset ℕ} {i : ℕ}
    (hi : 0 < i) (hS : i ∉ S) : uSeries h S i = 0 := by
  rw [uSeries]; simp [hi.ne', hS]

theorem uSeries_of_mem {B : Type*} [CommRing B] (h : ℕ → B) {S : Finset ℕ} {i : ℕ}
    (hi : 0 < i) (hS : i ∈ S) :
    uSeries h S i = -∑ l ∈ Finset.Ioc 0 i, h l * uSeries h S (i - l) := by
  rw [uSeries]
  simp only [hi.ne', hS, ite_true, ite_false]
  congr 1
  exact Finset.sum_attach (Finset.Ioc 0 i) (fun l => h l * uSeries h S (i - l))

theorem vSeries_zero {B : Type*} [CommRing B] (h : ℕ → B) (S : Finset ℕ) :
    vSeries h S 0 = 1 := by
  simp [vSeries, uSeries_zero]

theorem vSeries_of_mem {B : Type*} [CommRing B] (h : ℕ → B) {S : Finset ℕ} {i : ℕ}
    (hi : 0 < i) (hS : i ∈ S) : vSeries h S i = 0 := by
  unfold vSeries
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, ite_true, one_mul, Nat.add_one_ne_zero, ite_false]
  rw [uSeries_of_mem h hi hS]
  have hsum : ∑ k ∈ Finset.range i, h (k + 1) * uSeries h S (i - (k + 1)) =
      ∑ l ∈ Finset.Ioc 0 i, h l * uSeries h S (i - l) := by
    symm
    refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
    · intro l hl
      have := Finset.mem_Ioc.mp hl
      exact Finset.mem_range.mpr (by omega)
    · intro l₁ h₁ l₂ h₂ heq
      have := Finset.mem_Ioc.mp h₁
      have := Finset.mem_Ioc.mp h₂
      omega
    · intro k hk
      have := Finset.mem_range.mp hk
      exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      have := Finset.mem_Ioc.mp hl
      have hl1 : l - 1 + 1 = l := by omega
      rw [hl1]
  rw [hsum]
  ring

/-- The grid generator sequence `H_d = 1 + ∑_{1 ≤ j < m} x_j t^j` in `Trunc m GridRing`. -/
noncomputable def sampleH (m : ℕ) : Trunc m GridRing :=
  fun i => if i.val = 0 then 1 else MvPolynomial.X i.val

/-- The inverse `X = H_d⁻¹` in `Trunc m GridRing`. -/
noncomputable def sampleX (m : ℕ) : Trunc m GridRing := tInv (sampleH m) 1

/-- The sampled first boundary series `U` in `Trunc m GridRing`. -/
noncomputable def sampleU (m : ℕ) (P : Finset ℕ) : Trunc m GridRing :=
  fun i => uSeries (fun l => MvPolynomial.X l) P i.val

/-- The sampled second boundary series `V = H_d U` in `Trunc m GridRing`. -/
noncomputable def sampleV (m : ℕ) (P : Finset ℕ) : Trunc m GridRing :=
  tMul (sampleH m) (sampleU m P)

/-- The sampled quotient `R = U_Q / U_P` in `Trunc m GridRing`. -/
noncomputable def sampleR (m : ℕ) (P Q : Finset ℕ) : Trunc m GridRing :=
  tMul (sampleU m Q) (tInv (sampleU m P) 1)

theorem sampleH_zero {m : ℕ} (hm : 0 < m) : sampleH m ⟨0, hm⟩ = 1 := by
  simp [sampleH]

theorem sampleU_zero {m : ℕ} (P : Finset ℕ) (hm : 0 < m) : sampleU m P ⟨0, hm⟩ = 1 :=
  uSeries_zero _ P

theorem sampleV_zero {m : ℕ} (P : Finset ℕ) (hm : 0 < m) : sampleV m P ⟨0, hm⟩ = 1 := by
  rw [sampleV, tMul_zero_apply hm, sampleH_zero, sampleU_zero, mul_one]

theorem sampleR_zero {m : ℕ} (P Q : Finset ℕ) (hm : 0 < m) : sampleR m P Q ⟨0, hm⟩ = 1 := by
  rw [sampleR, tMul_zero_apply hm, sampleU_zero, tInv_zero, mul_one]

theorem sampleX_mul_sampleH {m : ℕ} : tMul (sampleX m) (sampleH m) = tOne :=
  tInv_tMul (sampleH m) 1 (fun hm => by rw [sampleH_zero hm, mul_one])

theorem sampleH_mul_sampleX {m : ℕ} : tMul (sampleH m) (sampleX m) = tOne :=
  tMul_tInv (sampleH m) 1 (fun hm => by rw [sampleH_zero hm, mul_one])

theorem sampleR_mul_sampleU {m : ℕ} (P Q : Finset ℕ) :
    tMul (sampleR m P Q) (sampleU m P) = sampleU m Q := by
  rw [sampleR, tMul_assoc, tInv_tMul _ 1 (fun hm => by rw [sampleU_zero P hm, mul_one]), tMul_one]

theorem sampleR_mul_sampleV {m : ℕ} (P Q : Finset ℕ) :
    tMul (sampleR m P Q) (sampleV m P) = sampleV m Q := by
  rw [sampleV, ← tMul_assoc, tMul_comm (sampleR m P Q) (sampleH m), tMul_assoc,
    sampleR_mul_sampleU, ← sampleV]

private theorem multiset_sum_map_mul_left (d : ℕ) (s : Multiset ℕ) :
    (s.map (d * ·)).sum = d * s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, mul_add]

/-- `AllGridEq N d F G` is equivalent to equality of the sampled coarsening polynomials
`G m (sampleCuts d m F) = G m (sampleCuts d m G)`. -/
theorem allGridEq_iff_sample_G_eq {N d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hN : N = d * m)
    {F H : Finset ℕ} (hF : IsCutSet N F) (hH : IsCutSet N H) :
    AllGridEq N d F H ↔ G m (sampleCuts d m F) = G m (sampleCuts d m H) := by
  have hmap_gaps : ∀ (S : Finset ℕ) (T : Finset ℕ), T ⊆ sampleCuts d m S →
      gaps N (T.image (d * ·)) = (gaps m T).map (d * ·) := by
    intro S T hT
    have hTm : T ⊆ Finset.Ioo 0 m := hT.trans (sampleCuts_isCutSet d m S)
    unfold gaps
    have hins : insert N (T.image (d * ·)) = (insert m T).image (d * ·) := by
      rw [Finset.image_insert, ← hN]
    rw [hins, Finset.image_val_of_injOn]
    · rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun x hx => ?_
      simp only [Function.comp_apply]
      have hfilt : (T.image (d * ·)).filter (· < d * x) = (T.filter (· < x)).image (d * ·) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
          exact ⟨a, ⟨ha, (Nat.mul_lt_mul_left hd).mp hlt⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, (Nat.mul_lt_mul_left hd).mpr hlt⟩
      rw [hfilt, Finset.sup_image]
      have hsup : (T.filter (· < x)).sup (id ∘ (d * ·)) =
          d * (T.filter (· < x)).sup id := by
        induction (T.filter (· < x)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sup_insert, Finset.sup_insert, ih]
          simp only [Function.comp_apply, id_eq]
          rw [Nat.mul_max_mul_left]
      rw [hsup, Nat.mul_sub_left_distrib]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hd hab
  have hmult : ∀ (S : Finset ℕ), IsCutSet N S → ∀ lam : Multiset ℕ,
      (∀ p ∈ lam, 0 < p) → lam.sum = m →
      mult N S (lam.map (d * ·)) = mult m (sampleCuts d m S) lam := by
    intro S hS lam hpos hsum
    unfold mult
    symm
    refine Finset.card_bij (fun T _ => T.image (d * ·)) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_sampleCuts.mp (hT.1 ha)).2.2
      · rw [hmap_gaps S T hT.1, hT.2]
    · intro T₁ _ T₂ _ heq
      ext a
      have := congrArg (fun U => d * a ∈ U) heq
      simp only [Finset.mem_image] at this
      constructor
      · intro ha
        obtain ⟨b, hb, hba⟩ := this.mp ⟨a, ha, rfl⟩
        rwa [Nat.eq_of_mul_eq_mul_left hd hba] at hb
      · intro ha
        obtain ⟨b, hb, hba⟩ := this.mpr ⟨a, ha, rfl⟩
        rwa [Nat.eq_of_mul_eq_mul_left hd hba] at hb
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU
      have hUdvd : ∀ y ∈ U, d ∣ y := by
        intro y hy
        have hUS : U ⊆ Finset.Ioo 0 N := hU.1.trans hS
        -- Every element of U is a partial sum of `gaps N U`, hence divisible by d.
        have hall : ∀ g ∈ gaps N U, d ∣ g := by
          rw [hU.2]
          intro g hg
          obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hg
          exact dvd_mul_right d p
        induction y using Nat.strong_induction_on with
        | _ y ih =>
          have hmem : y ∈ insert N U := Finset.mem_insert_of_mem hy
          set prev := (U.filter (· < y)).sup id
          have hgap : y - prev ∈ gaps N U := by
            unfold gaps
            exact Multiset.mem_map.mpr ⟨y, hmem, rfl⟩
          have hdgap : d ∣ (y - prev) := hall _ hgap
          have hprev_le : prev ≤ y := by
            refine Finset.sup_le fun z hz => (Finset.mem_filter.mp hz).2.le
          have hdprev : d ∣ prev := by
            by_cases hne : (U.filter (· < y)).Nonempty
            · obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_sup _ hne id
              change d ∣ (U.filter (· < y)).sup id
              rw [hzeq]
              exact ih z (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz).1
            · change d ∣ (U.filter (· < y)).sup id
              rw [Finset.not_nonempty_iff_eq_empty.mp hne]
              simp
          have := Nat.dvd_add hdprev hdgap
          rwa [Nat.add_sub_of_le hprev_le] at this
      refine ⟨U.image (· / d), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        have hsub : U.image (· / d) ⊆ sampleCuts d m S := by
          intro a ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
          have hyIoo := Finset.mem_Ioo.mp (hS (hU.1 hy))
          have hyd := hUdvd y hy
          have hmul : d * (y / d) = y := Nat.mul_div_cancel' hyd
          rw [mem_sampleCuts, hmul]
          refine ⟨?_, ?_, hU.1 hy⟩
          · exact Nat.div_pos (Nat.le_of_dvd hyIoo.1 hyd) hd
          · rw [hN] at hyIoo
            have hlt : d * (y / d) < d * m := by omega
            exact (Nat.mul_lt_mul_left hd).mp hlt
        have himg : (U.image (· / d)).image (d * ·) = U := by
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨a, ⟨z, hz, rfl⟩, rfl⟩
            rwa [Nat.mul_div_cancel' (hUdvd z hz)]
          · intro hy
            exact ⟨y / d, ⟨y, hy, rfl⟩, Nat.mul_div_cancel' (hUdvd y hy)⟩
        refine ⟨hsub, ?_⟩
        have hg := hmap_gaps S (U.image (· / d)) hsub
        rw [himg, hU.2] at hg
        have hinj : Function.Injective (d * ·) :=
          fun a b hab => Nat.eq_of_mul_eq_mul_left hd hab
        ext x
        have hc := congrArg (Multiset.count (d * x)) hg.symm
        rwa [Multiset.count_map_eq_count' _ _ hinj, Multiset.count_map_eq_count' _ _ hinj] at hc
      · ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨a, ⟨z, hz, rfl⟩, rfl⟩
          rwa [Nat.mul_div_cancel' (hUdvd z hz)]
        · intro hy
          exact ⟨y / d, ⟨y, hy, rfl⟩, Nat.mul_div_cancel' (hUdvd y hy)⟩
  rw [G_eq_iff_mult hm (sampleCuts_isCutSet d m F) (sampleCuts_isCutSet d m H)]
  constructor
  · intro hall P
    have hpos : ∀ p ∈ P.parts, 0 < p := fun _ hp => P.parts_pos hp
    rw [← hmult F hF P.parts hpos P.parts_sum, ← hmult H hH P.parts hpos P.parts_sum]
    refine hall (P.parts.map (d * ·)) ?_ ?_
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
      exact ⟨Nat.mul_pos hd (hpos p hp), dvd_mul_right d p⟩
    · rw [multiset_sum_map_mul_left, P.parts_sum, hN]
  · intro hsam lam hlam hsum
    have hex : ∃ μ : Multiset ℕ, (∀ p ∈ μ, 0 < p) ∧ μ.sum = m ∧ lam = μ.map (d * ·) := by
      refine ⟨lam.map (· / d), ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
        obtain ⟨hq0, hqd⟩ := hlam q hq
        exact Nat.div_pos (Nat.le_of_dvd hq0 hqd) hd
      · have hmap : (lam.map (· / d)).map (d * ·) = lam := by
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id lam]
          refine Multiset.map_congr rfl fun q hq => ?_
          simp only [Function.comp_apply, id_eq]
          exact Nat.mul_div_cancel' (hlam q hq).2
        have hs : d * (lam.map (· / d)).sum = d * m := by
          calc d * (lam.map (· / d)).sum
              = ((lam.map (· / d)).map (d * ·)).sum := (multiset_sum_map_mul_left d _).symm
            _ = lam.sum := by rw [hmap]
            _ = d * m := by rw [hsum, hN]
        exact Nat.eq_of_mul_eq_mul_left hd hs
      · rw [Multiset.map_map]
        conv_lhs => rw [← Multiset.map_id lam]
        refine Multiset.map_congr rfl fun q hq => ?_
        simp only [Function.comp_apply, id_eq]
        exact (Nat.mul_div_cancel' (hlam q hq).2).symm
    obtain ⟨μ, hμ0, hμsum, rfl⟩ := hex
    rw [hmult F hF μ hμ0 hμsum, hmult H hH μ hμ0 hμsum]
    exact hsam ⟨μ, fun hp => hμ0 _ hp, hμsum⟩

end SkewRibbonTensor
