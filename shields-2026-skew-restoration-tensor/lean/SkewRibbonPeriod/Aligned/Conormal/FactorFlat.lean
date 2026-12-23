-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/FactorFlat.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/FactorFlat.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/FactorFlat.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.AlignedSpan
import SkewRibbonPeriod.Aligned.Conormal.MarkSystem
import Mathlib.Data.Nat.Choose.Sum

/-!
# Connected factors of a flat polynomial are flat

Formalizes the degree-additivity step of `lem:conormal-caps` in
`shields-2026-skew-ribbon-period.tex` (`app:aligned`): "Degree additivity in each spectator makes
every connected factor of the proper product independent of it as well."

For a derivation `D` of a field of characteristic zero, an element `x` is *locally nilpotent* when
`D^n x = 0` for some `n`.  The general Leibniz rule (`iterate_leibniz`) shows that a nonzero
product of two locally nilpotent elements killed by `D` has both factors killed by `D`
(`flat_left_of_mul`): if `a`, `b` are the nilpotency orders, `D^{a+b}(f g)` is
`C(a+b, a) D^a f D^b g ≠ 0`.

For a pivot system and a spectator label `s ≥ q`, the compensator `Δ_s^{<J}` is a derivation of the
fraction field (`PivotSystem.compDer`), and it is locally nilpotent on every polynomial
(`isLN_iota`): by induction on the label, `Δ_s h_k` is a constant unless `h_k` is a pivot
`h_{x_i}`, where it is `a_{si} = -c_i⁻¹ Δ_s d_i` with `c_i` low and `d_i` below `x_i`.  Hence a
factor of a flat polynomial is flat (`Dlt_factor`), and a factor whose top label `d ≥ q` occurs
has `d` a pivot (`aligned_span_of_dvd`).

For the pivot system of a legal mark and a whole parent `Φ_η(s_C) = 𝓝 S` with `𝓝` low, `S` and its
top cofactor `∂_{h_{Kq+u}} S` are flat, so every factor of either whose top label `d ≥ q` occurs
has `d = jq + u` (`whole_parent_factor_aligned`, `whole_parent_corner_factor_aligned`).  Applied to
the connected components of the interior of `F`, whose functions multiply to the proper corner
(`kappa_eq_interior`), every high component has aligned span.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial

section LocallyNilpotent

variable {R K : Type*} [CommRing R] [Field K] {_inst : Algebra R K} (D : Derivation R K K)

theorem iterate_der_add (n : ℕ) (x y : K) : D^[n] (x + y) = D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

theorem iterate_der_zero (n : ℕ) : D^[n] (0 : K) = 0 :=
  Function.iterate_fixed (map_zero D) n

theorem iterate_der_eq_zero_of_le {x : K} {m n : ℕ} (hm : D^[m] x = 0) (hmn : m ≤ n) :
    D^[n] x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply, hm, iterate_der_zero]

/-- **The general Leibniz rule.** -/
theorem iterate_leibniz (f g : K) (n : ℕ) :
    D^[n] (f * g) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (n.choose ij.1 : K) * (D^[ij.1] f * D^[ij.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => D^[i] f * D^[j] g) n, map_sum]
    have hsym : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (n.choose ij.2 : K) * (D^[ij.1 + 1] f * D^[ij.2] g)
        = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (n.choose ij.1 : K) * (D^[ij.1 + 1] f * D^[ij.2] g) := by
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [Nat.choose_symm_of_eq_add hij.symm]
    rw [hsym, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    ring

/-- `x` is locally nilpotent for `D`. -/
def IsLN (x : K) : Prop := ∃ n, D^[n] x = 0

variable {D}

theorem IsLN.of_der {x : K} (h : IsLN D (D x)) : IsLN D x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

theorem IsLN.der {x : K} (h : IsLN D x) : IsLN D (D x) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hn, map_zero]⟩

theorem IsLN.of_der_eq_zero {x : K} (h : D x = 0) : IsLN D x := ⟨1, h⟩

theorem IsLN.add {x y : K} (hx : IsLN D x) (hy : IsLN D y) : IsLN D (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨max a b, by rw [iterate_der_add, iterate_der_eq_zero_of_le D ha (le_max_left _ _),
    iterate_der_eq_zero_of_le D hb (le_max_right _ _), add_zero]⟩

theorem IsLN.mul {x y : K} (hx : IsLN D x) (hy : IsLN D y) : IsLN D (x * y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, ?_⟩
  rw [iterate_leibniz]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rcases le_or_gt a ij.1 with h | h
  · rw [iterate_der_eq_zero_of_le D ha h]; ring
  · rw [iterate_der_eq_zero_of_le D hb (by omega)]; ring

theorem IsLN.zero : IsLN D (0 : K) := IsLN.of_der_eq_zero (map_zero D)

theorem IsLN.sum {ι : Type*} (s : Finset ι) {f : ι → K} (h : ∀ i ∈ s, IsLN D (f i)) :
    IsLN D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsLN.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem der_inv_eq_zero {c : K} (hc : c ≠ 0) (h : D c = 0) : D c⁻¹ = 0 := by
  have e : D (c * c⁻¹) = 0 := by rw [mul_inv_cancel₀ hc, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, h, smul_zero, add_zero, smul_eq_mul] at e
  exact (mul_eq_zero.1 e).resolve_left hc

variable [CharZero K]

/-- **Degree additivity.**  If a nonzero product of two locally nilpotent elements is killed by
`D`, so is each factor. -/
theorem flat_left_of_mul {f g : K} (hf : IsLN D f) (hg : IsLN D g) (hfg : D (f * g) = 0)
    (h0 : f * g ≠ 0) : D f = 0 := by
  have hf0 : f ≠ 0 := left_ne_zero_of_mul h0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul h0
  have hf' : ∃ n, D^[n + 1] f = 0 := by
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, iterate_der_eq_zero_of_le D hn (Nat.le_succ n)⟩
  have hg' : ∃ n, D^[n + 1] g = 0 := by
    obtain ⟨n, hn⟩ := hg
    exact ⟨n, iterate_der_eq_zero_of_le D hn (Nat.le_succ n)⟩
  classical
  set a := Nat.find hf' with ha
  set b := Nat.find hg' with hb
  have ha1 : D^[a + 1] f = 0 := Nat.find_spec hf'
  have hb1 : D^[b + 1] g = 0 := Nat.find_spec hg'
  have hmin : ∀ {x : K} (hx0 : x ≠ 0) (hx : ∃ n, D^[n + 1] x = 0), D^[Nat.find hx] x ≠ 0 := by
    intro x hx0 hx
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hx) with h | h
    · rw [h]; exact hx0
    · rw [h]; exact Nat.find_min hx (by omega)
  have hfa : D^[a] f ≠ 0 := hmin hf0 hf'
  have hgb : D^[b] g ≠ 0 := hmin hg0 hg'
  have htop : D^[a + b] (f * g) = (((a + b).choose a : ℕ) : K) * (D^[a] f * D^[b] g) := by
    rw [iterate_leibniz, Finset.sum_eq_single (a, b)]
    · intro ij hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rcases lt_or_ge a ij.1 with h | h
      · rw [iterate_der_eq_zero_of_le D ha1 h]; ring
      · have : b < ij.2 := by
          by_contra hc
          exact hne (Prod.ext (by omega) (by omega))
        rw [iterate_der_eq_zero_of_le D hb1 this]; ring
    · intro h; simp at h
  have hab : a + b = 0 := by
    by_contra hne
    have hz : D^[a + b] (f * g) = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hm, Function.iterate_succ_apply, hfg, iterate_der_zero]
    rw [htop] at hz
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right a b)).ne')
      (mul_ne_zero hfa hgb) hz
  have ha0 : a = 0 := by omega
  have := ha1
  rw [ha0] at this
  exact this

end LocallyNilpotent

namespace PivotSystem

attribute [local instance high] OreLocalization.instAlgebra

variable (P : PivotSystem)

/-- The compensator `Δ_s^{<J}` as a derivation of the fraction field. -/
noncomputable def compDer (s : ℕ+) (J : ℕ) :=
  gradK s + ∑ i ∈ Finset.Ico 1 J, P.aCoef s i • gradK (P.x i)

theorem compDer_apply (s : ℕ+) (J : ℕ) (x : LamK) :
    P.compDer s J x = gradK s x + ∑ i ∈ Finset.Ico 1 J, P.aCoef s i * gradK (P.x i) x := by
  unfold compDer
  rw [Derivation.add_apply]
  congr 1
  induction (Finset.Ico 1 J) using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem compDer_iota (s : ℕ+) (J : ℕ) (g : Lambda) : P.compDer s J (iota g) = P.Dlt s J g := by
  rw [compDer_apply]; rfl

variable {P}

/-- A polynomial below `q` is killed by every compensator at a spectator `s ≥ q`. -/
theorem Dlt_low {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (j : ℕ) {g : Lambda}
    (hg : ∀ k ∈ g.vars, (k : ℕ) < P.q) : P.Dlt s j g = 0 := by
  unfold Dlt
  rw [gradK_iota, pderiv_eq_zero_of_lt hg hsq, map_zero, zero_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨h1, -⟩ := Finset.mem_Ico.mp hi
  rw [gradK_iota, pderiv_eq_zero_of_lt hg (P.q_le i h1), map_zero, mul_zero]

/-- Lowering the cutoff of a compensator does not change it on a polynomial below `x_j`. -/
theorem Dlt_eq_of_vars {s : ℕ+} {j J : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ J) {g : Lambda}
    (hg : ∀ k ∈ g.vars, (k : ℕ) < P.x j) : P.Dlt s j g = P.Dlt s J g := by
  unfold Dlt
  congr 1
  rw [← Finset.sum_Ico_consecutive _ hj hjJ, left_eq_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨h1, -⟩ := Finset.mem_Ico.mp hi
  have hle : (P.x j : ℕ) ≤ P.x i := by
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
    · exact (P.x_mono j i hj h).le
  rw [gradK_iota, pderiv_eq_zero_of_lt hg hle, map_zero, mul_zero]

theorem isLN_iota_of_vars {s : ℕ+} {J : ℕ} {g : Lambda}
    (hX : ∀ k ∈ g.vars, IsLN (P.compDer s J) (iota (X k))) : IsLN (P.compDer s J) (iota g) := by
  have key : ∀ S : Set ℕ+, (∀ k ∈ S, IsLN (P.compDer s J) (iota (X k))) →
      ∀ f ∈ Algebra.adjoin ℚ (X '' S), IsLN (P.compDer s J) (iota f) := by
    intro S hS f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact hS k hk
    | algebraMap a =>
      refine IsLN.of_der_eq_zero ?_
      rw [compDer_iota]
      have : algebraMap ℚ Lambda a = C a := rfl
      rw [this]; exact Dlt_C _ _ _
    | add f g _ _ hf hg => rw [map_add]; exact hf.add hg
    | mul f g _ _ hf hg => rw [map_mul]; exact hf.mul hg
  refine key _ hX g ?_
  rw [← supported_eq_adjoin_X]; exact mem_supported_vars g

/-- **Local nilpotency.**  For a spectator `s ≥ q`, the compensator `Δ_s^{<J}` is locally
nilpotent on every polynomial. -/
theorem isLN_iota {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (J : ℕ) (g : Lambda) :
    IsLN (P.compDer s J) (iota g) := by
  have hX : ∀ m : ℕ, ∀ k : ℕ+, (k : ℕ) = m → IsLN (P.compDer s J) (iota (X k)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro k hk
    refine IsLN.of_der ?_
    rw [compDer_iota]
    unfold Dlt
    rw [gradK_X]
    refine IsLN.add (IsLN.of_der_eq_zero (by split_ifs <;> simp)) (IsLN.sum _ fun i hi => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    rw [gradK_X]
    split_ifs with hki
    · rw [mul_one, aCoef_eq P h1, Dlt_low hsq i (P.c_vars i h1), zero_mul, zero_add,
        Dlt_eq_of_vars h1 h2.le (P.d_vars i h1), ← compDer_iota]
      have hc0 : iota (P.c i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr (P.c_ne i h1)
      have hcD : P.compDer s J (iota (P.c i)) = 0 := by
        rw [compDer_iota]; exact Dlt_low hsq J (P.c_vars i h1)
      have hinv : IsLN (P.compDer s J) (-(iota (P.c i))⁻¹) :=
        IsLN.of_der_eq_zero (by rw [map_neg, der_inv_eq_zero hc0 hcD, neg_zero])
      refine hinv.mul (IsLN.der (isLN_iota_of_vars fun v hv => ih v ?_ v rfl))
      have := P.d_vars i h1 v hv
      rw [hki] at hk
      omega
    · rw [mul_zero]; exact IsLN.zero
  exact isLN_iota_of_vars fun k _ => hX k k rfl

/-- **A factor of a flat polynomial is flat.** -/
theorem Dlt_factor {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) {J : ℕ} {f g : Lambda}
    (hfg : P.Dlt s J (f * g) = 0) (h0 : f * g ≠ 0) : P.Dlt s J f = 0 := by
  rw [← compDer_iota] at hfg ⊢
  rw [map_mul] at hfg
  refine flat_left_of_mul (isLN_iota hsq J f) (isLN_iota hsq J g) hfg ?_
  rw [← map_mul]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr h0

/-- **Aligned span of a factor.**  A factor `G` of a nonzero flat polynomial, whose top label
`h_d`, `d ≥ q`, occurs, has `d` equal to a pivot. -/
theorem aligned_span_of_dvd {d : ℕ+} (hdq : P.q ≤ (d : ℕ)) {J : ℕ} {F G : Lambda}
    (hF : F ∈ P.flatAlg J) (hF0 : F ≠ 0) (hGF : G ∣ F) (hvars : ∀ k ∈ G.vars, (k : ℕ) ≤ d)
    (htop : pderiv d G ≠ 0) : ∃ i, 1 ≤ i ∧ d = P.x i := by
  by_contra hno
  push Not at hno
  obtain ⟨H, rfl⟩ := hGF
  have h := Dlt_factor hdq (Dlt_flat hdq (fun i hi e => hno i hi e) J hF) hF0
  unfold Dlt at h
  have hsum : ∑ i ∈ Finset.Ico 1 J, P.aCoef d i * gradK (P.x i) (iota G) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, -⟩ := Finset.mem_Ico.mp hi
    rcases lt_or_gt_of_ne (fun e : (P.x i : ℕ) = d => hno i h1 (PNat.coe_injective e.symm))
      with hlt | hgt
    · rw [aCoef_eq_zero_of_lt i h1 hlt, zero_mul]
    · rw [gradK_iota, pderiv_eq_zero_of_lt (n := (d : ℕ) + 1)
        (fun k hk => by have := hvars k hk; omega) (by omega), map_zero, mul_zero]
  rw [hsum, add_zero, gradK_iota] at h
  exact htop ((map_eq_zero_iff _ (IsFractionRing.injective Lambda LamK)).mp h)

/-- The derivative in the pivot `x_K` maps the flat algebra below `K + 1` into itself. -/
theorem pderiv_pivot_mem_flatAlg {K : ℕ} (hK : 1 ≤ K) {F : Lambda} (hF : F ∈ P.flatAlg (K + 1)) :
    pderiv (P.x K) F ∈ P.flatAlg (K + 1) := by
  unfold flatAlg at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨k, hk, rfl⟩ | ⟨j, hj1, hjJ, rfl⟩
    · rw [pderiv_X]
      have : k ≠ P.x K := fun e => by have := P.q_le K hK; rw [e] at hk; omega
      simp [this]
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjJ) with hlt | rfl
      · have h := gradK_later (P := P) hj1 hlt
        rw [gradK_iota] at h
        rw [(map_eq_zero_iff _ (IsFractionRing.injective Lambda LamK)).mp h]
        exact Subalgebra.zero_mem _
      · have hdc : pderiv (P.x j) (P.c j) = 0 :=
          pderiv_eq_zero_of_lt (P.c_vars j hj1) (P.q_le j hj1)
        have hdd : pderiv (P.x j) (P.d j) = 0 :=
          pderiv_eq_zero_of_lt (P.d_vars j hj1) le_rfl
        have : pderiv (P.x j) (P.y j) = P.c j := by
          unfold y
          rw [map_add, Derivation.leibniz, hdc, hdd, pderiv_X_self]
          simp
        rw [this]
        have hc : P.c j ∈ Algebra.adjoin ℚ ({f | ∃ k : ℕ+, (k : ℕ) < P.q ∧ f = X k} ∪
            {f | ∃ i, 1 ≤ i ∧ i < j + 1 ∧ f = P.y i}) := by
          have hcs : P.c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < P.q} := by
            rw [mem_supported]; intro k hk; exact P.c_vars j hj1 k hk
          rw [supported_eq_adjoin_X] at hcs
          refine Algebra.adjoin_mono ?_ hcs
          rintro _ ⟨k, hk, rfl⟩
          exact Or.inl ⟨k, hk, rfl⟩
        exact hc
  | algebraMap a =>
    have : algebraMap ℚ Lambda a = C a := rfl
    rw [this, pderiv_C]; exact Subalgebra.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul f g hf' hg' hf hg =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hf' hg) (Subalgebra.mul_mem _ hg' hf)

/-- A low polynomial lies in every flat algebra. -/
theorem low_mem_flatAlg {J : ℕ} {f : Lambda} (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < P.q}) :
    f ∈ P.flatAlg J := by
  rw [supported_eq_adjoin_X] at hf
  refine Algebra.adjoin_mono ?_ hf
  rintro _ ⟨k, hk, rfl⟩
  exact Or.inl ⟨k, hk, rfl⟩

end PivotSystem

end SkewRibbonPeriod.Response
