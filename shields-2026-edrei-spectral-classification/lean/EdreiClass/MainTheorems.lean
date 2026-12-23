/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.EdreiDuality
import EdreiClass.MobiusInvolution
import EdreiClass.Hook
import EdreiClass.Symbol
import EdreiClass.Parity
import EdreiClass.SturmArray
import EdreiClass.LogKernel
import EdreiClass.WeakLimit
import EdreiClass.Switching
import EdreiClass.Terminal
import EdreiClass.TerminalCutoff
import EdreiClass.TerminalAnchor
import EdreiClass.RationalSturm
import EdreiClass.RationalOrders

/-!
# The three headline theorems

Formalizes `shields-2026-edrei-spectral-classification.tex`, §2 «Schoenberg--Edrei symbols,
pencils, and principal results» (`sec:setup-main`, `thm:classification`, `thm:main-duality`,
`thm:main-exterior`).

Each headline is a structure whose fields are the paper's own enumerated clauses, so the
residual conditionality of each clause is visible in one place.  Everything a clause needs
that the development does not supply is a hypothesis in the assembling theorem's type; there
is no hypothesis restating a conclusion the development does supply.

* `MainDuality` / `main_duality` is `thm:main-duality`, unconditional.  Its five fields are
  `eq:main-dual-poly`, the statement that the identity survives an identically vanishing
  stratum, the reflection of the finite zero array with multiplicity and as a root multiset,
  the monic normalization across a rational degree drop, and `eq:main-dual-X`.  The
  branch-matching input of `thm:X-duality` sits as the antecedent of the last clause rather
  than in the theorem binder, so the first four clauses stay unconditional.
  `main_duality_measure` is the limiting-measure half of the same theorem.

* `isStaircaseArray_of_hook` builds `SturmArray.IsStaircaseArray` at odd rank from total
  nonnegativity of the Toeplitz windows and strict positivity of the rectangular minors.
  This is the missing instantiation that turns `thm:sturm` into a statement about
  `𝒟_{n,k}`.

* `MainExterior` / `main_exterior` is `thm:main-exterior`.  Clause (1) is proved from
  `isStaircaseArray_of_hook`; clause (2) is proved from power-sum convergence and
  `lem:real-switching`; clause (3) keeps `thm:compact-band` as hypotheses, since neither the
  band nor its edge behavior is formalized.

* `MainClassification` / `main_classification` is `thm:classification`(1)--(2), and
  `MainClassificationRational` / `main_classification_rational` is `thm:classification`(3).
  The cut-off, the terminal rank at every stratum, and the two terminal collapses are
  proved; the variable-degree strict Sturm array is conditional on `IsRationalStaircase`.

Sorry-free.
-/

namespace EdreiClass

open Filter Topology MeasureTheory PowerSeries
open scoped BigOperators

/-! ## `thm:main-duality` -/

section Duality

variable {K : Type*} [Field K]

/-- **Paper `thm:main-duality`.**  The five clauses of the exterior Edrei duality at a fixed
pair `(n, k)` with `n ≥ k`, for a symbol `f` and its dual `g = f^∨` of `eq:dual-def`. -/
structure MainDuality (f g : PowerSeries K) (n k : ℕ) : Prop where
  /-- `eq:main-dual-poly`: `P^f_{n,k}(p) = (-1)^{k(n+1)} P^{f∨}_{n,k}(1-p)`. -/
  poly : pPoly f n k
      = Polynomial.C ((-1 : K) ^ (k * (n + 1))) * reflectHom (pPoly g n k)
  /-- The identity survives an identically vanishing stratum: both sides vanish together. -/
  vanishing : pPoly f n k = 0 ↔ pPoly g n k = 0
  /-- `cor:zero-reflection`: every finite zero is reflected, with multiplicity. -/
  zeros : ∀ r : K, (pPoly f n k).rootMultiplicity r = (pPoly g n k).rootMultiplicity (1 - r)
  /-- `cor:zero-reflection` as an identity of root multisets. -/
  rootArray : (pPoly f n k).roots = (pPoly g n k).roots.map fun x => 1 - x
  /-- The monic normalizations, which is what survives a rational degree drop, differ by the
  degree sign alone. -/
  normalization : pPoly g n k ≠ 0 →
      monicNorm (pPoly f n k)
        = Polynomial.C ((-1 : K) ^ (pPoly f n k).natDegree) * reflectHom (monicNorm (pPoly g n k))
  /-- `eq:main-dual-X`: `𝔛^{f∨}_k(w) = (-1)^k 𝔛^f_k(T w)` with `T w = -w/(1-w)`.  The
  branch matching of `thm:X-duality` is the antecedent: on the switching locus only the
  modulus of `𝔛_k` is defined, so the pairing of the two branch families is an input. -/
  exterior : ∀ (χ χ' : ℕ → K → K) (w : K), (∀ ν < k, χ' ν w = -(χ ν (mobiusT w))) →
      exteriorProd χ' k w = (-1) ^ k * exteriorProd χ k (mobiusT w)

/-- **Paper `thm:main-duality`, proved.**  For `n ≥ k` and a symbol `f` with `f(0) = 1`
paired with its dual `g` through `f(-t) g(t) = 1`, all five clauses hold. -/
theorem main_duality {f g : PowerSeries K} (hf : constantCoeff f = 1)
    (hg : PowerSeries.rescale (-1) f * g = 1) {n k : ℕ} (hkn : k ≤ n) :
    MainDuality f g n k := by
  classical
  have hc : ((-1 : K) ^ (k * (n + 1))) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hpoly := pPoly_duality hf hg hkn
  refine ⟨hpoly, ?_, pPoly_rootMultiplicity hf hg hkn, ?_, ?_, ?_⟩
  · rw [hpoly, mul_eq_zero, Polynomial.C_eq_zero, reflectHom_eq_zero_iff]
    simp [hc]
  · exact roots_reflect (isUnit_iff_ne_zero.mpr hc) hpoly
  · intro hne
    exact pPoly_monicNorm hf hg hkn hne
  · intro χ χ' w hbranch
    exact X_duality hbranch

/-- **Paper `thm:main-duality`, the limiting-measure clause.**  Reflection of the finite zero
arrays passes to the weak limits: if the two empirical sequences are reflections of one
another and both converge, the limits are reflections of one another, and so are their
logarithmic potentials. -/
theorem main_duality_measure {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hstep : ∀ i, (μs i : Measure ℝ) = (νs i : Measure ℝ).map reflect)
    (hμ : Tendsto μs L (𝓝 μ)) (hν : Tendsto νs L (𝓝 ν)) :
    (μ : Measure ℝ) = (ν : Measure ℝ).map reflect ∧
      ∀ z : ℂ, logPotential (μ : Measure ℝ) z = logPotential (ν : Measure ℝ) (1 - z) := by
  have hmeas := measure_duality_of_tendsto hstep hμ hν
  exact ⟨hmeas, fun z => potential_duality hmeas (fun _ => rfl) (fun _ => rfl) z⟩

end Duality

/-! ## The staircase array at odd rank

`SturmArray.IsStaircaseArray` is the hypothesis bundle `thm:sturm` runs on.  It has no
instantiation in terms of the paper's own determinants until the three sign facts of
`prop:degree-parity-new` and `eq:Toda-new` are collected, which is what this section does. -/

/-- The endpoint sign of `thm:sturm` and the endpoint value of `prop:degree-parity-new` agree
at odd rank: `k(n-k) + (n+1)k = k(2n-k+1)` is even. -/
theorem even_sign_endpoint {k n : ℕ} (hodd : Odd k) (hkn : k ≤ n) :
    Even (k * (n - k) + (n + 1) * k) := by
  obtain ⟨m, hm⟩ := hodd
  refine ⟨k * (n - m), ?_⟩
  have h1 : n - k + n + 1 = 2 * (n - m) := by omega
  calc k * (n - k) + (n + 1) * k = k * (n - k + n + 1) := by ring
    _ = k * (2 * (n - m)) := by rw [h1]
    _ = k * (n - m) + k * (n - m) := by ring

/-- **The instantiation `thm:sturm` needs.**  For a symbol whose Toeplitz windows are totally
nonnegative and whose rectangular minors are all strictly positive, the residual polynomials
`P_{n,k} = 𝒟_{n,k}/p^k` at odd rank `k` form a staircase array on `(0,1)`.

`degree` is `prop:degree-parity-new`; `endpoint_zero` is its endpoint value combined with
`even_sign_endpoint`; `endpoint_one` is `eq:Pk-endpoints`; `toda` is `eq:Toda-new` at a zero,
where oddness of `k` makes the two neighboring ranks even and hence their determinants
strictly positive on `(0,1)`. -/
theorem isStaircaseArray_of_hook {d : ℕ → ℝ} (hd0 : d 0 = 1) {k : ℕ} (hodd : Odd k)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n))
    (hpos : ∀ j n : ℕ, 0 < (symbolWindow d j n).det) :
    SturmArray.IsStaircaseArray (fun n => staircaseReduced d k n) k := by
  have hk1 : 1 ≤ k := by obtain ⟨m, hm⟩ := hodd; omega
  have hlo : Even (k - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
  have hhi : Even (k + 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m + 1, by omega⟩
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn x hx hroot => ?_⟩
  · exact natDegree_staircaseReduced_odd hd0 hn hodd (hTN k n) (hpos k n)
  · rw [staircaseReduced_eval_zero d hn, ← mul_assoc, ← pow_add,
      (even_sign_endpoint hodd hn).neg_one_pow, one_mul]
    exact hpos n k
  · have h1 := staircaseMinor_eq_eval d k n hn (1 : ℝ)
    rw [one_pow, one_mul] at h1
    have h2 := det_symbolWindow_eq (d := d) (k := k) (n := n) hd0
    rw [h1] at h2
    rw [← h2]
    exact hpos k n
  · obtain ⟨hx0, hx1⟩ := hx
    have hkn : k ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hDn : staircaseMinor x d k n = 0 := by
      rw [staircaseMinor_eq_eval d k n hkn x, hroot, mul_zero]
    have hT := toda x d hk1 hn1
    rw [hDn] at hT
    have hT' : staircaseMinor x d k (n + 1) * staircaseMinor x d k (n - 1)
        + staircaseMinor x d (k - 1) n * staircaseMinor x d (k + 1) n = 0 := by
      rw [← hT]; ring
    have hposlo : 0 < staircaseMinor x d (k - 1) n :=
      degree_parity_new_even hd0 hlo (hTN (k - 1) n) (hpos (k - 1) n) hx0 hx1
    have hposhi : 0 < staircaseMinor x d (k + 1) n :=
      degree_parity_new_even hd0 hhi (hTN (k + 1) n) (hpos (k + 1) n) hx0 hx1
    have hprod : staircaseMinor x d k (n + 1) * staircaseMinor x d k (n - 1) < 0 := by
      nlinarith [mul_pos hposlo hposhi]
    rw [staircaseMinor_eq_eval d k (n + 1) (by omega) x,
      staircaseMinor_eq_eval d k (n - 1) (by omega) x] at hprod
    have hxk : (0 : ℝ) < x ^ k * x ^ k := mul_pos (pow_pos hx0 k) (pow_pos hx0 k)
    have hsplit : x ^ k * (staircaseReduced d k (n + 1)).eval x
          * (x ^ k * (staircaseReduced d k (n - 1)).eval x)
        = x ^ k * x ^ k
          * ((staircaseReduced d k (n + 1)).eval x * (staircaseReduced d k (n - 1)).eval x) := by
      ring
    rw [hsplit] at hprod
    by_contra hcon
    exact absurd hprod (not_lt.mpr (mul_nonneg hxk.le (not_lt.mp hcon)))

/-! ## `thm:main-exterior` -/

section Exterior

/-- **Paper `thm:main-exterior`.**  The three clauses at a nonrational symbol and odd rank
`k`, with the finite zero arrays `ρ`, their empirical measures `μs`, the limit `μ`, the
exterior potential `U`, the switching data, and the band endpoints as parameters.

The index convention is `ρ j : Fin (j+1) → ℝ` for the zeros of `P_{j+1+k,k}`, so that every
empirical measure in the sequence is that of a nonempty root array. -/
structure MainExterior (d : ℕ → ℝ) (k : ℕ) (ρ : ∀ j : ℕ, Fin (j + 1) → ℝ)
    (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) (U : ℂ → ℝ)
    (S : SwitchingData) (Sigma : ℕ → Set ℂ) (pm pp : ℝ) : Prop where
  /-- (1) `thm:sturm`, the degree: `deg P_{n,k} = n - k`. -/
  degree : ∀ n, k ≤ n → (staircaseReduced d k n).natDegree = n - k
  /-- (1) `thm:sturm`, the zeros: `n - k` of them, all simple, all in `(0,1)`. -/
  zeros : ∀ n, k ≤ n →
      Multiset.card (staircaseReduced d k n).roots = n - k ∧
        (∀ y ∈ (staircaseReduced d k n).roots, y ∈ Set.Ioo (0 : ℝ) 1) ∧
          (∀ y ∈ (staircaseReduced d k n).roots, (staircaseReduced d k n).rootMultiplicity y = 1)
  /-- (1) `thm:sturm`, strict interlacing of consecutive degrees. -/
  interlace : ∀ n, k ≤ n →
      ∃ (x : Fin (n - k) → ℝ) (z : Fin (n - k + 1) → ℝ),
        StrictMono x ∧ StrictMono z ∧
          (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧
            (∀ i, (staircaseReduced d k n).eval (x i) = 0) ∧
              (∀ i, (staircaseReduced d k (n + 1)).eval (z i) = 0) ∧
                ∀ i : Fin (n - k), z i.castSucc < x i ∧ x i < z i.succ
  /-- (2) `thm:riesz`, weak convergence of the empirical zero measures. -/
  weakLimit : Tendsto μs atTop (𝓝 μ)
  /-- (2) `thm:riesz`, the limit's logarithmic potential is the exterior potential. -/
  potential : ∀ z : ℂ, z.im ≠ 0 →
      Tendsto (fun j => logPotential (μs j : Measure ℝ) z) atTop (𝓝 (U z))
  /-- (2) `lem:real-switching` with `lem:switching-parity`: the rank-`k` switching locus is
  real and confined to `[0,1]`. -/
  switchingReal : Sigma k ⊆ {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc (0 : ℝ) 1}
  /-- (2) The switching locus carries the support of the limit. -/
  supportSwitching : (μ : Measure ℝ).support ⊆ {p : ℝ | (p : ℂ) ∈ Sigma k}
  /-- (3) `thm:compact-band`: `supp μ_{f,k} = [p_{k,-}, p_{k,+}]`. -/
  band : (μ : Measure ℝ).support = Set.Icc pm pp
  /-- (3) `thm:compact-band`: the band is compactly contained in `(0,1)`. -/
  bandCompact : Set.Icc pm pp ⊆ Set.Ioo (0 : ℝ) 1
  /-- (3) `thm:compact-band`: every finite zero lies strictly inside the band. -/
  bandZeros : ∀ j i, ρ j i ∈ Set.Ioo pm pp

/-- **Paper `thm:main-exterior`, assembled.**

`hρ` says the family `ρ j` enumerates the full root multiset of `P_{j+1+k,k}` with
multiplicity, so `μs` really is the sequence of empirical zero measures and not a selection
from it; its cardinality is consistent with `thm:sturm`, which gives that polynomial exactly
`j+1` roots.

Clause (1) is proved outright from `isStaircaseArray_of_hook`.  Clause (2) is proved from
`hpow` — convergence of the normalized power sums, which is what `thm:riesz`'s Hausdorff
moment argument supplies — together with `lem:real-switching`, whose two inputs `hcoll` and
`hunit` are the definition of the switching set and the parity confinement of
`eq:Sigma-unit`.  Clause (3) is `thm:compact-band`, which is not formalized: `hbandZeros`,
`hbandCompact` and `hbandSupp` carry it, and the containment half of `band` is nevertheless
deduced from clause (2) rather than assumed. -/
theorem main_exterior {d : ℕ → ℝ} (hd0 : d 0 = 1) {k : ℕ} (hodd : Odd k)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n))
    (hpos : ∀ j n : ℕ, 0 < (symbolWindow d j n).det)
    {ρ : ∀ j : ℕ, Fin (j + 1) → ℝ}
    (hρ : ∀ j, (staircaseReduced d k (j + 1 + k)).roots = ↑(List.ofFn (ρ j)))
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ j, (μs j : Measure ℝ) = empirical (ρ j))
    (hμ : (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ q : ℕ, Tendsto (fun j => ((j + 1 : ℕ) : ℝ)⁻¹ * ∑ i, ρ j i ^ q) atTop
      (𝓝 (∫ x, x ^ q ∂(μ : Measure ℝ))))
    {U : ℂ → ℝ} (hU : ∀ z, U z = logPotential (μ : Measure ℝ) z)
    {S : SwitchingData} {Sigma : ℕ → Set ℂ}
    (hcoll : ∀ z ∈ Sigma k, S.HasEquimodularPair z ∨ S.HasMultipleRoot z)
    (hunit : ∀ z ∈ Sigma k, z.im = 0 → z.re ∈ Set.Icc (0 : ℝ) 1)
    (hSigmaClosed : IsClosed {p : ℝ | (p : ℂ) ∈ Sigma k})
    (hSigmaZeros : ∀ j i, ((ρ j i : ℝ) : ℂ) ∈ Sigma k)
    {pm pp : ℝ} (hbandZeros : ∀ j i, ρ j i ∈ Set.Ioo pm pp)
    (hbandCompact : Set.Icc pm pp ⊆ Set.Ioo (0 : ℝ) 1)
    (hbandSupp : Set.Icc pm pp ⊆ (μ : Measure ℝ).support) :
    MainExterior d k ρ μs μ U S Sigma pm pp := by
  classical
  have harr := isStaircaseArray_of_hook hd0 hodd hTN hpos
  have hzeros : ∀ n, k ≤ n →
      Multiset.card (staircaseReduced d k n).roots = n - k ∧
        (∀ y ∈ (staircaseReduced d k n).roots, y ∈ Set.Ioo (0 : ℝ) 1) ∧
          (∀ y ∈ (staircaseReduced d k n).roots,
            (staircaseReduced d k n).rootMultiplicity y = 1) :=
    fun n hn => SturmArray.sturm_roots hodd harr n hn
  -- every listed zero lies in `(0,1)`
  have hρroot : ∀ j i, ρ j i ∈ (staircaseReduced d k (j + 1 + k)).roots := by
    intro j i
    rw [hρ j, Multiset.mem_coe, List.mem_ofFn']
    exact Set.mem_range_self i
  have hρmem : ∀ j i, ρ j i ∈ Set.Ioo (0 : ℝ) 1 := fun j i =>
    (hzeros (j + 1 + k) (by omega)).2.1 _ (hρroot j i)
  -- the empirical measures are carried by `[0,1]`
  have hcarrier : ∀ j, (μs j : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    intro j
    rw [hemp j]
    exact empirical_compl_eq_zero measurableSet_Icc fun i =>
      Set.Ioo_subset_Icc_self (hρmem j i)
  have hlim : Tendsto μs atTop (𝓝 μ) := by
    refine tendsto_empirical_of_tendsto_powerSum (m := fun j => j + 1) hemp ?_ hμ hpow
    exact fun j i => Set.Ioo_subset_Icc_self (hρmem j i)
  -- the band carries full mass at every finite stage
  have hbandone : ∀ j, (μs j : Measure ℝ) (Set.Icc pm pp) = 1 := by
    intro j
    have h0 : (μs j : Measure ℝ) (Set.Icc pm pp)ᶜ = 0 := by
      rw [hemp j]
      exact empirical_compl_eq_zero measurableSet_Icc fun i =>
        Set.Ioo_subset_Icc_self (hbandZeros j i)
    exact (prob_compl_eq_zero_iff measurableSet_Icc).mp h0
  have hsigone : ∀ j, (μs j : Measure ℝ) {p : ℝ | (p : ℂ) ∈ Sigma k} = 1 := by
    intro j
    have h0 : (μs j : Measure ℝ) {p : ℝ | (p : ℂ) ∈ Sigma k}ᶜ = 0 := by
      rw [hemp j]
      exact empirical_compl_eq_zero hSigmaClosed.measurableSet fun i => hSigmaZeros j i
    exact (prob_compl_eq_zero_iff hSigmaClosed.measurableSet).mp h0
  refine ⟨fun n hn => harr.degree n hn, hzeros, fun n hn => ?_, hlim, ?_, ?_, ?_, ?_,
    hbandCompact, hbandZeros⟩
  · exact SturmArray.sturm_interlacing hodd harr n hn
  · intro z hz
    rw [hU z]
    exact tendsto_logPotential_of_tendsto hcarrier hμ hlim hz
  · exact S.switchingSet_subset_Icc_of_odd hcoll hunit
  · exact support_subset_of_tendsto hlim hSigmaClosed hsigone
  · exact le_antisymm (support_subset_of_tendsto hlim isClosed_Icc hbandone) hbandSupp

end Exterior

/-! ## `thm:classification` -/

section Classification

/-- **Paper `thm:classification`(1)--(2).**  The hook criterion and the retention of the full
odd staircase hierarchy, for a symbol whose parameter counts and exponential factor are
recorded in `o`. -/
structure MainClassification (d : ℕ → ℝ) (o : SymbolOrder) : Prop where
  /-- (1) `thm:hook`: `Δ_{n,k} > 0` if and only if `γ > 0` or `k ≤ a` or `n ≤ b`. -/
  hook : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (0 < (hookMatrix d n k).det ↔ o.HookPos n k)
  /-- (2) `cor:hierarchy-retention`: every rectangular minor is positive if and only if the
  symbol is nonrational. -/
  retention : (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < (hookMatrix d n k).det) ↔ o.IsNonrational
  /-- (2) `cor:hierarchy-retention`, in the form the hierarchy is used: at a nonrational
  symbol every odd rank carries a staircase array, hence a strict Sturm array. -/
  hierarchy : o.IsNonrational →
      ∀ k, Odd k → SturmArray.IsStaircaseArray (fun n => staircaseReduced d k n) k

/-- **Paper `thm:classification`(1)--(2), assembled.**

`hposHalf` is the positivity half of `thm:hook`, which the development does not prove at a
general symbol.  `hrat` is the definition of rationality read coefficientwise: when `o` says
the symbol is rational, `D(z)∏(1 - β_j z) = ∏(1 + α_i z)` holds with the parameter counts of
`o`.  The vanishing half of clause (1) is then proved, not assumed, and clause (2) follows
from clause (1). -/
theorem main_classification {d : ℕ → ℝ} (hd0 : d 0 = 1) {o : SymbolOrder}
    (hposHalf : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → o.HookPos n k → 0 < (hookMatrix d n k).det)
    (hrat : o.IsRational → ∃ α β : List ℝ,
      (α.length : ℕ∞) = o.a ∧ (β.length : ℕ∞) = o.b ∧
        ∀ m : ℕ, convCoeff (rootProdCoeff (β.map fun x => -x)) d m = rootProdCoeff α m)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n)) :
    MainClassification d o := by
  have hhook : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (0 < (hookMatrix d n k).det ↔ o.HookPos n k) := by
    refine fun n k hn hk => ⟨fun hdet => ?_, hposHalf n k hn hk⟩
    by_contra hno
    -- `¬ HookPos` forces the symbol to be rational with `a < k` and `b < n`
    rw [SymbolOrder.HookPos, not_or, not_or] at hno
    obtain ⟨hγ, hak, hbn⟩ := hno
    have hγ0 : o.gamma = 0 := le_antisymm (not_lt.mp hγ) o.gamma_nonneg
    have hane : o.a ≠ ⊤ := fun h => hak (by rw [h]; exact le_top)
    have hbne : o.b ≠ ⊤ := fun h => hbn (by rw [h]; exact le_top)
    obtain ⟨α, β, hα, hβ, hprod⟩ := hrat ⟨hγ0, hane, hbne⟩
    have hαk : α.length < k := by
      have h : ¬ ((k : ℕ∞) ≤ (α.length : ℕ∞)) := by rw [hα]; exact hak
      exact_mod_cast not_le.mp h
    have hβn : β.length < n := by
      have h : ¬ ((n : ℕ∞) ≤ (β.length : ℕ∞)) := by rw [hβ]; exact hbn
      exact_mod_cast not_le.mp h
    exact absurd (det_hookMatrix_eq_zero_of_rational hprod hαk hβn) (ne_of_gt hdet)
  have hret : (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < (hookMatrix d n k).det) ↔ o.IsNonrational := by
    constructor
    · intro hall
      refine (o.isNonrational_iff_forall_hookPos).mpr fun n k hn hk => ?_
      exact (hhook n k hn hk).mp (hall n k hn hk)
    · intro hnr n k hn hk
      exact (hhook n k hn hk).mpr ((o.isNonrational_iff_forall_hookPos).mp hnr n k hn hk)
  refine ⟨hhook, hret, fun hnr k hk => ?_⟩
  refine isStaircaseArray_of_hook hd0 hk hTN fun j n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : (symbolWindow d j 0).det = 1 := Matrix.det_isEmpty
    rw [hempty]; exact zero_lt_one
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [← det_hookMatrix_eq_det_symbolWindow, det_hookMatrix_zero hd0]
    exact zero_lt_one
  · rw [← det_hookMatrix_eq_det_symbolWindow]
    exact hret.mpr hnr n j hn hj

end Classification

/-! ### `thm:classification`(3): the rational strata -/

section Rational

variable {a b : ℕ} (α : Fin a → ℝ) (β : Fin b → ℝ)

/-- **Paper `thm:terminal-rank` at every stratum, over the reals.**  With all parameters
strictly positive, `R = max(a,b)` is the largest rank at which the staircase determinant is
not identically zero.  The resultant anchor `eq:terminal-resultant` is now proved
(`staircaseMinor_terminal_anchor`), so the only work left is producing one parameter value at
which the propagated Casorati factor does not vanish: `p = 1` serves unless the denominator
count dominates, and `p = 1/2` serves there. -/
theorem isGreatest_nonvanishing_rank_real (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {n : ℕ} (hbn : b < n) (hR : 0 < max a b) :
    IsGreatest {k | ∃ p : ℝ, candMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n ≠ 0}
      (max a b) := by
  have hKpos : ∀ R : ℕ, (0 : ℝ) < terminalConst α β R := fun R => terminalConst_pos hα hβ
  rcases lt_trichotomy a b with hab | hab | hab
  · -- denominator dominant: `R = b`, and `p = 1/2` avoids the factor `(1 - p)`
    have hmax : max a b = b := max_eq_right hab.le
    have hBpos : (0 : ℝ) < ∏ j, β j := Finset.prod_pos fun j _ => hβ j
    rw [hmax]
    refine isGreatest_nonvanishing_rank α β (p₀ := (1 / 2 : ℝ))
      (K := terminalConst α β b) hmax.symm (by omega) hbn
      (staircaseMinor_terminal_anchor α β _ hab.le le_rfl) ?_
    have hkey := terminal_staircaseMinor_denom_of_roots α β (1 / 2 : ℝ) hab (n - b)
    have hrat := terminal_staircaseMinor_rational α β hab.le le_rfl (by omega)
      (staircaseMinor_terminal_anchor α β (1 / 2 : ℝ) hab.le le_rfl) (n - b)
    rw [← hrat, hkey]
    have h1 : ((-1 : ℝ)) ^ (b * (n - b)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (∏ j, β j) ^ (n - b) ≠ 0 := pow_ne_zero _ (ne_of_gt hBpos)
    have h3 : ((1 : ℝ) / 2) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4 : ((1 : ℝ) - 1 / 2) ^ (n - b) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (ne_of_gt (hKpos b))) h2) h3) h4
  · -- balanced: `R = a = b`, and `p = 1` kills the denominator factor, not the numerator one
    subst hab
    have hApos : (0 : ℝ) < ∏ i, α i := Finset.prod_pos fun i _ => hα i
    have hapos : 0 < a := by rwa [max_self] at hR
    rw [max_self]
    refine isGreatest_nonvanishing_rank α β (p₀ := (1 : ℝ))
      (K := terminalConst α β a) (max_self a).symm hapos hbn
      (staircaseMinor_terminal_anchor α β _ le_rfl le_rfl) ?_
    have hkey := terminal_staircaseMinor_balanced_of_roots hapos α β (1 : ℝ) (n - a)
    have hrat := terminal_staircaseMinor_rational α β le_rfl le_rfl hapos
      (staircaseMinor_terminal_anchor α β (1 : ℝ) le_rfl le_rfl) (n - a)
    rw [← hrat, hkey]
    have hfac : (1 : ℝ) * (∏ i, α i) + (-1) ^ a * ((1 - 1) * ∏ i, β i) = ∏ i, α i := by ring
    rw [hfac, one_pow, mul_one]
    exact mul_ne_zero (ne_of_gt (hKpos a)) (pow_ne_zero _ (ne_of_gt hApos))
  · -- numerator dominant: `R = a`, and `p = 1` again
    have hmax : max a b = a := max_eq_left hab.le
    have hApos : (0 : ℝ) < ∏ i, α i := Finset.prod_pos fun i _ => hα i
    rw [hmax]
    refine isGreatest_nonvanishing_rank α β (p₀ := (1 : ℝ))
      (K := terminalConst α β a) hmax.symm (by omega) hbn
      (staircaseMinor_terminal_anchor α β _ le_rfl hab.le) ?_
    have hkey := terminal_staircaseMinor_numer_of_roots α β (1 : ℝ) hab (n - b)
    have hrat := terminal_staircaseMinor_rational α β le_rfl hab.le (by omega)
      (staircaseMinor_terminal_anchor α β (1 : ℝ) le_rfl hab.le) (n - b)
    rw [← hrat, hkey, one_pow, mul_one]
    exact mul_ne_zero (ne_of_gt (hKpos a)) (pow_ne_zero _ (ne_of_gt hApos))

/-- **Paper `thm:classification`(3).**  The rational strata: the cut-off, the terminal rank,
the variable-degree strict Sturm array below it, and the two directional collapses at it. -/
structure MainClassificationRational : Prop where
  /-- `prop:app-cutoff`: above the terminal rank the determinant vanishes identically, and
  on the staircase domain `n ≥ k` the condition `n > b` is automatic. -/
  cutoff : ∀ (n k : ℕ) (p : ℝ), max a b < k → b < n →
      staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n = 0
  /-- `thm:terminal-rank`: `R = max(a,b)` is terminal. -/
  terminal : ∀ n : ℕ, b < n → 0 < max a b →
      IsGreatest {k | ∃ p : ℝ, candMinor p (ratSymbol (numerPoly α) (denomPoly β)) k n ≠ 0}
        (max a b)
  /-- `thm:rational-sturm`: below the terminal rank the residuals are a variable-degree strict
  Sturm array.  Conditional on `IsRationalStaircase`, which carries `prop:app-even-positive`
  and the endpoint orders of the skew-hook criterion. -/
  rationalSturm : ∀ (D Dlo Dhi Dh : ℕ → Polynomial ℝ) (k : ℕ),
      RationalSturm.IsRationalStaircase D Dlo Dhi Dh k a b →
        ∀ n, k ≤ n → ∃ x : Fin (RationalSturm.residualDegree n k a b) → ℝ,
          RationalSturm.RootList (Dh n) (RationalSturm.residualDegree n k a b) x
  /-- `thm:terminal-rank`(1): for `a > b` the terminal staircase is a power of `p` alone, so
  the spectrum collapses to `0`. -/
  collapseZero : b < a → ∀ (p : ℝ) (j : ℕ),
      staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) a (b + j)
        = terminalConst α β a * (∏ i, α i) ^ j * p ^ (b + j)
  /-- `thm:terminal-rank`(2): for `b > a` the terminal staircase carries `(1-p)^{n-b}`, so the
  spectrum collapses to `1`. -/
  collapseOne : a < b → ∀ (p : ℝ) (j : ℕ),
      staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) b (b + j)
        = (-1) ^ (b * j) * terminalConst α β b * (∏ j, β j) ^ j * p ^ b * (1 - p) ^ j
  /-- `cor:atomic-compactification`: on the stratum `b < a` the atom at `0` has mass
  `(k-b)/(a-b)`. -/
  atomZero : ∀ k : ℕ, b < a → b ≤ k →
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 (k - b),
          (⌈((n : ℝ) - a - j + 1) / ((a : ℝ) - b)⌉ : ℝ)) / ((n : ℝ) - k))
        atTop (𝓝 (((k : ℝ) - b) / ((a : ℝ) - b)))
  /-- `cor:atomic-compactification`: on the stratum `a < b` the atom at `1` has mass
  `(k-a)/(b-a)`. -/
  atomOne : ∀ k : ℕ, a < b → a ≤ k →
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 (k - a),
          (⌈((n : ℝ) - b - i + 1) / ((b : ℝ) - a)⌉ : ℝ)) / ((n : ℝ) - k))
        atTop (𝓝 (((k : ℝ) - a) / ((b : ℝ) - a)))

/-- **Paper `thm:classification`(3), assembled.**  Every clause but `rationalSturm` is
unconditional given positivity of the parameters; `rationalSturm` restates `thm:rational-sturm`
with its hypothesis bundle intact. -/
theorem main_classification_rational (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    MainClassificationRational α β where
  cutoff _n _k p hk hn := staircaseMinor_rational_eq_zero α β p hk hn
  terminal _n hbn hR := isGreatest_nonvanishing_rank_real α β hα hβ hbn hR
  rationalSturm _ _ _ _ _ hR n hn := RationalSturm.rational_sturm hR n hn
  collapseZero hab p j := terminal_staircaseMinor_numer_of_roots α β p hab j
  collapseOne hab p j := terminal_staircaseMinor_denom_of_roots α β p hab j
  atomZero _k hab hbk := tendsto_delta_zero_density hab hbk
  atomOne _k hab hak := tendsto_delta_one_density hab hak

/-- **Paper `eq:balanced-terminal-full` with `eq:balanced-collapse` and `thm:terminal-rank`(3),
the balanced stratum `a = b = R`.**  The terminal staircase is `K p^R` times the `n-R`-th
power of an affine factor.  For odd `R` that factor vanishes at the single interior point
`p_* = B_*/(A_*+B_*)`, and for even `R` it is strictly positive on `[0,1]`, so the terminal
rank carries no zero there. -/
theorem terminal_collapse_balanced {r : ℕ} (hr : 0 < r) (γ δ : Fin r → ℝ)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ j, 0 < δ j) :
    (∀ (p : ℝ) (j : ℕ),
        staircaseMinor p (ratSymbol (numerPoly γ) (denomPoly δ)) r (r + j)
          = terminalConst γ δ r * p ^ r
            * (p * (∏ i, γ i) + (-1) ^ r * ((1 - p) * ∏ j, δ j)) ^ j) ∧
      (Odd r → ∃ pstar ∈ Set.Ioo (0 : ℝ) 1, ∀ p : ℝ,
        p * (∏ i, γ i) + (-1) ^ r * ((1 - p) * ∏ j, δ j)
          = ((∏ i, γ i) + ∏ j, δ j) * (p - pstar)) ∧
      (Even r → ∀ p ∈ Set.Icc (0 : ℝ) 1,
        0 < p * (∏ i, γ i) + (-1) ^ r * ((1 - p) * ∏ j, δ j)) := by
  have hA : (0 : ℝ) < ∏ i, γ i := Finset.prod_pos fun i _ => hγ i
  have hB : (0 : ℝ) < ∏ j, δ j := Finset.prod_pos fun j _ => hδ j
  refine ⟨fun p j => terminal_staircaseMinor_balanced_of_roots hr γ δ p j, fun hodd => ?_,
    fun heven p hp => balanced_even_pos heven hA hB hp.1 hp.2⟩
  exact ⟨_, pStar_mem_Ioo hA hB, fun p => balanced_odd_collapse hodd (by positivity)⟩

end Rational

end EdreiClass
