import EdreiClass.QModel
import EdreiClass.Deformation

/-!
# Attainment of the `q`-band maximum and the mixed contour--residue expansion

Formalizes `shields-2026-edrei-spectral-classification.tex`, §11 «Cross-rank increments
and ordered subclasses» (`thm:q-rank-order`) and Appendix A «Uniform meromorphic Andréief
and residue estimates» (`prop:app-local-extraction`, `eq:app-packet-extraction`).

Two gaps left open by `QModel` and `Deformation` are closed here.

* `QModel` proves the strict outward nesting `eq:q-band-order` from an `IsGreatest`
  hypothesis: that `M_{q,k} = max_{q<s<1} Φ_{q,k}(s)` is attained was not proved.  It is
  proved here on the domain the paper maximizes over, the open interval `q < s < 1`,
  which is `uDomain` in the variable `u`.  Two facts do it.  Every term of `L_k` is
  negative on that interval, so `L_k` is bounded above by any single one of its terms;
  taking the two terms that degenerate at the endpoints, `ℓ(a/2 ∓ u)`, and `ell_le_log`,
  gives `L_k → -∞` at both ends of the interval.  A concave function on an open interval
  is continuous (`ConcaveOn.continuousOn`), so the maximum is attained on a compact
  sub-interval and is a maximum on the whole interval.  `q_band_ssubset_attained` is then
  `eq:q-band-order` with no hypothesis but `0 < a` and `1 ≤ k`.

* `Deformation` proves `prop:app-local-extraction` at rank `k = 1` and leaves the
  `k`-variable expansion open.  The `k` contour deformations are run here
  simultaneously.  Writing each residue as a small circle about its root turns the
  deformation into an identity between torus integrals of one integrand at different
  center and radius vectors, so the whole expansion stays inside `torusIntegral`:
  `torusIntegral_deform_expansion` peels the variables one at a time and produces the sum
  over `Fin k → Option (Fin N)`, a variable being sent either to the outer contour
  (`none`) or to a root (`some i`), with the sign `mixSign` contributing `-1` per residue
  taken.  `circleIntegralPow_deform_expansion` restates it on the `circleIntegralPow` the
  Andréief representation is written in.  Three regroupings follow.
  `torusIntegral_deform_expansion_bool` is the form the paper states, `2^k` term types
  indexed by which variables were left outside; `deform_expansion_two` is `k = 2` with
  its four types written out; and `torusIntegral_deform_split` separates the all-residue
  term, the sum over assignments `Fin k → Fin N` carrying the sign `(-1) ^ k`, from a
  remainder whose every term leaves at least one variable on the outer contour
  (`exists_none_of_not_allResidue`).  That split is the shape the estimate needs: the
  head is what `AndreiefRep.det_staircase_eq_root_subset` evaluates and the tail is what
  `norm_circleIntegralPow_outer_div_le` bounds.

  The single-coordinate step the induction consumes is the hypothesis `DeformStep`, a
  one-variable deformation quantified over the coordinate and over the configuration of
  the other contours.  That configuration is a `MixedConfig` — every frozen contour is
  the starting circle, the enlarged circle, or a small circle about a marked point — and
  `mixedConfig_mix` is the fact that the induction reaches no other.  Quantifying over
  every configuration instead would make the hypothesis unusable: a frozen contour
  through a pole of the integrand carries a non-integrable singularity, and there none of
  the three torus integrals is the integral it is written as.
  `torusIntegral_deform_coord` reduces one field of `DeformStep` to a genuinely
  one-variable statement about the partially integrated integrand, via
  `torusIntegral_succAbove`; `DeformAndreief.deformStep_andreief` supplies the whole
  hypothesis for the paper's integrand, so the expansion is proved at every `k` and so is
  its instantiation.

Sorry-free.
-/

namespace EdreiClass.Closures

open Set Filter

/-! ## The `q`-model maximum is attained

`thm:q-rank-order` maximizes `Φ_{q,k}` over the open interval `q < s < 1`, which is
`QModel.uDomain a` in the variable `u` of `s = √q e^u`.  The maximum is attained there.
-/

section QMax

open EdreiClass.QModel

/-- `ℓ(x) = log tanh(x/2) ≤ log x` on `(0,∞)`.  Through `tanh(x/2) = (1-e^{-x})/(1+e^{-x})`
the denominator is at least `1` and `1 - e^{-x} ≤ x`, so the whole quotient is at most `x`.
This is the bound that sends `ℓ` to `-∞` at the origin at a rate one can name. -/
theorem ell_le_log {x : ℝ} (hx : 0 < x) : ell x ≤ Real.log x := by
  have hE : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE0 : (0 : ℝ) < Real.exp (-x) := Real.exp_pos _
  have hlin : 1 - Real.exp (-x) ≤ x := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hnum : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hden : (1 : ℝ) ≤ 1 + Real.exp (-x) := by linarith
  have hquot : Real.tanh (x / 2) ≤ x := by
    rw [tanh_half_eq]
    calc (1 - Real.exp (-x)) / (1 + Real.exp (-x)) ≤ (1 - Real.exp (-x)) / 1 :=
          div_le_div_of_nonneg_left hnum.le zero_lt_one hden
      _ = 1 - Real.exp (-x) := by ring
      _ ≤ x := hlin
  exact Real.log_le_log (tanh_pos (by linarith)) hquot

/-- `A_0 = a/2`: the node that degenerates at either end of the parameter range. -/
theorem nodeA_zero (a : ℝ) : nodeA a 0 = a / 2 := by
  simp only [nodeA, Nat.cast_zero]; ring

/-- `L_k` is bounded above by the first term of its reflected tail: every other term is
negative on the parameter range.  Since `A_0 - u → 0` as `u ↑ a/2`, this is the upper
endpoint half of `L_k → -∞`. -/
theorem bigL_le_tail_head {a u : ℝ} (ha : 0 < a) (hu : u ∈ uDomain a) (k : ℕ) :
    bigL a k u ≤ ell (a / 2 - u) := by
  have hblock : (∑ m ∈ Finset.range k, ell (nodeA a m + u)) ≤ 0 :=
    Finset.sum_nonpos fun m _ => (ell_neg (nodeA_add_pos ha hu m)).le
  have hsum := summable_tail ha u
  have htail : (∑' m : ℕ, ell (nodeA a m - u)) ≤ ell (nodeA a 0 - u) := by
    rw [hsum.tsum_eq_zero_add]
    have : (∑' m : ℕ, ell (nodeA a (m + 1) - u)) ≤ 0 :=
      tsum_nonpos fun m => (ell_neg (nodeA_sub_pos ha hu (m + 1))).le
    linarith
  rw [nodeA_zero] at htail
  simp only [bigL]
  linarith

/-- `L_k` is bounded above by the first term of its forward block, for `k ≥ 1`.  Since
`A_0 + u → 0` as `u ↓ -a/2`, this is the lower endpoint half of `L_k → -∞`. -/
theorem bigL_le_block_head {a u : ℝ} (ha : 0 < a) (hu : u ∈ uDomain a) {k : ℕ} (hk : 0 < k) :
    bigL a k u ≤ ell (a / 2 + u) := by
  have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
  have hrest : (∑ m ∈ (Finset.range k).erase 0, ell (nodeA a m + u)) ≤ 0 :=
    Finset.sum_nonpos fun m _ => (ell_neg (nodeA_add_pos ha hu m)).le
  have hblock : (∑ m ∈ Finset.range k, ell (nodeA a m + u)) ≤ ell (nodeA a 0 + u) := by
    rw [← Finset.sum_erase_add _ _ h0]
    linarith
  rw [nodeA_zero] at hblock
  have := tail_nonpos ha hu
  simp only [bigL]
  linarith

/-- `L_k` is continuous on the parameter range: it is concave there and the range is
open.  No uniform convergence of the reflected tail is needed. -/
theorem continuousOn_bigL {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    ContinuousOn (bigL a k) (uDomain a) :=
  (bigL_strictConcaveOn ha hk).concaveOn.continuousOn isOpen_Ioo

/-- **The maximum of `thm:q-rank-order` is attained.**  On the parameter range
`q < s < 1` of the proof, `L_k` has a maximizer for every `k ≥ 1`.  Both endpoints send
`L_k` to `-∞`, so a compact sub-interval carries the maximum, and continuity on it does
the rest. -/
theorem exists_isMaxOn_bigL {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    ∃ u ∈ uDomain a, IsMaxOn (bigL a k) (uDomain a) u := by
  have h0mem : (0 : ℝ) ∈ uDomain a := ⟨by linarith, by linarith⟩
  set c : ℝ := bigL a k 0 with hc
  set δ : ℝ := min (a / 4) (Real.exp c / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδa : δ ≤ a / 4 := min_le_left _ _
  have hδc : δ ≤ Real.exp c / 2 := min_le_right _ _
  set K : Set ℝ := Icc (-(a / 2) + δ) (a / 2 - δ) with hK
  have hKsub : K ⊆ uDomain a := fun x hx =>
    ⟨by have := hx.1; linarith, by have := hx.2; linarith⟩
  have h0K : (0 : ℝ) ∈ K := ⟨by linarith, by linarith⟩
  -- outside `K` the function is already below its value at the origin
  have houter : ∀ u ∈ uDomain a, u ∉ K → bigL a k u < c := by
    intro u hu hnot
    have hsmall : ∀ y : ℝ, 0 < y → y < δ → ell y < c := by
      intro y hy0 hyδ
      have h1 : y < Real.exp c := by
        have : Real.exp c / 2 < Real.exp c := by
          have := Real.exp_pos c; linarith
        linarith
      calc ell y ≤ Real.log y := ell_le_log hy0
        _ < Real.log (Real.exp c) := Real.log_lt_log hy0 h1
        _ = c := Real.log_exp c
    rw [hK, mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi
    · have hpos : 0 < a / 2 + u := by have := hu.1; linarith
      exact lt_of_le_of_lt (bigL_le_block_head ha hu hk) (hsmall _ hpos (by linarith))
    · have hpos : 0 < a / 2 - u := by have := hu.2; linarith
      exact lt_of_le_of_lt (bigL_le_tail_head ha hu k) (hsmall _ hpos (by linarith))
  obtain ⟨u₀, hu₀K, hu₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, h0K⟩ ((continuousOn_bigL ha hk).mono hKsub)
  refine ⟨u₀, hKsub hu₀K, isMaxOn_iff.mpr fun u hu => ?_⟩
  by_cases hmem : u ∈ K
  · exact isMaxOn_iff.mp hu₀ u hmem
  · exact le_of_lt (lt_of_lt_of_le (houter u hu hmem) (isMaxOn_iff.mp hu₀ 0 h0K))

/-- The maximizer of `thm:q-rank-order` exists and is unique — the `u_k` of the proof.
Existence is `exists_isMaxOn_bigL`, uniqueness `QModel.bigL_isMaxOn_unique`. -/
theorem existsUnique_isMaxOn_bigL {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    ∃! u, u ∈ uDomain a ∧ IsMaxOn (bigL a k) (uDomain a) u := by
  obtain ⟨u, hu, hmax⟩ := exists_isMaxOn_bigL ha hk
  exact ⟨u, ⟨hu, hmax⟩, fun v hv => bigL_isMaxOn_unique ha hk hv.1 hu hv.2 hmax⟩

/-- The maximum value is attained as a greatest element of the image, which is the shape
`QModel.q_band_ssubset` asks for. -/
theorem exists_isGreatest_bigL {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    ∃ v, IsGreatest (bigL a k '' uDomain a) v := by
  obtain ⟨u, hu, hmax⟩ := exists_isMaxOn_bigL ha hk
  exact ⟨bigL a k u, ⟨u, hu, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact isMaxOn_iff.mp hmax w hw⟩

/-- `log M_{q,k}`: the maximum of `L_k` over the parameter range `q < s < 1`. -/
noncomputable def bigLMax (a : ℝ) (k : ℕ) : ℝ := sSup (bigL a k '' uDomain a)

/-- `bigLMax` is the maximum, not merely a supremum. -/
theorem isGreatest_bigLMax {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    IsGreatest (bigL a k '' uDomain a) (bigLMax a k) := by
  obtain ⟨v, hv⟩ := exists_isGreatest_bigL ha hk
  rw [bigLMax, hv.csSup_eq]
  exact hv

/-- **`eq:q-band-order`, unconditionally.**  With `M_{q,k} = exp(max_{q<s<1} L_k)` and
`p_{q,k} = (1+M_{q,k})⁻¹`, the band at rank `k` sits strictly inside the band at rank
`k+2`, strictly at both endpoints.  This is `QModel.q_band_ssubset` with its two
`IsGreatest` hypotheses discharged on the domain the paper maximizes over. -/
theorem q_band_ssubset_attained {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    band (bandUpper (Real.exp (bigLMax a k)))
      ⊂ band (bandUpper (Real.exp (bigLMax a (k + 2)))) :=
  q_band_ssubset ha (subset_refl _) hk (isGreatest_bigLMax ha (by omega))
    (isGreatest_bigLMax ha hk)

end QMax

/-! ## The `k`-fold contour--residue expansion -/

section Expansion

open MeasureTheory

/-- `Fin.snoc` read at an index below the join. -/
private theorem snoc_apply_lt {j : ℕ} {α : Type*} (s : Fin j → α) (x : α) {v : ℕ}
    (h : v < j) (h' : v < j + 1) :
    Fin.snoc (α := fun _ => α) s x ⟨v, h'⟩ = s ⟨v, h⟩ := by
  have hcast : (⟨v, h'⟩ : Fin (j + 1)) = Fin.castSucc ⟨v, h⟩ := rfl
  rw [hcast, Fin.snoc_castSucc]

/-- `Fin.snoc` read at the join. -/
private theorem snoc_apply_eq {j : ℕ} {α : Type*} (s : Fin j → α) (x : α) (h' : j < j + 1) :
    Fin.snoc (α := fun _ => α) s x ⟨j, h'⟩ = x := by
  have hlast : (⟨j, h'⟩ : Fin (j + 1)) = Fin.last j := rfl
  rw [hlast, Fin.snoc_last]

/-- A selection of the first `j` variables: `none` sends a variable out to the large
contour, `some i` takes its residue at the root `ζ i`. -/
abbrev Selection (j N : ℕ) : Type := Fin j → Option (Fin N)

/-- Center vector once the first `j` of `k` variables have been decided by `s`.  A variable
still undecided, or sent to the outer contour, is centered at the origin; one that took a
residue is centered at its root. -/
noncomputable def mixCentre {N : ℕ} (ζ : Fin N → ℂ) {j k : ℕ} (s : Selection j N) :
    Fin k → ℂ :=
  fun a => if h : (a : ℕ) < j then (s ⟨a, h⟩).elim 0 ζ else 0

/-- Radius vector once the first `j` of `k` variables have been decided by `s`: `R` on the
outer contour, `ε` on a small circle about a root, and the starting radius `ρ` on the
variables not yet decided. -/
def mixRadius (ρ R ε : ℝ) {j k N : ℕ} (s : Selection j N) : Fin k → ℝ :=
  fun a => if h : (a : ℕ) < j then (s ⟨a, h⟩).elim R fun _ => ε else ρ

/-- The sign `(-1) ^ (number of variables that took a residue)`. -/
noncomputable def mixSign {j N : ℕ} (s : Selection j N) : ℂ :=
  ∏ a, (s a).elim 1 fun _ => -1

theorem mixSign_snoc {j N : ℕ} (s : Selection j N) (x : Option (Fin N)) :
    mixSign (Fin.snoc s x) = mixSign s * x.elim 1 fun _ => -1 := by
  simp [mixSign, Fin.prod_univ_castSucc]

theorem mixCentre_snoc {j k N : ℕ} (hj : j < k) (ζ : Fin N → ℂ) (s : Selection j N)
    (x : Option (Fin N)) :
    (mixCentre ζ (Fin.snoc s x) : Fin k → ℂ)
      = Function.update (mixCentre ζ s) ⟨j, hj⟩ (x.elim 0 ζ) := by
  funext a
  rcases lt_trichotomy (a : ℕ) j with h | h | h
  · rw [Function.update_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)]
    simp only [mixCentre]
    rw [dite_eq_left (by omega : (a : ℕ) < j + 1), dite_eq_left h, snoc_apply_lt s x h]
  · have hae : a = (⟨j, hj⟩ : Fin k) := Fin.ext h
    subst hae
    rw [Function.update_self]
    simp only [mixCentre]
    rw [dite_eq_left (Nat.lt_succ_self j), snoc_apply_eq s x]
  · rw [Function.update_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)]
    simp only [mixCentre]
    rw [dite_eq_right (by omega : ¬ (a : ℕ) < j + 1), dite_eq_right (by omega : ¬ (a : ℕ) < j)]

theorem mixRadius_snoc {j k N : ℕ} (hj : j < k) (ρ R ε : ℝ) (s : Selection j N)
    (x : Option (Fin N)) :
    (mixRadius ρ R ε (Fin.snoc s x) : Fin k → ℝ)
      = Function.update (mixRadius ρ R ε s) ⟨j, hj⟩ (x.elim R fun _ => ε) := by
  funext a
  rcases lt_trichotomy (a : ℕ) j with h | h | h
  · rw [Function.update_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)]
    simp only [mixRadius]
    rw [dite_eq_left (by omega : (a : ℕ) < j + 1), dite_eq_left h, snoc_apply_lt s x h]
  · have hae : a = (⟨j, hj⟩ : Fin k) := Fin.ext h
    subst hae
    rw [Function.update_self]
    simp only [mixRadius]
    rw [dite_eq_left (Nat.lt_succ_self j), snoc_apply_eq s x]
  · rw [Function.update_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)]
    simp only [mixRadius]
    rw [dite_eq_right (by omega : ¬ (a : ℕ) < j + 1), dite_eq_right (by omega : ¬ (a : ℕ) < j)]

theorem mixCentre_undecided {j k N : ℕ} (hj : j < k) (ζ : Fin N → ℂ) (s : Selection j N) :
    (mixCentre ζ s : Fin k → ℂ) ⟨j, hj⟩ = 0 :=
  dite_eq_right (Nat.lt_irrefl j)

theorem mixRadius_undecided {j k N : ℕ} (hj : j < k) (ρ R ε : ℝ) (s : Selection j N) :
    (mixRadius ρ R ε s : Fin k → ℝ) ⟨j, hj⟩ = ρ :=
  dite_eq_right (Nat.lt_irrefl j)

theorem mixCentre_zero {k N : ℕ} (ζ : Fin N → ℂ) (s : Selection 0 N) :
    (mixCentre ζ s : Fin k → ℂ) = 0 := by
  funext a; exact dite_eq_right (by omega)

theorem mixRadius_zero {k N : ℕ} (ρ R ε : ℝ) (s : Selection 0 N) :
    (mixRadius ρ R ε s : Fin k → ℝ) = fun _ => ρ := by
  funext a; exact dite_eq_right (by omega)

theorem mixCentre_full {k N : ℕ} (ζ : Fin N → ℂ) (s : Selection k N) :
    (mixCentre ζ s : Fin k → ℂ) = fun a => (s a).elim 0 ζ := by
  funext a; rw [mixCentre, dite_eq_left a.isLt, Fin.eta]

theorem mixRadius_full {k N : ℕ} (ρ R ε : ℝ) (s : Selection k N) :
    (mixRadius ρ R ε s : Fin k → ℝ) = fun a => (s a).elim R fun _ => ε := by
  funext a; rw [mixRadius, dite_eq_left a.isLt, Fin.eta]

/-- Splitting a selection of `j + 1` variables into its first `j` choices and its last. -/
def selectionSnocEquiv (j N : ℕ) : Selection j N × Option (Fin N) ≃ Selection (j + 1) N where
  toFun p := Fin.snoc p.1 p.2
  invFun s := (Fin.init s, s (Fin.last j))
  left_inv p := by simp [Fin.init_snoc]
  right_inv s := Fin.snoc_init_self s

theorem sum_selection_succ {j N : ℕ} (f : Selection (j + 1) N → ℂ) :
    ∑ s : Selection (j + 1) N, f s
      = ∑ s : Selection j N, ∑ x : Option (Fin N), f (Fin.snoc s x) := by
  rw [← (selectionSnocEquiv j N).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem mixSign_snoc_none {j N : ℕ} (s : Selection j N) :
    mixSign (Fin.snoc s (none : Option (Fin N))) = mixSign s := by
  rw [mixSign_snoc]; exact mul_one _

theorem mixSign_snoc_some {j N : ℕ} (s : Selection j N) (i : Fin N) :
    mixSign (Fin.snoc s (some i)) = -mixSign s := by
  rw [mixSign_snoc]
  change mixSign s * (-1 : ℂ) = -mixSign s
  ring

theorem mixCentre_snoc_none {j k N : ℕ} (hj : j < k) (ζ : Fin N → ℂ) (s : Selection j N) :
    (mixCentre ζ (Fin.snoc s (none : Option (Fin N))) : Fin k → ℂ) = mixCentre ζ s := by
  rw [mixCentre_snoc hj]
  change Function.update (mixCentre ζ s : Fin k → ℂ) ⟨j, hj⟩ 0 = mixCentre ζ s
  rw [← mixCentre_undecided hj ζ s, Function.update_eq_self]

theorem mixCentre_snoc_some {j k N : ℕ} (hj : j < k) (ζ : Fin N → ℂ) (s : Selection j N)
    (i : Fin N) :
    (mixCentre ζ (Fin.snoc s (some i)) : Fin k → ℂ)
      = Function.update (mixCentre ζ s) ⟨j, hj⟩ (ζ i) := mixCentre_snoc hj ζ s (some i)

theorem mixRadius_snoc_none {j k N : ℕ} (hj : j < k) (ρ R ε : ℝ) (s : Selection j N) :
    (mixRadius ρ R ε (Fin.snoc s (none : Option (Fin N))) : Fin k → ℝ)
      = Function.update (mixRadius ρ R ε s) ⟨j, hj⟩ R := mixRadius_snoc hj ρ R ε s none

theorem mixRadius_snoc_some {j k N : ℕ} (hj : j < k) (ρ R ε : ℝ) (s : Selection j N)
    (i : Fin N) :
    (mixRadius ρ R ε (Fin.snoc s (some i)) : Fin k → ℝ)
      = Function.update (mixRadius ρ R ε s) ⟨j, hj⟩ ε := mixRadius_snoc hj ρ R ε s (some i)

/-- **The contours `eq:app-packet-extraction` puts a variable on.**  Each of the `k`
contours of the expansion is one of three circles: the starting circle `|t| = ρ`, the
enlarged circle `|t| = R`, or a small circle of radius `ε` about one of the marked points
`ζ i`.  Nothing else occurs, which is what `mixedConfig_mix` records. -/
def MixedConfig {k N : ℕ} (ζ : Fin N → ℂ) (ρ R ε : ℝ) (c : Fin k → ℂ) (r : Fin k → ℝ) : Prop :=
  ∀ b : Fin k, (c b = 0 ∧ r b = ρ) ∨ (c b = 0 ∧ r b = R) ∨ ∃ i : Fin N, c b = ζ i ∧ r b = ε

/-- Every configuration the expansion reaches is a mixed configuration: a variable is
undecided (`ρ`), sent out (`R`), or on a small circle about a marked point (`ε`). -/
theorem mixedConfig_mix {j k N : ℕ} (ζ : Fin N → ℂ) (ρ R ε : ℝ) (s : Selection j N) :
    MixedConfig ζ ρ R ε (mixCentre ζ s : Fin k → ℂ) (mixRadius ρ R ε s) := by
  intro b
  simp only [mixCentre, mixRadius]
  by_cases h : (b : ℕ) < j
  · rw [dite_eq_left h, dite_eq_left h]
    cases hs : s ⟨b, h⟩ with
    | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | some i => exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)
  · rw [dite_eq_right h, dite_eq_right h]
    exact Or.inl ⟨rfl, rfl⟩

/-- **One deformation, in one variable, inside a `k`-fold contour integral.**  This is the
hypothesis the expansion consumes: the `a`-th contour of a torus integral moves from the
starting radius `ρ` out to `R`, leaving behind a small circle of radius `ε` about each of
the `N` marked points `ζ i`, with the other `k - 1` contours held fixed.  `eq:app-andreief`
puts the integrand in exactly this form.

The frozen contours are quantified over, and not only the starting configuration: that is
what makes the `k` deformations independent, since the induction reaches configurations in
which some variables already sit on the enlarged contour or on small circles about marked
points.  They are quantified over as `MixedConfig`, which is exactly the set of
configurations `eq:app-packet-extraction` visits.  A configuration outside it is not
excluded for convenience — a frozen contour through a zero of `H_p` carries a
non-integrable singularity, and there neither side of the identity is the integral it is
written as.

Beyond that the frozen contours cost the Andréief integrand nothing, because the poles in
the `a`-th variable are the same wherever the other contours are --- the Vandermonde factor
sits in the numerator, so there is no pole at `t a = t b` to cross.
`DeformAndreief.deformStep_andreief` discharges the whole of it under the hypotheses of
`prop:app-local-extraction`. -/
def DeformStep {k N : ℕ} (G : (Fin k → ℂ) → ℂ) (ζ : Fin N → ℂ) (ρ R ε : ℝ) : Prop :=
  ∀ (a : Fin k) (c : Fin k → ℂ) (r : Fin k → ℝ), MixedConfig ζ ρ R ε c r → c a = 0 → r a = ρ →
    (∯ t in T(c, r), G t)
      = (∯ t in T(c, Function.update r a R), G t)
        - ∑ i : Fin N, ∯ t in T(Function.update c a (ζ i), Function.update r a ε), G t

/-- **`DeformStep` is a one-variable statement.**  Fixing the other `k - 1` contours,
`torusIntegral_succAbove` writes each of the three `k`-fold integrals as a circle integral
in the `a`-th variable of one and the same partially integrated integrand
`x ↦ ∯ y in T(c ∘ a.succAbove, r ∘ a.succAbove), G (a.insertNth x y)`; the centers and
radii of the other variables are untouched by `Function.update` at `a`.  So a single field
of `DeformStep` follows from the one-variable deformation `hone`, which is the shape
`circleIntegral_deform_of_simplePoles` produces once the partially integrated integrand is
known to be meromorphic with simple poles at the `ζ i` — a hypothesis about `G` that is not
established here. -/
theorem torusIntegral_deform_coord {n N : ℕ} (G : (Fin (n + 1) → ℂ) → ℂ) (ζ : Fin N → ℂ)
    (ρ R ε : ℝ) (a : Fin (n + 1)) (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ)
    (hc : c a = 0) (hr : r a = ρ)
    (hint : TorusIntegrable G c r)
    (hintR : TorusIntegrable G c (Function.update r a R))
    (hintε : ∀ i : Fin N, TorusIntegrable G (Function.update c a (ζ i)) (Function.update r a ε))
    (hone : (∮ x in C((0 : ℂ), ρ), ∯ y in T(c ∘ a.succAbove, r ∘ a.succAbove),
              G (a.insertNth x y))
        = (∮ x in C((0 : ℂ), R), ∯ y in T(c ∘ a.succAbove, r ∘ a.succAbove),
              G (a.insertNth x y))
          - ∑ i : Fin N, ∮ x in C(ζ i, ε), ∯ y in T(c ∘ a.succAbove, r ∘ a.succAbove),
              G (a.insertNth x y)) :
    (∯ t in T(c, r), G t)
      = (∯ t in T(c, Function.update r a R), G t)
        - ∑ i : Fin N, ∯ t in T(Function.update c a (ζ i), Function.update r a ε), G t := by
  have hcompr : ∀ v : ℝ, (Function.update r a v) ∘ a.succAbove = r ∘ a.succAbove := by
    intro v; funext m; exact Function.update_of_ne (Fin.succAbove_ne a m) _ _
  have hcompc : ∀ v : ℂ, (Function.update c a v) ∘ a.succAbove = c ∘ a.succAbove := by
    intro v; funext m; exact Function.update_of_ne (Fin.succAbove_ne a m) _ _
  have hres : ∀ i : Fin N,
      (∯ t in T(Function.update c a (ζ i), Function.update r a ε), G t)
        = ∮ x in C(ζ i, ε), ∯ y in T(c ∘ a.succAbove, r ∘ a.succAbove), G (a.insertNth x y) := by
    intro i
    rw [torusIntegral_succAbove (hintε i) a]
    simp only [hcompc, hcompr, Function.update_self]
  rw [torusIntegral_succAbove hint a, torusIntegral_succAbove hintR a]
  simp only [hres, hc, hr, hcompr, Function.update_self]
  exact hone

/-- **The `k` deformations run simultaneously.**  Peeling the variables one at a time,
`j` deformations of `DeformStep` turn the starting `k`-fold contour integral into a signed
sum over the ways of deciding the first `j` variables. -/
theorem torusIntegral_deform_expansion_aux {k N : ℕ} {G : (Fin k → ℂ) → ℂ} {ζ : Fin N → ℂ}
    {ρ R ε : ℝ} (hdef : DeformStep G ζ ρ R ε) :
    ∀ j : ℕ, j ≤ k →
      (∯ t in T((0 : Fin k → ℂ), fun _ => ρ), G t)
        = ∑ s : Selection j N,
            mixSign s * ∯ t in T(mixCentre ζ s, mixRadius ρ R ε s), G t := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Fintype.sum_unique, mixCentre_zero, mixRadius_zero]
    simp [mixSign]
  | succ j ih =>
    intro hj
    have hjk : j < k := by omega
    rw [ih (by omega), sum_selection_succ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_option]
    simp only [mixSign_snoc_none, mixSign_snoc_some, mixCentre_snoc_none hjk,
      mixCentre_snoc_some hjk, mixRadius_snoc_none hjk, mixRadius_snoc_some hjk]
    rw [hdef ⟨j, hjk⟩ (mixCentre ζ s) (mixRadius ρ R ε s) (mixedConfig_mix ζ ρ R ε s)
      (mixCentre_undecided hjk ζ s) (mixRadius_undecided hjk ρ R ε s), mul_sub, Finset.mul_sum]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring

/-- **`prop:app-local-extraction` at general rank.**  The `k` contour deformations of
`eq:app-packet-extraction` run simultaneously and expand the starting integral into a
signed sum over the selections `Fin k → Option (Fin N)`: each variable is either pushed
out to the large contour (`none`) or replaced by a small circle about one of the marked
points (`some i`), and a term carries the sign `(-1)` for each variable that took a
residue. -/
theorem torusIntegral_deform_expansion {k N : ℕ} {G : (Fin k → ℂ) → ℂ} {ζ : Fin N → ℂ}
    {ρ R ε : ℝ} (hdef : DeformStep G ζ ρ R ε) :
    (∯ t in T((0 : Fin k → ℂ), fun _ => ρ), G t)
      = ∑ s : Selection k N,
          mixSign s * ∯ t in T(fun a => (s a).elim 0 ζ, fun a => (s a).elim R fun _ => ε), G t := by
  rw [torusIntegral_deform_expansion_aux hdef k le_rfl]
  exact Finset.sum_congr rfl fun s _ => by rw [mixCentre_full, mixRadius_full]

/-- The expansion in the notation of `eq:app-andreief`, whose `k`-fold circle integral over
the torus of radius `ρ` is `circleIntegralPow k ρ`. -/
theorem circleIntegralPow_deform_expansion {k N : ℕ} {G : (Fin k → ℂ) → ℂ} {ζ : Fin N → ℂ}
    {ρ R ε : ℝ} (hdef : DeformStep G ζ ρ R ε) :
    circleIntegralPow k ρ G
      = ∑ s : Selection k N,
          mixSign s * ∯ t in T(fun a => (s a).elim 0 ζ, fun a => (s a).elim R fun _ => ε), G t := by
  rw [circleIntegralPow_eq_torusIntegral, torusIntegral_deform_expansion hdef]

/-- **The `2^k` term types.**  Grouping the selections by which variables took a residue
gives the `2^k` types of `eq:app-packet-extraction`: the type of `B : Fin k → Bool`
collects the terms whose residue variables are exactly `{a | B a}`, and inside a type the
sum runs over the assignments of marked points to those variables. -/
theorem torusIntegral_deform_expansion_bool {k N : ℕ} {G : (Fin k → ℂ) → ℂ} {ζ : Fin N → ℂ}
    {ρ R ε : ℝ} (hdef : DeformStep G ζ ρ R ε) :
    (∯ t in T((0 : Fin k → ℂ), fun _ => ρ), G t)
      = ∑ B : Fin k → Bool, ∑ s : Selection k N with (fun a => (s a).isSome) = B,
          mixSign s * ∯ t in T(mixCentre ζ s, mixRadius ρ R ε s), G t := by
  rw [torusIntegral_deform_expansion_aux hdef k le_rfl]
  exact (Finset.sum_fiberwise Finset.univ (fun (s : Selection k N) a => (s a).isSome) _).symm

/-- Sending every variable to a marked point. -/
def allResidueEmbedding (k N : ℕ) : (Fin k → Fin N) ↪ Selection k N where
  toFun v a := some (v a)
  inj' _ _ h := funext fun a => Option.some_injective _ (congrFun h a)

/-- A selection outside the image of `allResidueEmbedding` leaves at least one variable on
the outer contour.  This is what makes the remainder of `torusIntegral_deform_split`
estimable: `norm_circleIntegralPow_outer_div_le` needs `ℓ ≥ 1` outer variables. -/
theorem exists_none_of_not_allResidue {k N : ℕ} {s : Selection k N}
    (hs : s ∉ Finset.univ.map (allResidueEmbedding k N)) : ∃ a, s a = none := by
  by_contra h
  simp only [not_exists] at h
  have hsome : ∀ a, (s a).isSome := by
    intro a
    cases hsa : s a with
    | none => exact absurd hsa (h a)
    | some i => rfl
  exact hs (Finset.mem_map.mpr ⟨fun a => (s a).get (hsome a), Finset.mem_univ _,
    funext fun a => Option.some_get (hsome a)⟩)

theorem mixSign_allResidue {k N : ℕ} (v : Fin k → Fin N) :
    mixSign (fun a => some (v a)) = (-1) ^ k := by
  simp [mixSign]

/-- **The split `prop:app-local-extraction` makes.**  The expansion is the all-residue
term plus a remainder every one of whose terms leaves at least one variable on the outer
contour.  The all-residue term is what `det_staircase_eq_root_subset` evaluates, once each
small-circle integral is replaced by the residue it computes; each remainder term carries
`ℓ ≥ 1` outer variables and is the shape `norm_circleIntegralPow_outer_div_le` bounds by
`(s/R)^n`. -/
theorem torusIntegral_deform_split {k N : ℕ} {G : (Fin k → ℂ) → ℂ} {ζ : Fin N → ℂ}
    {ρ R ε : ℝ} (hdef : DeformStep G ζ ρ R ε) :
    (∯ t in T((0 : Fin k → ℂ), fun _ => ρ), G t)
      = (-1) ^ k * (∑ v : Fin k → Fin N, ∯ t in T(fun a => ζ (v a), fun _ => ε), G t)
        + ∑ s ∈ Finset.univ \ Finset.univ.map (allResidueEmbedding k N),
            mixSign s * ∯ t in T(mixCentre ζ s, mixRadius ρ R ε s), G t := by
  rw [torusIntegral_deform_expansion_aux hdef k le_rfl,
    ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map (allResidueEmbedding k N))),
    add_comm]
  congr 1
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show (allResidueEmbedding k N) v = fun a => some (v a) from rfl, mixSign_allResidue,
    mixCentre_full, mixRadius_full]
  rfl

/-- **The expansion at `k = 2`, written out.**  Two deformations produce the four term
types of `eq:app-packet-extraction`: both variables outside, either one taking a residue
while the other stays outside, and both taking residues.  The signs alternate with the
number of residues taken. -/
theorem deform_expansion_two {N : ℕ} {G : (Fin 2 → ℂ) → ℂ} {ζ : Fin N → ℂ} {ρ R ε : ℝ}
    (hdef : DeformStep G ζ ρ R ε) :
    (∯ t in T(![0, 0], ![ρ, ρ]), G t)
      = (∯ t in T(![0, 0], ![R, R]), G t)
        - (∑ i : Fin N, ∯ t in T(![ζ i, 0], ![ε, R]), G t)
        - (∑ i : Fin N, ∯ t in T(![0, ζ i], ![R, ε]), G t)
        + ∑ i : Fin N, ∑ i' : Fin N, ∯ t in T(![ζ i, ζ i'], ![ε, ε]), G t := by
  have u0c : ∀ x y v : ℂ, Function.update (![x, y] : Fin 2 → ℂ) 0 v = ![v, y] := by
    intro x y v; funext m; fin_cases m <;> simp
  have u1c : ∀ x y v : ℂ, Function.update (![x, y] : Fin 2 → ℂ) 1 v = ![x, v] := by
    intro x y v; funext m; fin_cases m <;> simp
  have u0r : ∀ x y v : ℝ, Function.update (![x, y] : Fin 2 → ℝ) 0 v = ![v, y] := by
    intro x y v; funext m; fin_cases m <;> simp
  have u1r : ∀ x y v : ℝ, Function.update (![x, y] : Fin 2 → ℝ) 1 v = ![x, v] := by
    intro x y v; funext m; fin_cases m <;> simp
  have m0 : MixedConfig ζ ρ R ε ![0, 0] ![ρ, ρ] := by
    intro b; fin_cases b <;> exact Or.inl ⟨by simp, by simp⟩
  have m1 : MixedConfig ζ ρ R ε ![0, 0] ![R, ρ] := by
    intro b
    fin_cases b
    · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
    · exact Or.inl ⟨by simp, by simp⟩
  have m2 : ∀ i : Fin N, MixedConfig ζ ρ R ε ![ζ i, 0] ![ε, ρ] := by
    intro i b
    fin_cases b
    · exact Or.inr (Or.inr ⟨i, by simp, by simp⟩)
    · exact Or.inl ⟨by simp, by simp⟩
  have h0 := hdef 0 ![0, 0] ![ρ, ρ] m0 (by simp) (by simp)
  have h1 := hdef 1 ![0, 0] ![R, ρ] m1 (by simp) (by simp)
  have h2 := fun i : Fin N => hdef 1 ![ζ i, 0] ![ε, ρ] (m2 i) (by simp) (by simp)
  simp only [u0c, u1c, u0r, u1r] at h0 h1 h2
  rw [h0, h1]
  simp only [h2, Finset.sum_sub_distrib]
  ring

end Expansion

end EdreiClass.Closures
