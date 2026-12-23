/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.RationalSigns

/-!
# `prop:app-even-positive` on a rational symbol, and the unconditional Sturm array

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`prop:app-even-positive`, `eq:app-Laplace`, `eq:hook-criterion`) and §10
«Rational hook compactification» (`sec:rational`, `thm:rational-sturm`).

`prop:app-even-positive` says `𝒟_{n,m}(p) > 0` on `(0,1)` for even `m ≤ R` and
`n ≥ m`.  At even `m` the Laplace expansion `eq:app-Laplace` has every sign equal
to `1`, so the determinant is a sum of nonnegative amplitudes and **one strictly
positive amplitude is the whole of the strict half**.  Two disjoint supplies
cover the two halves of `m ≤ R = max a b`.

* **`m ≤ a`.**  `RationalFactor.toeplitzMinor_range_pos` is `thm:hook` on the
  full window: the shape of `eq:app-lambda-mu` at `I = [n]` is an `n × m`
  rectangle, which holds no `(b+1) × (a+1)` block once `m ≤ a`, so the amplitude
  at `C = ∅` is positive.  `staircasePoly_pos_of_even_le_num` is the resulting
  positivity, with no relation assumed between `a` and `b`.
  `amp_univ_eq_det_hookMatrix` identifies that amplitude — `eq:app-Laplace` read
  at `p = 1`, where every other selection carries a vanishing factor — so
  `det_hookMatrix_pos_of_le_num` is `Δ_{n,m} > 0` for the alphabet `ρ_D` at every
  rank `m ≤ a` and either parity.  That is the branch `k ≤ a` of the positivity
  half of `eq:hook-criterion`, which `Hook` records as unproved at a *general*
  symbol.

* **`a < m ≤ b`.**  Here the amplitude at `C = ∅` is the hook minor `Δ_{n,m}`,
  which `eq:hook-criterion` makes *zero* for `n > b`, so the previous witness is
  genuinely gone.  `eq:D-duality` moves the question to the dual symbol, whose
  numerator degree is `b ≥ m`; at **even** `m` the constant `(-1)^{m(n+1)}` of
  `lem:scalar-duality` is `1`, so the cleared identity reads
  `(1-p)^m 𝒟_{n,m}(p) = p^m 𝒟^∨_{n,m}(1-p)` and the sign transports with no
  bookkeeping.  `staircasePoly_pos_of_even` is the two halves together, at every
  even `m ≤ max a b`.

`evenRankPositive_of_symbol` is `RationalSturm.EvenRankPositive`, so
`exists_isRationalStaircase` builds `RationalSturm.IsRationalStaircase` for a
concrete rational symbol `eq:rational-f` with positive alphabets **with no
carried field**: `even_lo` and `even_hi` join the seven
`RationalSigns.isRationalStaircase_of_symbol` already discharged.  Every
consequence in `RationalSturm` becomes unconditional there;
`exists_rootList_of_symbol` records the zero count of `thm:rational-sturm` in
that form.

The route does **not** pass through `Δ_{n,m} ≠ 0`.  That is not a shortcut but
the paper's own reading — «Proposition~\ref{prop:app-even-positive} is available
at every rank `m ≤ R`, including those at which `Δ_{n,m} = 0`» — and on `a < m`
the hook minor really does vanish, so a route demanding it could not reach that
stratum at all.  Where `m ≤ a`, the positivity half of `eq:hook-criterion` that
the amplitude needs is the one `RationalFactor` proves for the alphabet `ρ_D`,
not the general-symbol branch `Hook` records as missing.

Conventions are re-derived independently of the Lean in
`scripts/verify_appB_even_rank_positivity_3.py`: the sign collapse at even `m`,
the amplitude at `C = ∅` against `Δ_{n,m}`, `eq:hook-criterion` in both
directions, the cleared duality identity with constant `1`, and positivity on
`(0,1)` by an exact Sturm count — including six configurations with
`Δ_{n,m} = 0` and `𝒟_{n,m} > 0`.

Sorry-free.
-/

open scoped BigOperators

namespace EdreiClass

namespace EvenRank

/-! ## One positive amplitude suffices

`RationalOrders.candMinor_pos_of_even` reaches positivity from a single point
where the determinant is nonzero.  What the Laplace expansion actually asks for
is one step earlier and cheaper to supply: a single pair of selections whose
amplitude is positive, with every amplitude nonnegative.  The exponents
`p^{|s|}(1-p)^{n-|s|}` are strictly positive on `(0,1)`, so the sum is positive
term by term.
-/

/-- **`prop:app-even-positive`, the sum step.**  At even `k`, with every
amplitude of `eq:app-Laplace` nonnegative and one of them positive, the staircase
determinant `eq:candD` is strictly positive throughout `(0,1)`. -/
theorem candMinor_pos_of_amp_pos {d : ℕ → ℝ} {k n : ℕ} (hd0 : d 0 = 1) (hk : Even k)
    (hnn : ∀ s t : Finset (Fin n), 0 ≤ RationalOrders.amp d k n s t)
    {s₀ t₀ : Finset (Fin n)} (ht₀ : t₀.card = s₀.card)
    (hpos : 0 < RationalOrders.amp d k n s₀ t₀)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < candMinor p d k n := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  have hterm : ∀ s t : Finset (Fin n),
      0 ≤ p ^ s.card * (1 - p) ^ sᶜ.card * RationalOrders.amp d k n s t := fun s t =>
    mul_nonneg (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq.le _)) (hnn s t)
  rw [RationalOrders.candMinor_eq_sum_amp hd0 hk p]
  refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun t _ => hterm s t) ⟨s₀,
    Finset.mem_univ _, Finset.sum_pos' (fun t _ => hterm s₀ t) ⟨t₀, ?_, ?_⟩⟩
  · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ht₀⟩
  · exact mul_pos (mul_pos (pow_pos hp0 _) (pow_pos hq _)) hpos

/-! ## `m ≤ a`: the amplitude at `C = ∅`

`RationalFactor.isLeast_expCompl_zero` prices the endpoint `p = 1` by exhibiting
a pair of selections of full row set with a positive amplitude — that amplitude
is `Δ_{n,k}`, and `RationalFactor.toeplitzMinor_range_pos` is what makes it
positive.  Only its membership half is used here; the minimality is not needed.
-/

/-- The two selections of `eq:app-Laplace` behind a positive amplitude have the
same size, which is what puts the column set in `Finset.powersetCard`. -/
theorem card_eq_of_amp_pos {d : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    {st : Finset (Fin n) × Finset (Fin n)} (hpos : 0 < RationalOrders.amp d k n st.1 st.2) :
    st.2.card = st.1.card := by
  obtain ⟨-, -, hc, -⟩ := RationalFactor.amp_structure hkn (ne_of_gt hpos)
  rw [← RationalFactor.card_image_val st.2]
  exact hc

/-- **The amplitude at `C = ∅` is the hook minor.**  Read `eq:app-Laplace` at
`p = 1`: every selection but the full one carries a factor `(1-p)^{|Cᶜ|}` and
dies, the shift minor of the empty pair is `1`, and the sign is `(-1)^{2 idxSum}`.
What is left is `Δ_{n,k}` of `eq:hook-criterion`, at every rank. -/
theorem amp_univ_eq_det_hookMatrix (d : ℕ → ℝ) (k n : ℕ) :
    RationalOrders.amp d k n Finset.univ Finset.univ = (hookMatrix d n k).det := by
  have h := LaplaceSet.det_pencil_eq_sum_minor (symbolWindow d k n) (shiftPow (R := ℝ) k n) 1
  rw [sub_self, zero_smul, add_zero, one_smul] at h
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))] at h
  · rw [Finset.powersetCard_self, Finset.sum_singleton, Finset.compl_univ,
      Finset.card_empty, pow_zero, mul_one, one_pow, one_mul,
      Even.neg_one_pow ⟨LaplaceSet.idxSum (Finset.univ : Finset (Fin n)), rfl⟩,
      one_mul] at h
    rw [det_hookMatrix_eq_det_symbolWindow, h, RationalOrders.amp, Finset.compl_univ]
  · intro s _ hs
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : sᶜ.card ≠ 0 := fun h0 =>
      hs ((Finset.compl_eq_empty_iff s).mp (Finset.card_eq_zero.mp h0))
    rw [zero_pow hne, mul_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- **The positivity half of `eq:hook-criterion` on the branch `k ≤ a`, for a
rational symbol.**  `Hook` records this branch as unproved at a general symbol;
for the alphabet `ρ_D` of `eq:app-skew-Schur` it is `toeplitzMinor_range_pos`
read through the amplitude at `C = ∅`.  No relation is assumed between `a` and
`b`, and no parity is asked of `k`. -/
theorem det_hookMatrix_pos_of_le_num {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {n k : ℕ} (hkn : k ≤ n) (hka : k ≤ a)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    0 < (hookMatrix d n k).det := by
  obtain ⟨⟨st, hstpos, hstcard⟩, -⟩ :=
    RationalFactor.isLeast_expCompl_zero hd (Lk := n) (L := n + k) rfl hkn le_rfl hka hβ hα
  have hcard1 : st.1.card = Fintype.card (Fin n) := by
    have hle : st.1.card ≤ n := by
      have h' := Finset.card_le_univ st.1
      rwa [Fintype.card_fin] at h'
    rw [Fintype.card_fin]
    omega
  have h1 : st.1 = Finset.univ := Finset.eq_univ_of_card _ hcard1
  have h2 : st.2 = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [card_eq_of_amp_pos hkn hstpos]; exact hcard1)
  rw [h1, h2, amp_univ_eq_det_hookMatrix] at hstpos
  exact hstpos

/-- **`prop:app-even-positive` below the numerator degree.**  For a finite
rational symbol `eq:rational-f` with positive alphabets and even rank `k ≤ a`,
the staircase polynomial is strictly positive on `(0,1)`, at every `n ≥ k` and
with no relation assumed between `a` and `b`.

The positive amplitude is the one at `C = ∅`, which `thm:hook` on the full window
supplies: an `n × k` rectangle holds no `(b+1) × (a+1)` block when `k ≤ a`. -/
theorem staircasePoly_pos_of_even_le_num {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {k n : ℕ} (hk : Even k) (hkn : k ≤ n) (hka : k ≤ a)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (staircasePoly d k n).eval p := by
  have hd0 : d 0 = 1 := by rw [hd 0, superHom_zero]
  rw [RationalSturm.eval_staircasePoly_eq_candMinor d k n hd0]
  refine candMinor_pos_of_amp_pos hd0 hk
    (RationalFactor.amp_nonneg hd (Lk := n) (L := n + k) rfl hkn le_rfl
      (fun i hi => (hβ i hi).le) (fun i hi => (hα i hi).le))
    (s₀ := Finset.univ) (t₀ := Finset.univ) rfl ?_ hp0 hp1
  rw [amp_univ_eq_det_hookMatrix]
  exact det_hookMatrix_pos_of_le_num hd hkn hka hβ hα

/-! ## `a < m ≤ b`: the reflection

Above the numerator degree the amplitude at `C = ∅` is the hook minor, and
`eq:hook-criterion` makes it vanish for `n > b`.  `eq:D-duality` exchanges the two
degrees, so the dual symbol has numerator degree `b` and the previous section
applies to it; at even `k` the constant of `lem:scalar-duality` is `1` and the
positivity crosses unchanged.
-/

/-- **`eq:D-duality` in cleared form at even rank.**  The constant
`(-1)^{k(n+1)}` of `lem:scalar-duality` is `1` when `k` is even, so the reflection
carries the staircase polynomial of a rational symbol to that of its dual with no
sign. -/
theorem eval_duality_of_even {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {k n : ℕ} (hk : Even k) (hkn : k ≤ n) (p : ℝ) :
    (1 - p) ^ k * (staircasePoly d k n).eval p
      = p ^ k * (staircasePoly d' k n).eval (1 - p) := by
  have hdu : ((1 : Polynomial ℝ) - Polynomial.X) ^ k * staircasePoly d k n
      = Polynomial.C ((-1 : ℝ) ^ (k * (n + 1))) * Polynomial.X ^ k
        * reflectHom (staircasePoly d' k n) :=
    RationalFactor.duality_of_coeff d d' hkn
      fun m hm => HEInvolution.coeff_pencilInv_duality hd hd' hm
  have heval := congrArg (Polynomial.eval p) hdu
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, eval_reflectHom] at heval
  rw [(hk.mul_right (n + 1)).neg_one_pow, one_mul] at heval
  exact heval

/-- **`prop:app-even-positive` on a rational symbol.**  For a finite rational
symbol `eq:rational-f` with positive alphabets and even rank `k ≤ R = max a b`,
the staircase polynomial is strictly positive on `(0,1)` at every `n ≥ k`.

Below the numerator degree this is the amplitude at `C = ∅`; above it the hook
minor vanishes and `eq:D-duality` supplies the sign from the dual symbol, whose
numerator degree is `b`. -/
theorem staircasePoly_pos_of_even {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {k n : ℕ} (hk : Even k) (hkn : k ≤ n) (hkR : k ≤ max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (staircasePoly d k n).eval p := by
  rcases le_or_gt k a with hka | hak
  · exact staircasePoly_pos_of_even_le_num hd hk hkn hka hβ hα hp0 hp1
  · have hkb : k ≤ b := by
      rcases max_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have hq : (0 : ℝ) < 1 - p := by linarith
    have hdual : 0 < (staircasePoly d' k n).eval (1 - p) :=
      staircasePoly_pos_of_even_le_num hd' hk hkn hkb hα hβ hq (by linarith)
    have hid := eval_duality_of_even hd hd' hk hkn p
    have hmul : 0 < (1 - p) ^ k * (staircasePoly d k n).eval p := by
      rw [hid]
      exact mul_pos (pow_pos hp0 k) hdual
    exact pos_of_mul_pos_right hmul (pow_pos hq k).le

/-! ## The two even-rank fields, and the unconditional array -/

/-- **`RationalSturm.EvenRankPositive` on a rational symbol.**  The predicate the
two flanking fields of `RationalSturm.IsRationalStaircase` ask for, at every even
rank `k ≤ R` and from any threshold `n₀ ≥ k`. -/
theorem evenRankPositive_of_symbol {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {k n₀ : ℕ} (hk : Even k) (hkR : k ≤ max a b) (hkn₀ : k ≤ n₀)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    RationalSturm.EvenRankPositive (staircasePoly d k) n₀ := fun _ hn _ hy =>
  staircasePoly_pos_of_even hd hd' hk (le_trans hkn₀ hn) hkR hβ hα hy.1 hy.2

/-- **`RationalSturm.IsRationalStaircase`, with nothing carried.**  For a finite
rational symbol `eq:rational-f` with positive alphabets and odd rank
`k < R = max a b`, the whole of `thm:rational-sturm`'s input holds: the seven
fields of `RationalSigns.isRationalStaircase_of_symbol` together with
`even_lo` and `even_hi`, which are `prop:app-even-positive` at the flanking even
ranks `k - 1` and `k + 1`, both at most `R`. -/
theorem exists_isRationalStaircase {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {k : ℕ} (hk : Odd k) (hkR : k < max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Dh : ℕ → Polynomial ℝ,
      RationalSturm.IsRationalStaircase (staircasePoly d k) (staircasePoly d (k - 1))
        (staircasePoly d (k + 1)) Dh k a b := by
  obtain ⟨j, hj⟩ := hk
  refine RationalSigns.isRationalStaircase_of_symbol hd hd' ⟨j, hj⟩ hkR hβ hα
    (evenRankPositive_of_symbol hd hd' ⟨j, by omega⟩ (by omega) (by omega) hβ hα)
    (evenRankPositive_of_symbol hd hd' ⟨j + 1, by omega⟩ (by omega) le_rfl hβ hα)

/-- **`thm:rational-sturm` on a concrete rational symbol, unconditionally.**  At
an odd rank `k < R` the residual polynomial `𝒟̂_{n,k}` has exactly
`eq:residual-degree` zeros, all simple and all in `(0,1)`, at every `n ≥ k`.
Nothing is assumed beyond positivity of the two alphabets. -/
theorem exists_rootList_of_symbol {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {k : ℕ} (hk : Odd k) (hkR : k < max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Dh : ℕ → Polynomial ℝ,
      RationalSturm.IsRationalStaircase (staircasePoly d k) (staircasePoly d (k - 1))
          (staircasePoly d (k + 1)) Dh k a b ∧
        ∀ n, k ≤ n → ∃ x : Fin (RationalSturm.residualDegree n k a b) → ℝ,
          RationalSturm.RootList (Dh n) (RationalSturm.residualDegree n k a b) x := by
  obtain ⟨Dh, hR⟩ := exists_isRationalStaircase hd hd' hk hkR hβ hα
  exact ⟨Dh, hR, fun n hn => RationalSturm.rational_sturm hR n hn⟩

/-- **The hypothesis set is inhabited.**  A polynomial symbol
`D(z) = (1 + α_0 z)(1 + α_1 z)` has `a = 2`, `b = 0` and terminal rank `R = 2`,
so the odd rank `1` lies below it and `RationalSturm.IsRationalStaircase` holds
outright — no field carried, and the two flanking even ranks `0` and `2` supplied
by `prop:app-even-positive`.  Rank `2` is the interesting one: it is the terminal
rank itself, and `evenRankPositive_rank_zero` says nothing there. -/
theorem exists_isRationalStaircase_deg_two (α : ℕ → ℝ) (hα : ∀ i, i < 2 → 0 < α i) :
    ∃ Dh : ℕ → Polynomial ℝ,
      RationalSturm.IsRationalStaircase
        (staircasePoly (fun j => superHom 0 2 j (fun _ => 0) α) 1)
        (staircasePoly (fun j => superHom 0 2 j (fun _ => 0) α) 0)
        (staircasePoly (fun j => superHom 0 2 j (fun _ => 0) α) 2) Dh 1 2 0 :=
  exists_isRationalStaircase (d' := fun j => superHom 2 0 j α (fun _ => 0))
    (fun _ => rfl) (fun _ => rfl) odd_one (by norm_num)
    (fun i hi => absurd hi (by omega)) hα

/-- The same instance with every parameter fixed, so the statement carries no
hypothesis at all: `D(z) = (1 + z)^2`. -/
theorem exists_isRationalStaircase_one_one :
    ∃ Dh : ℕ → Polynomial ℝ,
      RationalSturm.IsRationalStaircase
        (staircasePoly (fun j => superHom 0 2 j (fun _ => 0) (fun _ => 1)) 1)
        (staircasePoly (fun j => superHom 0 2 j (fun _ => 0) (fun _ => 1)) 0)
        (staircasePoly (fun j => superHom 0 2 j (fun _ => 0) (fun _ => 1)) 2) Dh 1 2 0 :=
  exists_isRationalStaircase_deg_two _ fun _ _ => one_pos

/-! ## Axiom footprint -/

section AxiomGuards

/-- info: 'EdreiClass.EvenRank.candMinor_pos_of_amp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_pos_of_amp_pos

/-- info: 'EdreiClass.EvenRank.amp_univ_eq_det_hookMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amp_univ_eq_det_hookMatrix

/-- info: 'EdreiClass.EvenRank.det_hookMatrix_pos_of_le_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_hookMatrix_pos_of_le_num

/-- info: 'EdreiClass.EvenRank.staircasePoly_pos_of_even_le_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_pos_of_even_le_num

/-- info: 'EdreiClass.EvenRank.eval_duality_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eval_duality_of_even

/-- info: 'EdreiClass.EvenRank.staircasePoly_pos_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_pos_of_even

/-- info: 'EdreiClass.EvenRank.evenRankPositive_of_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evenRankPositive_of_symbol

/-- info: 'EdreiClass.EvenRank.exists_isRationalStaircase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isRationalStaircase

/-- info: 'EdreiClass.EvenRank.exists_rootList_of_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rootList_of_symbol

/-- info: 'EdreiClass.EvenRank.exists_isRationalStaircase_deg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isRationalStaircase_deg_two

/-- info: 'EdreiClass.EvenRank.exists_isRationalStaircase_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_isRationalStaircase_one_one

end AxiomGuards

end EvenRank

end EdreiClass
