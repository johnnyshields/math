/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.WholeLayer
import SkewExistenceAyb.Boundary.Kernel
import SkewExistenceAyb.Boundary.NativeSupport
import SkewRestorationClock.Operators.WordLink

/-!
# The period-two layer

`subsec:alternating`: what `eq:whole-layer` gives at `h = 2`, the chart from one alternating
label, and the counting that closes the paper's argument: if no odd proper date is bad, the tests
of one word are the odd dates.  `ShorterDropSliceStatement` is split into `AlternatingStatement`
and `HigherSliceStatement`; `AlternatingStatement` is reduced to `AlternatingSignalStatement`.
Neither of the latter two is proved.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewExistenceAyb.Classification
  Finset SkewExistenceAyb.Layers Function

/-- **A chart from one alternating label**: if one of the two labels of `A` depends on the
position only through its parity, `lem:two-positions` gives a proper chart at `2`. -/
theorem exists_chart_of_alternating {A : Diagram} (hA : IsConnectedSkew A) (hN : 4 ≤ span A)
    (ℓ : Label) (alt : ∀ i ≤ span A,
      word (wordX A) (wordY A) ℓ i = word (wordX A) (wordY A) ℓ (i % 2)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A := by
  have hsub : diagramVariesSet A 2 ⊆ ({ℓ}ᶜ : Finset Label) ×ˢ range 2 := by
    intro v hv
    obtain ⟨hr, hvar⟩ := mem_variesSet.1 hv
    refine mem_product.2 ⟨mem_compl.2 fun c => ?_, mem_range.2 hr⟩
    rw [mem_singleton] at c
    refine not_varies_iff.2 (fun i j hi hj hir hjr => ?_) hvar
    rw [c, alt i hi, alt j hj, hir, hjr]
  have hcard : (diagramVariesSet A 2).card ≤ 2 := by
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_range, card_compl, card_singleton]
    exact le_of_eq (by decide)
  obtain ⟨-, χ, h1, h2, -⟩ := two_positions hA le_rfl (M := span A / 2) (w := span A % 2)
    (by omega) (Nat.mod_lt _ two_pos) (by omega) hcard
  exact ⟨χ, h1, h2⟩

/-- `subsec:alternating`: at `h = 2` the lag is `1`, the layer has the cost `N - m`, and the
normalized entries of `X` of positive cost on the last total are `±ε`; one label of one of the two
words then alternates.  Not proved here. -/
def AlternatingStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t 1 q₀ →
      ∀ (X' Y' : ℕ → ℕ → HField), Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ∀ ε : HField, ε ≠ 0 → Even m → Odd (N - m) → Even Q → 2 ∣ q₀ →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < N → X' i j = 0) →
        (∀ u v : ℕ, 0 < u → u < N → u + v = N → X' u v = (-1) ^ (u + 1) * ε) →
        ∃ A, (A = F ∨ A = B) ∧ ∃ ℓ : Label, ∀ i ≤ N,
          word (wordX A) (wordY A) ℓ i = word (wordX A) (wordY A) ℓ (i % 2)

/-- `ShorterDropSliceStatement` at periods `k > 2`.  Not proved here. -/
def HigherSliceStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n ≤ m → D < Q → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (X' Y' : ℕ → ℕ → HField), Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ∀ (r k : ℕ) (f : ℤ → HField), 0 < r → r ≤ N - m →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0) →
        (∀ u v : ℕ, 0 < u → u < m + r → u + v = m + r → X' u v = f (-u)) →
        (∃ u v : ℕ, 0 < u ∧ u + v = m + r ∧ X' u v ≠ 0) →
        (∀ s, f (-r - s) = -f s) → Periodic f k →
        2 < k → D < k → k ∣ m → k ∣ m - n → k ∣ Q → k ∣ q₀ → N - m - r < k →
        (∀ i : ℤ, 1 ≤ i → i ≤ N - m - r → f i = 0) →
        (∀ i : ℤ, -(N - m : ℕ) ≤ i → i ≤ -r - 1 → f i = 0) →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **The split of the slice at period two.** -/
theorem shorterDropSlice_of (hA : AlternatingStatement) (hH : HigherSliceStatement) :
    ShorterDropSliceStatement := by
  intro N FM EB F B pair h m n Q t D q₀ hm nm hD lose data X' Y' ch r k f hr rc low slice nz
    skew per k1 Dk km kH kQ kq far blank1 blank2
  rcases eq_or_lt_of_le (show 2 ≤ k by omega) with e | k2
  swap
  · exact hH N FM EB F B pair h m n Q t D q₀ hm nm hD lose data X' Y' ch r k f hr rc low slice nz
      skew per k2 Dk km kH kQ kq far blank1 blank2
  subst e
  have D1 : D = 1 := by have := data.lag_pos; omega
  subst D1
  -- the values of a list of period two
  have shift : ∀ s t : ℤ, (2 : ℤ) ∣ s - t → f s = f t := by
    intro s t ⟨z, hz⟩
    have := per.int_mul z t
    rw [show s = t + z * ((2 : ℕ) : ℤ) by push_cast; omega]
    exact this
  have nonzero : ¬ (f 0 = 0 ∧ f 1 = 0) := by
    rintro ⟨z0, z1⟩
    obtain ⟨u, v, u0, uv, ne⟩ := nz
    have um : u < m + r := by
      refine lt_of_le_of_ne (by omega) fun c => ne ?_
      have v0 : v = 0 := by omega
      -- the column `0` of the changed matrix lies on the zero axis of the slice
      have z : ∀ s : ℤ, f s = 0 := fun s => by
        rcases Int.even_or_odd s with hs | hs
        · rw [shift s 0 (by rw [sub_zero]; exact hs.two_dvd), z0]
        · obtain ⟨a, ha⟩ := hs
          rw [shift s 1 ⟨a, by omega⟩, z1]
      have := slice 1 (m + r - 1) one_pos (by have := data.double; omega)
        (by have := data.double; omega)
      rw [z] at this
      have m0 : 0 < m := by have := data.double; omega
      -- skewness of the changed matrix
      have skX : ∀ i j, X' i j = -X' j i := by
        clear slice this ne low
        induction ch with
        | refl => exact h.ent_skew
        | step θ r' _ _ ih => exact substXY_skew _ _ ih
      have row : ∀ j, X' 0 j = 0 := by
        clear slice this ne low skX
        induction ch with
        | refl =>
          intro j
          unfold ent
          split_ifs
          exacts [h.xM_zero_row _, rfl]
        | step θ r' _ _ ih => exact substXY_row_zero _ _ ih
      rw [v0, skX, row, neg_zero]
    exact ne (by
      rw [slice u v u0 um uv]
      rcases Int.even_or_odd (-(u : ℤ)) with hs | hs
      · rw [shift _ 0 (by rw [sub_zero]; exact hs.two_dvd), z0]
      · obtain ⟨a, ha⟩ := hs
        rw [shift _ 1 ⟨a, by omega⟩, z1])
  have two : ∀ x : HField, x = -x → x = 0 := fun x hx => by
    have : (2 : HField) * x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  -- the cost is odd
  have rodd : Odd r := by
    rcases Nat.even_or_odd r with ⟨a, ha⟩ | ho
    swap
    · exact ho
    exfalso
    have h1 : f (-a) = 0 := two _ (by
      have := skew (-a)
      rwa [show -(r : ℤ) - -(a : ℤ) = -a by omega] at this)
    have h2 : f (-a + 1) = 0 := by
      have := skew (-a + 1)
      rw [shift (-(r : ℤ) - (-a + 1)) (-a + 1) ⟨-1, by omega⟩] at this
      exact two _ this
    refine nonzero ?_
    rcases Int.even_or_odd (-(a : ℤ)) with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨(shift 0 (-a) ⟨-b, by omega⟩).trans h1,
        (shift 1 (-a + 1) ⟨-b, by omega⟩).trans h2⟩
    · exact ⟨(shift 0 (-a + 1) ⟨-b - 1, by omega⟩).trans h2,
        (shift 1 (-a) ⟨-b, by omega⟩).trans h1⟩
  obtain ⟨a, ha⟩ := rodd
  have flip : ∀ s, f (s + 1) = -f s := fun s => by
    rw [← skew s]
    exact shift _ _ ⟨s + a + 1, by omega⟩
  have f1 : f 1 ≠ 0 := fun z => by
    have := flip 0
    rw [zero_add, z] at this
    exact nonzero ⟨neg_eq_zero.mp this.symm, z⟩
  -- the cost of the layer is the whole width
  have rtop : r = N - m := by
    by_contra c
    exact f1 (blank1 1 le_rfl (by omega))
  have alt : ∀ u : ℕ, f (-u) = (-1) ^ (u + 1) * f (-1) := by
    intro u
    induction u with
    | zero =>
      have := flip (-1)
      rw [neg_add_cancel] at this
      rw [Nat.cast_zero, neg_zero, this]
      ring
    | succ u ih =>
      have := flip (-((u + 1 : ℕ) : ℤ))
      rw [show -((u + 1 : ℕ) : ℤ) + 1 = -(u : ℤ) by push_cast; ring, ih] at this
      rw [← neg_neg (f (-((u + 1 : ℕ) : ℤ))), ← this]
      ring
  have mr : m + r = N := by omega
  have m2 : Even m := even_iff_two_dvd.mpr km
  obtain ⟨A, hA', ℓ, hℓ⟩ := hA N FM EB F B pair h m n Q t q₀ hm nm lose data X' Y' ch (f (-1))
    (by
      intro z
      refine f1 ?_
      rw [shift 1 (-1) ⟨1, by omega⟩, z]) m2 (rtop ▸ ⟨a, ha⟩) (even_iff_two_dvd.mpr kQ) kq
    (fun i hi j hj h1 h2 => low i hi j hj h1 (by omega))
    (fun u v u0 uN uv => by rw [slice u v u0 (by omega) (by omega), alt])
  have hAc : IsConnectedSkew A ∧ span A = N := by
    rcases hA' with rfl | rfl
    exacts [⟨h.left, h.span_left⟩, ⟨h.right, h.span_right⟩]
  obtain ⟨χ, hχ, hc⟩ := exists_chart_of_alternating hAc.1
    (by have := data.double; have := data.order; have := data.lag_le; have := hAc.2; omega) ℓ
    (fun i hi => hℓ i (hAc.2 ▸ hi))
  refine ⟨χ, hχ, ?_⟩
  rcases hA' with rfl | rfl
  exacts [Or.inl hc, Or.inr hc]

/-! ## The counting at the end of `subsec:alternating` -/

private theorem card_filter_parity (M : ℕ) :
    ((range (2 * M + 2)).filter Odd).card = M + 1 ∧
      ((range (2 * M + 1)).filter Even).card = M + 1 := by
  induction M with
  | zero => decide
  | succ M ih =>
    have o1 : ¬ Odd (2 * M + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨M + 1, by ring⟩
    have o2 : Odd (2 * M + 2 + 1) := ⟨M + 1, by ring⟩
    have e1 : ¬ Even (2 * M + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨M, by ring⟩
    have e2 : Even (2 * M + 1 + 1) := ⟨M + 1, by ring⟩
    constructor
    · rw [show 2 * (M + 1) + 2 = 2 * M + 2 + 1 + 1 by ring, range_add_one, filter_insert,
        ite_eq_left o2, range_add_one, filter_insert, ite_eq_right o1,
        card_insert_of_notMem (by simp), ih.1]
    · rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, range_add_one, filter_insert,
        ite_eq_left e2, range_add_one, filter_insert, ite_eq_right e1,
        card_insert_of_notMem (by simp), ih.2]

private theorem wordX_bit {A : Diagram} (hA : IsConnectedSkew A) (k : ℕ) :
    wordX A k = 0 ∨ wordX A k = 1 := by
  obtain ⟨v, hv⟩ := hA.exists_translate_cells
  have e : wordX A k = wordX ((cellProfile A).2.cells) k := by
    conv_lhs => rw [hv]
    exact SkewRestorationClock.Operators.wordX_translate v
      ((cellProfile A).2.isConnectedSkew_cells) k
  rw [e, SkewRestorationClock.Operators.Prof.wordX_cells]
  split_ifs <;> simp

/-- **The tests of `A` are the odd dates** when, at every odd proper date, `V_A` and `U_{A'}`
vanish for a coequal `A'`: the label `X` of `A` then alternates. -/
theorem wordX_alternates {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (hco : cellSchur A = cellSchur A') (hN : Odd (span A))
    (zero : ∀ t < span A, Odd t → vA hA t = 0 ∧ uA hA' t = 0) :
    ∀ i ≤ span A, word (wordX A) (wordY A) .X i = word (wordX A) (wordY A) .X (i % 2) := by
  obtain ⟨M, hM⟩ := hN
  obtain ⟨hspan, -, hX, -⟩ := coequal_invariants hA hA' hco
  obtain ⟨S⟩ := nonempty_seats hA
  obtain ⟨T⟩ := nonempty_seats hA'
  have cX : (boundaryX A).card = S.rows + 1 := by
    rw [← S.image_x, card_image_of_injective _ S.x_mono.injective, card_univ, Fintype.card_fin]
  have cX' : (boundaryX A').card = T.rows + 1 := by
    rw [← T.image_x, card_image_of_injective _ T.x_mono.injective, card_univ, Fintype.card_fin]
  have cY' : (boundaryY A').card = T.rows + 1 := by
    rw [← T.image_y, card_image_of_injective _ T.y_mono.injective, card_univ, Fintype.card_fin]
  have inX : ∀ k, k ∈ boundaryX A ↔ k ≤ span A ∧ wordX A k = 1 := fun k => by
    rw [boundaryX, mem_filter, mem_range, Nat.lt_succ_iff]
  have last : span A ∈ boundaryX A := (inX _).2 ⟨le_rfl, wordX_span hA⟩
  have odds : (range (2 * M + 2)).filter Odd ⊆ boundaryX A := by
    intro t ht
    obtain ⟨t1, t2⟩ := mem_filter.mp ht
    rw [mem_range] at t1
    rcases eq_or_lt_of_le (show t ≤ span A by omega) with e | c
    · exact e ▸ last
    · exact (vA_eq_zero_iff hA c).1 (zero t c t2).1
  have evens : boundaryY A' ⊆ (range (2 * M + 1)).filter Even := by
    intro t ht
    have tu : uA hA' t ≠ 0 := (uA_ne_zero_iff hA').2 ht
    have t1 : t < span A := by
      have h1 := ht
      rw [boundaryY, mem_filter, mem_range] at h1
      refine lt_of_le_of_ne (by omega) fun e => tu ?_
      rw [e, hspan]
      by_contra c
      obtain ⟨i, -, hi⟩ := mem_image.mp (T.image_y ▸ (uA_ne_zero_iff hA').1 c)
      have := T.y_lt_x i
      have : T.x i ≤ span A' := by
        have := T.x_mono.monotone (Fin.le_last i)
        rwa [T.x_last] at this
      omega
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [← Nat.not_odd_iff_even]
    exact fun o => tu (zero t t1 o).2
  have c1 := card_le_card odds
  have c2 := card_le_card evens
  rw [(card_filter_parity M).1] at c1
  rw [(card_filter_parity M).2] at c2
  have eq : (range (2 * M + 2)).filter Odd = boundaryX A :=
    eq_of_subset_of_card_le odds (by rw [(card_filter_parity M).1]; omega)
  have val : ∀ i ≤ span A, wordX A i = if Odd i then 1 else 0 := by
    intro i hi
    have mem : i ∈ boundaryX A ↔ Odd i := by
      rw [← eq, mem_filter, mem_range]
      exact and_iff_right (by omega)
    split_ifs with o
    · exact ((inX i).1 (mem.2 o)).2
    · have ne : wordX A i ≠ 1 := fun c => o (mem.1 ((inX i).2 ⟨hi, c⟩))
      have := wordX_bit hA i
      omega
  intro i hi
  change wordX A i = wordX A (i % 2)
  have parity : Odd (i % 2) ↔ Odd i := by
    rw [Nat.odd_iff, Nat.odd_iff, Nat.mod_mod]
  rw [val i hi, val (i % 2) (by omega)]
  simp only [parity]

/-- `subsec:alternating` up to its counting: at `h = 2`, for one of the two orders no odd proper
date is bad.  Not proved here: the signal fact, the simultaneous openings and the odd offsets
below `N - m`. -/
def AlternatingSignalStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t 1 q₀ →
      ∀ (X' Y' : ℕ → ℕ → HField), Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ∀ ε : HField, ε ≠ 0 → Even m → Odd (N - m) → Even Q → 2 ∣ q₀ →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < N → X' i j = 0) →
        (∀ u v : ℕ, 0 < u → u < N → u + v = N → X' u v = (-1) ^ (u + 1) * ε) →
        (∀ s < N, Odd s → vA h.left s = 0 ∧ uA h.right s = 0) ∨
          (∀ s < N, Odd s → vA h.right s = 0 ∧ uA h.left s = 0)

theorem alternating_of_signal (hs : AlternatingSignalStatement) : AlternatingStatement := by
  intro N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low slice
  have Nodd : Odd N := by
    have : N = N - m + m := by omega
    rw [this]
    exact co.add_even me
  have sF : span F = N := h.span_left
  have sB : span B = N := h.span_right
  rcases hs N FM EB F B pair h m n Q t q₀ mN nm lose data X' Y' ch ε ε0 me co Qe q2 low slice
    with z | z
  · refine ⟨F, Or.inl rfl, .X, fun i hi => ?_⟩
    exact wordX_alternates h.left h.right h.schur (sF.symm ▸ Nodd)
      (fun s s1 s2 => z s (sF ▸ s1) s2) i (sF.symm ▸ hi)
  · refine ⟨B, Or.inr rfl, .X, fun i hi => ?_⟩
    exact wordX_alternates h.right h.left h.schur.symm (sB.symm ▸ Nodd)
      (fun s s1 s2 => z s (sB ▸ s1) s2) i (sB.symm ▸ hi)

/-! ## The logarithm at the first bad date -/

private theorem coeff_inv_odd {A : PowerSeries HField} (h0 : PowerSeries.constantCoeff A = 1)
    {t : ℕ} (even : ∀ s < t, Odd s → PowerSeries.coeff s A = 0) :
    ∀ s < t, Odd s → PowerSeries.coeff s A⁻¹ = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro st so
    have h1 : PowerSeries.coeff s (A⁻¹ * A) = 0 := by
      rw [PowerSeries.inv_mul_cancel _ (by rw [h0]; exact one_ne_zero), PowerSeries.coeff_one,
        ite_eq_right (by rcases so with ⟨a, ha⟩; omega)]
    rw [PowerSeries.coeff_mul, sum_eq_single (s, 0)] at h1
    · rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_one] at h1
    · rintro ⟨i, j⟩ hij ne
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      have j0 : j ≠ 0 := fun c => ne (Prod.ext (by dsimp only; omega) c)
      rcases Nat.even_or_odd j with je | jo
      · have io : Odd i := by
          rw [← hij] at so
          exact (Nat.odd_add.mp so).mpr je
        rw [ih i (by omega) (by omega) io, zero_mul]
      · rw [even j (by omega) jo, mul_zero]
    · exact fun c => absurd (HasAntidiagonal.mem_antidiagonal.mpr (by omega)) c

/-- If the odd coefficients of `A` below the odd date `t` vanish, the logarithmic derivative of
`A` reads the coefficient of `A` at `t`. -/
theorem coeff_logDeriv_first_odd {A : PowerSeries HField}
    (h0 : PowerSeries.constantCoeff A = 1) {t : ℕ} (ht : Odd t)
    (even : ∀ s < t, Odd s → PowerSeries.coeff s A = 0) :
    PowerSeries.coeff (t - 1) (PowerSeries.derivative A * A⁻¹) = t * PowerSeries.coeff t A := by
  have t0 : 0 < t := ht.pos
  have inv := coeff_inv_odd h0 even
  rw [PowerSeries.coeff_mul, sum_eq_single (t - 1, 0)]
  · rw [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_inv, h0, inv_one, mul_one, show t - 1 + 1 = t by omega,
      Nat.cast_sub t0, Nat.cast_one, sub_add_cancel, mul_comm]
  · rintro ⟨i, j⟩ hij ne
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have j0 : j ≠ 0 := fun c => ne (Prod.ext (by dsimp only; omega) c)
    rw [PowerSeries.coeff_derivative]
    rcases Nat.even_or_odd j with je | jo
    · have io : Odd (i + 1) := by
        have : Odd (i + 1 + j) := by
          rw [show i + 1 + j = t by omega]
          exact ht
        exact (Nat.odd_add.mp this).mpr je
      rw [even (i + 1) (by omega) io, zero_mul, zero_mul]
    · rw [inv j (by omega) jo, mul_zero]
  · exact fun c => absurd (HasAntidiagonal.mem_antidiagonal.mpr (by omega)) c

/-- `subsec:alternating`, the first bad date: for words whose tested signals vanish at the odd
dates before `t`, `[z^t](log R - log H) = U_{A'}[t] - V_A[t]`, written with logarithmic
derivatives. -/
theorem first_bad_log {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A') {t : ℕ}
    (ht : Odd t) (even : ∀ s < t, Odd s → vA hA s = 0 ∧ uA hA' s = 0) :
    PowerSeries.coeff (t - 1)
        (PowerSeries.derivative (uS hA') * (uS hA')⁻¹
          - PowerSeries.derivative (hS * uS hA) * (hS * uS hA)⁻¹)
      = t * (uA hA' t - vA hA t) := by
  have cu : ∀ {E : Diagram} (hE : IsConnectedSkew E),
      PowerSeries.constantCoeff (uS hE) = 1 := fun hE => by
    rw [uS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, uA_zero]
  have cv : PowerSeries.constantCoeff (hS * uS hA) = 1 := by
    rw [map_mul, cu, mul_one, hS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk]
    simp [hK]
  have eu : ∀ s, PowerSeries.coeff s (uS hA') = uA hA' s := fun s => by
    rw [uS, PowerSeries.coeff_mk]
  rw [map_sub, coeff_logDeriv_first_odd (cu hA') ht
      (fun s s1 s2 => by rw [eu]; exact (even s s1 s2).2),
    coeff_logDeriv_first_odd cv ht
      (fun s s1 s2 => by rw [coeff_hS_mul_uS]; exact (even s s1 s2).1),
    eu, coeff_hS_mul_uS, mul_sub]

end SkewExistenceAyb.Induction
