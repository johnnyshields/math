-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/WideCoprime.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/WideCoprime.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/WideCoprime.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.WideFold
import SkewRibbonRecognition.BoundaryApp.CoprimeCycle
import SkewRibbonPeriod.Core.LastWindow

/-!
# The ordinary coprime case of a wide upper mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" (`app:boundary`,
`rt:wide`, the ordinary coprime case) and "The upper width equal to the finer period"
(`rt:boundary`, `g = 1`).

Let `E = V ∘_μ J` be a proper chart of period `r` with a nonempty case-(a) mark, and let `E` carry a
legal upper mark `ω` of width `w ≥ r` and period `Q` with `gcd (r, Q) = 1`.  Then `J` is a row
(`coprime_row`).

The proof reads the upper mark through the flux `F i = H_i - H_{Q+i}` of the heights of `E`, which
is `dLo i - dHi i` of `ω`: it is nondecreasing, `F 0 ≥ -1`, `F (w - 1) ≤ 1` (`flux_ends`), its jumps
are the upper charges `A_i - A_{Q+i}` and `B_{Q+i} - B_i`, and `H_{r-1} = H_{S-r} = 1` on the two
private diagonals of the finer.  Along the punctured addition-by-`Q` cycle each generic word is
monotone; a constant generic word makes `J` a literal row (`row_of_constA`, `row_of_constB`), and two
nonconstant ones give two upper charges, which the flux cannot carry (`charge_contra`).  At `w = r`
the private diagonals `w` and `Q - 1` of the upper mark first force `t = 0` and `s = v`, and the flux
is then identically zero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner SkewGluing.FoldSupplied ResidueCycles

/-! ### The flux of an upper mark -/

/-- The flux of a legal mark starts at least `-1` and ends at most `1`. -/
theorem flux_ends {ω : MarkedInner} (h : ω.IsLegalNonempty) :
    -1 ≤ ω.dLo 0 - ω.dHi 0 ∧ ω.dLo (ω.widthZ - 1) - ω.dHi (ω.widthZ - 1) ≤ 1 := by
  have hw := h.width_pos
  have z := h.dLo_zero_le
  have l := h.last_dLo
  have t0 := h.thin_lower 0 le_rfl (by omega)
  have u0 := h.thin_upper (a := 0) le_rfl (by omega)
  have t1 := h.thin_lower (ω.widthZ - 1) (by omega) le_rfl
  have u1 := h.thin_upper (a := ω.widthZ - 1) (by omega) le_rfl
  cases hc : ω.case
  · have := h.sides_a hc (a := 0) le_rfl (by omega)
    have := h.sides_a hc (a := ω.widthZ - 1) (by omega) le_rfl
    omega
  · have := h.sides_b hc (a := 0) le_rfl (by omega)
    have := h.sides_b hc (a := ω.widthZ - 1) (by omega) le_rfl
    omega
  · have := h.sides_c hc (a := 0) le_rfl (by omega)
    have := h.sides_c hc (a := ω.widthZ - 1) (by omega) le_rfl
    omega
  · have := h.sides_d hc (a := 0) le_rfl (by omega)
    have := h.sides_d hc (a := ω.widthZ - 1) (by omega) le_rfl
    omega

theorem dLo_step_eq (ω : MarkedInner) (a : ℤ) :
    ω.dLo a - ω.dLo (a - 1) = wordA ω.E a - wordA ω.E (a + ω.period) := by
  rw [wordA_eq_lo, wordA_eq_lo]
  unfold MarkedInner.dLo
  have e : a + ω.period - 1 = a - 1 + ω.period := by ring
  rw [e]; ring

theorem dHi_step_eq (ω : MarkedInner) (a : ℤ) :
    ω.dHi (a - 1) - ω.dHi a = wordB ω.E (a + ω.period) - wordB ω.E a := by
  rw [wordB_eq_hi, wordB_eq_hi]
  unfold MarkedInner.dHi
  have e : a + ω.period - 1 = a - 1 + ω.period := by ring
  rw [e]; ring

/-- **Two upper charges and their repeats exceed the flux.** -/
theorem charge_contra {dL dH : ℤ → ℤ} {r w a b : ℤ} (hrw : r < w) (hr : 1 ≤ r)
    (hmL : ∀ x y, 0 ≤ x → x ≤ y → y ≤ w - 1 → dL x ≤ dL y)
    (hmH : ∀ x y, 0 ≤ x → x ≤ y → y ≤ w - 1 → dH y ≤ dH x)
    (h0 : -1 ≤ dL 0 - dH 0) (h1 : dL (w - 1) - dH (w - 1) ≤ 1)
    (hr1 : dL (r - 1) - dH (r - 1) ≤ 0) (hwr : 0 ≤ dL (w - r) - dH (w - r))
    (ha1 : 1 ≤ a) (ha2 : a ≤ r) (hb1 : 1 ≤ b) (hb2 : b ≤ r)
    (haj : dL a - dL (a - 1) = 1) (hbj : dH (b - 1) - dH b = 1)
    (hap : a + r ≤ w - 1 → dL (a + r) - dL (a + r - 1) = 1)
    (hbp : b + r ≤ w - 1 → dH (b + r - 1) - dH (b + r) = 1)
    (haw : a + r = w → dL (w - 1) - dH (w - 1) = 1 → False)
    (hbw : b + r = w → dL (w - 1) - dH (w - 1) = 1 → False) : False := by
  have m1 := hmL 0 (a - 1) le_rfl (by omega) (by omega)
  have m2 := hmL a (w - 1) (by omega) (by omega) le_rfl
  have n1 := hmH 0 (b - 1) le_rfl (by omega) (by omega)
  have n2 := hmH b (w - 1) (by omega) (by omega) le_rfl
  have hF0 : dL 0 - dH 0 = -1 := by omega
  have hF1 : dL (w - 1) - dH (w - 1) = 1 := by omega
  -- the larger charge is at `r`
  have hlarge : a = r ∨ b = r := by
    by_contra hc
    push Not at hc
    have p1 := hmL a (r - 1) (by omega) (by omega) (by omega)
    have p2 := hmH b (r - 1) (by omega) (by omega) (by omega)
    omega
  -- the smaller charge is at most `w - r`
  have hsmall : a ≤ w - r ∨ b ≤ w - r := by
    by_contra hc
    push Not at hc
    have p1 := hmL a (w - 1) (by omega) (by omega) le_rfl
    have p2 := hmL (w - r) (a - 1) (by omega) (by omega) (by omega)
    have p3 := hmL 0 (w - r) le_rfl (by omega) (by omega)
    have q1 := hmH b (w - 1) (by omega) (by omega) le_rfl
    have q2 := hmH (w - r) (b - 1) (by omega) (by omega) (by omega)
    have q3 := hmH 0 (w - r) le_rfl (by omega) (by omega)
    omega
  clear hlarge
  rcases hsmall with ha | hb
  · by_cases hc : a + r ≤ w - 1
    · have j := hap hc
      have p1 := hmL (a + r) (w - 1) (by omega) hc le_rfl
      have p2 := hmL a (a + r - 1) (by omega) (by omega) (by omega)
      omega
    · exact haw (by omega) hF1
  · by_cases hc : b + r ≤ w - 1
    · have j := hbp hc
      have p1 := hmH (b + r) (w - 1) (by omega) hc le_rfl
      have p2 := hmH b (b + r - 1) (by omega) (by omega) (by omega)
      omega
    · exact hbw (by omega) hF1

/-! ### Steps of a monotone word -/

theorem const_of_steps {g : ℤ → ℤ} {n : ℤ} (h : ∀ k, 1 ≤ k → k ≤ n → g (k - 1) = g k) :
    ∀ k, 0 ≤ k → k ≤ n → g k = g 0 := by
  intro k hk0
  induction k, hk0 using Int.le_induction with
  | base => intro _; rfl
  | succ k hk ih =>
    intro hkn
    rw [← ih (by omega)]
    have := h (k + 1) (by omega) hkn
    rw [show k + 1 - 1 = k by ring] at this
    exact this.symm

theorem steps_zero {g : ℤ → ℤ} {n : ℤ} (hn : 0 ≤ n)
    (hstep : ∀ k, 1 ≤ k → k ≤ n → g k ≤ g (k - 1)) (hend : g n = g 0) :
    ∀ k, 1 ≤ k → k ≤ n → g (k - 1) = g k := by
  have anti : ∀ i j, 0 ≤ i → i ≤ j → j ≤ n → g j ≤ g i := by
    intro i j hi hij
    induction j, hij using Int.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih =>
      intro hjn
      have := hstep (j + 1) (by omega) hjn
      rw [show j + 1 - 1 = j by ring] at this
      exact le_trans this (ih (by omega))
  intro k hk1 hkn
  have a1 := anti 0 (k - 1) le_rfl (by omega) (by omega)
  have a2 := anti k n (by omega) hkn le_rfl
  have a3 := hstep k hk1 hkn
  omega

/-! ### The punctured path -/

theorem rep_eq_self {r : ℕ} {x : ℤ} (h1 : 1 ≤ x) (h2 : x < r) : rep r (x % r) = x := by
  rw [Int.emod_eq_of_lt (by omega) h2]
  unfold rep; rw [if_neg (by omega : _ ≠ _)]

/-- **The dichotomy along the punctured cycle.**  At `gcd (r, Q) = 1`, a bit word of period `r` off
the hole `h` whose upper comparisons hold is either constant off the hole, or carries an upper
charge `f a = 1`, `f (a + Q) = 0` at a representative `a ∈ [1, r]` off the hole, with `a + Q` off
the hole as well. -/
theorem path_dichotomy {f : ℤ → ℤ} {L r : ℕ} {Q w h : ℤ} (hr2 : 2 ≤ r)
    (hcop : Int.gcd r Q = 1) (hrw : (r : ℤ) ≤ w) (hQ : 0 < Q) (hQw : Q + w - 1 ≤ L)
    (h0 : 0 ≤ h) (h1 : h < r) (hp : PeriodWords.PeriodExcept L r {h} f)
    (hup : ∀ i, 1 ≤ i → i ≤ w - 1 → f (i + Q) ≤ f i)
    (hbit : ∀ x : ℤ, 1 ≤ x → x ≤ L → f x = 0 ∨ f x = 1)
    (hnz : ∀ k : ℕ, 1 ≤ k → k + 1 < r → (r : ℤ) < w ∨ node r Q h k ≠ 0) :
    (∀ ρ : ℤ, 0 ≤ ρ → ρ < r → ρ ≠ h → f (rep r ρ) = f (rep r (node r Q h 1))) ∨
    ∃ a : ℤ, 1 ≤ a ∧ a ≤ r ∧ a % r ≠ h ∧ (a + Q) % r ≠ h ∧ ((r : ℤ) < w ∨ a ≤ r - 1) ∧
      f a = 1 ∧ f (a + Q) = 0 := by
  have hr : 0 < r := by omega
  have hrL : r ≤ L := by omega
  have gen := eq_generic hr hrL hp
  set α : ℕ → ℤ := fun k => f (rep r (node r Q h k)) with hα
  by_cases hc : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → α k = α 1
  · left
    intro ρ hρ0 hρ1 hρh
    obtain ⟨k, hk1, hk2, hk⟩ := node_surj hr hcop h0 h1 hρ0 hρ1 hρh
    have := hc k hk1 (by omega)
    simp only [hα, hk] at this
    exact this
  · right
    push Not at hc
    obtain ⟨k, hk1, hk2, hne⟩ := hc
    have hbitα : ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → α k = 0 ∨ α k = 1 := by
      intro k _ _
      obtain ⟨n0, n1⟩ := node_bounds (Q := Q) (h := h) hr k
      obtain ⟨b1, b2⟩ := rep_bounds hr n0 n1
      exact hbit _ b1 (by omega)
    have hmono : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ r - 1 → α (k + 1) ≤ α k := by
      intro k hk1 hk2
      exact path_step hr hcop hrw hQ hQw h0 h1 hp (fun i h1 h2 _ _ => hup i h1 h2) hk1
        (by omega) (hnz k hk1 (by omega))
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_descent hbitα hmono hk1 hk2 le_rfl (by omega) hne
    obtain ⟨n0, n1⟩ := node_bounds (Q := Q) (h := h) hr j
    have hnj := node_ne hr hcop h0 h1 hj1 (by omega)
    have hnj' := node_ne (Q := Q) hr hcop h0 h1 (k := j + 1) (by omega) (by omega)
    obtain ⟨b1, b2⟩ := rep_bounds hr n0 n1
    have hm := rep_mod hr n0 n1
    have hw : (r : ℤ) < w ∨ rep r (node r Q h j) ≤ r - 1 := by
      rcases hnz j hj1 (by omega) with h' | h'
      · exact Or.inl h'
      · right; unfold rep; rw [if_neg h']; omega
    have hs : (rep r (node r Q h j) + Q) % r = node r Q h (j + 1) := by
      rw [Int.add_emod, hm, ← node_succ, Int.add_emod (node r Q h j) Q,
        Int.emod_eq_of_lt n0 n1]
    refine ⟨rep r (node r Q h j), b1, b2, by rw [hm]; exact hnj, by rw [hs]; exact hnj', hw,
      hj3, ?_⟩
    rw [gen _ (by omega) (by rcases hw with h' | h' <;> omega) (by rw [hs]; simpa using hnj'),
      hs]
    exact hj4

/-! ### The coprime case -/

variable {μ ω : MarkedInner} {V : Diagram}

/-- **The ordinary coprime case of `rt:wide` and `rt:boundary`.**  The finer inner is a row. -/
theorem coprime_row (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hω : ω.IsLegal) (hE : ω.E = μ.compose V)
    (hrw : μ.period ≤ ω.width) (hcop : Int.gcd μ.period ω.period = 1) : IsRowDiagram μ.E := by
  classical
  have hl : μ.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  have hV : IsConnectedSkew V := hχ.1
  obtain ⟨hr2', -, hV2, hNnat⟩ := Lines.chart_numerics hχ
  change 2 ≤ span V at hV2
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  set r : ℕ := μ.period.toNat with hrdef
  change 2 ≤ r at hr2'
  have hq := hl.1.period_pos
  have hrc : ((r : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg hq.le
  have hvr := hl.width_lt_period
  have hv1 := hl.width_pos
  set v : ℤ := μ.widthZ with hvdef
  set E := μ.compose V with hEdef
  set Q : ℤ := ω.period with hQdef
  have hQpos : 0 < Q := hω.period_pos
  have hcop' : Int.gcd (r : ℤ) Q = 1 := by rw [hrc]; exact hcop
  have hωW : ω.W.Nonempty := by
    by_contra hne
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega
  have hωl : ω.IsLegalNonempty := ⟨hω, hωW⟩
  set w : ℤ := ω.widthZ with hwdef
  have hrw' : (r : ℤ) ≤ w := by rw [hrc]; exact hrw
  have hspω : (span E : ℤ) = Q + w := by rw [← hE]; exact hω.1.span_eq
  have hSμ : (span E : ℤ) = (span V : ℤ) * μ.period + v := span_compose hV hl.1
  set L : ℕ := span E - 1 with hLdef
  have hL : (L : ℤ) = Q + w - 1 := by
    have hw1 := hωl.width_pos
    have : 1 ≤ span E := by omega
    rw [hLdef]; push_cast [this]; omega
  have hQw : Q + w - 1 ≤ (L : ℤ) := by omega
  have hEc : IsConnectedSkew E := hl.isConnectedSkew_compose hV
  -- words, heights
  obtain ⟨pA, pB⟩ := hl.gluing_coding_periodic hV hph
  rw [hca] at pA pB
  change PeriodWords.PeriodExcept L r {t} (wordA E) at pA
  change PeriodWords.PeriodExcept L r {s} (wordB E) at pB
  have hA : ∀ k, wordA E k = ω.lo (k - 1) - ω.lo k := fun k => by rw [← hE]; exact wordA_eq_lo ω k
  have hB : ∀ k, wordB E k = ω.hi (k - 1) - ω.hi k := fun k => by rw [← hE]; exact wordB_eq_hi ω k
  have bitA : ∀ x : ℤ, 1 ≤ x → x ≤ L → wordA E x = 0 ∨ wordA E x = 1 :=
    fun x h1 h2 => Lines.wordA_bit hEc h1 (by omega)
  have bitB : ∀ x : ℤ, 1 ≤ x → x ≤ L → wordB E x = 0 ∨ wordB E x = 1 :=
    fun x h1 h2 => Lines.wordB_bit hEc h1 (by omega)
  have hupA : ∀ i, 1 ≤ i → i ≤ w - 1 → wordA E (i + Q) ≤ wordA E i := by
    intro i h1 h2; rw [← hE]; exact wordA_upper_le hωl h1 h2
  have hupB : ∀ i, 1 ≤ i → i ≤ w - 1 → wordB E i ≤ wordB E (i + Q) := by
    intro i h1 h2; rw [← hE]; exact wordB_upper_le hωl h1 h2
  have hle : ∀ a, 0 ≤ a → a ≤ Q + w - 1 → ω.lo a ≤ ω.hi a := fun a h1 h2 => hωl.lo_le_hi h1 h2
  have e0 := hωl.lo_zero
  have eS1 : ω.lo (Q + w - 1) = ω.hi (Q + w - 1) := hωl.lo_last
  have ew : ω.lo w = ω.hi w := hωl.lo_w_eq_hi_w
  have eQ1 : ω.lo (Q - 1) = ω.hi (Q - 1) := hωl.lo_pred_period_eq_hi
  -- the finer's private diagonal `r - 1`, read in the first window
  have hfirst : ∀ j, 0 ≤ j → j ≤ μ.period - 1 → ω.hi j - ω.lo j = μ.hi j - μ.lo j := by
    intro j h0 h1
    obtain ⟨d1, d2⟩ := hl.1.diag_compose_first hV h0 h1
    unfold MarkedInner.lo MarkedInner.hi
    rw [hE]
    change diagHi E (minContent E + j) - diagLo E (minContent E + j) = _
    rw [d1, d2]; ring
  have er1 : ω.lo (r - 1) = ω.hi (r - 1) := by
    have := hfirst (r - 1) (by omega) (by omega)
    have h2 := hl.lo_pred_period_eq_hi
    rw [hrc] at this ⊢
    omega
  -- the finer's private diagonal `v` in its last copy
  have eSr : ω.lo (Q + w - r) = ω.hi (Q + w - r) := by
    have hle' : μ.width ≤ μ.width := le_rfl
    obtain ⟨d1, d2⟩ := SkewRibbonPeriod.diag_compose_last hl.1 hV (j := v) (by simp [hvdef, widthZ])
      (by simp only [hvdef, widthZ] at hvr ⊢; omega)
    have h2 := hl.lo_w_eq_hi_w
    have hmin : minContent E = minContent μ.E + minContent V * μ.period :=
      hl.1.minContent_compose hV
    have hsp := span_eq_of_isConnectedSkew hV
    have epos : minContent ω.E + (Q + w - r) = minContent μ.E + maxContent V * μ.period + v := by
      rw [hE, hmin]
      have : Q + w = (span V : ℤ) * μ.period + v := by rw [← hspω, hSμ]
      rw [show minContent μ.E + minContent V * μ.period + (Q + w - r) =
        minContent μ.E + minContent V * μ.period + (Q + w) - r by ring, this, hsp, hrc]
      ring
    unfold MarkedInner.lo MarkedInner.hi
    rw [epos, hE]
    unfold MarkedInner.lo MarkedInner.hi at h2
    have d1' : diagLo E (minContent μ.E + maxContent V * μ.period + v) =
        diagLo μ.E (minContent μ.E + v) + (μ.origin V (ne V)).1 := d1
    have d2' : diagHi E (minContent μ.E + maxContent V * μ.period + v) =
        diagHi μ.E (minContent μ.E + v) + (μ.origin V (ne V)).1 := d2
    rw [d1', d2', h2]
  -- the caps of the finer
  obtain ⟨capA, capB, -, -⟩ := hl.caps_a hV hca hph
  have hA_r : t ≠ 0 → wordA E r = 1 :=
    fun ht0 => wordA_compose_period hl hV hV2 hca hph ht0
  have hB_r : wordB E r = 0 := wordB_compose_period hl hV hV2 hca hph
  have hfwA : ∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordA E k = wordA μ.E k := fun k h1 h2 =>
    hl.1.wordA_compose_first hV h1 (by omega)
  have hfwB : ∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordB E k = wordB μ.E k := fun k h1 h2 =>
    hl.1.wordB_compose_first hV h1 (by omega)
  obtain ⟨hLH, -⟩ := hl.attach.1 hca
  obtain ⟨c1, c2, c3⟩ := hl.lower_caps_H hLH
  have hA_v : wordA E v = 0 := by
    rw [hfwA v (by omega) (by omega), wordA_eq_lo]
    rw [← hvdef] at c2; omega
  have hB_v : s < v → wordB E v = 1 := by
    intro hsv
    rw [hfwB v (by omega) (by omega), wordB_eq_hi]
    have hT := (hph.2.2.2.2.1 (v - 1) (by omega) (by omega)).mpr (by omega)
    have sa := hl.sides_a hca (a := v - 1) (by omega) (by omega)
    have th := hl.thin_lower (v - 1) (by omega) (by omega)
    unfold TailLower at hT
    rw [← hvdef] at c3
    omega
  -- a word vanishing on the first window
  have hrow : (∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordA E k = 0) →
      (∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordB E k = 0) → IsRowDiagram μ.E := by
    intro zA zB
    have ht0 : t = 0 := by
      by_contra ht0
      have := capA (by omega)
      rw [zA t (by omega) (by omega)] at this
      omega
    exact hl.isRowDiagram_of_prefix hca hph ht0 hrc (fun k hk => by
      rw [Finset.mem_Icc] at hk
      rw [← hfwA k hk.1 (by omega), ← hfwB k hk.1 (by omega)]
      exact ⟨zA k hk.1 (by omega), zB k hk.1 (by omega)⟩)
  -- one word vanishing on the first window makes the other vanish
  have hlohi : ω.lo (r - 1) = ω.lo 0 ↔ ω.hi (r - 1) = ω.hi 0 := by
    rw [er1, e0]
  have zB_of_zA : (∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordA E k = 0) →
      ∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordB E k = 0 := by
    intro zA
    have c := const_of_steps (g := ω.lo) (n := r - 1) (fun k h1 h2 => by
      have := zA k h1 h2; rw [hA] at this; omega) (r - 1) (by omega) le_rfl
    have e := steps_zero (g := ω.hi) (n := r - 1) (by omega) (fun k h1 h2 => by
      have := bitB k h1 (by omega); rw [hB] at this; omega) (hlohi.mp c)
    intro k h1 h2
    have := e k h1 h2
    rw [hB]; omega
  have zA_of_zB : (∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordB E k = 0) →
      ∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordA E k = 0 := by
    intro zB
    have c := const_of_steps (g := ω.hi) (n := r - 1) (fun k h1 h2 => by
      have := zB k h1 h2; rw [hB] at this; omega) (r - 1) (by omega) le_rfl
    have e := steps_zero (g := ω.lo) (n := r - 1) (by omega) (fun k h1 h2 => by
      have := bitA k h1 (by omega); rw [hA] at this; omega) (hlohi.mpr c)
    intro k h1 h2
    have := e k h1 h2
    rw [hA]; omega
  have hr0 : (0 : ℤ) < r := by omega
  -- a constant generic word gives a row
  have row_of_constA : (∀ ρ : ℤ, 0 ≤ ρ → ρ < r → ρ ≠ t →
      wordA E (rep r ρ) = wordA E (rep r v)) → IsRowDiagram μ.E := by
    intro hc
    have hrv : rep r v = v := by
      have := rep_eq_self (r := r) (x := v) (by omega) (by omega)
      rwa [Int.emod_eq_of_lt (by omega) (by omega)] at this
    have ht0 : t = 0 := by
      by_contra ht0
      have := hc 0 le_rfl hr0 (Ne.symm ht0)
      rw [show rep r 0 = r by simp [rep], hA_r ht0, hrv, hA_v] at this
      omega
    have zA : ∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordA E k = 0 := by
      intro k h1 h2
      have := hc k (by omega) (by omega) (by omega)
      rw [hrv, hA_v, show rep r k = k by unfold rep; rw [if_neg (by omega : _ ≠ _)]] at this
      exact this
    exact hrow zA (zB_of_zA zA)
  have row_of_constB : (∀ ρ : ℤ, 0 ≤ ρ → ρ < r → ρ ≠ s →
      wordB E (rep r ρ) = wordB E r) → IsRowDiagram μ.E := by
    intro hc
    have hsv : s = v := by
      by_contra hsv
      have := hc v (by omega) (by omega) (Ne.symm hsv)
      rw [show rep r v = v by unfold rep; rw [if_neg (by omega : _ ≠ _)], hB_v (by omega), hB_r] at this
      omega
    have zB : ∀ k : ℤ, 1 ≤ k → k ≤ r - 1 → wordB E k = 0 := by
      intro k h1 h2
      by_cases hks : k = s
      · rw [hks]; exact capB
      · have := hc k (by omega) (by omega) hks
        rw [hB_r, show rep r k = k by unfold rep; rw [if_neg (by omega : _ ≠ _)]] at this
        exact this
    exact hrow (zA_of_zB zB) zB
  -- the path data for both words
  have pB' : PeriodWords.PeriodExcept L r {s} (fun x => 1 - wordB E x) := by
    intro x hx hs; simp only [pB x hx hs]
  have bitB' : ∀ x : ℤ, 1 ≤ x → x ≤ L → 1 - wordB E x = 0 ∨ 1 - wordB E x = 1 := by
    intro x h1 h2; rcases bitB x h1 h2 with h | h <;> omega
  have hupB' : ∀ i, 1 ≤ i → i ≤ w - 1 → 1 - wordB E (i + Q) ≤ 1 - wordB E i := by
    intro i h1 h2; have := hupB i h1 h2; omega
  have convA : (∀ ρ : ℤ, 0 ≤ ρ → ρ < r → ρ ≠ t →
      wordA E (rep r ρ) = wordA E (rep r (node r Q t 1))) → IsRowDiagram μ.E := by
    intro cA
    apply row_of_constA
    intro ρ h0 h1 hne
    by_cases htv : v = t
    · omega
    rw [cA ρ h0 h1 hne, cA v (by omega) (by omega) htv]
  have convB : (∀ ρ : ℤ, 0 ≤ ρ → ρ < r → ρ ≠ s →
      1 - wordB E (rep r ρ) = 1 - wordB E (rep r (node r Q s 1))) → IsRowDiagram μ.E := by
    intro cB
    apply row_of_constB
    intro ρ h0 h1 hne
    have e1 := cB ρ h0 h1 hne
    have e2 := cB 0 le_rfl hr0 (by omega)
    rw [show rep r 0 = r by simp [rep]] at e2
    omega
  -- the flux
  have hmL : ∀ x y, 0 ≤ x → x ≤ y → y ≤ w - 1 → ω.dLo x ≤ ω.dLo y :=
    fun x y h0 hxy hy => (dLo_dHi_mono hωl h0 hxy hy).1
  have hmH : ∀ x y, 0 ≤ x → x ≤ y → y ≤ w - 1 → ω.dHi y ≤ ω.dHi x :=
    fun x y h0 hxy hy => (dLo_dHi_mono hωl h0 hxy hy).2
  have jumpA : ∀ a, wordA E a = 1 → wordA E (a + Q) = 0 → ω.dLo a - ω.dLo (a - 1) = 1 := by
    intro a h1 h2
    have := dLo_step_eq ω a
    rw [hE] at this
    rw [this]; change wordA E a - wordA E (a + Q) = 1; rw [h1, h2]; norm_num
  have jumpB : ∀ b, wordB E b = 0 → wordB E (b + Q) = 1 → ω.dHi (b - 1) - ω.dHi b = 1 := by
    intro b h1 h2
    have := dHi_step_eq ω b
    rw [hE] at this
    rw [this]; change wordB E (b + Q) - wordB E b = 1; rw [h1, h2]; norm_num
  have eS1' : ω.lo (w - 1 + Q) = ω.hi (w - 1 + Q) := by
    rw [show w - 1 + Q = Q + w - 1 by ring]; exact eS1
  have hFr1 : ω.dLo (r - 1) - ω.dHi (r - 1) ≤ 0 := by
    have := hle (r - 1 + Q) (by omega) (by omega)
    unfold MarkedInner.dLo MarkedInner.dHi
    change ω.lo (r - 1 + Q) - ω.rowShift - ω.lo (r - 1) -
      (ω.hi (r - 1 + Q) - ω.rowShift - ω.hi (r - 1)) ≤ 0
    omega
  rcases lt_or_eq_of_le hrw' with hlt | heq
  · -- the strict case `w > r`: two charges are impossible
    rcases path_dichotomy (f := wordA E) hr2' hcop' hrw' hQpos hQw ht1 (by omega) pA hupA bitA
      (fun _ _ _ => Or.inl hlt) with cA | ⟨a, ha1, ha2, ham, haQm, -, hfa, hfaQ⟩
    · exact convA cA
    rcases path_dichotomy (f := fun x => 1 - wordB E x) hr2' hcop' hrw' hQpos hQw
      (by omega : (0 : ℤ) ≤ s) (by omega) pB' hupB' bitB' (fun _ _ _ => Or.inl hlt) with
      cB | ⟨b, hb1, hb2, hbm, hbQm, -, hfb, hfbQ⟩
    · exact convB cB
    exfalso
    have hAper : ∀ x : ℤ, 1 ≤ x → x + r ≤ L → x % r ≠ t → wordA E x = wordA E (x + r) :=
      fun x h1 h2 h3 => pA x (Finset.mem_Icc.mpr ⟨h1, by omega⟩) (by simpa using h3)
    have hBper : ∀ x : ℤ, 1 ≤ x → x + r ≤ L → x % r ≠ s → wordB E x = wordB E (x + r) :=
      fun x h1 h2 h3 => pB x (Finset.mem_Icc.mpr ⟨h1, by omega⟩) (by simpa using h3)
    have hwend : ω.dLo (w - 1) - ω.dHi (w - 1) = 1 →
        wordA E w = 0 ∧ wordB E w = 1 := by
      intro hF
      unfold MarkedInner.dLo MarkedInner.dHi at hF
      rw [eS1'] at hF
      have bA := bitA w (by omega) (by omega)
      have bB := bitB w (by omega) (by omega)
      rw [hA] at bA ⊢; rw [hB] at bB ⊢
      have ew2 : ω.lo w = ω.hi w := ew
      have hF2 : ω.hi (w - 1) - ω.lo (w - 1) = 1 := by linarith
      constructor <;> omega
    refine charge_contra (dL := ω.dLo) (dH := ω.dHi) (r := r) (w := w) (a := a) (b := b) hlt
      (by omega) hmL hmH (flux_ends hωl).1 (flux_ends hωl).2 hFr1 ?_ ha1 ha2 hb1 hb2
      (jumpA a hfa hfaQ) (jumpB b (by omega) (by omega)) ?_ ?_ ?_ ?_
    · have h1 := hle (w - r) (by omega) (by omega)
      have h2 : ω.lo (w - r + Q) = ω.hi (w - r + Q) := by
        rw [show w - r + Q = Q + w - r by ring]; exact eSr
      unfold MarkedInner.dLo MarkedInner.dHi
      change 0 ≤ ω.lo (w - r + Q) - ω.rowShift - ω.lo (w - r) -
        (ω.hi (w - r + Q) - ω.rowShift - ω.hi (w - r))
      omega
    · intro hc
      apply jumpA
      · rw [← hAper a ha1 (by omega) ham]; exact hfa
      · rw [show a + r + Q = a + Q + r by ring, ← hAper (a + Q) (by omega) (by omega) haQm]
        exact hfaQ
    · intro hc
      apply jumpB
      · rw [← hBper b hb1 (by omega) hbm]; omega
      · rw [show b + r + Q = b + Q + r by ring, ← hBper (b + Q) (by omega) (by omega) hbQm]
        omega
    · intro hc hF
      have := (hwend hF).1
      rw [← hc, ← hAper a ha1 (by omega) ham, hfa] at this
      omega
    · intro hc hF
      have := (hwend hF).2
      rw [← hc, ← hBper b hb1 (by omega) hbm] at this
      omega
  · -- the boundary case `w = r`
    have hQmod : Q % r = v := by
      have : Q = ((span V : ℤ) * μ.period + v) - w := by rw [← hSμ, hspω]; ring
      rw [this, ← heq, hrc]
      rw [show (span V : ℤ) * μ.period + v - μ.period = v + μ.period * ((span V : ℤ) - 1) by
        ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have eQ : ω.lo Q = ω.hi Q := by
      have := eSr; rw [show Q + w - r = Q by omega] at this; exact this
    have hrL : r ≤ L := by omega
    -- `t = 0`
    have ht0 : t = 0 := by
      by_contra ht0
      have h1 := hA_r ht0
      have h2 := hB_r
      rw [hA] at h1; rw [hB] at h2
      have ew' : ω.lo r = ω.hi r := by rw [heq]; exact ew
      omega
    -- `s = v`
    have hsv : s = v := by
      by_contra hsv
      have hAQ := eq_generic (by omega) hrL pA Q (by omega) (by omega)
        (by rw [hQmod]; simp; omega)
      have hBQ := eq_generic (by omega) hrL pB Q (by omega) (by omega)
        (by rw [hQmod]; simp; omega)
      rw [hQmod, show rep r v = v by unfold rep; rw [if_neg (by omega : _ ≠ _)]] at hAQ hBQ
      rw [hA_v] at hAQ
      rw [hB_v (by omega)] at hBQ
      rw [hA] at hAQ; rw [hB] at hBQ
      omega
    have hF0 : ω.dLo 0 - ω.dHi 0 = 0 := by
      unfold MarkedInner.dLo MarkedInner.dHi
      change ω.lo (0 + Q) - ω.rowShift - ω.lo 0 - (ω.hi (0 + Q) - ω.rowShift - ω.hi 0) = 0
      rw [zero_add, eQ, e0]; ring
    have hFend : ω.dLo (r - 1) - ω.dHi (r - 1) = 0 := by
      unfold MarkedInner.dLo MarkedInner.dHi
      change ω.lo (r - 1 + Q) - ω.rowShift - ω.lo (r - 1) -
        (ω.hi (r - 1 + Q) - ω.rowShift - ω.hi (r - 1)) = 0
      rw [show (r : ℤ) - 1 + Q = Q + w - 1 by omega, eS1, er1]; ring
    have noJump : ∀ a : ℤ, 1 ≤ a → a ≤ r - 1 → ω.dLo a - ω.dLo (a - 1) = 1 ∨
        ω.dHi (a - 1) - ω.dHi a = 1 → False := by
      intro a h1 h2 hj
      have p1 := hmL 0 (a - 1) le_rfl (by omega) (by omega)
      have p2 := hmL a (r - 1) (by omega) h2 (by omega)
      have q1 := hmH 0 (a - 1) le_rfl (by omega) (by omega)
      have q2 := hmH a (r - 1) (by omega) h2 (by omega)
      have p3 := hmL (a - 1) a (by omega) (by omega) (by omega)
      have q3 := hmH (a - 1) a (by omega) (by omega) (by omega)
      omega
    rcases path_dichotomy (f := wordA E) hr2' hcop' hrw' hQpos hQw ht1 (by omega) pA hupA bitA
      (fun k hk1 hk2 => Or.inr (by
        have := node_ne (Q := Q) (by omega) hcop' ht1 (by omega) hk1 (by omega)
        rw [ht0] at this ⊢; exact this)) with cA | ⟨a, ha1, -, -, -, ha, hfa, hfaQ⟩
    · exact convA cA
    · exfalso
      exact noJump a ha1 (by omega) (Or.inl (jumpA a hfa hfaQ))

end SkewRibbonRecognition
