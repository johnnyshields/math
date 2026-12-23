/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsExtensionMate.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Strip.WordsExtendsRatio
import SkewRestorationClock.Strip.WordsExtensionLong
import SkewRestorationClock.Strip.WordsPrivP3Actual
import SkewRestorationClock.Grid.PosCompReflect
import SkewRestorationClock.Strip.WordsFigCriterion
import SkewRestorationClock.Grid.ChartLayout

/-!
# `lem:extension` for an arbitrary mate profile with a trial child on each large interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`).

The mate `P₂` is an arbitrary profile.  The proof of `lem:extension` uses of the mate only its holes
on the interval of the child and the two actual outside cuts; the holes on the interval are the
words of the cell of the occurrence, `ChildData P₂ ω p D a`, and the trial `ω ∘ T` has the child `D`
at the position `a` (`T`'s outer words on `[a, a + span D]` are those of `D`).

* `compose_window_words_eq`: outers with equal bits on `[a, a + l]` against `[0, l]` have composites
  with equal words on `[a p, (a + l) p + w]` against `[0, l p + w]` (heads:
  `compose_head_words_cross`, private positions: `compose_private_const`);
* `StripShape.congr_hole`: `StripShape` depends on the holes only on the interval;
* `extendsThrough_ratioP_mate`: `Grid.ExtendsThrough p ω.width large (ratioP P₂ (ω ∘ T))`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Windows PowerSeries

theorem compose_window_words_eq {ω : MarkedInner} {p s t : ℕ} (hω : ω.IsLegal)
    (hper : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) {A D : Diagram}
    (hA : IsConnectedSkew A) (hD : IsConnectedSkew D) {a l : ℕ} (hspD : span D = l)
    (hal : a + l ≤ span A)
    (hb : ∀ j ≤ l, wordX A (a + j) = wordX D j ∧ wordY A (a + j) = wordY D j) :
    ∀ j ≤ l * p + ω.width, wordX (ω.compose A) (a * p + j) = wordX (ω.compose D) j ∧
      wordY (ω.compose A) (a * p + j) = wordY (ω.compose D) j := by
  intro j hj
  have hw : ω.width < p := by
    obtain ⟨-, -, -, -, -, hwp⟩ := MarkedInner.HasPhases.facts hω hph
    have : (ω.width : ℤ) < p := by rw [← hper]; exact hwp
    exact_mod_cast this
  have hp0 : 0 < p := by omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < p ∧ j = q * p + r :=
    ⟨j / p, j % p, Nat.mod_lt _ hp0, by rw [mul_comm]; exact (Nat.div_add_mod j p).symm⟩
  have hql : q ≤ l := by
    by_contra hno
    have : (l + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega
  have hsA := span_compose_nat hω hper hA
  have hsD := span_compose_nat hω hper hD
  have e : a * p + (q * p + r) = (a + q) * p + r := by ring
  rw [e]
  by_cases hrw : r ≤ ω.width
  · exact compose_head_words_cross hω hper hf hph hA hD (j := a + q) (j' := q) (by omega)
      (by omega) (hb q hql).1 (hb q hql).2 hrw
  · have h1 : ω.width < r := by omega
    have hqq : q < l := by
      rcases hql.lt_or_eq with h | h
      · exact h
      · rw [h] at hj
        omega
    have c1 := compose_private_const hω hper hf hph hA h1 hr (j := a + q)
      (by rw [hsA]; have : (a + q + 1) * p ≤ span A * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.add_mul] at this; omega)
    have c2 := compose_private_const hω hper hf hph hD h1 hr (j := q)
      (by rw [hsD, hspD]; have : (q + 1) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.add_mul] at this; omega)
    rw [c1.1, c1.2, c2.1, c2.2]
    have f1 := compose_first_words hω hper hA (r := r) (by omega) hr
    have f2 := compose_first_words hω hper hD (r := r) (by omega) hr
    exact ⟨f1.1.trans f2.1.symm, f1.2.trans f2.2.symm⟩

theorem stripShape_congr_hole {K : Type*} [Field K] {H uT : K⟦X⟧} {hole hole' : Bool → ℕ → Prop}
    {p s t a l w : ℕ} {τ₁ τ₂ : Bool} {Yc Xc : Finset ℕ} {c lc : K⟦X⟧} {a₀ b₀ : K}
    (h : StripShape H uT hole p s t a l w τ₁ τ₂ Yc Xc c lc a₀ b₀) (hts : t ≤ w) (hss : s ≤ w)
    (hiff : ∀ τ k, a * p ≤ k → k ≤ (a + l) * p + w → (hole τ k ↔ hole' τ k)) :
    StripShape H uT hole' p s t a l w τ₁ τ₂ Yc Xc c lc a₀ b₀ where
  port₁ := h.port₁
  port₂ := h.port₂
  hole₁ j hj := by
    have h1 : a * p ≤ (a + j) * p + t := by
      have := Nat.mul_le_mul_right p (Nat.le_add_right a j); omega
    have h2 : (a + j) * p + t ≤ (a + l) * p + w := by
      have := Nat.mul_le_mul_right p (by omega : a + j ≤ a + l); omega
    rw [← hiff τ₁ _ h1 h2]; exact h.hole₁ j hj
  hole₂ j hj := by
    have h1 : a * p ≤ (a + j) * p + s := by
      have := Nat.mul_le_mul_right p (Nat.le_add_right a j); omega
    have h2 : (a + j) * p + s ≤ (a + l) * p + w := by
      have := Nat.mul_le_mul_right p (by omega : a + j ≤ a + l); omega
    rw [← hiff τ₂ _ h1 h2]; exact h.hole₂ j hj
  fixed τ k hk1 hk2 hh hn1 hn2 i hi := h.fixed τ k hk1 hk2 ((hiff τ k hk1 hk2).2 hh) hn1 hn2 i hi

/-- The holes of a profile at a position strictly inside its span are the vanishings of the support
of the words of its cells. -/
theorem mate_hole_iff {n : ℕ} (P : Profile n) (τ : Bool) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < Prof.span P) :
    holeAt (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P)) τ k ↔
      support (wordX P.cells) (wordY P.cells) (boolLabel τ) k = 0 := by
  have hB := P.isConnectedSkew_cells
  have hcp : cellProfile P.cells = ⟨n, P⟩ :=
    cellProfile_compose_of_cells hB (t := 0) (by rw [translate_zero])
  have key : ∀ c : (Σ n, Profile n), cellProfile P.cells = c →
      (holeAt (Finset.univ.image (Prof.properCol c.2)) (Finset.univ.image (Prof.properRow c.2))
        τ k ↔ support (wordX P.cells) (wordY P.cells) (boolLabel τ) k = 0) := by
    intro c hc
    subst hc
    exact holeAt_iff_support hB τ h1 (by rw [Prof.span_cells]; exact hk)
  exact key ⟨n, P⟩ hcp

set_option maxHeartbeats 1600000 in
theorem extendsThrough_ratioP_mate {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {R T : Diagram} {M N : ℕ}
    (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hspR : span R = N) (hspT : span T = M)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (large : ℕ → ℕ → Prop)
    (hlarge : ∀ a l, large a l → ∃ D : Diagram, IsConnectedSkew D ∧ span D = l ∧ a + l < M ∧
      ChildData P₂ ω p D a ∧
      ∀ j ≤ l, wordX T (a + j) = wordX D j ∧ wordY T (a + j) = wordY D j) :
    ExtendsThrough p ω.width large (ratioP P₂ (ω.compose T)) := by
  obtain ⟨l0, l0', c0, h0, h0', hstrip, -⟩ := lem_strip hω hper hf hT hR hspT hspR hMN hRrow
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hσ := Grid.sigma_port_ne_zero hω hper hph hR
  obtain ⟨hs, ht⟩ := phases_lt hω hper hph
  obtain ⟨hsw, htw, -⟩ := phases_le hω hph
  have hw : ω.width < p := by
    obtain ⟨-, -, -, -, -, hwp⟩ := MarkedInner.HasPhases.facts hω hph
    have : (ω.width : ℤ) < p := by rw [← hper]; exact hwp
    exact_mod_cast this
  have hp0 : 0 < p := by omega
  set c : LambdaField⟦X⟧ := PowerSeries.mk fun i => coeff (i * p + s) (diagSignal (ω.compose R)
    (xPortLabel ω.case)) / coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) with hc
  have hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) := fun i => coeff_mk _ _
  have hc0 : coeff 0 c = 1 := by rw [hHc 0, zero_mul, zero_add, div_self hσ]
  have hinj := coarse_aeval_injective hω hper hf hph hR hspR hRrow hσ hHc
  have hlc : constantCoeff l0 = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  have hg0 : constantCoeff (gridExpand p l0) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [hlc] using (coeff_gridExpand_mul_left hp0 l0 0).trans h0
  have hS0 : constantCoeff (diagU (ω.compose R) * gridExpand p l0) = 1 := by
    rw [map_mul, constantCoeff_diagU, hg0, one_mul]
  have hT0 : constantCoeff (diagU (ω.compose T)) = 1 := constantCoeff_diagU _
  have hag : AgreeBelow (M * p) (diagU (ω.compose T)) (diagU (ω.compose R) * gridExpand p l0) :=
    fun k hk => hstrip k hk
  have hinv := agreeBelow_inv (by rw [hT0]; exact one_ne_zero) (by rw [hS0]; exact one_ne_zero) hag
  have hrat : AgreeBelow (M * p) (ratioP P₂ (ω.compose T))
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
        (diagU (ω.compose R) * gridExpand p l0)⁻¹) := by
    intro k hk
    unfold ratioP
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 < M * p := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      omega
    rw [hinv x.2 hx2]
  intro a l hl ha hb
  obtain ⟨D, hD, hsD, haM, hCD, hbits⟩ := hlarge a l hl
  obtain ⟨hmate, hcomp⟩ := hCD
  rw [hsD] at hmate
  have hcomp' : SkewRestorationClock.Ribbon.IsPosComp (profRows P₂, profCols P₂) (a * p)
      ((a + l) * p + ω.width) := by rw [hsD] at hcomp; exact hcomp
  have hbs : (a + l) * p + ω.width < Prof.span P₂ := rows_lt_span P₂ (posComp_b hcomp').1
  have hdpos : 0 < a * p := cols_pos P₂ (posComp_a hcomp').1
  have hwin := compose_window_words_eq hω hper hf hph hT hD hsD (by omega) hbits
  have hsT := span_compose_nat hω hper hT
  rw [hspT] at hsT
  have hCT := hω.isConnectedSkew_compose hT
  have hexp : (a + l) * p = a * p + l * p := by ring
  -- the holes of the mate and of the trial agree on the interval
  have hiff : ∀ τ k, a * p ≤ k → k ≤ (a + l) * p + ω.width →
      (holeAt (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂)) τ k ↔
        holeAt (Finset.univ.image (Prof.properCol (cellProfile (ω.compose T)).2))
          (Finset.univ.image (Prof.properRow (cellProfile (ω.compose T)).2)) τ k) := by
    intro τ k hk1 hk2
    have hk1' : 1 ≤ k := by omega
    have hkT : k < span (ω.compose T) := by
      have : (a + l + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul] at this
      omega
    rw [mate_hole_iff P₂ τ hk1' (by omega), holeAt_iff_support hCT τ hk1' hkT]
    obtain ⟨j, rfl⟩ : ∃ j, k = a * p + j := ⟨k - a * p, by omega⟩
    have hj : j ≤ l * p + ω.width := by omega
    have e1 := hmate j hj
    have e2 := hwin j hj
    cases τ
    · simp only [boolLabel, support]
      rw [e1.2, ← e2.2]
    · simp only [boolLabel, support]
      rw [e1.1, ← e2.1]
  have hshT := stripShape_of_strip (lc := l0) hω hper hf hph hT hR hspT hspR hMN ha (l := l)
    (by omega) hRrow hσ hHc
  have hsh := stripShape_congr_hole hshT htw hsw (fun τ k h1 h2 => (hiff τ k h1 h2).symm)
  have hcut : IsCut (Prof.properPaddedInverse P₂) ((a + l) * p + ω.width + 1) :=
    isCut_of_hAt P₂ hcomp'.2.2.2
  -- the child profile and its flags
  have hspc : Prof.span (cellProfile D).2 = l := by
    rw [Domino.span_cellProfile hD, hsD]
  have hYc : ∀ j ≤ l, wordY (cellProfile D).2.cells j = 1 ↔ wordY T (a + j) = 1 := by
    intro j hj
    rw [← Domino.wordY_cellProfile hD, (hbits j hj).2]
  have hXc : ∀ j ≤ l, wordX (cellProfile D).2.cells j = 1 ↔ wordX T (a + j) = 1 := by
    intro j hj
    rw [← Domino.wordX_cellProfile hD, (hbits j hj).1]
  obtain ⟨hYf, hXf⟩ := flags_eq_of_child (cellProfile D).2 hspc hYc hXc
  have hcard : ((Finset.range (l + 1)).filter fun j => wordY T (a + j) = 1).card =
      ((Finset.range (l + 1)).filter fun j => wordX T (a + j) = 1).card := by
    rw [hYf, hXf, card_zetaFlags, card_xiFlags]
  have hns : CoarseNonsingular c ((Finset.range (l + 1)).filter fun j => wordY T (a + j) = 1)
      ((Finset.range (l + 1)).filter fun j => wordX T (a + j) = 1) := by
    rw [hYf, hXf]
    exact coarseNonsingular_of_below (cellProfile D).2 hc0 (m := N - 1) (by omega) hinj
  have hap : a * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have hb' : GriddedBelow p (a * p) (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
      (diagU (ω.compose R) * gridExpand p l0)⁻¹) :=
    GriddedBelow.of_agree hb (AgreeBelow.symm (hrat.mono hap))
  have hext := lem_extension_core (m := Prof.span P₂) (by omega) ha ht hs
    (Prof.isPaddedInverse_properPaddedInverse P₂) (Prof.properPadded_zero_notMem P₂)
    (by omega) hcut hS0 hcard hns hlc hsh hb'
  have hle : (a + l) * p + ω.width + 1 ≤ M * p := by
    have : (a + l + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega
  exact GriddedBelow.of_agree hext (hrat.mono hle)

/-- The trial `trialOuter r M a D` has the child `D i` at the position `a i`. -/
theorem trialOuter_window {r M : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram} (hlay : TrialLayout r M a D)
    {i : ℕ} (hi : i < r) :
    ∀ j ≤ span (D i), wordX (trialOuter r M a D) (a i + j) = wordX (D i) j ∧
      wordY (trialOuter r M a D) (a i + j) = wordY (D i) j := by
  intro j hj
  have hk := hlay.fin i hi
  obtain ⟨hx, hy⟩ := trialOuter_words hlay (k := a i + j) (by omega)
  rw [hx, hy, trialX_of_mem hlay hi (by omega) (by omega),
    trialY_of_mem hlay hi (by omega) (by omega)]
  simp

/-- **`ExtendsThrough` of the mate's ratio for the trial of a layout**, any mate profile with the
`ChildData` of each child. -/
theorem extendsThrough_ratioP_of_layout {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p r M N : ℕ}
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) (hlay : TrialLayout r M a D) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hch : ∀ i, i < r → ChildData P₂ ω p (D i) (a i)) (large : ℕ → ℕ → Prop)
    (hchildren : ∀ a' l, large a' l → ∃ i, i < r ∧ a i = a' ∧ span (D i) = l) :
    ExtendsThrough p ω.width large (ratioP P₂ (ω.compose (trialOuter r M a D))) := by
  refine extendsThrough_ratioP_mate hω hper hf hR (trialOuter_connected hlay) hspR
    (trialOuter_span hlay) hMN hRrow large ?_
  intro a' l hl
  obtain ⟨i, hi, rfl, rfl⟩ := hchildren a' l hl
  exact ⟨D i, hlay.conn i hi, rfl, hlay.fin i hi, hch i hi, trialOuter_window hlay hi⟩

theorem ratioM_eq_ratioP_rotate {n : ℕ} (P : Profile n) {ω : MarkedInner} {T : Diagram}
    (hω : ω.IsLegal) (hT : IsConnectedSkew T) :
    ratioM P (ω.compose T) = ratioP P.rotate (ω.rotate.compose (rotate T)) := by
  unfold ratioM ratioP
  rw [Domino.unitU_rotate, diagU_rotate_compose_gen hω hT]

/-- **The turned read for an arbitrary mate profile.**  The children are given as the `ChildData` of
the half-turned mate `P₂.rotate` under `ω.rotate` for the half-turned child `rotate D` at the
reflected position `a'` (`M - a' - l = a`); the trial `T` has the child `D` at `a`. -/
theorem extendsThrough_ratioM_mate {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {R T : Diagram} {M N : ℕ}
    (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hspR : span R = N) (hspT : span T = M)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (large : ℕ → ℕ → Prop)
    (hlarge : ∀ a' l, large a' l → ∃ (D : Diagram) (a : ℕ), IsConnectedSkew D ∧ span D = l ∧
      0 < a ∧ a + l < M ∧ M - a' - l = a ∧ a' + l ≤ M ∧
      ChildData P₂.rotate ω.rotate p (rotate D) a' ∧
      ∀ j ≤ l, wordX T (a + j) = wordX D j ∧ wordY T (a + j) = wordY D j) :
    ExtendsThrough p ω.width large (ratioM P₂ (ω.compose T)) := by
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hper
  rw [ratioM_eq_ratioP_rotate P₂ hω hT]
  have h := extendsThrough_ratioP_mate (P₂ := P₂.rotate) (ω := ω.rotate) hωr hpr hf
    (isConnectedSkew_rotate hR) (isConnectedSkew_rotate hT) (M := M) (N := N)
    (by rw [span_rotate]; exact hspR) (by rw [span_rotate]; exact hspT) hMN
    (wordY_rotate_row hR hspR hRrow) large (by
      intro a' l hl
      obtain ⟨D, a, hD, hsD, ha, haM, he, hle, hCD, hbits⟩ := hlarge a' l hl
      refine ⟨rotate D, isConnectedSkew_rotate hD, by rw [span_rotate]; exact hsD, by omega, hCD,
        fun j hj => ?_⟩
      have hsT' : span T = M := hspT
      rw [wordX_rotate hT (by omega), wordY_rotate hT (by omega),
        wordX_rotate hD (by omega), wordY_rotate hD (by omega),
        show span T - (a' + j) = a + (l - j) by omega, hsD,
        (hbits (l - j) (by omega)).1, (hbits (l - j) (by omega)).2]
      exact ⟨rfl, rfl⟩)
  rw [MarkedInner.width_rotate] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **`lem:extension` across a free neutral head of an arbitrary mate profile**: the head
`[a p, a p + w]` of the mate has the words of the head of a composite `ω ∘ A` (a model outer `A` of
span `M`), the mate is cut at `a p + w + 1`, and the outer bits of `A` at `a` are equal (the paper's
"already known to be one of the neutral choices through `K`").  The trial `T` enters only through
the comparison of its unit with the strip input. -/
theorem extendsThrough_free_mate {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {R T A : Diagram} {M N : ℕ}
    (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hA : IsConnectedSkew A)
    (hspR : span R = N) (hspT : span T = M) (hspA : span A = M)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (large : ℕ → ℕ → Prop)
    (hfree : ∀ a l, large a l → l = 0 ∧ 0 < a ∧ a < M ∧ a * p + ω.width < Prof.span P₂ ∧
      IsCut (Prof.properPaddedInverse P₂) (a * p + ω.width + 1) ∧
      (wordY A a = 1 ↔ wordX A a = 1) ∧
      ∀ j ≤ ω.width, wordX P₂.cells (a * p + j) = wordX (ω.compose A) (a * p + j) ∧
        wordY P₂.cells (a * p + j) = wordY (ω.compose A) (a * p + j)) :
    ExtendsThrough p ω.width large (ratioP P₂ (ω.compose T)) := by
  obtain ⟨l0, l0', c0, h0, h0', hstrip, -⟩ := lem_strip hω hper hf hT hR hspT hspR hMN hRrow
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hσ := Grid.sigma_port_ne_zero hω hper hph hR
  obtain ⟨hs, ht⟩ := phases_lt hω hper hph
  obtain ⟨hsw, htw, -⟩ := phases_le hω hph
  have hw : ω.width < p := by
    obtain ⟨-, -, -, -, -, hwp⟩ := MarkedInner.HasPhases.facts hω hph
    have : (ω.width : ℤ) < p := by rw [← hper]; exact hwp
    exact_mod_cast this
  have hp0 : 0 < p := by omega
  set c : LambdaField⟦X⟧ := PowerSeries.mk fun i => coeff (i * p + s) (diagSignal (ω.compose R)
    (xPortLabel ω.case)) / coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) with hc
  have hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) := fun i => coeff_mk _ _
  have hc0 : constantCoeff c = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hHc 0, zero_mul, zero_add, div_self hσ]
  have hlc : constantCoeff l0 = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  have hg0 : constantCoeff (gridExpand p l0) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [hlc] using (coeff_gridExpand_mul_left hp0 l0 0).trans h0
  have hS0 : constantCoeff (diagU (ω.compose R) * gridExpand p l0) = 1 := by
    rw [map_mul, constantCoeff_diagU, hg0, one_mul]
  have hT0 : constantCoeff (diagU (ω.compose T)) = 1 := constantCoeff_diagU _
  have hag : AgreeBelow (M * p) (diagU (ω.compose T)) (diagU (ω.compose R) * gridExpand p l0) :=
    fun k hk => hstrip k hk
  have hinv := agreeBelow_inv (by rw [hT0]; exact one_ne_zero) (by rw [hS0]; exact one_ne_zero) hag
  have hrat : AgreeBelow (M * p) (ratioP P₂ (ω.compose T))
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
        (diagU (ω.compose R) * gridExpand p l0)⁻¹) := by
    intro k hk
    unfold ratioP
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 < M * p := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      omega
    rw [hinv x.2 hx2]
  intro a l hl ha hb
  obtain ⟨rfl, ha0, haM, hbs, hcut, hn, hhead⟩ := hfree a l hl
  have hsA := span_compose_nat hω hper hA
  rw [hspA] at hsA
  have hCA := hω.isConnectedSkew_compose hA
  have hiff : ∀ τ k, a * p ≤ k → k ≤ a * p + ω.width →
      (holeAt (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂)) τ k ↔
        holeAt (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))
          (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) τ k) := by
    intro τ k hk1 hk2
    have hk1' : 1 ≤ k := by
      have := Nat.mul_pos ha0 hp0
      omega
    have hkT : k < span (ω.compose A) := by
      have : (a + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul] at this
      omega
    rw [mate_hole_iff P₂ τ hk1' (by omega), holeAt_iff_support hCA τ hk1' hkT]
    obtain ⟨j, rfl⟩ : ∃ j, k = a * p + j := ⟨k - a * p, by omega⟩
    have e1 := hhead j (by omega)
    cases τ
    · simp only [boolLabel, support]
      rw [e1.2]
    · simp only [boolLabel, support]
      rw [e1.1]
  have hshT := stripShape_of_strip (lc := l0) hω hper hf hph hA hR hspA hspR hMN ha0 (l := 0)
    (by omega) hRrow hσ hHc
  have hsh := stripShape_congr_hole hshT htw hsw
    (fun τ k h1 h2 => (hiff τ k h1 (by simpa using h2)).symm)
  have heq : ((Finset.range (0 + 1)).filter fun j => wordY A (a + j) = 1) =
      ((Finset.range (0 + 1)).filter fun j => wordX A (a + j) = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hy⟩
      have : j = 0 := by omega
      subst this
      exact ⟨hj, hn.1 hy⟩
    · rintro ⟨hj, hx⟩
      have : j = 0 := by omega
      subst this
      exact ⟨hj, hn.2 hx⟩
  have hsub : ((Finset.range (0 + 1)).filter fun j => wordY A (a + j) = 1) ⊆ {0} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_singleton]
    omega
  have hap : a * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have hb' : GriddedBelow p (a * p) (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
      (diagU (ω.compose R) * gridExpand p l0)⁻¹) :=
    GriddedBelow.of_agree hb (AgreeBelow.symm (hrat.mono hap))
  have hext := lem_extension_core (m := Prof.span P₂) (by omega) ha0 ht hs
    (Prof.isPaddedInverse_properPaddedInverse P₂) (Prof.properPadded_zero_notMem P₂)
    (l := 0) (by simpa using hbs.le) (by simpa using hcut) hS0 (by rw [heq])
    (coarseNonsingular_of_neutral hc0 hsub heq) hlc hsh hb'
  have hle : a * p + ω.width + 1 ≤ M * p := by
    have : (a + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega
  simp only [add_zero] at hext ⊢
  exact GriddedBelow.of_agree hext (hrat.mono hle)

/-- **Instance at the `p = 3` pair** (a profile `P₂` with no composite hypothesis in the statement):
the forward `ExtendsThrough` for the trial `markP3W1 ∘ p3TrialOuter`. -/
theorem p3_extendsThrough_mate :
    ExtendsThrough 3 1 (trialLarge 1 p3A (fun _ => cellD))
      (ratioP p3Mate (markP3W1.compose p3TrialOuter)) :=
  extendsThrough_ratioP_of_layout (ω := markP3W1) (p := 3) (r := 1) (M := 7) (N := 8)
    (a := p3A) (D := fun _ => cellD) markP3W1_legal markP3W1_period (by norm_num)
    p3w1_row_words.1 p3Layout (by decide +kernel) (by norm_num) (by decide +kernel)
    (fun _ _ => childData_of_childSetting markP3W1_legal markP3W1_period cellD_connected
      p3_childSetting) _ (by rintro a' l ⟨i, hi, rfl, rfl⟩; exact ⟨i, hi, rfl, rfl⟩)

theorem p3_freeHeads_eq : ∀ a < 7, (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6) →
    (wordY matP3A a = 1 ↔ wordX matP3A a = 1) := by
  decide +kernel

/-- **Instance of the free-head clause at the `p = 3` pair**: the free neutral heads `1, 2, 3, 6` of
the mate `p3Mate`, for the trial `markP3W1 ∘ p3TrialOuter`. -/
theorem p3_extendsThrough_free_mate :
    ExtendsThrough 3 1 (fun a l => l = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6))
      (ratioP p3Mate (markP3W1.compose p3TrialOuter)) := by
  refine extendsThrough_free_mate (ω := markP3W1) (p := 3) (M := 7) (N := 8) (R := skewOf [8] [])
    (T := p3TrialOuter) (A := matP3A) markP3W1_legal markP3W1_period (by norm_num)
    p3w1_row_words.1 (trialOuter_connected p3Layout) outers_connected.2.2.2.1
    (by decide +kernel) (trialOuter_span p3Layout) outers_span.2.2.2.1 (by norm_num)
    (by decide +kernel) _ ?_
  rintro a l ⟨rfl, ha⟩
  have hbits := p3_freeHeads_eq a (by omega) ha
  have hmate : ∀ j ≤ 1, wordX p3Mate.cells (a * 3 + j) =
      wordX (markP3W1.compose matP3A) (a * 3 + j) ∧
      wordY p3Mate.cells (a * 3 + j) = wordY (markP3W1.compose matP3A) (a * 3 + j) := fun j hj =>
    word_cells_of_translate p3Mate_hv (k := a * 3 + j) (by rw [p3Mate_span]; omega)
  refine ⟨rfl, by omega, by omega, by rw [p3Mate_span, markP3W1_width]; omega, ?_, hbits, ?_⟩
  · rw [markP3W1_width]
    have hd : a * 3 + 1 + 1 = 2 ∨ a * 3 + 1 + 1 = 3 ∨ a * 3 + 1 + 1 = 5 ∨ a * 3 + 1 + 1 = 6 ∨
        a * 3 + 1 + 1 = 8 ∨ a * 3 + 1 + 1 = 9 ∨ a * 3 + 1 + 1 = 11 ∨ a * 3 + 1 + 1 = 12 ∨
        a * 3 + 1 + 1 = 17 ∨ a * 3 + 1 + 1 = 18 ∨ a * 3 + 1 + 1 = 20 ∨ a * 3 + 1 + 1 = 21 := by
      omega
    exact p3_isCut _ hd
  · intro j hj
    rw [markP3W1_width] at hj
    exact hmate j hj

/-- **`ChildData` reflects to the turned mate**: the half-turned child `rotate D` sits at the
reflected position `M - a - span D` of the half-turned mate `P₂.rotate` under `ω.rotate`, when
`Prof.span P₂ = M p + w`. -/
theorem childData_rotate {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p a M : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) {D : Diagram} (hD : IsConnectedSkew D)
    (hspP : Prof.span P₂ = M * p + ω.width) (haM : a + span D ≤ M)
    (h : ChildData P₂ ω p D a) :
    ChildData P₂.rotate ω.rotate p (rotate D) (M - a - span D) := by
  obtain ⟨hmate, hcomp⟩ := h
  have hsC := span_compose_nat hω hper hD
  have hB := P₂.isConnectedSkew_cells
  have hspc : span P₂.cells = Prof.span P₂ := Prof.span_cells
  have hrot : ω.rotate.compose (rotate D) = rotate (ω.compose D) :=
    MarkedInner.rotate_compose hD.2.1 ω
  have hsD : span (rotate D) = span D := span_rotate
  have hC := hω.isConnectedSkew_compose hD
  obtain ⟨a', ha'⟩ : ∃ a', a' = M - a - span D := ⟨_, rfl⟩
  have hM : M = a + span D + a' := by omega
  have hexp : M * p = a * p + span D * p + a' * p := by rw [hM]; ring
  have hrc : ∀ k ≤ Prof.span P₂, wordX P₂.rotate.cells k = wordY P₂.cells (Prof.span P₂ - k) ∧
      wordY P₂.rotate.cells k = wordX P₂.cells (Prof.span P₂ - k) := by
    intro k hk
    have e1 := rotate_cells_eq P₂
    have hk' : k ≤ span P₂.rotate.cells :=
      calc k ≤ Prof.span P₂ := hk
        _ = Prof.span P₂.rotate := (Domino.span_rotate_eq P₂).symm
        _ = span P₂.rotate.cells := Prof.span_cells.symm
    have hcr := P₂.rotate.isConnectedSkew_cells
    have hx := wordX_translate hcr (-((n₂ : ℤ), P₂.xi 0 + n₂ - 1)) hk'
    have hy := wordY_translate hcr (-((n₂ : ℤ), P₂.xi 0 + n₂ - 1)) hk'
    rw [← e1] at hx hy
    rw [← hx, ← hy, wordX_rotate hB (by omega), wordY_rotate hB (by omega), hspc]
    exact ⟨rfl, rfl⟩
  rw [← ha']
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hsD, MarkedInner.width_rotate] at hj
    rw [hrot]
    have hjP : a' * p + j ≤ Prof.span P₂ := by
      rw [hspP, hexp]
      omega
    obtain ⟨h1, h2⟩ := hrc _ hjP
    rw [h1, h2, wordX_rotate hC (by omega), wordY_rotate hC (by omega), hsC]
    have e : Prof.span P₂ - (a' * p + j) = a * p + (span D * p + ω.width - j) := by
      rw [hspP, hexp]; omega
    rw [e]
    have := hmate (span D * p + ω.width - j) (by omega)
    exact ⟨this.2, this.1⟩
  · have := isPosComp_reflect P₂ hcomp
    rw [hsD, MarkedInner.width_rotate]
    have e1 : Prof.span P₂ - ((a + span D) * p + ω.width) = a' * p := by
      rw [hspP, hexp, Nat.add_mul]; omega
    have e2 : Prof.span P₂ - a * p = (a' + span D) * p + ω.width := by
      rw [hspP, hexp, Nat.add_mul]; omega
    rw [e1, e2] at this
    exact this

/-- **The large components of the turned mate are the reflections of those of the mate.** -/
theorem largeComp_rotate {n₂ : ℕ} {P₂ : Profile n₂} {p w M a' l : ℕ}
    (hspP : Prof.span P₂ = M * p + w) (h : LargeComp P₂.rotate p w a' l) :
    a' + l ≤ M ∧ LargeComp P₂ p w (M - a' - l) l := by
  obtain ⟨A, B, hc, hpB, hA, hB⟩ := h
  have hr := isPosComp_reflect P₂.rotate hc
  rw [Profile.rotate_rotate, Domino.span_rotate_eq] at hr
  have hbs : B < Prof.span P₂.rotate := rows_lt_span P₂.rotate (posComp_b hc).1
  rw [Domino.span_rotate_eq, hspP, hB] at hbs
  have hlt : (a' + l) * p < M * p := by omega
  have hle : a' + l ≤ M := (Nat.lt_of_mul_lt_mul_right hlt).le
  obtain ⟨a'', ha''⟩ : ∃ a'', a'' = M - a' - l := ⟨_, rfl⟩
  have hM : M = a' + l + a'' := by omega
  have hexp : M * p = a' * p + l * p + a'' * p := by rw [hM]; ring
  refine ⟨hle, ?_⟩
  rw [← ha'']
  refine ⟨Prof.span P₂ - B, Prof.span P₂ - A, hr, by omega, ?_, ?_⟩
  · rw [hspP, hB, hexp, Nat.add_mul]; omega
  · rw [hspP, hA, hexp, Nat.add_mul]; omega

/-- **`lem:extension` for a mate profile and the trial of a layout, both reads.**  Hypotheses: the
mate has span `M p + w`; each trial child `D i` has `ChildData` at `a i` (the mate's words on the
interval are those of `ω ∘ D i`, and the interval is a positive component); the large positive
components of the mate are exactly the children (`hchildren`).  The turned read follows from the
reflection of the components and of `ChildData`. -/
theorem lem_extension_of_layout {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p r M N : ℕ}
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) (hlay : TrialLayout r M a D) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hspP : Prof.span P₂ = M * p + ω.width)
    (hch : ∀ i, i < r → ChildData P₂ ω p (D i) (a i))
    (hchildren : ∀ a' l, LargeComp P₂ p ω.width a' l → ∃ i, i < r ∧ a i = a' ∧ span (D i) = l) :
    ExtendsThrough p ω.width (LargeComp P₂ p ω.width)
        (ratioP P₂ (ω.compose (trialOuter r M a D))) ∧
      ExtendsThrough p ω.width (LargeComp P₂.rotate p ω.width)
        (ratioM P₂ (ω.compose (trialOuter r M a D))) := by
  refine ⟨extendsThrough_ratioP_of_layout hω hper hf hR hlay hspR hMN hRrow hch _ hchildren, ?_⟩
  refine extendsThrough_ratioM_mate hω hper hf hR (trialOuter_connected hlay) hspR
    (trialOuter_span hlay) hMN hRrow _ ?_
  intro a' l hl
  obtain ⟨hle, hL⟩ := largeComp_rotate hspP hl
  obtain ⟨i, hi, hai, hsi⟩ := hchildren _ _ hL
  have hfin := hlay.fin i hi
  have hstart := hlay.start i hi
  subst hsi
  refine ⟨D i, a i, hlay.conn i hi, rfl, by omega, hfin, by omega, hle, ?_,
    trialOuter_window hlay hi⟩
  have := childData_rotate hω hper (hlay.conn i hi) hspP hfin.le (hch i hi)
  have e : M - a i - span (D i) = a' := by omega
  rw [e] at this
  exact this

/-- **Instance of `lem_extension_of_layout` at the `p = 3` pair**: every hypothesis holds; the
large components of `p3Mate` are the single child `(4, 1)` (`p3_kids`). -/
theorem p3_lem_extension_of_layout :
    ExtendsThrough 3 1 (LargeComp p3Mate 3 1) (ratioP p3Mate (markP3W1.compose p3TrialOuter)) ∧
      ExtendsThrough 3 1 (LargeComp p3Mate.rotate 3 1)
        (ratioM p3Mate (markP3W1.compose p3TrialOuter)) := by
  have h := lem_extension_of_layout (P₂ := p3Mate) (ω := markP3W1) (p := 3) (r := 1) (M := 7)
    (N := 8) (a := p3A) (D := fun _ => cellD) markP3W1_legal markP3W1_period (by norm_num)
    p3w1_row_words.1 p3Layout (by decide +kernel) (by norm_num) (by decide +kernel)
    (by rw [p3Mate_span, markP3W1_width])
    (fun _ _ => childData_of_childSetting markP3W1_legal markP3W1_period cellD_connected
      p3_childSetting) (by
      rintro a' l ⟨A, B, hc, hpB, hA, hB⟩
      obtain ⟨i, hi, e1, e2⟩ := p3_kids A B hc hpB
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [p3A, cellD_span] at e1 e2 ⊢
      rw [markP3W1_width] at hB
      refine ⟨0, by norm_num, by omega, by omega⟩)
  rw [markP3W1_width] at h
  exact h

end SkewRestorationClock.Strip
