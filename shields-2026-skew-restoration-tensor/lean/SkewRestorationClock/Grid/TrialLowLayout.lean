/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TrialLowLayout.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CoarseLayout
import SkewRestorationClock.Grid.TrialFromKids
import SkewRestorationClock.Grid.ChartChildren
import SkewRestorationClock.Strip.WordsStripBelow

/-!
# The low coefficients of the trial's strip form at a defect

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "The trial has the same property: its large layout is unchanged and its
free pieces through `m` end below `t p`.  All ratio coefficients through `m` belong to
`ℚ(h_1, …, h_{S-1})`."

`coarseNonsingular_of_paddedInverse`: if `L_c` is a padded inverse of the coarse square of a coarse
word (rows `I`, columns `C`) and the flags below `Q` are balanced, the truncated square (rows `I`
and columns `C` through `Q`) has trivial kernel: `L_c` is cut at `Q` (`padded_inverse_cut`), so the
leading block of `L_c` is a left inverse of the truncated square.

`lem_strip_trial_low`: for the trial `A` on a layout whose children are positive components of the
mate, `lem_strip` gives the coarse input `l` of the trial, and for `m < t p` in no large interval the
coefficients of `U_{R ∘ L} \cdot l(z^p)` through `m` are quotients free of the top letter of the
maximum prime (`trial_lowCoeffs_of_coarse`): the coarse word of the trial has height one at
`m / p` because every child that has started has ended (`children_end_by`), so the flags through
`m / p` are balanced.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip SkewRestorationClock.Probes
  SkewRestorationClock.Windows PowerSeries

section CoarseCut

variable {K : Type*} [Field K]

/-- **The truncated coarse square is nonsingular at a balanced cut.** -/
theorem coarseNonsingular_of_paddedInverse {n : ℕ} {c : K⟦X⟧}
    {Lc : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {C I : Finset (Fin (n + 1))}
    (hL : IsPaddedInverse (mulMat n c) Lc C I) {Q : ℕ}
    (hcount : (I.filter fun i : Fin (n + 1) => (i : ℕ) ≤ Q).card =
      (C.filter fun x : Fin (n + 1) => (x : ℕ) ≤ Q).card) :
    CoarseNonsingular c ((C.filter fun x : Fin (n + 1) => (x : ℕ) ≤ Q).image Fin.val)
      ((I.filter fun i : Fin (n + 1) => (i : ℕ) ≤ Q).image Fin.val) := by
  classical
  have hM : ∀ i x : Fin (n + 1), (i : ℕ) < x → mulMat n c i x = 0 := by
    intro i x h
    simp only [mulMat, Matrix.of_apply]
    rw [if_neg (by omega)]
  have hcut : ∀ x ∈ C, (x : ℕ) ≤ Q → ∀ b ∈ I, Q < (b : ℕ) → Lc x b = 0 := fun x hx hxQ b hb hbQ =>
    padded_inverse_cut hL hM hcount hx hxQ hb hbQ
  set Y := (C.filter fun x : Fin (n + 1) => (x : ℕ) ≤ Q).image Fin.val with hY
  set X := (I.filter fun i : Fin (n + 1) => (i : ℕ) ≤ Q).image Fin.val with hX
  intro v w hvw
  set u : Y → K := v - w with hu
  have hu0 : (coarseSquare c Y X).mulVec u = 0 := by
    rw [hu, Matrix.mulVec_sub, hvw, sub_self]
  let U : ℕ → K := fun y => if h : y ∈ Y then u ⟨y, h⟩ else 0
  have hA : ∀ i : Fin (n + 1), i ∈ I → (i : ℕ) ≤ Q →
      ∑ x ∈ C.filter (fun x : Fin (n + 1) => (x : ℕ) ≤ Q), mulMat n c i x * U (x : ℕ) = 0 := by
    intro i hi hiQ
    have hiX : (i : ℕ) ∈ X := Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, hiQ⟩, rfl⟩
    have h1 := congrFun hu0 ⟨(i : ℕ), hiX⟩
    rw [coarseSquare_mulVec_eq, Pi.zero_apply] at h1
    have h1' : ∑ y ∈ Y, (if y ≤ (i : ℕ) then coeff ((i : ℕ) - y) c else 0) * U y = 0 := h1
    have hsum : ∀ g : ℕ → K, ∑ y ∈ Y, g y = ∑ x ∈ C.filter (fun x : Fin (n + 1) => (x : ℕ) ≤ Q),
        g (x : ℕ) := by
      intro g
      rw [hY]
      exact Finset.sum_image (fun x _ y _ hxy => Fin.ext hxy)
    rw [hsum] at h1'
    rw [← h1']
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mulMat, Matrix.of_apply]
  funext y
  obtain ⟨xy, hxy, hyv⟩ := Finset.mem_image.1 y.2
  obtain ⟨hxC, hxQ⟩ := Finset.mem_filter.1 hxy
  have key : U (y : ℕ) = 0 := by
    have hdel : U (y : ℕ) = ∑ x' ∈ C.filter (fun x : Fin (n + 1) => (x : ℕ) ≤ Q),
        (if xy = x' then (1 : K) else 0) * U (x' : ℕ) := by
      rw [Finset.sum_eq_single_of_mem xy hxy]
      · rw [if_pos rfl, one_mul, hyv]
      · intro x' _ hne
        rw [if_neg (Ne.symm hne), zero_mul]
    rw [hdel]
    have h2 : ∀ x' ∈ C.filter (fun x : Fin (n + 1) => (x : ℕ) ≤ Q),
        (if xy = x' then (1 : K) else 0) * U (x' : ℕ) =
          ∑ i ∈ I, Lc xy i * (mulMat n c i x' * U (x' : ℕ)) := by
      intro x' hx'
      have := hL.left xy hxC x' (Finset.mem_filter.1 hx').1
      rw [← this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mul_sum]
    by_cases hiQ : (i : ℕ) ≤ Q
    · rw [hA i hi hiQ, mul_zero]
    · rw [hcut xy hxC hxQ i hi (by omega), zero_mul]
  have hy0 : u y = 0 := by
    have : U (y : ℕ) = u y := by simp only [U, dif_pos y.2]
    rw [← this]; exact key
  simpa [hu, sub_eq_zero] using hy0

end CoarseCut


theorem span_pos_of_connected {D : Diagram} (hD : IsConnectedSkew D) : 1 ≤ span D := by
  unfold span contents
  exact Finset.card_pos.2 (hD.2.1.image _)

/-- **The coarse word of the trial has height one at a position outside every large interval.** -/
theorem trial_height_one {n : ℕ} {P₂ : Profile n} {ω : MarkedInner} {p w M r' : ℕ}
    {a : ℕ → ℕ} {Dk : ℕ → Diagram} (hp0 : 0 < p) (hwid : ω.width = w)
    (hlay : TrialLayout r' M a Dk) (hchd : ∀ i, i < r' → ChildData P₂ ω p (Dk i) (a i)) {m : ℕ}
    (hnot : ∀ a' l', LargeComp P₂ p w a' l' → ¬ (a' * p ≤ m ∧ m ≤ (a' + l') * p + w))
    (hQM : m / p < M) :
    wordHeight (trialX r' M a Dk) (trialY r' a Dk) (m / p) = 1 := by
  rw [trial_height hlay, if_neg (by omega)]
  have h0 : ∑ i ∈ Finset.range r', (if a i ≤ m / p then
      wordHeight (wordX (Dk i)) (wordY (Dk i)) (min (m / p - a i) (span (Dk i))) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hai : a i ≤ m / p
    · rw [if_pos hai]
      have hsp1 := span_pos_of_connected (hlay.conn i hi')
      have hlarge : LargeComp P₂ p w (a i) (span (Dk i)) := by
        obtain ⟨-, hpos⟩ := hchd i hi'
        refine ⟨a i * p, (a i + span (Dk i)) * p + ω.width, hpos, ?_, rfl, by rw [hwid]⟩
        have h1 : (a i + span (Dk i)) * p = a i * p + span (Dk i) * p := by ring
        have h2 : p ≤ span (Dk i) * p := Nat.le_mul_of_pos_left p hsp1
        omega
      have hend := children_end_by hp0 hnot hlarge hai
      rw [Nat.min_eq_right (by omega)]
      exact (closedWord_wordX_wordY (hlay.conn i hi')).height_span
    · rw [if_neg hai]
  rw [h0]
  norm_num

/-- **The truncated coarse square of a profile's flags is nonsingular at a balanced position.**
If the words of `P` have height one at `Q < span P` and `L_c` is a padded inverse of the coarse
square of the proper flags of `P`, the flags `Y = {1 ≤ y ≤ Q | Y_P(y) = 1}`,
`X = {e ≤ Q | X_P(e) = 1}` give a square with trivial kernel. -/
theorem coarseNonsingular_of_flags {n : ℕ} (P : Profile n) {c : LambdaField⟦X⟧}
    {Lc : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span P) c) Lc (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P))) {Q : ℕ} (hQ : Q < Prof.span P)
    (hbal : ∑ j ∈ Finset.range (Q + 1), (wordY P.cells j - wordX P.cells j) = 1) :
    CoarseNonsingular c ((Finset.range (Q + 1)).filter fun y => 1 ≤ y ∧ wordY P.cells y = 1)
      ((Finset.range (Q + 1)).filter fun e => wordX P.cells e = 1) := by
  classical
  have hcw := closedWord_wordX_wordY P.isConnectedSkew_cells
  have hsp : span P.cells = Prof.span P := Prof.span_cells
  rw [hsp] at hcw
  have hbin : ∀ j, j ≤ Q → (wordX P.cells j = 0 ∨ wordX P.cells j = 1) ∧
      (wordY P.cells j = 0 ∨ wordY P.cells j = 1) := fun j hj => hcw.binary_le (by omega)
  set Y : Finset ℕ := (Finset.range (Q + 1)).filter fun y => 1 ≤ y ∧ wordY P.cells y = 1 with hYdef
  set X : Finset ℕ := (Finset.range (Q + 1)).filter fun e => wordX P.cells e = 1 with hXdef
  have hCimg : ((Finset.univ.image (Prof.properCol P)).filter
      fun x : Fin (Prof.span P + 1) => (x : ℕ) ≤ Q).image Fin.val = Y := by
    ext y
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hxC, hxQ⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx1, hx0⟩ := (mem_properCol_iff P x).1 hxC
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, hx1⟩
      by_contra h'
      apply hx0
      have : (x : ℕ) = 0 := by omega
      exact Fin.ext this
    · intro h
      obtain ⟨hyr, hy1, hy⟩ := Finset.mem_filter.1 h
      have hyQ : y < Q + 1 := Finset.mem_range.1 hyr
      refine Finset.mem_image.2 ⟨⟨y, by omega⟩, Finset.mem_filter.2 ⟨?_, by simp; omega⟩, rfl⟩
      rw [mem_properCol_iff]
      refine ⟨hy, ?_⟩
      intro h'
      have := congrArg Fin.val h'
      simp at this
      omega
  have hIimg : ((Finset.univ.image (Prof.properRow P)).filter
      fun x : Fin (Prof.span P + 1) => (x : ℕ) ≤ Q).image Fin.val = X := by
    ext y
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hxC, hxQ⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx1, hx0⟩ := (mem_properRow_iff P x).1 hxC
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hx1⟩
    · intro h
      obtain ⟨hyr, hy⟩ := Finset.mem_filter.1 h
      have hyQ : y < Q + 1 := Finset.mem_range.1 hyr
      refine Finset.mem_image.2 ⟨⟨y, by omega⟩, Finset.mem_filter.2 ⟨?_, by simp; omega⟩, rfl⟩
      rw [mem_properRow_iff]
      refine ⟨hy, ?_⟩
      intro h'
      have := congrArg Fin.val h'
      simp at this
      omega
  have hcardY : (Y.card : ℤ) = ∑ j ∈ Finset.range (Q + 1), wordY P.cells j - 1 := by
    have h1 : ∑ j ∈ Finset.range (Q + 1), wordY P.cells j =
        ∑ j ∈ Finset.range (Q + 1), (if wordY P.cells j = 1 then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases (hbin j (by have := Finset.mem_range.1 hj; omega)).2 with h | h <;> simp [h]
    rw [h1, Finset.sum_boole]
    have h2 : Y = ((Finset.range (Q + 1)).filter fun j => wordY P.cells j = 1).erase 0 := by
      ext y
      simp only [hYdef, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨hyQ, hy1, hy⟩
        exact ⟨by omega, hyQ, hy⟩
      · rintro ⟨hy0, hyQ, hy⟩
        exact ⟨hyQ, by omega, hy⟩
    have h3 : 0 ∈ (Finset.range (Q + 1)).filter fun j => wordY P.cells j = 1 := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hcw.cap_zero.1⟩
    rw [h2, Finset.card_erase_of_mem h3]
    have : 1 ≤ ((Finset.range (Q + 1)).filter fun j => wordY P.cells j = 1).card :=
      Finset.card_pos.2 ⟨0, h3⟩
    push_cast [Nat.cast_sub this]
    ring
  have hcardX : (X.card : ℤ) = ∑ j ∈ Finset.range (Q + 1), wordX P.cells j := by
    have h1 : ∑ j ∈ Finset.range (Q + 1), wordX P.cells j =
        ∑ j ∈ Finset.range (Q + 1), (if wordX P.cells j = 1 then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases (hbin j (by have := Finset.mem_range.1 hj; omega)).1 with h | h <;> simp [h]
    rw [h1, Finset.sum_boole]
  have hcard : X.card = Y.card := by
    have h : (X.card : ℤ) = Y.card := by
      rw [hcardX, hcardY]
      rw [Finset.sum_sub_distrib] at hbal
      linarith
    exact_mod_cast h
  have hcount : (((Finset.univ.image (Prof.properRow P)).filter
      fun x : Fin (Prof.span P + 1) => (x : ℕ) ≤ Q)).card =
      (((Finset.univ.image (Prof.properCol P)).filter
        fun x : Fin (Prof.span P + 1) => (x : ℕ) ≤ Q)).card := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hIimg,
      ← Finset.card_image_of_injective ((Finset.univ.image (Prof.properCol P)).filter
        fun x : Fin (Prof.span P + 1) => (x : ℕ) ≤ Q) Fin.val_injective, hCimg]
    exact hcard
  have := coarseNonsingular_of_paddedInverse hLc hcount
  rw [hCimg, hIimg] at this
  exact this

/-- **`lem:calibration`, proof: the trial has low coefficients through `m` at a position outside
every large interval.** -/
theorem lem_strip_trial_low {n : ℕ} {P₂ : Profile n} {ω : MarkedInner} {p w M t r' : ℕ}
    {a : ℕ → ℕ} {Dk : ℕ → Diagram} (hω : ω.IsLegal) (hper : ω.period = p) (hp2 : 2 ≤ p)
    (hwid : ω.width = w) (hlay : TrialLayout r' M a Dk)
    (hchd : ∀ i, i < r' → ChildData P₂ ω p (Dk i) (a i)) {R : Diagram} (hR : IsConnectedSkew R)
    {N : ℕ} (hspR : span R = N) (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (htM : t ≤ M) :
    ∃ l : LambdaField⟦X⟧, coeff 0 l = 1 ∧
      (∀ k, k < M * p → coeff k (diagU (ω.compose (trialOuter r' M a Dk))) =
        coeff k (diagU (ω.compose R) * gridExpand p l)) ∧
      ∀ m, m < t * p →
        (∀ a' l', LargeComp P₂ p w a' l' → ¬ (a' * p ≤ m ∧ m ≤ (a' + l') * p + w)) →
        LowCoeffs (t * p + w).toPNat' m (diagU (ω.compose R) * gridExpand p l) := by
  classical
  have hp0 : 0 < p := by omega
  have hA := trialOuter_connected hlay
  have hspA := trialOuter_span hlay
  obtain ⟨l, l', c, hl0, hl0', hsA, hsA', hα, hform, hbounds, ⟨Lc, hLc, hl⟩,
    ⟨s, t0, hph, hσ, hHc⟩⟩ := lem_strip hω hper hp2 hA hR hspA hspR hMN hRrow
  refine ⟨l, hl0, hsA, ?_⟩
  intro m hm hnot
  have hQt : m / p < t := (Nat.div_lt_iff_lt_mul hp0).2 hm
  have hQM : m / p < M := by omega
  have hspP : Prof.span (cellProfile (trialOuter r' M a Dk)).2 = M := (span_cellProfile hA).trans hspA
  have hbal : ∑ j ∈ Finset.range (m / p + 1),
      (wordY (cellProfile (trialOuter r' M a Dk)).2.cells j -
        wordX (cellProfile (trialOuter r' M a Dk)).2.cells j) = 1 := by
    have hh := trial_height_one (P₂ := P₂) hp0 hwid hlay hchd hnot hQM
    have e : wordHeight (trialX r' M a Dk) (trialY r' a Dk) (m / p) =
        ∑ j ∈ Finset.range (m / p + 1), (trialY r' a Dk j - trialX r' M a Dk j) := rfl
    rw [e] at hh
    rw [← hh]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ M := by have := Finset.mem_range.1 hj; omega
    rw [← wordY_cellProfile hA j, ← wordX_cellProfile hA j, (trialOuter_words hlay hj').2,
      (trialOuter_words hlay hj').1]
  have hns := coarseNonsingular_of_flags _ hLc (Q := m / p) (by omega) hbal
  obtain ⟨hs, -⟩ := phases_lt hω hper hph
  have hS : (m / p + 1) * p ≤ (((t * p + w).toPNat' : ℕ+) : ℕ) := by
    have hpos : 0 < t * p + w := by nlinarith
    rw [PNat.toPNat'_coe hpos]
    have : (m / p + 1) * p ≤ t * p := Nat.mul_le_mul_right p hQt
    omega
  obtain ⟨hl0', hlY, hlX⟩ := unitU_flags (cellProfile (trialOuter r' M a Dk)).2 hLc
  rw [← hl] at hl0' hlY hlX
  have hbin : ∀ j, j ≤ m / p → (wordY (cellProfile (trialOuter r' M a Dk)).2.cells j = 0 ∨
      wordY (cellProfile (trialOuter r' M a Dk)).2.cells j = 1) := by
    intro j hj
    have hcw := closedWord_wordX_wordY (cellProfile (trialOuter r' M a Dk)).2.isConnectedSkew_cells
    have hsp' : span (cellProfile (trialOuter r' M a Dk)).2.cells =
        Prof.span (cellProfile (trialOuter r' M a Dk)).2 := Prof.span_cells
    rw [hsp', hspP] at hcw
    exact (hcw.binary_le (by omega)).2
  refine trial_lowCoeffs_of_coarse hω hper hp2 hR hspR hRrow (m := m) (Q := m / p) le_rfl
    (by omega) hS hs hHc ?_ ?_ hl0 ?_ ?_ hns
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    exact ⟨hy.2.1, by omega⟩
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    omega
  · intro j hj1 hjQ hjY
    refine hlY j hj1 (by omega) ?_
    rcases hbin j hjQ with h | h
    · exact h
    · exact absurd (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hj1, h⟩) hjY
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    exact hlX e (by omega) he.2

end SkewRestorationClock.Grid
