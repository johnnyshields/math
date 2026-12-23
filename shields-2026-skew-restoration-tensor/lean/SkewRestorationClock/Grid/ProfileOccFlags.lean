/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ProfileOccFlags.lean (restored clock version)
import SkewRestorationClock.Grid.FlagsMinor
import CornerGluing.SchurAssociates
import SkewRestorationClock.Grid.CompSchurDvd
import SkewRestorationClock.Windows.BordersFlags
import SkewRestorationClock.Windows.BordersMatch

/-!
# The occurrences of a prime in the flags of a profile

Toward `ProfileOcc P f s` for a prime `f` from the flags of `P` alone (`shields-2026-skew-restoration-clock.tex`,
«Whole components and the two end windows», `eq:borders`): the occurrences are all positive
components whose function is `±f`; `q_ne`, `inner_ne` follow from the factorization of the minor
of the quotient flags into component minors (`exists_comp_of_dvd`).

* `compSchur_irreducible`, `compSchur_span`: the Schur function of a positive component of any
  flags is irreducible of span the length of the component.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  Finset

section Comp

variable {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b)

theorem compSchur_irreducible : Irreducible (compProfile h).schur := by
  set Q := compProfile h
  have hQc : CornerGluing.IsConnectedSkew (toCornerProfile Q).cells :=
    isConnectedSkew_iff.mpr Q.isConnectedSkew_cells
  have hsch : Q.schur = CornerGluing.cellSchur (toCornerProfile Q).cells hQc.1 :=
    (CornerGluing.cellSchur_cells (toCornerProfile Q)).symm
  rw [hsch]; exact CornerGluing.irreducible_cellSchur hQc

theorem compSchur_span : SkewCornerDescent.Matrix.polynomialSpan (compProfile h).schur = b - a := by
  set Q := compProfile h with hQ
  have hQc : CornerGluing.IsConnectedSkew (toCornerProfile Q).cells :=
    isConnectedSkew_iff.mpr Q.isConnectedSkew_cells
  have hsch : Q.schur = CornerGluing.cellSchur (toCornerProfile Q).cells hQc.1 :=
    (CornerGluing.cellSchur_cells (toCornerProfile Q)).symm
  rw [hsch, CornerGluing.polynomialSpan_cellSchur hQc]
  have h1 : CornerGluing.span (toCornerProfile Q).cells = (Q.xi 0).toNat := Prof.span_cells (P := Q)
  have h2 := span_compProfile h
  unfold Prof.span at h2
  rw [h1]
  exact h2

end Comp

/-- `polynomialSpan` of `±f` is that of `f`. -/
theorem polynomialSpan_unit_mul (f : Lambda) (ε : ℤˣ) :
    SkewCornerDescent.Matrix.polynomialSpan (((ε : ℤ) : Lambda) * f) =
      SkewCornerDescent.Matrix.polynomialSpan f := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    unfold SkewCornerDescent.Matrix.polynomialSpan
    rw [MvPolynomial.vars_neg]

section Occ

variable {n : ℕ} (P : Profile n) (f : Lambda)

/-- `[A, A + s]` is a positive component of the flags of `P` whose minor is `±f`. -/
def IsOccAt (s A : ℕ) : Prop :=
  IsPosComp (profRows P, profCols P) A (A + s) ∧ ∃ ε : ℤˣ,
    bd toep (window (profRows P) A (A + s + 1)) (window (profCols P) A (A + s + 1)) =
      ((ε : ℤ) : Lambda) * f

/-- Every positive component with minor `±f` has span `polynomialSpan f`. -/
theorem isOccAt_of_comp {A B : ℕ} (hf : f ≠ 0) (h : IsPosComp (profRows P, profCols P) A B)
    (hε : ∃ ε : ℤˣ, bd toep (window (profRows P) A (B + 1)) (window (profCols P) A (B + 1)) =
      ((ε : ℤ) : Lambda) * f) :
    B = A + SkewCornerDescent.Matrix.polynomialSpan f ∧
      IsOccAt P f (SkewCornerDescent.Matrix.polynomialSpan f) A := by
  obtain ⟨ε, hε⟩ := hε
  have h1 := compSchur_span h
  rw [compProfile_schur h, hε, polynomialSpan_unit_mul] at h1
  have hAB := h.1
  have hB : B = A + SkewCornerDescent.Matrix.polynomialSpan f := by omega
  refine ⟨hB, ?_, ε, ?_⟩
  · rw [← hB]; exact h
  · rw [← hB]; exact hε

open Classical in
/-- The set of starts of the occurrences. -/
noncomputable def occStarts (s : ℕ) : Finset ℕ :=
  (Finset.range (Prof.span P + 1)).filter fun A => IsOccAt P f s A

end Occ

section QFlags

variable {Pr Pc : Finset ℕ} {N r : ℕ} {a e : ℕ → ℕ} (D : OccFlags Pr Pc N r a e)

/-- The number of occurrences open at `t`, that is `a (j + 1) < t ≤ e j`. -/
def openCnt (D : OccFlags Pr Pc N r a e) (t : ℕ) : ℕ :=
  ((range r).filter fun j => a (j + 1) < t ∧ t ≤ e j).card

include D in
theorem openCnt_le_one (t : ℕ) : openCnt D t ≤ 1 := by
  unfold openCnt
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := D.e_lt_a (i := i) (by omega)
    have := D.a_le (i := i + 2) (j := j + 1) (by omega) (by omega)
    omega
  · have := D.e_lt_a (i := j) (by omega)
    have := D.a_le (i := j + 2) (j := i + 1) (by omega) (by omega)
    omega

include D in
/-- **The height of the quotient flags** is the height of the flags less the number of open
occurrences. -/
theorem hAt_Q (t : ℕ) :
    hAt (OccFlags.Qr Pr r e, OccFlags.Qc Pc r a) t = hAt (Pr, Pc) t - (openCnt D t : ℤ) := by
  have h1 := OccFlags.card_below_sdiff (OccFlags.E_subset D) t
  have h2 := OccFlags.card_below_sdiff (OccFlags.A_subset D) t
  rw [OccFlags.card_below_image (g := e) (OccFlags.e_inj D)] at h1
  rw [OccFlags.card_below_image (g := fun j => a (j + 1)) (OccFlags.a_inj D)] at h2
  have hsplit : ((range r).filter fun j => a (j + 1) < t).card =
      ((range r).filter fun j => e j < t).card + openCnt D t := by
    unfold openCnt
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
      constructor
      · rintro ⟨hj, h⟩
        by_cases he : e j < t
        · exact Or.inl ⟨hj, he⟩
        · exact Or.inr ⟨hj, h, by omega⟩
      · rintro (⟨hj, h⟩ | ⟨hj, h, -⟩)
        · exact ⟨hj, by have := (D.comp j hj).1; omega⟩
        · exact ⟨hj, h⟩
    · rw [Finset.disjoint_left]
      intro j h1' h2'
      simp only [Finset.mem_filter] at h1' h2'
      omega
  rw [hAt_eq, hAt_eq]
  unfold OccFlags.Qr OccFlags.Qc
  omega

include D in
theorem hAt_pos_of_open {t j : ℕ} (hj : j < r) (h1 : a (j + 1) < t) (h2 : t ≤ e j) :
    0 < hAt (Pr, Pc) t := by
  have := (D.comp j hj).2.2.1 (t - 1) (by omega) (by omega)
  rwa [show t - 1 + 1 = t by omega] at this

include D in
theorem openCnt_eq_one {t j : ℕ} (hj : j < r) (h1 : a (j + 1) < t) (h2 : t ≤ e j) :
    openCnt D t = 1 := by
  have h0 : 0 < openCnt D t := by
    unfold openCnt
    exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h1, h2⟩⟩
  have := openCnt_le_one D t
  omega

include D in
theorem openCnt_eq_zero_of_not {t : ℕ} (h : ∀ j, j < r → ¬ (a (j + 1) < t ∧ t ≤ e j)) :
    openCnt D t = 0 := by
  unfold openCnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  exact h j (Finset.mem_range.1 hj)

include D in
/-- **The quotient flags are valid** when the flags are. -/
theorem validFlags_Q (hv : ValidFlags Pr Pc) :
    ValidFlags (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) := by
  obtain ⟨hnn, N', hS, hT, hN⟩ := hv
  refine ⟨fun d => ?_, N', ?_, ?_, ?_⟩
  · rw [hAt_Q D]
    by_cases h : openCnt D d = 0
    · rw [h]; have := hnn d; simpa using this
    · have h1 : openCnt D d = 1 := by have := openCnt_le_one D d; omega
      have : ∃ j, j < r ∧ a (j + 1) < d ∧ d ≤ e j := by
        by_contra hno
        push Not at hno
        exact h (openCnt_eq_zero_of_not D fun j hj hh => by have := hno j hj hh.1; omega)
      obtain ⟨j, hj, h2, h3⟩ := this
      have := hAt_pos_of_open D hj h2 h3
      rw [h1]; omega
  · intro x hx; exact hS x (Finset.mem_sdiff.1 hx).1
  · intro x hx; exact hT x (Finset.mem_sdiff.1 hx).1
  · rw [hAt_Q D, hN]
    have : openCnt D N' = 0 := by
      refine openCnt_eq_zero_of_not D fun j hj hh => ?_
      have := hS (e j) (D.e_mem hj).1
      omega
    rw [this]; simp

include D in
theorem hAt_Q_a {j : ℕ} (hj : j < r) : hAt (OccFlags.Qr Pr r e, OccFlags.Qc Pc r a) (a (j + 1) + 1) = 0 := by
  rw [hAt_Q D, openCnt_eq_one D hj (by omega) (by have := (D.comp j hj).1; omega)]
  have h0 := D.hAt_a (i := j + 1) (by omega)
  have := OccFlags.a_mem D hj
  rw [hAt_succ, h0]
  simp [step, this.1, this.2]

include D in
theorem hAt_Q_e {j : ℕ} (hj : j < r) : hAt (OccFlags.Qr Pr r e, OccFlags.Qc Pc r a) (e j + 1) = 0 := by
  rw [hAt_Q D, D.hAt_e hj.le]
  have : openCnt D (e j + 1) = 0 := by
    refine openCnt_eq_zero_of_not D fun k hk hh => ?_
    rcases lt_trichotomy j k with h | rfl | h
    · have := D.e_lt_a (i := j) (by omega)
      have := D.a_le (i := j + 2) (j := k + 1) (by omega) (by omega)
      omega
    · omega
    · have := D.e_lt h (by omega); omega
  rw [this]; simp

include D in
/-- **The quotient minor is not divisible by `f`**, when every positive component of the flags
whose minor `f` divides is one of the listed occurrences, and `f` has span `s` while the
occurrences have length `s`. -/
theorem not_dvd_bd_Q (hv : ValidFlags Pr Pc) {f : Lambda} (hf : Prime f) {s : ℕ}
    (hes : ∀ i, i < r → e i = a (i + 1) + s)
    (hs : SkewCornerDescent.Matrix.polynomialSpan f = s)
    (hcomp : ∀ A B, IsPosComp (Pr, Pc) A B →
      f ∣ bd toep (window Pr A (B + 1)) (window Pc A (B + 1)) → ∃ i, i < r ∧ A = a (i + 1)) :
    ¬ f ∣ bd toep (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) := by
  intro hd
  obtain ⟨A', B', hAB, hdv⟩ := exists_comp_of_dvd hf _ _ _ rfl (validFlags_Q D hv) hd
  have hsch := compProfile_schur hAB
  have hg0 : bd toep (window (OccFlags.Qr Pr r e) A' (B' + 1))
      (window (OccFlags.Qc Pc r a) A' (B' + 1)) ≠ 0 := by
    rw [← hsch]; exact (compSchur_irreducible hAB).ne_zero
  have hspan : s ≤ B' - A' := by
    have h1 := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd hg0 hdv
    rw [← hsch, compSchur_span hAB, hs] at h1
    exact h1
  obtain ⟨hAB1, hA0, hpos, hB0⟩ := hAB
  have hBr := (posComp_b ⟨hAB1, hA0, hpos, hB0⟩).1
  have hBr' : B' ∈ Pr := (Finset.mem_sdiff.1 hBr).1
  by_cases hin : ∃ d j, A' < d ∧ d ≤ B' ∧ j < r ∧ a (j + 1) < d ∧ d ≤ e j
  · obtain ⟨d, j, hd1, hd2, hj, hd3, hd4⟩ := hin
    have z1 := hAt_Q_a D hj
    have z2 := hAt_Q_e D hj
    have hA' : a (j + 1) + 1 ≤ A' := by
      by_contra hlt
      have := hpos (a (j + 1)) (by omega) (by omega)
      rw [z1] at this; exact lt_irrefl _ this
    have hB' : B' ≤ e j := by
      by_contra hlt
      have := hpos (e j) (by omega) (by omega)
      rw [z2] at this; exact lt_irrefl _ this
    have := hes j hj
    omega
  · push Not at hin
    have hno : ∀ d, A' < d → d ≤ B' → ∀ j, j < r → a (j + 1) < d → e j < d := fun d h1 h2 j hj h3 =>
      by have := hin d j h1 h2 hj h3; omega
    -- the height agrees on `(A', B']`
    have hcnt : ∀ d, A' < d → d ≤ B' → openCnt D d = 0 := fun d h1 h2 =>
      openCnt_eq_zero_of_not D fun j hj hh => by have := hno d h1 h2 j hj hh.1; omega
    have hQP : ∀ d, A' < d → d ≤ B' → hAt (Pr, Pc) d = hAt (OccFlags.Qr Pr r e, OccFlags.Qc Pc r a) d := by
      intro d h1 h2; rw [hAt_Q D, hcnt d h1 h2]; simp
    have hneA : ∀ j, j < r → e j ≠ A' := by
      intro j hj heq
      have := hpos A' le_rfl hAB1
      rw [← heq, hAt_Q_e D hj] at this
      exact lt_irrefl _ this
    have hneB : ∀ j, j < r → a (j + 1) ≠ B' := by
      intro j hj heq
      have := (D.a_mem hj).2
      rw [heq] at this; exact this hBr'
    have hcA : openCnt D A' = 0 := by
      refine openCnt_eq_zero_of_not D fun j hj hh => ?_
      have := hno (A' + 1) (by omega) (by omega) j hj (by omega)
      have := hneA j hj
      omega
    have hcB : openCnt D (B' + 1) = 0 := by
      refine openCnt_eq_zero_of_not D fun j hj hh => ?_
      have h1 : a (j + 1) < B' := by
        have := hneB j hj; omega
      have := hno B' (by omega) le_rfl j hj h1
      omega
    have hPcomp : IsPosComp (Pr, Pc) A' B' := by
      refine ⟨hAB1, ?_, fun j hj1 hj2 => ?_, ?_⟩
      · have := hAt_Q D A'; rw [hcA, hA0] at this; simpa using this.symm
      · rw [hQP (j + 1) (by omega) (by omega)]; exact hpos j hj1 hj2
      · have := hAt_Q D (B' + 1); rw [hcB, hB0] at this; simpa using this.symm
    have hwr : window (OccFlags.Qr Pr r e) A' (B' + 1) = window Pr A' (B' + 1) := by
      ext x; simp only [window, above, OccFlags.Qr, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩; exact ⟨⟨h1, h3⟩, h4⟩
      · rintro ⟨⟨h1, h3⟩, h4⟩
        refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩
        rintro ⟨j, hj, rfl⟩
        have := hneA j hj
        have := hno (e j) (by omega) (by omega) j hj (by have := (D.comp j hj).1; omega)
        omega
    have hwc : window (OccFlags.Qc Pc r a) A' (B' + 1) = window Pc A' (B' + 1) := by
      ext x; simp only [window, above, OccFlags.Qc, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩; exact ⟨⟨h1, h3⟩, h4⟩
      · rintro ⟨⟨h1, h3⟩, h4⟩
        refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩
        rintro ⟨j, hj, rfl⟩
        have := hneB j hj
        have h5 := hno (a (j + 1) + 1) (by omega) (by omega) j hj (by omega)
        have := (D.comp j hj).1
        omega
    rw [hwr, hwc] at hdv
    obtain ⟨i, hi, rfl⟩ := hcomp A' B' hPcomp hdv
    have := hpos (a (i + 1)) le_rfl hAB1
    rw [hAt_Q_a D hi] at this
    exact lt_irrefl _ this

end QFlags

/-- Associated Schur functions of positive components of any flags are equal. -/
theorem compSchur_eq_of_associated {Pr Pc Pr' Pc' : Finset ℕ} {a b a' b' : ℕ}
    (h : IsPosComp (Pr, Pc) a b) (h' : IsPosComp (Pr', Pc') a' b')
    (ha : Associated (compProfile h).schur (compProfile h').schur) :
    (compProfile h).schur = (compProfile h').schur := by
  have e1 : (compProfile h).schur = CornerGluing.cellSchur (toCornerProfile (compProfile h)).cells
      (toCornerProfile (compProfile h)).isSkew_cells :=
    (CornerGluing.cellSchur_cells (toCornerProfile (compProfile h))).symm
  have e2 : (compProfile h').schur = CornerGluing.cellSchur (toCornerProfile (compProfile h')).cells
      (toCornerProfile (compProfile h')).isSkew_cells :=
    (CornerGluing.cellSchur_cells (toCornerProfile (compProfile h'))).symm
  rw [e1, e2] at ha ⊢
  exact CornerGluing.cellSchur_eq_of_associated _ _ ha

/-- The flags of a profile are valid. -/
theorem validFlags_profile {n : ℕ} (P : Profile n) : ValidFlags (profRows P) (profCols P) :=
  ⟨hAt_profile_nonneg P, Prof.span P + 1,
    fun x hx => by have := rows_lt_span P hx; omega,
    fun x hx => by have := cols_lt_span P hx; omega, hAt_profile_end P⟩

section Assemble

variable {n : ℕ} (P : Profile n)

open Classical in
/-- **`ProfileOcc` from the flags.**  For a positive component `[A₀, B₀]` of the flags of `P`, with
function `f`, the occurrences of `f` in `P` (all positive components with function exactly `f`)
form a `ProfileOcc P f (B₀ - A₀)` containing `[A₀, B₀]`. -/
theorem profileOcc_of_flags {A0 B0 : ℕ} (h0 : IsPosComp (profRows P, profCols P) A0 B0) :
    ∃ O : ProfileOcc P (compProfile h0).schur (B0 - A0),
      (∃ i, i < O.r ∧ O.a (i + 1) = A0) ∧
      ∀ A, IsPosComp (profRows P, profCols P) A (A + (B0 - A0)) →
        bd toep (window (profRows P) A (A + (B0 - A0) + 1))
          (window (profCols P) A (A + (B0 - A0) + 1)) = (compProfile h0).schur →
        ∃ i, i < O.r ∧ O.a (i + 1) = A := by
  set f := (compProfile h0).schur with hfdef
  set s := B0 - A0 with hsdef
  have hfir := compSchur_irreducible h0
  have hf : Prime f := hfir.prime
  have hsp : SkewCornerDescent.Matrix.polynomialSpan f = s := compSchur_span h0
  have hB0 : B0 < Prof.span P := rows_lt_span P (posComp_b h0).1
  have hAB := h0.1
  let IsOcc : ℕ → Prop := fun A => IsPosComp (profRows P, profCols P) A (A + s) ∧
    bd toep (window (profRows P) A (A + s + 1)) (window (profCols P) A (A + s + 1)) = f
  let 𝒜 : Finset ℕ := (Finset.range (Prof.span P + 1)).filter IsOcc
  have hA0 : A0 ∈ 𝒜 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, ?_⟩
    · rw [show A0 + s = B0 by omega]; exact h0
    · rw [show A0 + s = B0 by omega]; exact (compProfile_schur h0).symm
  set r := 𝒜.card with hr
  let emb := 𝒜.orderEmbOfFin rfl
  let a : ℕ → ℕ := fun i => if hi : 1 ≤ i ∧ i ≤ r then emb ⟨i - 1, by omega⟩ else 0
  let e : ℕ → ℕ := fun i => if i < r then a (i + 1) + s else Prof.span P
  have ha_succ : ∀ i (hi : i < r), a (i + 1) = emb ⟨i, hi⟩ := by
    intro i hi
    simp only [a, dif_pos (show 1 ≤ i + 1 ∧ i + 1 ≤ r by omega)]
    rfl
  have ha_mem : ∀ i, i < r → a (i + 1) ∈ 𝒜 := fun i hi => by
    rw [ha_succ i hi]; exact Finset.orderEmbOfFin_mem _ _ _
  have he_eq : ∀ i, i < r → e i = a (i + 1) + s := fun i hi => by simp [e, hi]
  have hocc : ∀ i, i < r → IsOcc (a (i + 1)) := fun i hi => (Finset.mem_filter.1 (ha_mem i hi)).2
  have hcomp : ∀ A B, IsPosComp (profRows P, profCols P) A B →
      f ∣ bd toep (window (profRows P) A (B + 1)) (window (profCols P) A (B + 1)) →
        ∃ i, i < r ∧ A = a (i + 1) := by
    intro A B h' hdv
    rw [← compProfile_schur h'] at hdv
    have hass := hfir.associated_of_dvd (compSchur_irreducible h') hdv
    have heq := compSchur_eq_of_associated h0 h' hass
    have hspan := compSchur_span h'
    rw [← heq, hsp] at hspan
    have hBA : B = A + s := by have := h'.1; omega
    have hAm : A ∈ 𝒜 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_, ?_⟩
      · have := rows_lt_span P (posComp_b h').1; omega
      · rw [← hBA]; exact h'
      · rw [← hBA, ← compProfile_schur h', ← heq]
    have : A ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hAm
    obtain ⟨⟨i, hi⟩, hiA⟩ := this
    exact ⟨i, hi, by rw [ha_succ i hi]; exact hiA.symm⟩
  have D : OccFlags (profRows P) (profCols P) (Prof.span P) r a e :=
    { N_pos := by omega
      rows_lt := fun x hx => rows_lt_span P hx
      cols_pos := fun x hx => cols_pos P hx
      cols_lt := fun x hx => cols_lt_span P hx
      card := (profRows_card P).trans (profCols_card P).symm
      comp := fun i hi => by rw [he_eq i hi]; exact (hocc i hi).1
      a_inc := fun i hi => by
        rw [ha_succ i (by omega), ha_succ (i + 1) (by omega)]
        exact emb.strictMono (by simp [Fin.lt_def])
      a_zero := by simp [a]
      e_last := by simp [e] }
  have hrpos : 0 < r := Finset.card_pos.2 ⟨A0, hA0⟩
  have hqne := not_dvd_bd_Q D (validFlags_profile P) hf he_eq hsp hcomp
  have hoccE : ∀ i, i < r → ∃ ε : ℤˣ, bd toep (window (profRows P) (a (i + 1)) (e i + 1))
      (window (profCols P) (a (i + 1)) (e i + 1)) = ((ε : ℤ) : Lambda) * f := by
    intro i hi
    refine ⟨1, ?_⟩
    rw [he_eq i hi, (hocc i hi).2]; simp
  have hq : bd toep (OccFlags.Qr (profRows P) r e) (OccFlags.Qc (profCols P) r a) ∉
      Ideal.span {f} := by
    rw [Ideal.mem_span_singleton]; exact hqne
  have hinner : ∀ i, i ≤ r → innerMinor toep (OccFlags.Qr (profRows P) r e)
      (OccFlags.Qc (profCols P) r a) a e i ∉ Ideal.span {f} := by
    intro i hi hmem
    rw [Ideal.mem_span_singleton] at hmem
    refine hqne ?_
    have h12 : a i ≤ e i + 1 := by
      rcases Nat.lt_or_ge i r with h | h
      · have := D.a_le (i := i) (j := i + 1) (by omega) (by omega)
        have := (D.comp i h).1
        omega
      · have hir : i = r := by omega
        rw [hir]
        have := (D.comp (r - 1) (by omega)).1
        have h1 : a r = a (r - 1 + 1) := by rw [Nat.sub_add_cancel hrpos]
        have h2 := D.rows_lt _ (D.e_mem (i := r - 1) (by omega)).1
        have h3 : e r = Prof.span P := by simp [e]
        omega
    have hcut := bd_cut3 toep (fun ρ c hlt => toep_lower ρ c hlt) (OccFlags.Qr (profRows P) r e)
      (OccFlags.Qc (profCols P) r a) h12 (OccFlags.card_Q D) (D.bal_a hi) (D.bal_e hi)
    rw [hcut]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hmem _) _
  obtain ⟨i0, hi0, hA0i⟩ := hcomp A0 B0 h0 (by rw [← compProfile_schur h0])
  refine ⟨⟨r, a, e, D, hrpos, he_eq, hoccE, hq, hinner⟩, ⟨i0, hi0, hA0i.symm⟩, ?_⟩
  intro A hA hmin
  obtain ⟨i, hi, hAi⟩ := hcomp A (A + s) hA (by rw [hmin])
  exact ⟨i, hi, hAi.symm⟩

end Assemble

end SkewRestorationClock.Grid
