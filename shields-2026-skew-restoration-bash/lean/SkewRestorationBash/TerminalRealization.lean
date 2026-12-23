/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.FeasibleMinors
import SkewAreaInduction.HalfBand
import SkewCornerDescent.Matrix.PolynomialLowerField
import SkewCornerDescent.Matrix.RegularMatrices

/-!
# Realization of the terminal weak boards

The converse of `a12terminal:spectrum`: the actual flag edits are feasible, the
resulting weak determinant is regular at the selected larger connected prime,
and the candidate solve retains the old solution modulo the terminal residual.
The modular statement works over the polynomial ring of effective incoming
columns; it does not assert a new coframe observation of the full parent.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

/-- A literal edit of a proper terminal board below its true terminal coordinate. -/
inductive TerminalEdit (w : ℤ) (I C : Finset ℤ) : Finset ℤ → Finset ℤ → Prop
  | unchanged : TerminalEdit w I C I C
  | replace (i : ℤ) (hi : i ∈ I) : TerminalEdit w I C (insert w (I.erase i)) C
  | add (c : ℤ) (hc : c ∉ C) (hc₀ : 0 ≤ c) (hcw : c ≤ w) :
      TerminalEdit w I C (insert w I) (insert c C)

/-- The candidate keeps every old output column and uses only old rows and the
actual terminal row. -/
theorem TerminalEdit.inclusions {w : ℤ} {I C J D : Finset ℤ}
    (h : TerminalEdit w I C J D) : J ⊆ insert w I ∧ C ⊆ D := by
  cases h with
  | unchanged => exact ⟨fun _ hx => Finset.mem_insert_of_mem hx, fun _ h => h⟩
  | replace i hi =>
    refine ⟨?_, fun _ h => h⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hh
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hh)
  | add c hc hc₀ hcw => exact ⟨fun _ hx => hx, fun _ hx => Finset.mem_insert_of_mem hx⟩

private theorem filter_insert_of_le {S : Finset ℤ} {x a : ℤ} (h : x ≤ a) :
    (insert x S).filter (· ≤ a) = insert x (S.filter (· ≤ a)) := by
  ext j
  by_cases he : j = x <;> simp [he, h]

private theorem filter_insert_of_lt {S : Finset ℤ} {x a : ℤ} (h : a < x) :
    (insert x S).filter (· ≤ a) = S.filter (· ≤ a) := by
  ext j
  by_cases he : j = x <;> simp [he, not_le_of_gt h]

private theorem filter_erase_terminal {S : Finset ℤ} {x a : ℤ} :
    (S.erase x).filter (· ≤ a) = (S.filter (· ≤ a)).erase x := by
  ext j
  simp [and_left_comm, and_comm]

/-- Every literal edit is a square weak board: its ordered-prefix height is
nonnegative. This includes adding `w` itself as a genuine terminal unit. -/
theorem TerminalEdit.square_and_height {w : ℤ} {I C J D : Finset ℤ}
    (h : TerminalEdit w I C J D) (hI : ∀ i ∈ I, i < w)
    (hs : I.card = C.card) (hh : ∀ a, 0 ≤ SkewRibbonPeriod.height I C a) :
    J.card = D.card ∧ ∀ a, 0 ≤ SkewRibbonPeriod.height J D a := by
  have hw : w ∉ I := fun hm => (lt_irrefl _) (hI _ hm)
  cases h with
  | unchanged => exact ⟨hs, hh⟩
  | replace i hi =>
    have hwn : w ∉ I.erase i := fun hm => hw (Finset.mem_of_mem_erase hm)
    refine ⟨?_, fun a => ?_⟩
    · rw [Finset.card_insert_of_notMem hwn, Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have hheight := hh a
    unfold SkewRibbonPeriod.height at hheight ⊢
    by_cases hwa : w ≤ a
    · have hia : i ∈ I.filter (· ≤ a) := Finset.mem_filter.mpr ⟨hi, (hI i hi).le.trans hwa⟩
      have hn : w ∉ (I.filter (· ≤ a)).erase i := fun hmem =>
        hw (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).1
      rw [filter_insert_of_le hwa, filter_erase_terminal, Finset.card_insert_of_notMem hn,
        Finset.card_erase_of_mem hia]
      have := Finset.card_pos.mpr ⟨i, hia⟩
      omega
    · rw [filter_insert_of_lt (lt_of_not_ge hwa)]
      have hle : ((I.erase i).filter (· ≤ a)).card ≤ (I.filter (· ≤ a)).card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
      omega
  | add c hc hc₀ hcw =>
    refine ⟨?_, fun a => ?_⟩
    · rw [Finset.card_insert_of_notMem hw, Finset.card_insert_of_notMem hc, hs]
    have hheight := hh a
    unfold SkewRibbonPeriod.height at hheight ⊢
    by_cases hwa : w ≤ a
    · rw [filter_insert_of_le hwa, filter_insert_of_le (hcw.trans hwa),
        Finset.card_insert_of_notMem (fun hm => hw (Finset.mem_filter.mp hm).1),
        Finset.card_insert_of_notMem (fun hm => hc (Finset.mem_filter.mp hm).1)]
      omega
    · rw [filter_insert_of_lt (lt_of_not_ge hwa)]
      have hle : (C.filter (· ≤ a)).card ≤ ((insert c C).filter (· ≤ a)).card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
      omega

/-- Every row and column of an edited terminal square stays in the true window. -/
theorem TerminalEdit.bounds {w : ℤ} {I C J D : Finset ℤ}
    (h : TerminalEdit w I C J D) (hw : 0 ≤ w)
    (hI : ∀ i ∈ I, 0 ≤ i ∧ i < w) (hC : ∀ c ∈ C, 0 ≤ c ∧ c < w) :
    (∀ i ∈ J, 0 ≤ i ∧ i ≤ w) ∧ ∀ c ∈ D, 0 ≤ c ∧ c ≤ w := by
  have hrow (i : ℤ) (hi : i ∈ J) : 0 ≤ i ∧ i ≤ w := by
    rcases Finset.mem_insert.mp (h.inclusions.1 hi) with rfl | hh
    · exact ⟨hw, le_rfl⟩
    · exact ⟨(hI _ hh).1, (hI _ hh).2.le⟩
  refine ⟨hrow, ?_⟩
  cases h with
  | unchanged => exact fun c hc => ⟨(hC c hc).1, (hC c hc).2.le⟩
  | replace i hi => exact fun c hc => ⟨(hC c hc).1, (hC c hc).2.le⟩
  | add c hc hc₀ hcw =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hmem
    · exact ⟨hc₀, hcw⟩
    · exact ⟨(hC _ hmem).1, (hC _ hmem).2.le⟩

private theorem terminal_matching_of_height {r : ℕ} (X Y : Fin r → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y)
    (hh : ∀ a, 0 ≤ SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) a) :
    ∀ i, Y i ≤ X i := by
  intro i
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    by_contra! hbad
    have hrow := (SkewRibbonPeriod.lt_iff_lt_card hX (X i) i).not.mp (lt_irrefl _)
    have hcol := (SkewRibbonPeriod.lt_iff_lt_card hY (X i) i).mp hbad
    have h := hh (X i)
    rw [SkewRibbonPeriod.height_image hX hY] at h
    omega

open SkewCornerDescent.Matrix

/-- The companion weak determinant criterion applied to the actual ordered edited
lists. Their determinant is a unit in the local ring at the original larger
connected prime. Neither rank nor regularity is inferred by deleting a scalar. -/
theorem TerminalEdit.has_regular_inverse {A : CornerGluing.Diagram}
    {hA : CornerGluing.IsConnectedSkew A} (c : SelectedCoordinate A hA)
    {w : ℤ} {I C J D : Finset ℤ} (h : TerminalEdit w I C J D)
    (hw : 0 ≤ w) (hlarge : w < (c.top : ℤ))
    (hI : ∀ i ∈ I, 0 ≤ i ∧ i < w) (hC : ∀ j ∈ C, 0 ≤ j ∧ j < w)
    (hs : I.card = C.card) (hh : ∀ a, 0 ≤ SkewRibbonPeriod.height I C a) :
    ∃ (r : ℕ) (X Y : Fin r → ℤ), StrictAnti X ∧ StrictAnti Y ∧
      Finset.univ.image X = J ∧ Finset.univ.image Y = D ∧ (∀ i, Y i ≤ X i) ∧
      Nonempty (Invertible ((algebraMap CornerGluing.Lambda c.RegularRing).mapMatrix
        (CornerGluing.jtMatrix X Y))) := by
  obtain ⟨hs', hh'⟩ := h.square_and_height (fun i hi => (hI i hi).2) hs hh
  obtain ⟨X, hx, hX⟩ := SkewAreaInduction.exists_beta_enumeration J rfl
  obtain ⟨Y, hy, hY⟩ := SkewAreaInduction.exists_beta_enumeration D hs'.symm
  have hmatch := terminal_matching_of_height X Y hx hy (by simpa only [hX, hY] using hh')
  let M := CornerGluing.jtMatrix X Y
  have hdet : M.det ≠ 0 :=
    (SkewAreaInduction.physical_minor_ne_zero_iff X Y hx hy).mpr hmatch
  let S := MvPolynomial.supported ℚ {j : ℕ+ | j < c.top}
  have hbound := h.bounds hw hI hC
  have hlow (i j : Fin J.card) : M i j ∈ S := by
    have hi : X i ∈ J := hX ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hj : Y j ∈ D := hY ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hir := (hbound.1 _ hi).2
    have hjc := (hbound.2 _ hj).1
    change CornerGluing.hh (X i - Y j) ∈ S
    exact (originalMap_mem_lower_iff (K := c.top)).mp
      (hh_mem_lowerGeneratorField c.top (X i - Y j) (by omega))
  have hsupport : M.det ∈ S := by
    rw [Matrix.det_apply']
    exact Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
      (Subalgebra.prod_mem _ fun i _ => hlow _ _)
  exact ⟨J.card, X, Y, hx, hy, hX, hY, hmatch,
    ⟨c.regularMatrixInverse M (c.not_dvd_lower hdet hsupport)⟩⟩

section Solve

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The actual residual on row `i`, with all retained output coefficients. -/
def terminalRowEquation (H : ι → ι → R) (C : Finset ι) (v x : ι → R) (i : ι) : R :=
  v i + ∑ j ∈ C, H i j * x j

omit [DecidableEq ι] in
/-- Extending the old weak solution by zero on new columns retains every old row
equation and changes no term of the true terminal equation. -/
theorem terminalRowEquation_extend (H : ι → ι → R) {C D : Finset ι}
    (hCD : C ⊆ D) (v x : ι → R) (hx : ∀ j ∉ C, x j = 0) (i : ι) :
    terminalRowEquation H D v x i = terminalRowEquation H C v x i := by
  unfold terminalRowEquation
  congr 1
  symm
  exact Finset.sum_subset hCD (fun j _ hj => by rw [hx j hj, mul_zero])

/-- The exact solution difference is divisible by the full terminal equation. The
actual old solution is used on the common columns and is zero on the added one.
This applies over a polynomial ring using the constant weak-matrix inverse. -/
theorem terminal_candidate_solve_dvd {r : ℕ} (H : ι → ι → R)
    {I C J D : Finset ι} {w : ι} (hJ : J ⊆ insert w I) (hD : C ⊆ D)
    (X Y : Fin r → ι) (hX : Finset.univ.image X = J) (hY : Finset.univ.image Y = D)
    (hYinj : Function.Injective Y) (B : Matrix (Fin r) (Fin r) R)
    (hB : B * (Matrix.of fun i j => H (X i) (Y j)) = 1)
    (v x : ι → R) (hx : ∀ j ∉ C, x j = 0)
    (hsolve : ∀ i ∈ I, terminalRowEquation H C v x i = 0) (hw : w ∉ I) :
    ∀ j : Fin r, terminalRowEquation H C v x w ∣
      -(B *ᵥ (v ∘ X)) j - x (Y j) := by
  let A : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => H (X i) (Y j)
  let f := terminalRowEquation H C v x w
  let e : Fin r → R := fun i => if X i = w then 1 else 0
  have hres : v ∘ X + A *ᵥ (x ∘ Y) = f • e := by
    funext i
    have hXi : X i ∈ J := hX ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have he : ((v ∘ X) + A *ᵥ (x ∘ Y)) i = terminalRowEquation H D v x (X i) := by
      change v (X i) + (∑ j : Fin r, H (X i) (Y j) * x (Y j)) = _
      unfold terminalRowEquation
      rw [← hY, Finset.sum_image (fun _ _ _ _ h => hYinj h)]
    rw [he, terminalRowEquation_extend H hD v x hx]
    rcases Finset.mem_insert.mp (hJ hXi) with hi | hi
    · change terminalRowEquation H C v x (X i) = f * (if X i = w then 1 else 0)
      rw [hi, ite_eq_left rfl, mul_one]
    · have hn : X i ≠ w := fun ha => hw (ha ▸ hi)
      change terminalRowEquation H C v x (X i) = f * (if X i = w then 1 else 0)
      rw [hsolve _ hi, ite_eq_right hn, mul_zero]
  have hdiff := congrArg (fun y => B *ᵥ y) hres
  change B *ᵥ (v ∘ X + A *ᵥ (x ∘ Y)) = B *ᵥ (f • e) at hdiff
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, show B * A = 1 from hB,
    Matrix.one_mulVec, Matrix.mulVec_smul] at hdiff
  intro j
  refine ⟨-(B *ᵥ e) j, ?_⟩
  have he := congrFun hdiff j
  change (B *ᵥ (v ∘ X)) j + x (Y j) = f * (B *ᵥ e) j at he
  change -(B *ᵥ (v ∘ X)) j - x (Y j) = f * (-(B *ᵥ e) j)
  calc
    _ = -((B *ᵥ (v ∘ X)) j + x (Y j)) := by ring
    _ = _ := by rw [he]; ring

end Solve

/-- Every candidate has an actual inverse and solves the same creation problem
modulo the terminal row. The coefficient map may be the inclusion into the
polynomial ring in the selected raws or the map to the selected residue field. -/
theorem TerminalEdit.realizes_modulo {A : CornerGluing.Diagram}
    {hA : CornerGluing.IsConnectedSkew A} (c : SelectedCoordinate A hA)
    {w : ℤ} {I C J D : Finset ℤ} (h : TerminalEdit w I C J D)
    (hw : 0 ≤ w) (hlarge : w < (c.top : ℤ))
    (hI : ∀ i ∈ I, 0 ≤ i ∧ i < w) (hC : ∀ j ∈ C, 0 ≤ j ∧ j < w)
    (hs : I.card = C.card) (hh : ∀ a, 0 ≤ SkewRibbonPeriod.height I C a)
    {R : Type*} [CommRing R] (φ : c.RegularRing →+* R) (v x : ℤ → R)
    (hx : ∀ j ∉ C, x j = 0)
    (hsolve : ∀ i ∈ I, terminalRowEquation
      (fun a j : ℤ =>
        φ (algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.hh (a - j))))
      C v x i = 0) :
    let H : ℤ → ℤ → R := fun i j =>
      φ (algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.hh (i - j)))
    ∃ (r : ℕ) (X Y : Fin r → ℤ) (B : Matrix (Fin r) (Fin r) R),
      StrictAnti X ∧ StrictAnti Y ∧ Finset.univ.image X = J ∧ Finset.univ.image Y = D ∧
      (B * (Matrix.of fun i j => H (X i) (Y j)) = 1) ∧
      ((Matrix.of fun i j => H (X i) (Y j)) * B = 1) ∧
      ∀ j : Fin r, terminalRowEquation H C v x w ∣ -(B *ᵥ (v ∘ X)) j - x (Y j) := by
  dsimp only
  obtain ⟨r, X, Y, hX, hY, hxJ, hyD, _, ⟨hinv⟩⟩ :=
    h.has_regular_inverse c hw hlarge hI hC hs hh
  let M := (algebraMap CornerGluing.Lambda c.RegularRing).mapMatrix (CornerGluing.jtMatrix X Y)
  let : Invertible M := hinv
  let B := (⅟M).map φ
  let H : ℤ → ℤ → R := fun i j =>
    φ (algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.hh (i - j)))
  have hB : B * (Matrix.of fun i j => H (X i) (Y j)) = 1 := by
    change ((⅟M).map φ) * M.map φ = _
    rw [← Matrix.map_mul, invOf_mul_self, Matrix.map_one _ φ.map_zero φ.map_one]
  have hB' : (Matrix.of fun i j => H (X i) (Y j)) * B = 1 := by
    change M.map φ * (⅟M).map φ = _
    rw [← Matrix.map_mul, mul_invOf_self, Matrix.map_one _ φ.map_zero φ.map_one]
  have hwI : w ∉ I := fun hm => (lt_irrefl _) (hI _ hm).2
  exact ⟨r, X, Y, B, hX, hY, hxJ, hyD, hB, hB',
    terminal_candidate_solve_dvd H h.inclusions.1 h.inclusions.2 X Y hxJ hyD
      hY.injective B hB v x hx hsolve hwI⟩

/-- The extra column `w` is genuinely a scalar terminal unit. At old rows the
entry is zero; at the actual terminal row the entry is the fixed physical one. -/
theorem terminal_unit_entries {w i : ℤ} (hi : i < w) :
    CornerGluing.hh (i - w) = 0 ∧ CornerGluing.hh (w - w) = 1 := by
  exact ⟨CornerGluing.hh_of_neg (sub_neg.mpr hi), by rw [sub_self, CornerGluing.hh_zero]⟩

/-- Inserting the terminal scalar is one of the literal candidates. -/
theorem terminal_unit_edit {w : ℤ} {I C : Finset ℤ} (hw : 0 ≤ w)
    (hC : ∀ j ∈ C, j < w) : TerminalEdit w I C (insert w I) (insert w C) :=
  TerminalEdit.add w (fun h => (lt_irrefl _) (hC _ h)) hw le_rfl

/-- The literal weak area of a terminal flag pair. -/
def terminalWeakArea (I C : Finset ℤ) : ℤ := (∑ i ∈ I, i) - ∑ c ∈ C, c

/-- The rank and area changes for the three classes of actual terminal edits. -/
theorem TerminalEdit.rank_area {w : ℤ} {I C J D : Finset ℤ}
    (h : TerminalEdit w I C J D) (hw : w ∉ I) :
    (J = I ∧ D = C ∧ J.card = I.card ∧ terminalWeakArea J D = terminalWeakArea I C) ∨
      (∃ i ∈ I, J = insert w (I.erase i) ∧ D = C ∧ J.card = I.card ∧
        terminalWeakArea J D = terminalWeakArea I C + (w - i)) ∨
      ∃ c ∉ C, J = insert w I ∧ D = insert c C ∧ J.card = I.card + 1 ∧
        terminalWeakArea J D = terminalWeakArea I C + (w - c) := by
  cases h with
  | unchanged => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | replace i hi =>
    have hn : w ∉ I.erase i := fun hm => hw (Finset.mem_of_mem_erase hm)
    refine Or.inr (Or.inl ⟨i, hi, rfl, rfl, ?_, ?_⟩)
    · rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    · unfold terminalWeakArea
      have hsum : (∑ j ∈ I, j) = i + ∑ j ∈ I.erase i, j := by
        calc
          _ = ∑ j ∈ insert i (I.erase i), j := by rw [Finset.insert_erase hi]
          _ = _ := Finset.sum_insert (by simp)
      rw [Finset.sum_insert hn, hsum]
      ring
  | add c hc hc₀ hcw =>
    refine Or.inr (Or.inr ⟨c, hc, rfl, rfl, Finset.card_insert_of_notMem hw, ?_⟩)
    unfold terminalWeakArea
    rw [Finset.sum_insert hw, Finset.sum_insert hc]
    ring

/-- Within the literal terminal spectrum the occupied area and weak rank identify
both complete incidence sets. -/
theorem TerminalEdit.eq_of_rank_area {w : ℤ} {I C J D J' D' : Finset ℤ}
    (h : TerminalEdit w I C J D) (h' : TerminalEdit w I C J' D')
    (hI : ∀ i ∈ I, i < w) (hr : J.card = J'.card)
    (ha : terminalWeakArea J D = terminalWeakArea J' D') : J = J' ∧ D = D' := by
  have hw : w ∉ I := fun hm => (lt_irrefl _) (hI _ hm)
  rcases h.rank_area hw with ⟨rfl, rfl, hr₀, ha₀⟩ | h | h <;>
    rcases h'.rank_area hw with ⟨rfl, rfl, hr₁, ha₁⟩ | h' | h'
  · exact ⟨rfl, rfl⟩
  · obtain ⟨i, hi, _, _, _, ha'⟩ := h'
    have := hI i hi
    omega
  · obtain ⟨i, hi, _, _, hrc, _⟩ := h'
    omega
  · obtain ⟨i, hi, _, _, _, hai⟩ := h
    have := hI i hi
    omega
  · obtain ⟨i, hi, rfl, rfl, _, hai⟩ := h
    obtain ⟨j, hj, rfl, rfl, _, haj⟩ := h'
    have hij : i = j := by omega
    subst j
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, hi, _, _, hri, _⟩ := h
    obtain ⟨j, hj, _, _, hrj, _⟩ := h'
    omega
  · obtain ⟨i, hi, _, _, hri, _⟩ := h
    omega
  · obtain ⟨i, hi, _, _, hri, _⟩ := h
    obtain ⟨j, hj, _, _, hrj, _⟩ := h'
    omega
  · obtain ⟨i, hi, rfl, rfl, _, hai⟩ := h
    obtain ⟨j, hj, rfl, rfl, _, haj⟩ := h'
    have hij : i = j := by omega
    subst j
    exact ⟨rfl, rfl⟩

end SkewRestorationBash
