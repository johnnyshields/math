/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCofactorIndependence.PolynomialReadings
import SkewCofactorIndependence.ConnectedIrreducibility
import CornerGluing.SchurFunction
import SkewRestorationBash.Exit.SingleScalarJoin
import SkewRestorationBash.Exit.SingleFaithfulDegree

/-!
# Nonvanishing of boards with strictly increasing lists

A board with strictly increasing row and column enumerations and `c p < r p` at every position is
a beta diagram (read from the top), so its determinant is nonzero.  The scalar join of two
normalized beta diagrams and the splice of two normalized beta diagrams are such boards.
-/

namespace SkewRestorationBash

namespace Faithful

open CornerGluing

/-- The complete generators of the beta-diagram algebra are the Jacobi--Trudi entries. -/
theorem complete_eq_hh (k : ℤ) : SkewCofactorIndependence.complete k = hh k := by
  unfold SkewCofactorIndependence.complete SkewCofactorIndependence.integerLift hh hPos
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [SkewCofactorIndependence.Base.complete_of_neg hk, hk]
  · simp
  · rw [SkewCofactorIndependence.Base.complete_of_pos hk]
    have hk' : ¬ k < 0 := not_lt.mpr hk.le
    have hpos : 0 < k.toNat := by omega
    refine (MvPolynomial.map_X (Int.castRingHom ℚ) _).trans ?_
    rw [if_neg hk', dif_pos hpos]

/-- A board with strictly increasing lists and `c p < r p` is nonzero. -/
theorem det_hh_ne_zero_of_increasing {n : ℕ} (r c : Fin n → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hrc : ∀ p, c p < r p) :
    (PeriodBand.rawMatrix hh r c).det ≠ 0 := by
  let D : SkewCofactorIndependence.BetaDiagram n :=
    { row := fun i => r (Fin.rev i)
      col := fun i => c (Fin.rev i)
      row_strictAnti := fun i j hij => hr (Fin.rev_lt_rev.mpr hij)
      col_strictAnti := fun i j hij => hc (Fin.rev_lt_rev.mpr hij)
      row_nonempty := fun i => hrc _ }
  have hD := D.schur_ne_zero
  have : D.schur = (PeriodBand.rawMatrix hh r c).det := by
    unfold SkewCofactorIndependence.BetaDiagram.schur SkewCofactorIndependence.BetaDiagram.matrix
    have e : (Matrix.of fun i j : Fin n => SkewCofactorIndependence.complete (D.row i - D.col j)) =
        (PeriodBand.rawMatrix hh r c).submatrix Fin.rev Fin.rev := by
      ext i j
      simp [PeriodBand.rawMatrix, D, complete_eq_hh]
    rw [e]
    exact Matrix.det_submatrix_equiv_self Fin.revPerm _
  rwa [this] at hD

theorem strictMono_append {a b : ℕ} (f : Fin a → ℤ) (g : Fin b → ℤ) (hf : StrictMono f)
    (hg : StrictMono g) (hfg : ∀ i j, f i < g j) : StrictMono (Fin.append f g) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact hf (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; simpa using this))
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      exact hfg _ _
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      exfalso
      have := Fin.lt_def.mp hij
      simp at this
      omega
    | right j =>
      simp only [Fin.append_right]
      exact hg (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; simpa using this))

/-- The scalar join of two normalized beta diagrams has nonzero determinant: its row and column
lists are strictly increasing with each column below its row. -/
theorem scalar_join_ne_zero {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) :
    (PeriodBand.rawMatrix hh (Fin.append rA fun i => N + rB i)
      (Fin.append cA fun j => N + cB j)).det ≠ 0 := by
  have hrB0 : 0 < rB 0 := by
    have := hBrc 0
    omega
  have hrle : ∀ i, rA i ≤ N := fun i => by
    have := hrA.monotone (Fin.le_last i)
    rwa [hrN] at this
  have hrB0' : ∀ j, rB 0 ≤ rB j := fun j => hrB.monotone (Fin.zero_le j)
  have hcB0 : ∀ j, 0 ≤ cB j := fun j => by
    have := hcB.monotone (Fin.zero_le j)
    rwa [hc0] at this
  apply det_hh_ne_zero_of_increasing
  · apply strictMono_append rA (fun i => N + rB i) hrA (fun i j hij => by simpa using hrB hij)
    intro i j
    have := hrle i
    have := hrB0' j
    omega
  · apply strictMono_append cA (fun i => N + cB i) hcA (fun i j hij => by simpa using hcB hij)
    intro i j
    have := hrle i
    have := hArc i
    have := hcB0 j
    omega
  · intro p
    refine Fin.addCases (fun i => ?_) (fun i => ?_) p
    · simpa using hArc i
    · simpa using hBrc i

theorem append_apply_val {a b : ℕ} (f : Fin a → ℤ) (g : Fin b → ℤ) (q : Fin (a + b)) :
    Fin.append f g q = if h : q.val < a then f ⟨q.val, h⟩ else g ⟨q.val - a, by omega⟩ := by
  induction q using Fin.addCases with
  | left i => simp [Fin.append_left]
  | right i => simp [Fin.append_right]

theorem succAbove_val {n : ℕ} (i : Fin (n + 1)) (p : Fin n) :
    (i.succAbove p).val = if p.val < i.val then p.val else p.val + 1 := by
  by_cases h : Fin.castSucc p < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have := Fin.lt_def.mp h
    simp at this ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
    have := not_lt.mp h
    have h2 := Fin.le_def.mp this
    simp at h2 ⊢
    omega

/-- The positions of a join: for indices at the same height, or the seam pair, each column of the
join is below the paired row. -/
theorem join_pair_lt {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hrA : StrictMono rA) (hc0 : cB 0 = 0) (ir jc : Fin (m + 1 + (k + 1)))
    (h : (ir.val = jc.val ∧ ir.val ≠ m) ∨ (ir.val = m + 1 ∧ jc.val = m)) :
    (Fin.append cA fun j => N + cB j) jc < (Fin.append rA fun i => N + rB i) ir := by
  have hcA : ∀ i, cA i < N := fun i => by
    have h1 := hArc i
    have h2 := hrA.monotone (Fin.le_last i)
    rw [hrN] at h2
    omega
  rw [append_apply_val cA, append_apply_val rA]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases h3 : ir.val < m + 1
    · have h4 : jc.val < m + 1 := by omega
      rw [dif_pos h3, dif_pos h4]
      have := hArc ⟨ir.val, h3⟩
      have e : (⟨jc.val, h4⟩ : Fin (m + 1)) = ⟨ir.val, h3⟩ := Fin.ext h1.symm
      rw [e]
      exact this
    · have h4 : ¬ jc.val < m + 1 := by omega
      rw [dif_neg h3, dif_neg h4]
      have := hBrc ⟨ir.val - (m + 1), by omega⟩
      have e : (⟨jc.val - (m + 1), by omega⟩ : Fin (k + 1)) = ⟨ir.val - (m + 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [e]
      omega
  · have h3 : ¬ ir.val < m + 1 := by omega
    have h4 : jc.val < m + 1 := by omega
    rw [dif_neg h3, dif_pos h4]
    have e : (⟨ir.val - (m + 1), by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp; omega)
    rw [e]
    have h5 := hcA ⟨jc.val, h4⟩
    have h6 := hBrc 0
    rw [hc0] at h6
    omega

/-- The splice board of two normalized beta diagrams (the join with its seam row and seam column
removed) has each column below its row. -/
theorem splice_pointwise {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hrA : StrictMono rA) (hc0 : cB 0 = 0) (p : Fin (m + 1 + k)) :
    ((Fin.append cA fun j => N + cB j) ∘ (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove) p <
      ((Fin.append rA fun i => N + rB i) ∘
        (Fin.castAdd (k + 1) (Fin.last m)).succAbove) p := by
  apply join_pair_lt N rA cA rB cB hArc hBrc hrN hrA hc0
  rw [succAbove_val, succAbove_val]
  simp only [Fin.val_castAdd, Fin.val_last, Fin.val_natAdd, Fin.val_zero, add_zero]
  have hp := p.isLt
  by_cases h1 : p.val < m
  · left
    have h2 : p.val < m + 1 := by omega
    simp [h1, h2]
    omega
  · by_cases h3 : p.val = m
    · right
      have h2 : p.val < m + 1 := by omega
      simp [h1, h2]
      omega
    · left
      have h2 : ¬ p.val < m + 1 := by omega
      simp [h1, h2]
      omega

/-- The splice of two normalized beta diagrams has nonzero determinant. -/
theorem splice_ne_zero {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) :
    (PeriodBand.rawMatrix hh
      ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ((Fin.append cA fun j => N + cB j) ∘
        (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove)).det ≠ 0 := by
  have hrB0 : 0 < rB 0 := by
    have := hBrc 0
    omega
  have hrle : ∀ i, rA i ≤ N := fun i => by
    have := hrA.monotone (Fin.le_last i)
    rwa [hrN] at this
  have hrB0' : ∀ j, rB 0 ≤ rB j := fun j => hrB.monotone (Fin.zero_le j)
  have hcB0 : ∀ j, 0 ≤ cB j := fun j => by
    have := hcB.monotone (Fin.zero_le j)
    rwa [hc0] at this
  have hRow : StrictMono (Fin.append rA fun i => N + rB i) := by
    apply strictMono_append rA (fun i => N + rB i) hrA (fun i j hij => by simpa using hrB hij)
    intro i j
    have := hrle i
    have := hrB0' j
    omega
  have hCol : StrictMono (Fin.append cA fun j => N + cB j) := by
    apply strictMono_append cA (fun i => N + cB i) hcA (fun i j hij => by simpa using hcB hij)
    intro i j
    have := hrle i
    have := hArc i
    have := hcB0 j
    omega
  exact det_hh_ne_zero_of_increasing _ _ (hRow.comp (Fin.strictMono_succAbove _))
    (hCol.comp (Fin.strictMono_succAbove _))
    (splice_pointwise N rA cA rB cB hArc hBrc hrN hrA hc0)

/-- Increasing boards are connected when each column lies at most at the row just below its
partner. -/
def IncConnected {n : ℕ} (r c : Fin n → ℤ) : Prop :=
  0 < n ∧ ∀ p : Fin n, ∀ hp : 0 < p.val, c p ≤ r ⟨p.val - 1, by omega⟩

/-- A connected board with strictly increasing lists and `c p < r p` has an irreducible
determinant. -/
theorem det_hh_irreducible {n : ℕ} (r c : Fin n → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (hrc : ∀ p, c p < r p) (hconn : IncConnected r c) :
    Irreducible (PeriodBand.rawMatrix hh r c).det := by
  let D : SkewCofactorIndependence.BetaDiagram n :=
    { row := fun i => r (Fin.rev i)
      col := fun i => c (Fin.rev i)
      row_strictAnti := fun i j hij => hr (Fin.rev_lt_rev.mpr hij)
      col_strictAnti := fun i j hij => hc (Fin.rev_lt_rev.mpr hij)
      row_nonempty := fun i => hrc _ }
  have hD : D.Connected := by
    refine ⟨hconn.1, fun i hi => ?_⟩
    have := hconn.2 (Fin.rev i) (by simp [Fin.val_rev]; omega)
    have e : (⟨(Fin.rev i).val - 1, by omega⟩ : Fin n) = Fin.rev ⟨i.val + 1, hi⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [e] at this
    exact this
  have h1 := D.schur_irreducible hD
  have : D.schur = (PeriodBand.rawMatrix hh r c).det := by
    unfold SkewCofactorIndependence.BetaDiagram.schur SkewCofactorIndependence.BetaDiagram.matrix
    have e : (Matrix.of fun i j : Fin n => SkewCofactorIndependence.complete (D.row i - D.col j)) =
        (PeriodBand.rawMatrix hh r c).submatrix Fin.rev Fin.rev := by
      ext i j
      simp [PeriodBand.rawMatrix, D, complete_eq_hh]
    rw [e]
    exact Matrix.det_submatrix_equiv_self Fin.revPerm _
  rwa [this] at h1

theorem join_conn_pair {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hA : IncConnected rA cA) (hB : IncConnected rB cB) (ir jc : Fin (m + 1 + (k + 1)))
    (h : jc.val = ir.val + 1 ∧ (ir.val + 1 ≤ m ∨ m + 1 ≤ ir.val)) :
    (Fin.append cA fun j => N + cB j) jc ≤ (Fin.append rA fun i => N + rB i) ir := by
  rw [append_apply_val cA, append_apply_val rA]
  obtain ⟨h1, h2 | h2⟩ := h
  · have h3 : ir.val < m + 1 := by omega
    have h4 : jc.val < m + 1 := by omega
    rw [dif_pos h3, dif_pos h4]
    have := hA.2 ⟨jc.val, h4⟩ (show 0 < jc.val by omega)
    have e : (⟨jc.val - 1, by omega⟩ : Fin (m + 1)) = ⟨ir.val, h3⟩ := Fin.ext (by simp; omega)
    simp only [] at this
    rw [e] at this
    exact this
  · have h3 : ¬ ir.val < m + 1 := by omega
    have h4 : ¬ jc.val < m + 1 := by omega
    rw [dif_neg h3, dif_neg h4]
    have := hB.2 ⟨jc.val - (m + 1), by omega⟩ (show 0 < jc.val - (m + 1) by omega)
    have e : (⟨jc.val - (m + 1) - 1, by omega⟩ : Fin (k + 1)) = ⟨ir.val - (m + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    simp only [] at this
    rw [e] at this
    omega

/-- The splice of two connected normalized beta diagrams is connected. -/
theorem splice_incConnected {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hA : IncConnected rA cA) (hB : IncConnected rB cB) :
    IncConnected ((Fin.append rA fun i => N + rB i) ∘
        (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ((Fin.append cA fun j => N + cB j) ∘
        (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove) := by
  refine ⟨Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_right _ _), fun p hp => ?_⟩
  simp only [Function.comp]
  apply join_conn_pair N rA cA rB cB hA hB
  rw [succAbove_val, succAbove_val]
  simp only [Fin.val_castAdd, Fin.val_last, Fin.val_natAdd, Fin.val_zero, add_zero]
  have hp' := p.isLt
  by_cases h1 : p.val - 1 < m
  · by_cases h2 : p.val < m + 1
    · simp [h1, h2]
      omega
    · omega
  · have h2 : ¬ p.val < m + 1 ∨ p.val = m + 1 := by omega
    have h3 : ¬ p.val < m + 1 := by omega
    simp [h1, h3]
    omega

/-- The splice of two connected normalized beta diagrams has an irreducible determinant. -/
theorem splice_irreducible {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) (hA : IncConnected rA cA) (hB : IncConnected rB cB) :
    Irreducible (PeriodBand.rawMatrix hh
      ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ((Fin.append cA fun j => N + cB j) ∘
        (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove)).det := by
  have hrB0 : 0 < rB 0 := by
    have := hBrc 0
    omega
  have hrle : ∀ i, rA i ≤ N := fun i => by
    have := hrA.monotone (Fin.le_last i)
    rwa [hrN] at this
  have hrB0' : ∀ j, rB 0 ≤ rB j := fun j => hrB.monotone (Fin.zero_le j)
  have hcB0 : ∀ j, 0 ≤ cB j := fun j => by
    have := hcB.monotone (Fin.zero_le j)
    rwa [hc0] at this
  have hRow : StrictMono (Fin.append rA fun i => N + rB i) := by
    apply strictMono_append rA (fun i => N + rB i) hrA (fun i j hij => by simpa using hrB hij)
    intro i j
    have := hrle i
    have := hrB0' j
    omega
  have hCol : StrictMono (Fin.append cA fun j => N + cB j) := by
    apply strictMono_append cA (fun i => N + cB i) hcA (fun i j hij => by simpa using hcB hij)
    intro i j
    have := hrle i
    have := hArc i
    have := hcB0 j
    omega
  exact det_hh_irreducible _ _ (hRow.comp (Fin.strictMono_succAbove _))
    (hCol.comp (Fin.strictMono_succAbove _))
    (splice_pointwise N rA cA rB cB hArc hBrc hrN hrA hc0)
    (splice_incConnected N rA cA rB cB hA hB)

/-- A prime of degree `0` in a raw `ζ` does not divide the spliced whole when that whole has
positive degree in `ζ`. -/
theorem splice_not_dvd {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) (hA : IncConnected rA cA) (hB : IncConnected rB cB)
    {g : MvPolynomial ℕ+ ℚ} (hg : Prime g) (ζ : ℕ+) (hgζ : g.degreeOf ζ = 0)
    (hs : 1 ≤ (PeriodBand.rawMatrix hh
      ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ((Fin.append cA fun j => N + cB j) ∘
        (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove)).det.degreeOf ζ) :
    ¬ g ∣ (PeriodBand.rawMatrix hh
      ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ((Fin.append cA fun j => N + cB j) ∘
        (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove)).det :=
  not_dvd_of_degreeOf hg (splice_irreducible N rA cA rB cB hrA hcA hrB hcB hArc hBrc hrN hc0 hA hB)
    ζ hgζ hs

/-- Weak feasibility suffices: a board with strictly increasing lists and `c p ≤ r p` has nonzero
determinant (the increasing diagonal term cannot be cancelled). -/
theorem det_hh_ne_zero_of_weak {n : ℕ} (r c : Fin n → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hrc : ∀ p, c p ≤ r p) :
    (PeriodBand.rawMatrix hh r c).det ≠ 0 := by
  let A : Fin n → ℤ := fun i => -r (Fin.rev i)
  let d : Fin n → ℤ := fun i => -c (Fin.rev i)
  have hA : StrictMono A := fun i j hij => by
    have := hr (Fin.rev_lt_rev.mpr hij)
    simp only [A]; omega
  have hd : StrictMono d := fun i j hij => by
    have := hc (Fin.rev_lt_rev.mpr hij)
    simp only [d]; omega
  have hf : ∀ i, A i ≤ d i := fun i => by
    have := hrc (Fin.rev i)
    simp only [A, d]; omega
  have hz := SkewCofactorIndependence.Base.monge_minor_ne_zero
    (SkewCofactorIndependence.Base.squareWeight) hA hd hf
  have hlift := SkewCofactorIndependence.integerLift_injective
  intro h0
  apply hz
  apply hlift
  rw [SkewCofactorIndependence.integerLift_det]
  have e : (SkewCofactorIndependence.Base.staircaseMatrix A d).map
      SkewCofactorIndependence.integerLift =
      (PeriodBand.rawMatrix hh r c).submatrix Fin.rev Fin.rev := by
    ext i j
    simp only [Matrix.map_apply, SkewCofactorIndependence.Base.staircaseMatrix, Matrix.of_apply,
      Matrix.submatrix_apply, PeriodBand.rawMatrix]
    rw [← complete_eq_hh]
    unfold SkewCofactorIndependence.complete
    congr 2
    simp only [A, d]
    ring
  rw [e]
  have h' : ((PeriodBand.rawMatrix hh r c).submatrix Fin.rev Fin.rev).det =
      (PeriodBand.rawMatrix hh r c).det := Matrix.det_submatrix_equiv_self Fin.revPerm _
  rw [h', h0]
  simp

/-- The corner of a connected increasing board has nonzero determinant (`κ ≠ 0`). -/
theorem corner_ne_zero_of_incConnected {N : ℕ} (r c : Fin (N + 1) → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hconn : IncConnected r c) :
    ((PeriodBand.rawMatrix hh r c).submatrix Fin.castSucc Fin.succ).det ≠ 0 := by
  have : (Matrix.of fun i j : Fin N => hh (r (Fin.castSucc i) - c (Fin.succ j))) =
      (PeriodBand.rawMatrix hh r c).submatrix Fin.castSucc Fin.succ := by
    ext i j; simp [PeriodBand.rawMatrix]
  rw [← this]
  have h := det_hh_ne_zero_of_weak (n := N) (fun i => r (Fin.castSucc i))
    (fun j => c (Fin.succ j)) (fun i j hij => hr (Fin.castSucc_lt_castSucc_iff.mpr hij))
    (fun i j hij => hc (Fin.succ_lt_succ_iff.mpr hij)) (fun p => by
      have := hconn.2 (Fin.succ p) (by simp)
      have e : (⟨(Fin.succ p).val - 1, by omega⟩ : Fin (N + 1)) = Fin.castSucc p :=
        Fin.ext (by simp)
      rw [e] at this
      exact this)
  exact h

theorem join_strictMono {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) :
    StrictMono (Fin.append rA fun i => N + rB i) ∧ StrictMono (Fin.append cA fun j => N + cB j) := by
  have hrB0 : 0 < rB 0 := by
    have := hBrc 0
    omega
  have hrle : ∀ i, rA i ≤ N := fun i => by
    have := hrA.monotone (Fin.le_last i)
    rwa [hrN] at this
  have hrB0' : ∀ j, rB 0 ≤ rB j := fun j => hrB.monotone (Fin.zero_le j)
  have hcB0 : ∀ j, 0 ≤ cB j := fun j => by
    have := hcB.monotone (Fin.zero_le j)
    rwa [hc0] at this
  refine ⟨?_, ?_⟩
  · apply strictMono_append rA (fun i => N + rB i) hrA (fun i j hij => by simpa using hrB hij)
    intro i j
    have := hrle i
    have := hrB0' j
    omega
  · apply strictMono_append cA (fun i => N + cB i) hcA (fun i j hij => by simpa using hcB hij)
    intro i j
    have := hrle i
    have := hArc i
    have := hcB0 j
    omega

/-- The corner of a board over `Fin M`, `M = N + 1`: rows `0, …, N - 1` against columns `1, …, N`. -/
noncomputable def cornerDet {M N : ℕ} (hN : M = N + 1) (r c : Fin M → ℤ) : Lambda :=
  (Matrix.of fun i j : Fin N => hh (r ⟨i.val, by omega⟩ - c ⟨j.val + 1, by omega⟩)).det

/-- The corner of a connected increasing board over `Fin M` is nonzero, for any `M = N + 1`. -/
theorem cornerDet_ne_zero {M N : ℕ} (hN : M = N + 1) (r c : Fin M → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hconn : IncConnected r c) : cornerDet hN r c ≠ 0 := by
  subst hN
  have := corner_ne_zero_of_incConnected r c hr hc hconn
  unfold cornerDet
  have e : (Matrix.of fun i j : Fin N => hh (r ⟨i.val, by omega⟩ - c ⟨j.val + 1, by omega⟩)) =
      (PeriodBand.rawMatrix hh r c).submatrix Fin.castSucc Fin.succ := by
    refine Matrix.ext fun i j => ?_
    simp only [PeriodBand.rawMatrix, Matrix.of_apply, Matrix.submatrix_apply]
    rfl
  rw [e]
  exact this

theorem join_strictMono_comp {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ) (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) :
    StrictMono ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove) ∧
    StrictMono ((Fin.append cA fun j => N + cB j) ∘
      (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove) := by
  obtain ⟨hRow, hCol⟩ := join_strictMono N rA cA rB cB hrA hcA hrB hcB hArc hBrc hrN hc0
  exact ⟨hRow.comp (Fin.strictMono_succAbove _), hCol.comp (Fin.strictMono_succAbove _)⟩

/-- The corner of the splice of two connected normalized beta diagrams is nonzero
(`κ_{A⋆B} ≠ 0`). -/
theorem splice_corner_ne_zero {m k : ℕ} (N : ℤ) (rA cA : Fin (m + 1) → ℤ)
    (rB cB : Fin (k + 1) → ℤ)
    (hrA : StrictMono rA) (hcA : StrictMono cA) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hArc : ∀ p, cA p < rA p) (hBrc : ∀ q, cB q < rB q) (hrN : rA (Fin.last m) = N)
    (hc0 : cB 0 = 0) (hA : IncConnected rA cA) (hB : IncConnected rB cB) :
    cornerDet (M := m + 1 + k) (N := m + k) (by omega)
      ((Fin.append rA fun i => N + rB i) ∘ (Fin.castAdd (k + 1) (Fin.last m)).succAbove)
      ((Fin.append cA fun j => N + cB j) ∘
        (Fin.natAdd (m + 1) (0 : Fin (k + 1))).succAbove) ≠ 0 := by
  obtain ⟨h1, h2⟩ := join_strictMono_comp N rA cA rB cB hrA hcA hrB hcB hArc hBrc hrN hc0
  exact cornerDet_ne_zero _ _ _ h1 h2 (splice_incConnected N rA cA rB cB hA hB)

end Faithful

end SkewRestorationBash
