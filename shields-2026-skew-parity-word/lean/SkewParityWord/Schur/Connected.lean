/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Schur.Dictionary

/-!
# Connected diagrams and the unpadded frame

Formalizes `shields-2026-skew-parity-word.tex`, «Introduction» (`sec:intro`), the sentences on a
«nonempty connected diagram» and its «unpadded frame».  A diagram is a set of cells, and
`CellsConnected` says that it is nonempty and that any two of its cells are joined by a chain of
edge-adjacent cells of the set (`CellAdj`: same row and consecutive columns, or same column and
consecutive rows).

For a skew shape `λ / μ` of `r` rows all occupied, `cellsConnected_skewCells_iff` shows that the
cell set is connected exactly when every two adjacent rows meet, `μ_u < λ_{u+1}`, because the
row segments `[μ_u, λ_u)` have both ends weakly decreasing in `u`.  For a flag pair of occupied
rows this is the condition `y_j ≤ x_i` for `j = i + 1` (`FlagPair.cellsConnected_iff`), which gives
the bridge to the flag form of the unpadded frame: `FlagPair.unpaddedConnected_iff` says that
`UnpaddedConnected` is the normalization `y_1 = 0`, `x_r = N` together with `0 < r`, every row
occupied and the cell set of `F.outer / F.inner` connected.  Finally
`exists_unpaddedConnected_of_connected` is the converse of the dictionary for a connected diagram
occupying rows `0, …, r - 1`: its skew Schur function is `s_{X,Y}` for a flag pair in its unpadded
frame.

Sorry-free.
-/

namespace SkewParityWord

open Finset Shields

/-! ## Connectivity of a cell set -/

/-- Two cells are **edge-adjacent** when they share a row and have consecutive columns, or share a
column and have consecutive rows. -/
def CellAdj (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨ (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

theorem CellAdj.symm {a b : ℕ × ℕ} (h : CellAdj a b) : CellAdj b a := by
  unfold CellAdj at *
  omega

/-- A set of cells is **connected** when it is nonempty and any two of its cells are joined by a
chain of edge-adjacent cells of the set. -/
def CellsConnected (S : Finset (ℕ × ℕ)) : Prop :=
  S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S,
    Relation.ReflTransGen (fun c d ↦ c ∈ S ∧ d ∈ S ∧ CellAdj c d) a b

/-! ## Connectivity of a skew diagram, row by row -/

section Skew

variable {lam mu : YoungDiagram} {r : ℕ}

theorem mem_skewCells_iff_row {i j : ℕ} :
    (i, j) ∈ skewCells lam mu ↔ mu.rowLen i ≤ j ∧ j < lam.rowLen i := by
  rw [mem_skewCells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  omega

/-- The cells of one row segment are joined by a path along the row. -/
theorem reach_row {S : Finset (ℕ × ℕ)} {i lo hi : ℕ} (hS : ∀ m, lo ≤ m → m < hi → (i, m) ∈ S) :
    ∀ k, lo ≤ k → k < hi →
      Relation.ReflTransGen (fun c d ↦ c ∈ S ∧ d ∈ S ∧ CellAdj c d) (i, lo) (i, k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; exact Relation.ReflTransGen.refl
  | succ k hk ih =>
    intro hk1
    refine (ih (by omega)).tail ⟨hS k hk (by omega), hS (k + 1) (by omega) hk1, ?_⟩
    unfold CellAdj
    omega

/-- Chains of adjacent cells of a set can be reversed. -/
theorem reach_symm {S : Finset (ℕ × ℕ)} {a b : ℕ × ℕ}
    (h : Relation.ReflTransGen (fun c d ↦ c ∈ S ∧ d ∈ S ∧ CellAdj c d) a b) :
    Relation.ReflTransGen (fun c d ↦ c ∈ S ∧ d ∈ S ∧ CellAdj c d) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

/-- Two occupied adjacent rows of a connected skew diagram meet: no chain of adjacent cells can
pass from rows `≤ u` to rows `> u` unless `μ_u < λ_{u+1}`. -/
theorem lt_rowLen_succ_of_connected (hconn : CellsConnected (skewCells lam mu)) {u : ℕ}
    (hu : mu.rowLen u < lam.rowLen u) (hu1 : mu.rowLen (u + 1) < lam.rowLen (u + 1)) :
    mu.rowLen u < lam.rowLen (u + 1) := by
  by_contra hcon
  have hcon : lam.rowLen (u + 1) ≤ mu.rowLen u := by omega
  have ha : (u, mu.rowLen u) ∈ skewCells lam mu := mem_skewCells_iff_row.mpr ⟨le_rfl, hu⟩
  have hb : (u + 1, mu.rowLen (u + 1)) ∈ skewCells lam mu :=
    mem_skewCells_iff_row.mpr ⟨le_rfl, hu1⟩
  have key := hconn.2 _ ha _ hb
  have inv : ∀ c : ℕ × ℕ, Relation.ReflTransGen
      (fun c d ↦ c ∈ skewCells lam mu ∧ d ∈ skewCells lam mu ∧ CellAdj c d)
      (u, mu.rowLen u) c → c.1 ≤ u := by
    intro c hc
    induction hc with
    | refl => exact le_rfl
    | @tail c d _ hstep ih =>
      obtain ⟨hcS, hdS, hadj⟩ := hstep
      obtain ⟨c1, c2⟩ := c
      obtain ⟨d1, d2⟩ := d
      have h1 := mem_skewCells_iff_row.mp hcS
      have h2 := mem_skewCells_iff_row.mp hdS
      unfold CellAdj at hadj
      simp only at ih hadj ⊢
      by_contra hd
      have hc1 : c1 = u := by omega
      have hd1 : d1 = u + 1 := by omega
      subst hc1 hd1
      omega
  have := inv _ key
  simp at this

/-- The occupied rows of a connected skew diagram form an interval: a chain of adjacent cells
from row `a` to row `c` changes the row by at most one at each step, so it visits every row
between. -/
theorem occupied_between_of_connected (hconn : CellsConnected (skewCells lam mu)) {a b c : ℕ}
    (ha : mu.rowLen a < lam.rowLen a) (hc : mu.rowLen c < lam.rowLen c) (hab : a ≤ b)
    (hbc : b ≤ c) : mu.rowLen b < lam.rowLen b := by
  have hSa : (a, mu.rowLen a) ∈ skewCells lam mu := mem_skewCells_iff_row.mpr ⟨le_rfl, ha⟩
  have hSc : (c, mu.rowLen c) ∈ skewCells lam mu := mem_skewCells_iff_row.mpr ⟨le_rfl, hc⟩
  have inv : ∀ e : ℕ × ℕ, Relation.ReflTransGen
      (fun c d ↦ c ∈ skewCells lam mu ∧ d ∈ skewCells lam mu ∧ CellAdj c d)
      (a, mu.rowLen a) e → ∀ b, min a e.1 ≤ b → b ≤ max a e.1 → mu.rowLen b < lam.rowLen b := by
    intro e he
    induction he with
    | refl =>
      intro b h1 h2
      have : b = a := by simp only at h1 h2; omega
      subst this
      exact ha
    | @tail e f _ hstep ih =>
      obtain ⟨heS, hfS, hadj⟩ := hstep
      obtain ⟨e1, e2⟩ := e
      obtain ⟨f1, f2⟩ := f
      have h2 := mem_skewCells_iff_row.mp hfS
      unfold CellAdj at hadj
      simp only at ih hadj ⊢
      intro b h3 h4
      by_cases hb : min a e1 ≤ b ∧ b ≤ max a e1
      · exact ih b hb.1 hb.2
      · have : b = f1 := by omega
        subst this
        omega
  exact inv _ (hconn.2 _ hSa _ hSc) b (by simp only; omega) (by simp only; omega)

/-- **Connectivity of a skew diagram.**  If the rows `0, …, r - 1` of `λ / μ` are all occupied and
there is no other row, its cell set is connected exactly when every two adjacent rows meet:
`μ_u < λ_{u+1}`. -/
theorem cellsConnected_skewCells_iff (hr : 0 < r) (hrow : ∀ i, r ≤ i → lam.rowLen i = 0)
    (hocc : ∀ u, u < r → mu.rowLen u < lam.rowLen u) :
    CellsConnected (skewCells lam mu) ↔ ∀ u, u + 1 < r → mu.rowLen u < lam.rowLen (u + 1) := by
  constructor
  · intro hconn u hu
    exact lt_rowLen_succ_of_connected hconn (hocc u (by omega)) (hocc (u + 1) hu)
  · intro hadj
    have hS : ∀ i, i < r → ∀ m, mu.rowLen i ≤ m → m < lam.rowLen i →
        (i, m) ∈ skewCells lam mu := fun i _ m h1 h2 ↦ mem_skewCells_iff_row.mpr ⟨h1, h2⟩
    have anchor : ∀ u, u < r → Relation.ReflTransGen
        (fun c d ↦ c ∈ skewCells lam mu ∧ d ∈ skewCells lam mu ∧ CellAdj c d)
        (u, mu.rowLen u) (0, mu.rowLen 0) := by
      intro u
      induction u with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ u ih =>
        intro hu
        have h1 : mu.rowLen u < lam.rowLen (u + 1) := hadj u hu
        have h2 : mu.rowLen (u + 1) ≤ mu.rowLen u := mu.rowLen_anti _ _ (Nat.le_succ u)
        have hrow' := reach_row (S := skewCells lam mu) (i := u + 1) (lo := mu.rowLen (u + 1))
          (hi := lam.rowLen (u + 1))
          (fun m hm hm' ↦ hS (u + 1) hu m hm hm') (mu.rowLen u) h2 h1
        have hstep : (u + 1, mu.rowLen u) ∈ skewCells lam mu ∧
            (u, mu.rowLen u) ∈ skewCells lam mu ∧ CellAdj (u + 1, mu.rowLen u) (u, mu.rowLen u) :=
          ⟨mem_skewCells_iff_row.mpr ⟨h2, h1⟩,
            mem_skewCells_iff_row.mpr ⟨le_rfl, hocc u (by omega)⟩, by unfold CellAdj; omega⟩
        exact (hrow'.tail hstep).trans (ih (by omega))
    have toAnchor : ∀ c ∈ skewCells lam mu, c.1 < r ∧ Relation.ReflTransGen
        (fun c d ↦ c ∈ skewCells lam mu ∧ d ∈ skewCells lam mu ∧ CellAdj c d)
        c (0, mu.rowLen 0) := by
      rintro ⟨i, j⟩ hc
      have h := mem_skewCells_iff_row.mp hc
      have hi : i < r := by
        by_contra hi
        have := hrow i (by omega)
        omega
      refine ⟨hi, ?_⟩
      have hrow' := reach_row (S := skewCells lam mu) (i := i) (lo := mu.rowLen i)
        (hi := lam.rowLen i) (fun m hm hm' ↦ hS i hi m hm hm') j h.1 h.2
      exact (reach_symm hrow').trans (anchor i hi)
    refine ⟨⟨(0, mu.rowLen 0), mem_skewCells_iff_row.mpr ⟨le_rfl, hocc 0 hr⟩⟩, ?_⟩
    intro a ha b hb
    exact ((toAnchor a ha).2).trans (reach_symm (toAnchor b hb).2)

end Skew

/-! ## Connectivity of a flag pair -/

section Flag

variable {N r : ℕ}

/-- Every row of the diagram `F.outer / F.inner` is occupied when every flag pair `y_i < x_i`
is. -/
theorem FlagPair.inner_lt_outer (F : FlagPair N r) (hocc : ∀ i, F.y i < F.x i) (u : ℕ)
    (hu : u < r) : F.inner.rowLen u < F.outer.rowLen u := by
  have h1 := F.rowLen_inner ⟨u, hu⟩
  have h2 := F.rowLen_outer ⟨u, hu⟩
  have := hocc (Fin.rev ⟨u, hu⟩)
  simp only at h1 h2
  omega

/-- **Connectivity in flag form.**  For a flag pair of `r > 0` occupied rows, the cell set of
`F.outer / F.inner` is connected exactly when adjacent rows meet: `y_j ≤ x_i` for `j = i + 1`. -/
theorem FlagPair.cellsConnected_iff (F : FlagPair N r) (hr : 0 < r) (hocc : ∀ i, F.y i < F.x i) :
    CellsConnected (skewCells F.outer F.inner) ↔
      ∀ i j : Fin r, i.val + 1 = j.val → F.y j ≤ F.x i := by
  rw [cellsConnected_skewCells_iff hr (fun _ hi ↦ F.rowLen_outer_of_le hi)
    (F.inner_lt_outer hocc)]
  constructor
  · intro hg i j hij
    have h := hg j.rev (by simp only [Fin.val_rev]; omega)
    have e : (i.rev : ℕ) = j.rev + 1 := by simp only [Fin.val_rev]; omega
    rw [← e, F.rowLen_inner, F.rowLen_outer] at h
    simp only [Fin.rev_rev, Fin.val_rev] at h
    omega
  · intro hf u hu
    have h := hf (Fin.rev ⟨u + 1, hu⟩) (Fin.rev ⟨u, by omega⟩)
      (by simp only [Fin.val_rev]; omega)
    have h1 := F.rowLen_inner ⟨u, by omega⟩
    have h2 := F.rowLen_outer ⟨u + 1, hu⟩
    simp only at h h1 h2
    omega

/-- **The bridge to the unpadded frame.**  The flag-form `UnpaddedConnected` is the normalization
`y_1 = 0`, `x_r = N` of the frame, together with `0 < r`, every row occupied, and a connected cell
set for `F.outer / F.inner`. -/
theorem FlagPair.unpaddedConnected_iff (F : FlagPair N r) :
    F.UnpaddedConnected ↔
      0 < r ∧ (∀ i : Fin r, i.val = 0 → F.y i = 0) ∧ (∀ i : Fin r, i.val + 1 = r → F.x i = N) ∧
        (∀ i : Fin r, F.y i < F.x i) ∧ CellsConnected (skewCells F.outer F.inner) := by
  constructor
  · rintro ⟨hr, hy, hx, hocc, hadj⟩
    exact ⟨hr, hy, hx, hocc, (F.cellsConnected_iff hr hocc).mpr hadj⟩
  · rintro ⟨hr, hy, hx, hocc, hconn⟩
    exact ⟨hr, hy, hx, hocc, (F.cellsConnected_iff hr hocc).mp hconn⟩

end Flag

/-! ## The converse of the dictionary for a connected diagram -/

section Converse

variable {R : Type*} [CommRing R] [Algebra ℚ R] {lam mu : YoungDiagram}

/-- **Converse of the dictionary, in the unpadded frame.**  A nonempty connected skew diagram
`λ / μ` whose occupied rows are exactly rows `0, …, r - 1` is the skew determinant `s_{X,Y}` of a
flag pair in its unpadded frame: the occupied rows are all of `X` and `Y`, `y_1 = 0` and
`x_r = N`.  The translation is by `μ_{r-1}`, the smallest row start, which is what makes `y_1 = 0`.

Rows of `λ / μ` that are empty above the occupied band are not removed here: the hypothesis `hocc`
asks every row `u < r` to be occupied. -/
theorem exists_unpaddedConnected_of_connected (hmu : mu ≤ lam) {r : ℕ} (hr : 0 < r)
    (hrow : ∀ i, r ≤ i → lam.rowLen i = 0) (hocc : ∀ u, u < r → mu.rowLen u < lam.rowLen u)
    (hconn : CellsConnected (skewCells lam mu)) :
    ∃ (N : ℕ) (F : FlagPair N r), F.UnpaddedConnected ∧
      ∀ (n : ℕ) (β : ℕ → R), alphabetEval n β F.s = skewSchur lam mu n β := by
  have hadj := (cellsConnected_skewCells_iff hr hrow hocc).mp hconn
  have hs : ∀ u, u < r → mu.rowLen (r - 1) ≤ mu.rowLen u :=
    fun u hu ↦ mu.rowLen_anti _ _ (by omega)
  refine ⟨_, FlagPair.ofSkew lam mu hmu r (mu.rowLen (r - 1)) 0, ⟨hr, ?_, ?_, ?_, ?_⟩,
    fun n β ↦ FlagPair.alphabetEval_s_ofSkew hmu hrow _ 0 hs n β⟩
  · intro i hi
    have e : (i.rev : ℕ) = r - 1 := by simp only [Fin.val_rev]; omega
    rw [FlagPair.y_ofSkew, e]
    omega
  · intro i hi
    have e : (i.rev : ℕ) = 0 := by simp only [Fin.val_rev]; omega
    rw [FlagPair.x_ofSkew, e]
    omega
  · intro i
    rw [FlagPair.y_ofSkew, FlagPair.x_ofSkew]
    have h1 := hocc i.rev (by simp only [Fin.val_rev]; omega)
    have h2 := hs i.rev (by simp only [Fin.val_rev]; omega)
    omega
  · intro i j hij
    rw [FlagPair.y_ofSkew, FlagPair.x_ofSkew]
    have e : (i.rev : ℕ) = j.rev + 1 := by simp only [Fin.val_rev]; omega
    have h1 := hadj j.rev (by simp only [Fin.val_rev]; omega)
    have h2 := hs j.rev (by simp only [Fin.val_rev]; omega)
    rw [e]
    omega

end Converse

/-! ## Non-vacuity -/

/-- Smallest instance: the one-cell diagram `(1) / ∅` is connected, and its flag pair in the
unpadded frame is `x_1 = 1`, `y_1 = 0`, `N = 1`. -/
example :
    let lam := rowsDiagram (fun _ : Fin 1 ↦ 1) (fun _ _ _ ↦ le_rfl)
    CellsConnected (skewCells lam ⊥) ∧ ∃ (N : ℕ) (F : FlagPair N 1), F.UnpaddedConnected ∧
      ∀ (n : ℕ) (β : ℕ → ℚ), alphabetEval n β F.s = skewSchur lam ⊥ n β := by
  intro lam
  have hrow : ∀ i, 1 ≤ i → lam.rowLen i = 0 := fun i hi ↦ rowLen_rowsDiagram_of_le hi
  have hl : lam.rowLen 0 = 1 := rowLen_rowsDiagram (0 : Fin 1)
  have h0 : (⊥ : YoungDiagram).rowLen 0 = 0 := by simp [YoungDiagram.rowLen]
  have hocc : ∀ u, u < 1 → (⊥ : YoungDiagram).rowLen u < lam.rowLen u := fun u hu ↦ by
    obtain rfl : u = 0 := by omega
    rw [h0, hl]
    exact one_pos
  have hconn : CellsConnected (skewCells lam ⊥) :=
    (cellsConnected_skewCells_iff Nat.one_pos hrow hocc).mpr fun u hu ↦ by omega
  exact ⟨hconn, exists_unpaddedConnected_of_connected (R := ℚ) bot_le Nat.one_pos hrow hocc hconn⟩

end SkewParityWord
