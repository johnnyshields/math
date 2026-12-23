/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Minor.Target

/-!
# The target coordinate of a column pair

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`): for columns `(P; Q)` of the two streams (odd slots, even slots),
expansion on the occupied odd identity rows gives the coordinate of the target `D` as
`ε_D det K_{X_D,Y_D}` for the columns `(1; K)`, and `(P; Q) = (1; Q P⁻¹) P` when `P` is
invertible.

The sibling formalization of the parity-word criterion proves this for Toeplitz columns
(`SkewParityWord.eq_minor_cmp`).  Here `P` and `Q` are arbitrary content matrices, so the
streams need not commute with the full shift.

* `unitRowMat`: the matrix with rows indexed by the sorted target, the identity row at each odd
  target slot and the row of `K` at each even one.
* `det_unitRowMat`: its determinant is `ε_D det K_{X_D,Y_D}`.
* `cmp_stT_eq`: the target coordinate of a slot matrix with odd block `P` and even block `Q`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewParityWord Finset

variable {N r : ℕ}

section Rows

variable {R : Type*} [CommRing R]

/-- The matrix with rows the sorted target slots `b`: at an odd slot `2x + 1` the unit row `e_x`,
at an even slot `2x` the row `K_x` of the extended content matrix `Kf`. -/
def unitRowMat (b : Fin (N + 1) → ℕ) (Kf : ℕ → ℕ → R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun a l ↦
    if b a % 2 = 1 then (if (l : ℕ) = b a / 2 then 1 else 0) else Kf (b a / 2) l

/-- Laplace expansion of `unitRowMat` on its unit rows, with the surviving columns named. -/
theorem det_unitRowMat_aux {m k : ℕ} (hn : N + 1 = m + k) (b : Fin (N + 1) → ℕ)
    (hb : StrictMono b) (hbN : ∀ a, b a < 2 * N + 2)
    (hk : (univ.filter fun a : Fin (N + 1) ↦ b a % 2 = 1).card = k) (Kf : ℕ → ℕ → R) :
    ∃ f g : Fin m → Fin (N + 1), StrictMono f ∧ StrictMono g ∧ (∀ a, b (f a) % 2 = 0) ∧
      (∀ a a', b a' % 2 = 1 → (g a : ℕ) ≠ b a' / 2) ∧
      (unitRowMat b Kf).det =
        (-1) ^ (∑ a ∈ univ.filter (fun a : Fin (N + 1) ↦ b a % 2 = 1), (a.1 + b a / 2)) *
          (Matrix.of fun i j : Fin m ↦ Kf (b (f i) / 2) (g j)).det := by
  set P : Finset (Fin (N + 1)) := univ.filter fun a : Fin (N + 1) ↦ b a % 2 = 1 with hP
  set ι : Fin k ↪o Fin (N + 1) := P.orderEmbOfFin hk with hι
  have hιP : ∀ a, b (ι a) % 2 = 1 := fun a ↦ by
    exact (Finset.mem_filter.1 (P.orderEmbOfFin_mem hk a)).2
  let κ : Fin k → Fin (N + 1) := fun a ↦ ⟨b (ι a) / 2, by have := hbN (ι a); omega⟩
  have hκ : StrictMono κ := by
    intro a a' haa
    have h1 := hb (ι.strictMono haa)
    have := hιP a
    have := hιP a'
    simp only [κ, Fin.mk_lt_mk]
    omega
  have hrow : ∀ a c, (unitRowMat b Kf) (ι a) c = if c = κ a then 1 else 0 := by
    intro a c
    have h1 := hιP a
    simp only [unitRowMat, Matrix.of_apply, h1, ↓reduceIte]
    by_cases h : (c : ℕ) = b (ι a) / 2
    · have hc : c = κ a := Fin.ext h
      simp [hc, κ]
    · have hc : c ≠ κ a := fun e ↦ h (congrArg Fin.val e)
      simp [hc, h]
  obtain ⟨f, g, hf, hg, hfa, hga, hdet⟩ :=
    Shields.det_of_unitRows_of_card_avoid hn (unitRowMat b Kf) ι κ ι.strictMono hκ hrow
  have hfe : ∀ a, b (f a) % 2 = 0 := by
    intro a
    by_contra hodd
    have hmem : f a ∈ P := by simp [hP]; omega
    have : f a ∈ Set.range ι := by rw [hι, Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨c, hc⟩ := this
    exact hfa a c hc.symm
  refine ⟨f, g, hf, hg, hfe, ?_, ?_⟩
  · intro a a' ha'
    have hmem : a' ∈ P := by simp [hP]; omega
    have : a' ∈ Set.range ι := by rw [hι, Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨c, rfl⟩ := this
    intro heq
    exact hga a c (Fin.ext heq)
  · have hs : ∑ a : Fin k, ((ι a : ℕ) + (κ a : ℕ)) = ∑ a ∈ P, (a.1 + b a / 2) :=
      sum_orderEmbOfFin_fin hk (fun x : Fin (N + 1) ↦ (x.1 + b x / 2))
    rw [hdet, hs]
    congr 2
    ext i j
    have h0 : ¬ b (f i) % 2 = 1 := by have := hfe i; omega
    simp only [Matrix.submatrix_apply, unitRowMat, Matrix.of_apply, h0, ↓reduceIte]

/-- The determinant of `unitRowMat` at the target of a flag pair: `ε_D det K_{X_D,Y_D}`. -/
theorem det_unitRowMat (F : FlagPair N r) (Kf : ℕ → ℕ → R) :
    (unitRowMat F.b Kf).det =
      (F.eps : R) * (Matrix.of fun i j : Fin r ↦ Kf (F.x i) (F.y j)).det := by
  have hbN : ∀ a, F.b a < 2 * N + 2 := fun a ↦ by have := F.b_le a; omega
  have hrk : r ≤ N + 1 := by
    have := Finset.card_le_card F.hYI
    rwa [F.hY, card_range] at this
  obtain ⟨f, g, hf, hg, hfe, hga, hdet⟩ := det_unitRowMat_aux (m := r) (k := N + 1 - r)
    (by omega) F.b (fun a a' h ↦ F.b_lt_b h) hbN F.card_odd_positions Kf
  rw [hdet, F.sum_odd_positions]
  have hfx : ∀ i, F.b (f i) / 2 = F.x i := by
    have hmono : StrictMono (fun i : Fin r ↦ F.b (f i) / 2) := by
      intro i j hij
      have h1 := F.b_lt_b (hf hij)
      have h2 := hfe i
      have h3 := hfe j
      simp only
      omega
    have hmem : ∀ i, F.b (f i) / 2 ∈ F.X := by
      intro i
      have := F.b_mem (f i)
      rw [FlagPair.mem_target] at this
      have h2 := hfe i
      rcases this with h | h
      · exact h.2
      · omega
    have := Finset.orderEmbOfFin_unique F.hX hmem hmono
    intro i
    exact congrFun this i
  have hgy : ∀ j, (g j : ℕ) = F.y j := by
    have hmono : StrictMono (fun j : Fin r ↦ (g j : ℕ)) := fun i j hij ↦ hg hij
    have hmem : ∀ j, (g j : ℕ) ∈ F.Y := by
      intro j
      by_contra hnot
      have h2 : 2 * (g j : ℕ) + 1 ∈ F.target := by
        rw [FlagPair.mem_target]
        right
        have := (g j).isLt
        refine ⟨by omega, by omega, ?_⟩
        have : (2 * (g j : ℕ) + 1) / 2 = g j := by omega
        rw [this]; exact hnot
      obtain ⟨a, ha⟩ := F.exists_b_eq h2
      exact hga j a (by omega) (by omega)
    have := Finset.orderEmbOfFin_unique F.hY hmem hmono
    intro j
    exact congrFun this j
  have hentry : (Matrix.of fun i j : Fin r ↦ Kf (F.b (f i) / 2) (g j)) =
      Matrix.of fun i j : Fin r ↦ Kf (F.x i) (F.y j) := by
    ext i j
    simp only [Matrix.of_apply, hfx i, hgy j]
  rw [hentry]
  simp only [FlagPair.eps]
  push_cast
  ring

end Rows

/-! ## The coordinate of a slot matrix -/

section Coordinate

variable {R : Type*} [CommRing R]

/-- The odd block of a slot matrix: the entry at `(x, y)` is the entry at slots `(2x + 1, 2y)`. -/
def oddBlock (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun x y ↦ g ⟨2 * x + 1, by have := x.isLt; simp only [nSlots]; omega⟩
    ⟨2 * y, by have := y.isLt; simp only [nSlots]; omega⟩

/-- The even block of a slot matrix: the entry at `(x, y)` is the entry at slots `(2x, 2y)`. -/
def evenBlock (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun x y ↦ g ⟨2 * x, by have := x.isLt; simp only [nSlots]; omega⟩
    ⟨2 * y, by have := y.isLt; simp only [nSlots]; omega⟩

/-- A content matrix extended by zero to all natural indices. -/
def extend (K : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (x y : ℕ) : R :=
  if h : x < N + 1 ∧ y < N + 1 then K ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

/-- The minor of a content matrix on the rows `X_D` and columns `Y_D`. -/
noncomputable def flagMinor (F : FlagPair N r) (K : Matrix (Fin (N + 1)) (Fin (N + 1)) R) : R :=
  (Matrix.of fun i j : Fin r ↦ extend K (F.x i) (F.y j)).det

/-- The target coordinate of a slot matrix whose odd block `P` is invertible: expansion on the
occupied odd identity rows of the columns `(P; Q) = (1; Q P⁻¹) P`. -/
theorem cmp_stT_eq (F : FlagPair N r) (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R)
    (hP : IsUnit (oddBlock g).det) :
    cmp g F.stT (groundSt N) =
      (F.eps : R) * (oddBlock g).det * flagMinor F (evenBlock g * (oddBlock g)⁻¹) := by
  set P := oddBlock g with hPdef
  set Q := evenBlock g with hQdef
  set K := Q * P⁻¹ with hK
  have hKP : K * P = Q := by
    rw [hK, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
  have hmat : g.submatrix (sortedSel F.stT) (sortedSel (groundSt N)) =
      unitRowMat F.b (extend K) * P := by
    ext a y
    have hy : sortedSel (groundSt N) y =
        ⟨2 * y, by have := y.isLt; simp only [nSlots]; omega⟩ :=
      Fin.ext (sortedSel_groundSt y)
    have hbN := F.b_le a
    simp only [Matrix.submatrix_apply, hy, Matrix.mul_apply, unitRowMat,
      Matrix.of_apply]
    by_cases hodd : F.b a % 2 = 1
    · simp only [hodd, ↓reduceIte, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (⟨F.b a / 2, by omega⟩ : Fin (N + 1))]
      · simp only [↓reduceIte]
        have : F.b a = 2 * (F.b a / 2) + 1 := by omega
        simp only [hPdef, oddBlock, Matrix.of_apply]
        congr 2
        exact Fin.ext this
      · intro l _ hl
        have : ¬ (l : ℕ) = F.b a / 2 := fun h ↦ hl (Fin.ext h)
        simp [this]
      · simp
    · simp only [hodd, ↓reduceIte]
      have hx : F.b a / 2 < N + 1 := by omega
      have : ∀ l : Fin (N + 1), extend K (F.b a / 2) l = K ⟨F.b a / 2, hx⟩ l := by
        intro l
        simp [extend, hx, l.isLt]
      simp only [this]
      have h2 : (K * P) ⟨F.b a / 2, hx⟩ y = Q ⟨F.b a / 2, hx⟩ y := by rw [hKP]
      rw [Matrix.mul_apply] at h2
      rw [h2]
      simp only [hQdef, evenBlock, Matrix.of_apply]
      congr 2
      exact Fin.ext (show F.b a = 2 * (F.b a / 2) by omega)
  rw [cmp_apply, hmat, Matrix.det_mul, det_unitRowMat]
  unfold flagMinor
  ring

end Coordinate

end SkewCoframeRigidity.Chronological
