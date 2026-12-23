/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Minor.lean (hop-history model for the chronological departure colors)
import Mathlib
import Shields.LinearAlgebra.Matrix.UnitRowLaplace
import SkewParityWord.Intervals

/-!
# The minor formula `eq:minor`

Formalizes `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the
determinant» (`sec:equivalence`), `eq:minor`: for a pair `(u, v)` of truncated series and
`K = v / u`,
`[B] g v_G = ε(B) u(0)^{N+1} det (K_{x-y})_{x ∈ X, y ∈ Y}`, where `[B] g v_G` is the minor of the
columns `z^j (u, v)` at the rows `B`, and `ε(B) = (-1)^{∑_{t ∉ Y} (p_B(2t+1) + t)}`.

The columns `z^j (u, v)` carry `v_{i-j}` at slot `2i` and `u_{i-j}` at slot `2i+1`; the rows are
the sorted target `B`.  Only the relation `u * K = v` through degree `N` is used: no inverse of
`u(0)` is needed, so the identity is polynomial.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- `p_B(s) = |{b ∈ B : b < s}|`. -/
def FlagPair.pB (F : FlagPair N r) (s : ℕ) : ℕ := (F.target.filter (· < s)).card

/-- The sign `ε(B) = (-1)^{∑_{t ∉ Y} (p_B(2t+1) + t)}` of `eq:minor`. -/
def FlagPair.eps (F : FlagPair N r) : ℤ :=
  (-1) ^ (∑ t ∈ range (N + 1) \ F.Y, (F.pB (2 * t + 1) + t))

/-- Entry of the column `z^i (u, v)` at the slot `s`: `v_{j-i}` at `s = 2j` and `u_{j-i}` at
`s = 2j + 1`, and `0` below `z^i`. -/
def toeplitzEntry {R : Type*} [Zero R] (u v : ℕ → R) (s i : ℕ) : R :=
  if 2 * i ≤ s then (if s % 2 = 0 then v ((s - 2 * i) / 2) else u ((s - 2 * i) / 2)) else 0

/-- The series `K` with negative subscripts zero: `K_{x - y}` for `x - y` an integer. -/
def kz {R : Type*} [Zero R] (K : ℕ → R) (d : ℤ) : R := if d < 0 then 0 else K d.toNat

/-! ### Helper lemmas -/

section Helpers

variable {R : Type*} [CommRing R]

/-- The constant series `1`. -/
def oneSeries (R : Type*) [CommRing R] : ℕ → R := fun m ↦ if m = 0 then 1 else 0

theorem toeplitz_col_change (u v K : ℕ → R)
    (hK : ∀ d ≤ N, ∑ i ∈ range (d + 1), u i * K (d - i) = v d)
    {s : ℕ} (hs : s < 2 * N + 2) (i : Fin (N + 1)) :
    toeplitzEntry u v s i =
      ∑ l : Fin (N + 1), toeplitzEntry (oneSeries R) K s l *
        (if (i : ℕ) ≤ l then u (l - i) else 0) := by
  have hi := i.isLt
  rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
  · -- even slot `2 j`
    have hj : j ≤ N := by omega
    have hL : toeplitzEntry u v (2 * j) i = if (i : ℕ) ≤ j then v (j - i) else 0 := by
      unfold toeplitzEntry
      by_cases h : (i : ℕ) ≤ j
      · simp only [h, ite_true, show 2 * (i : ℕ) ≤ 2 * j by omega]
        simp [show (2 * j - 2 * (i : ℕ)) / 2 = j - i by omega]
      · simp [h, show ¬ (2 * (i : ℕ) ≤ 2 * j) by omega]
    rw [hL, Fin.sum_univ_eq_sum_range
      (fun l ↦ toeplitzEntry (oneSeries R) K (2 * j) l * (if (i : ℕ) ≤ l then u (l - i) else 0))
      (N + 1)]
    have hterm : ∀ l ∈ range (N + 1),
        toeplitzEntry (oneSeries R) K (2 * j) l * (if (i : ℕ) ≤ l then u (l - i) else 0) =
          if (i : ℕ) ≤ l ∧ l ≤ j then u (l - i) * K (j - l) else 0 := by
      intro l _
      unfold toeplitzEntry
      by_cases h1 : (i : ℕ) ≤ l <;> by_cases h2 : l ≤ j
      · simp only [show 2 * l ≤ 2 * j by omega, ↓reduceIte, Nat.mul_mod_right, h1, h2, and_self]
        rw [show (2 * j - 2 * l) / 2 = j - l by omega, mul_comm]
      · simp [h1, h2, show ¬ (2 * l ≤ 2 * j) by omega]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    by_cases h : (i : ℕ) ≤ j
    · simp only [h, ite_true]
      have hfilt : (range (N + 1)).filter (fun l ↦ (i : ℕ) ≤ l ∧ l ≤ j) =
          Finset.Ico (i : ℕ) (j + 1) := by
        ext l; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [hfilt, Finset.sum_Ico_eq_sum_range, ← hK (j - i) (by omega)]
      have : j + 1 - (i : ℕ) = (j - i) + 1 := by omega
      rw [this]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mem_range] at hp
      rw [show (i : ℕ) + p - i = p by omega, show j - (i + p) = j - i - p by omega]
    · simp only [h, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro l hl
      simp only [mem_filter, mem_range] at hl
      omega
  · -- odd slot `2 j + 1`
    have hj : j ≤ N := by omega
    have hL : toeplitzEntry u v (2 * j + 1) i = if (i : ℕ) ≤ j then u (j - i) else 0 := by
      unfold toeplitzEntry
      by_cases h : (i : ℕ) ≤ j
      · simp only [h, ite_true, show 2 * (i : ℕ) ≤ 2 * j + 1 by omega]
        simp [show (2 * j + 1 - 2 * (i : ℕ)) / 2 = j - i by omega]
      · simp [h, show ¬ (2 * (i : ℕ) ≤ 2 * j + 1) by omega]
    rw [hL, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (N + 1))]
    · unfold toeplitzEntry oneSeries
      simp [show 2 * j ≤ 2 * j + 1 by omega]
    · intro l _ hl
      have hl' : (l : ℕ) ≠ j := fun h ↦ hl (Fin.ext h)
      unfold toeplitzEntry oneSeries
      by_cases h : 2 * (l : ℕ) ≤ 2 * j + 1
      · have : (2 * j + 1 - 2 * (l : ℕ)) / 2 ≠ 0 := by omega
        simp [h, this]
      · simp [h]
    · simp

theorem sum_orderEmbOfFin_fin {M : Type*} [AddCommMonoid M] {n k : ℕ} {S : Finset (Fin n)}
    (h : S.card = k) (f : Fin n → M) :
    ∑ i : Fin k, f (S.orderEmbOfFin h i) = ∑ x ∈ S, f x := by
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S h]
  rw [Finset.sum_image (fun a _ b _ hab ↦ (S.orderEmbOfFin h).injective hab)]

theorem det_unitRows_toeplitz {m k : ℕ} (hn : N + 1 = m + k) (b : Fin (N + 1) → ℕ)
    (hb : StrictMono b) (hbN : ∀ a, b a < 2 * N + 2)
    (hk : (univ.filter fun a : Fin (N + 1) ↦ b a % 2 = 1).card = k) (K : ℕ → R) :
    ∃ f g : Fin m → Fin (N + 1), StrictMono f ∧ StrictMono g ∧ (∀ a, b (f a) % 2 = 0) ∧
      (∀ a a', b a' % 2 = 1 → (g a : ℕ) ≠ b a' / 2) ∧
      (Matrix.of fun a l : Fin (N + 1) ↦ toeplitzEntry (oneSeries R) K (b a) l).det =
        (-1) ^ (∑ a ∈ univ.filter (fun a : Fin (N + 1) ↦ b a % 2 = 1), (a.1 + b a / 2)) *
          (Matrix.of fun i j : Fin m ↦ toeplitzEntry (oneSeries R) K (b (f i)) (g j)).det := by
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
  have hrow : ∀ a c, (Matrix.of fun a l : Fin (N + 1) ↦
      toeplitzEntry (oneSeries R) K (b a) l) (ι a) c = if c = κ a then 1 else 0 := by
    intro a c
    have h1 := hιP a
    simp only [Matrix.of_apply, toeplitzEntry, oneSeries]
    by_cases h : (c : ℕ) = b (ι a) / 2
    · have hc : c = κ a := Fin.ext h
      simp [hc, κ, h1, show 2 * (b (ι a) / 2) ≤ b (ι a) by omega,
        show (b (ι a) - 2 * (b (ι a) / 2)) / 2 = 0 by omega]
    · have hc : c ≠ κ a := fun e ↦ h (congrArg Fin.val e)
      rw [ite_eq_right hc]
      by_cases hle : 2 * (c : ℕ) ≤ b (ι a)
      · have : (b (ι a) - 2 * (c : ℕ)) / 2 ≠ 0 := by omega
        simp [hle, h1, this]
      · simp [hle]
  obtain ⟨f, g, hf, hg, hfa, hga, hdet⟩ :=
    Shields.det_of_unitRows_of_card_avoid hn (Matrix.of fun a l : Fin (N + 1) ↦
      toeplitzEntry (oneSeries R) K (b a) l) ι κ ι.strictMono hκ hrow
  refine ⟨f, g, hf, hg, ?_, ?_, ?_⟩
  · intro a
    by_contra hodd
    have hmem : f a ∈ P := by simp [hP]; omega
    have : f a ∈ Set.range ι := by rw [hι, Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨c, hc⟩ := this
    exact hfa a c hc.symm
  · intro a a' ha'
    have hmem : a' ∈ P := by simp [hP]; omega
    have : a' ∈ Set.range ι := by rw [hι, Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨c, rfl⟩ := this
    intro heq
    exact hga a c (Fin.ext heq)
  · have hs : ∑ a : Fin k, ((ι a : ℕ) + (κ a : ℕ)) = ∑ a ∈ P, (a.1 + b a / 2) :=
      sum_orderEmbOfFin_fin hk (fun x : Fin (N + 1) ↦ (x.1 + b x / 2))
    rw [hdet, hs]
    rfl

end Helpers

section Positions

/-- Slot `s` of the sorted target is occupied at position `a`. -/
theorem FlagPair.b_mem (F : FlagPair N r) (a : Fin (N + 1)) : F.b a ∈ F.target :=
  F.target.orderEmbOfFin_mem F.card_target a

theorem FlagPair.exists_b_eq (F : FlagPair N r) {s : ℕ} (hs : s ∈ F.target) :
    ∃ a : Fin (N + 1), F.b a = s := by
  have : s ∈ Set.range (F.target.orderEmbOfFin F.card_target) := by
    rw [Finset.range_orderEmbOfFin]; exact hs
  exact this

theorem FlagPair.b_injective (F : FlagPair N r) : Function.Injective F.b :=
  fun _ _ h ↦ (F.target.orderEmbOfFin F.card_target).injective h

theorem FlagPair.b_odd_iff (F : FlagPair N r) (a : Fin (N + 1)) (hodd : F.b a % 2 = 1) :
    F.b a / 2 ∈ range (N + 1) \ F.Y := by
  have := F.b_mem a
  have hle := F.b_le a
  rw [FlagPair.mem_target] at this
  simp only [mem_sdiff, mem_range]
  rcases this with h | h
  · omega
  · exact ⟨by omega, h.2.2⟩

theorem FlagPair.card_odd_positions (F : FlagPair N r) :
    (univ.filter fun a : Fin (N + 1) ↦ F.b a % 2 = 1).card = N + 1 - r := by
  have h1 := card_filter_eq_card_orderEmbOfFin F.card_target (fun s ↦ s % 2 = 1)
  have h2 : F.target.filter (fun s ↦ s % 2 = 1) =
      ((range (N + 1)) \ F.Y).image (fun j ↦ 2 * j + 1) := by
    ext s
    simp only [mem_filter, FlagPair.mem_target, mem_image, mem_sdiff, mem_range]
    constructor
    · rintro ⟨h | h, h'⟩
      · omega
      · exact ⟨s / 2, ⟨by omega, h.2.2⟩, by omega⟩
    · rintro ⟨j, ⟨hj, hjY⟩, rfl⟩
      refine ⟨Or.inr ⟨by omega, by omega, ?_⟩, by omega⟩
      have : (2 * j + 1) / 2 = j := by omega
      rwa [this]
  rw [h2, card_image_of_injective _ (fun a b h ↦ by omega), card_sdiff_of_subset F.hYI,
    card_range, F.hY] at h1
  exact h1.symm

theorem FlagPair.sum_odd_positions (F : FlagPair N r) :
    ∑ a ∈ univ.filter (fun a : Fin (N + 1) ↦ F.b a % 2 = 1), (a.1 + F.b a / 2) =
      ∑ t ∈ range (N + 1) \ F.Y, (F.pB (2 * t + 1) + t) := by
  refine Finset.sum_bij (fun a _ ↦ F.b a / 2) ?_ ?_ ?_ ?_
  · intro a ha
    exact F.b_odd_iff a (by simpa using ha)
  · intro a ha a' ha' h
    simp only [mem_filter, mem_univ, true_and] at ha ha'
    exact F.b_injective (by omega)
  · intro t ht
    have h2 : 2 * t + 1 ∈ F.target := by
      rw [FlagPair.mem_target]
      simp only [mem_sdiff, mem_range] at ht
      right
      refine ⟨by omega, by omega, ?_⟩
      have : (2 * t + 1) / 2 = t := by omega
      rw [this]; exact ht.2
    obtain ⟨a, ha⟩ := F.exists_b_eq h2
    exact ⟨a, by simp [ha], by omega⟩
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    have h1 : F.pB (2 * (F.b a / 2) + 1) = a := by
      unfold FlagPair.pB
      rw [show 2 * (F.b a / 2) + 1 = F.b a by omega]
      exact card_filter_lt_orderEmbOfFin F.card_target a
    rw [h1]

end Positions

section Main

/-- The upper-left block change of columns: `T_{l,i} = u_{l-i}` for `i ≤ l`. -/
def colChange {R : Type*} [CommRing R] (N : ℕ) (u : ℕ → R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun l i ↦ if (i : ℕ) ≤ l then u (l - i) else 0

theorem det_colChange {R : Type*} [CommRing R] (u : ℕ → R) :
    (colChange N u).det = u 0 ^ (N + 1) := by
  rw [Matrix.det_of_isLowerTriangular _ (fun i j hij ↦ by
    simp only [colChange, Matrix.of_apply]
    rw [ite_eq_right (by simpa using hij)])]
  simp [colChange]

/-- `eq:minor`.

**Differs from the paper's route.**  The paper changes columns by the matrix of multiplication
by `u⁻¹`, so it needs `u(0)` invertible.  Here the columns `z^i (u, v)` are written as the
columns `z^l (1, K)` times the lower triangular matrix of `u` (determinant `u(0)^{N+1}`), which
uses only `u * K = v` through degree `N`.  The Laplace expansion on the odd rows is the version
of `Shields.det_of_unitRows_avoid`, which names the surviving columns. -/
theorem eq_minor {R : Type*} [CommRing R] (F : FlagPair N r) (u v K : ℕ → R)
    (hK : ∀ d ≤ N, ∑ i ∈ range (d + 1), u i * K (d - i) = v d) :
    (Matrix.of fun (a i : Fin (N + 1)) ↦ toeplitzEntry u v (F.b a) i).det =
      (F.eps : R) * u 0 ^ (N + 1) *
        (Matrix.of fun i j : Fin r ↦ kz K ((F.x i : ℤ) - F.y j)).det := by
  have hbN : ∀ a, F.b a < 2 * N + 2 := fun a ↦ by have := F.b_le a; omega
  have hmat : (Matrix.of fun (a i : Fin (N + 1)) ↦ toeplitzEntry u v (F.b a) i) =
      (Matrix.of fun a l : Fin (N + 1) ↦ toeplitzEntry (oneSeries R) K (F.b a) l) *
        colChange N u := by
    ext a i
    rw [Matrix.mul_apply]
    exact toeplitz_col_change u v K hK (hbN a) i
  have hrk : r ≤ N + 1 := by
    have := Finset.card_le_card F.hYI
    rwa [F.hY, card_range] at this
  obtain ⟨f, g, hf, hg, hfe, hga, hdet⟩ := det_unitRows_toeplitz (m := r) (k := N + 1 - r)
    (by omega) F.b (fun a a' h ↦ F.b_lt_b h) hbN F.card_odd_positions K
  rw [hmat, Matrix.det_mul, hdet, det_colChange, F.sum_odd_positions]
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
  have hentry : (Matrix.of fun i j : Fin r ↦
        toeplitzEntry (oneSeries R) K (F.b (f i)) (g j)) =
      Matrix.of fun i j : Fin r ↦ kz K ((F.x i : ℤ) - F.y j) := by
    ext i j
    simp only [Matrix.of_apply]
    have h1 := hfx i
    have h2 := hfe i
    have h3 := hgy j
    have h4 : F.b (f i) = 2 * F.x i := by omega
    rw [h4, h3]
    unfold toeplitzEntry kz
    by_cases h : F.y j ≤ F.x i
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [show (2 * F.x i - 2 * F.y j) / 2 = F.x i - F.y j by omega]
      congr 1
      omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [hentry]
  simp only [FlagPair.eps]
  push_cast
  ring

end Main

/-- A truncated series with unit constant term has a quotient `K` with `u * K = v`. -/
theorem exists_series_quotient {R : Type*} [CommRing R] (u v : ℕ → R) (hu : IsUnit (u 0)) :
    ∃ K : ℕ → R, ∀ d, ∑ i ∈ range (d + 1), u i * K (d - i) = v d := by
  let φ : PowerSeries R := PowerSeries.mk u
  have hφ : PowerSeries.constantCoeff φ = (hu.unit : R) := by
    simp [φ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hmul := PowerSeries.mul_invOfUnit φ hu.unit hφ
  refine ⟨fun n ↦ PowerSeries.coeff n (PowerSeries.mk v * PowerSeries.invOfUnit φ hu.unit),
    fun d ↦ ?_⟩
  have h1 : PowerSeries.coeff d
      (φ * (PowerSeries.mk v * PowerSeries.invOfUnit φ hu.unit)) = v d := by
    rw [show φ * (PowerSeries.mk v * PowerSeries.invOfUnit φ hu.unit) =
      PowerSeries.mk v * (φ * PowerSeries.invOfUnit φ hu.unit) by ring, hmul, mul_one]
    simp
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i φ * PowerSeries.coeff j
      (PowerSeries.mk v * PowerSeries.invOfUnit φ hu.unit))] at h1
  simpa [φ] using h1

end SkewParityWord
