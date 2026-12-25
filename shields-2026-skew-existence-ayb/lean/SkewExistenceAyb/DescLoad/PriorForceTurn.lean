/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceRows
import SkewExistenceAyb.Slab.Final

/-!
# The turned branch `p = n + v` of `LossPaid` from one level of `lem:whole-force`

Beyond the date the negative solutions of the two placements `s₁`, `s₂` are compared on the turned
word, at the bases `N - s₁`, `N - s₂`: the zero row of `lem:whole-force` there, at the offset `v`
with `p = a' + v`, and the columns `N - s_i + r` ahead of the bases.

The columns ahead need the turned word cut before its bases, that is the word cut at `s_i`. The
continuation of the initial unit of the turned word comes from the turned gap. The two mask
inclusions and the translation are read on the word itself, on the labels reflected in `N`.

The turned translate `b'` carries the labels of the initial window with one more unit of height, so
the word can be cut at `N - b' - Q - 2` only when `Q + 1` passes that window: the cut distance `Q`
is free of `p` and in the example below exceeds it.

The turned date is `a' = R' + n'`, the row and the distance of the column on the turned word.
`negative_of_turned_zeroRows` takes any date. The one-level producer gives `p = R' + n' + v`, which
is the branch `p = n + v` of `eq:post-split` only at `R' = 0`; for `R' > 0` the zero row at date `n`
is not produced here.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-! ### The turned word in the letters of the word -/

/-- The span of the turned word. -/
theorem span_turn (hN : span X = N) : span (rotate X) = N := by rw [span_rotate, hN]

/-- A gap of the turned word, from the two reflected cuts of the word. -/
theorem cutGap_turn (hX : IsConnectedSkew X) (hN : span X = N) {s m : ℕ} (s0 : 0 < s)
    (sm : s + m < N) (before : IsCut X (N - s)) (after : IsCut X (N - 1 - (s + m))) :
    CutGap (rotate X) s m :=
  ⟨s0, Slab.isCut_rotate hX hN (p := N - s) (by omega) before,
    Slab.isCut_rotate hX hN (p := N - 1 - (s + m)) (by omega) after⟩

/-- An input of the turned word at `N - u + x` is a test of the word at `u - x`. -/
theorem turn_boundaryY_iff (hX : IsConnectedSkew X) (hN : span X = N) {u x : ℕ} (uN : u ≤ N)
    (xu : x ≤ u) : N - u + x ∈ boundaryY (rotate X) ↔ u - x ∈ boundaryX X := by
  rw [mem_boundaryY_rotate hX, hN, show N - (N - u + x) = u - x by omega]
  exact and_iff_right (by omega)

/-- A test of the turned word at `N - u + x` is an input of the word at `u - x`. -/
theorem turn_boundaryX_iff (hX : IsConnectedSkew X) (hN : span X = N) {u x : ℕ} (uN : u ≤ N)
    (xu : x ≤ u) : N - u + x ∈ boundaryX (rotate X) ↔ u - x ∈ boundaryY X := by
  rw [mem_boundaryX_rotate hX, hN, show N - (N - u + x) = u - x by omega]
  exact and_iff_right (by omega)

/-- **The two mask inclusions of the turned windows**, from the labels of the word behind `s` and at
its far end. -/
theorem turn_inclusions (hX : IsConnectedSkew X) (hN : span X = N) {s m : ℕ} (sN : s ≤ N)
    (ms : m ≤ s)
    (inputs : ∀ x ≤ m, s - x ∈ boundaryX X → N - x ∈ boundaryX X)
    (tests : ∀ x ≤ m, N - x ∈ boundaryY X → s - x ∈ boundaryY X) :
    gapS (rotate X) (N - s) m ⊆ gapS (rotate X) 0 m ∧
      gapP (rotate X) 0 m ⊆ gapP (rotate X) (N - s) m := by
  have zero : ∀ x ≤ m, (0 + x ∈ boundaryY (rotate X) ↔ N - x ∈ boundaryX X) ∧
      (0 + x ∈ boundaryX (rotate X) ↔ N - x ∈ boundaryY X) := by
    intro x xm
    have h₁ := turn_boundaryY_iff hX hN (u := N) (x := x) le_rfl (by omega)
    have h₂ := turn_boundaryX_iff hX hN (u := N) (x := x) le_rfl (by omega)
    rw [Nat.sub_self] at h₁ h₂
    exact ⟨h₁, h₂⟩
  constructor
  · intro k hk
    have km : k.val ≤ m := by have := k.isLt; omega
    have h := (turn_boundaryY_iff hX hN sN (km.trans ms)).1 (mem_filter.1 hk).2
    exact mem_filter.2 ⟨mem_univ _, (zero _ km).1.2 (inputs _ km h)⟩
  · intro k hk
    have km : k.val ≤ m := by have := k.isLt; omega
    have h := (zero _ km).2.1 (mem_filter.1 hk).2
    exact mem_filter.2 ⟨mem_univ _,
      (turn_boundaryX_iff hX hN sN (km.trans ms)).2 (tests _ km h)⟩

/-! ### The columns ahead on the turn -/

/-- **The negative solutions beyond the date** from one zero row on the turned word, taken at the
bases `N - s` and `N - t` in either order. The turned bases are cut off before (`IsCut X s₁`,
`IsCut X s₂` on the word), and the word is cut at distance `Q + 2` behind the placements. -/
theorem negative_of_turned_zeroRows {s₁ s₂ s t a Q M : ℕ} {W₁ W₂ : WeakMask M}
    {o : Fin (M + 1)} (order : s = s₁ ∧ t = s₂ ∨ s = s₂ ∧ t = s₁)
    (Z : ZeroRows (isConnectedSkew_rotate hX) N (N - s) (N - t) a W₁ W₂ o)
    (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂) (s₁N : s₁ < N) (s₂N : s₂ < N)
    (cut₁ : IsCut X (s₁ - Q - 2)) (cut₂ : IsCut X (s₂ - Q - 2))
    (base₁ : IsCut X s₁) (base₂ : IsCut X s₂)
    (pQ : a + o.val ≤ Q + 1) (r : ℕ) (r0 : 1 ≤ r) (rQ : r ≤ Q + 1) :
    solSeq hX hN (s₁ - (a + o.val)) (s₁ - r) = solSeq hX hN (s₂ - (a + o.val)) (s₂ - r) := by
  refine negative_of_turned (span_turn hN) room₁ room₂ s₁N.le s₂N.le cut₁ cut₂ pQ
    (fun r r0 rQ => ?_) r r0 rQ
  have turnCut : ∀ u, u < N → IsCut X u → IsCut (rotate X) (N - u - 1) :=
    fun u uN cut => Slab.isCut_rotate hX hN (p := u) (by omega) cut
  have c₁ := turnCut s₁ s₁N base₁
  have c₂ := turnCut s₂ s₂N base₂
  have key : kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (N - s + a + o.val) (N - s + r)
      = kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (N - t + a + o.val)
        (N - t + r) := by
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Z.entry_ahead (by omega) (by omega) c₁ c₂ r0 (by omega) (by omega)
    · exact Z.entry_ahead (by omega) (by omega) c₂ c₁ r0 (by omega) (by omega)
  rw [← add_assoc, ← add_assoc]
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · exact key.symm

/-! ### The turned zero rows from one level of `lem:whole-force` -/

/-- **One level of `lem:whole-force` on the turned word**, at the bases `col - R = N - s` and `N - t`.
The translation of `N - t` and the two mask inclusions are stated on the labels of the word. -/
theorem zeroRows_turn_of_whole_force_one (hX : IsConnectedSkew X) (hN : span X = N)
    {G n M R dist s t : ℕ}
    (head : CutGap (rotate X) G n) (initial : IsCut (rotate X) n) (col : Fin (n + 1))
    (Rc : R ≤ col.val) (base : col.val - R = N - s) (dist0 : 0 < dist)
    (gap : CutGap (rotate X) (R + dist) M) (slab : CutGap (rotate X) (G + (col.val + dist)) M)
    (fits : col.val + dist + M ≤ n) (tN : t ≤ N) (sN : s ≤ N) (end' : N - t + (R + dist) + M < N)
    (size : R + dist + M ≤ t) (short' : R + dist ≤ s)
    (sameY : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryY (rotate X) ↔
      col.val + dist + x ∈ boundaryY (rotate X)))
    (sameX : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryX (rotate X) ↔
      col.val + dist + x ∈ boundaryX (rotate X)))
    (post : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G n col (col.val + dist)
      ≠ 0)
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G n col (col.val - R) ≠ 0)
    (chain : ∀ y < col.val + dist, y ≠ col.val - R →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G n col y = 0)
    (short : ∀ u : Fin (M + 1), 0 < u.val → u.val < R + dist →
      ((gap.mask (isConnectedSkew_rotate hX)).stopFrom u).val < R + dist + u.val ∧
        ((slab.mask (isConnectedSkew_rotate hX)).stopFrom u).val < R + dist + u.val)
    (o : Fin (M + 1)) (o0 : 0 < o.val) (oz : o.val < R + dist)
    (run : ∀ u, 0 < u → u ≤ o.val →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G n col (col.val + dist + u) = 0)
    (shiftX : ∀ x ≤ R + dist + M, (t - x ∈ boundaryX X ↔ N - x ∈ boundaryX X))
    (shiftY : ∀ x ≤ R + dist + M, (t - x ∈ boundaryY X ↔ N - x ∈ boundaryY X))
    (inputs : ∀ x ≤ R + dist - 1, s - x ∈ boundaryX X → N - x ∈ boundaryX X)
    (tests : ∀ x ≤ R + dist - 1, N - x ∈ boundaryY X → s - x ∈ boundaryY X) :
    ZeroRows (isConnectedSkew_rotate hX) N (N - s) (N - t) (R + dist)
      (slab.mask (isConnectedSkew_rotate hX)) (gap.mask (isConnectedSkew_rotate hX)) o := by
  have inc := turn_inclusions hX hN (s := s) (m := R + dist - 1) sN (by omega) inputs tests
  rw [← base] at inc ⊢
  refine zeroRows_of_whole_force_one (span_turn hN) head initial col Rc dist0 gap slab fits end'
    sameY sameX post lead chain short o o0 oz run (fun x hx => ?_) (fun x hx => ?_) inc.1 inc.2
  · have zero := turn_boundaryY_iff hX hN (u := N) (x := x) le_rfl (by omega)
    rw [Nat.sub_self, zero_add] at zero
    rw [turn_boundaryY_iff hX hN tN (by omega), zero]
    exact shiftX x hx
  · have zero := turn_boundaryX_iff hX hN (u := N) (x := x) le_rfl (by omega)
    rw [Nat.sub_self, zero_add] at zero
    rw [turn_boundaryX_iff hX hN tN (by omega), zero]
    exact shiftY x hx

/-! ### The loss -/

/-- **One loss beyond the date**, `p = a' + o'`: the zero row at the post offset `o` on the word, at
the placements `s₁`, `s₂` and the date `a`, and the zero row at `o'` on the turned word at their
reflections give `LossPaid`. No preceding blocks are compared. -/
theorem lossPaid_of_turned_zeroRows {s₁ s₂ s t a a' Q p M M' : ℕ} {W₁ W₂ : WeakMask M}
    {o : Fin (M + 1)} {V₁ V₂ : WeakMask M'} {o' : Fin (M' + 1)}
    (Z : ZeroRows hX N s₁ s₂ a W₁ W₂ o) (order : s = s₁ ∧ t = s₂ ∨ s = s₂ ∧ t = s₁)
    (Z' : ZeroRows (isConnectedSkew_rotate hX) N (N - s) (N - t) a' V₁ V₂ o')
    (date : p = a' + o'.val)
    (room₁ : Q + 1 < s₁) (room₂ : Q + 1 < s₂) (s₁N : s₁ < N) (s₂N : s₂ < N)
    (cut₁ : IsCut X (s₁ - Q - 2)) (cut₂ : IsCut X (s₂ - Q - 2))
    (base₁ : IsCut X s₁) (base₂ : IsCut X s₂) (pQ : p ≤ Q + 1) :
    LossPaid hX hN s₁ s₂ a p o.val := by
  subst date
  have := Z'.date
  exact ⟨Q, M, W₁, W₂, o, rfl, Z, room₁, room₂, cut₁, cut₂, by omega, pQ,
    fun r r0 rQ => negative_of_turned_zeroRows order Z' room₁ room₂ s₁N s₂N cut₁ cut₂ base₁ base₂
      pQ r r0 rQ⟩

section Witness

private def exampleX (i : ℕ) : ℤ := if i = 7 ∨ i = 20 ∨ i = 23 ∨ i = 32 ∨ i = 36 then 1 else 0
private def exampleY (i : ℕ) : ℤ := if i = 0 ∨ i = 6 ∨ i = 20 ∨ i = 22 ∨ i = 28 then 1 else 0

private theorem exampleWord : ClosedWord 36 exampleX exampleY := by
  refine ⟨by decide, by decide, by decide, fun i _ _ => ?_, fun i hi => ?_, by decide⟩
  · unfold exampleX exampleY
    split_ifs <;> simp
  · exact (show ∀ i : Fin 36, 0 < wordHeight exampleX exampleY i by decide) ⟨i, hi⟩

/-- A nonempty instance of the branch beyond the date. `A` is the word of span `36` of the one-level
example and `B = rotate A`; the turned zero row lives on `rotate T = A` at the bases `4`, `28`. On
`B` the placements are `32`, `8`, with `a' = 2`, `v = 1`, `p = 3` and `Q = 3`. -/
example :
    ∃ (T : Diagram) (hT : IsConnectedSkew T) (hTN : span T = 36) (S : CutGap (rotate T) 22 1),
      (S.mask (isConnectedSkew_rotate hT)).S.Nonempty ∧ ∀ r, 1 ≤ r → r ≤ 4 →
        solSeq hT hTN (32 - 3) (32 - r) = solSeq hT hTN (8 - 3) (8 - r) := by
  obtain ⟨A₀, hA₀, hN₀, labels₀, -⟩ := exists_connectedSkew_of_closedWord exampleWord
  set T := rotate A₀ with hTdef
  have hT : IsConnectedSkew T := isConnectedSkew_rotate hA₀
  have hTN : span T = 36 := span_turn hN₀
  have twice : rotate T = A₀ := (rotate_rotate : rotate (rotate A₀) = A₀)
  set A := rotate T with hAdef
  have hA : IsConnectedSkew A := isConnectedSkew_rotate hT
  have hN : span A = 36 := span_turn hTN
  have labels : ∀ i ≤ 36, wordX A i = exampleX i ∧ wordY A i = exampleY i := by
    rw [twice]
    exact labels₀
  have X (i : ℕ) (hi : i ≤ 36) :
      i ∈ boundaryX A ↔ i = 7 ∨ i = 20 ∨ i = 23 ∨ i = 32 ∨ i = 36 := by
    simp [boundaryX, hN, (labels i hi).1, exampleX, show i < 37 by omega]
    tauto
  have Y (i : ℕ) (hi : i ≤ 36) :
      i ∈ boundaryY A ↔ i = 0 ∨ i = 6 ∨ i = 20 ∨ i = 22 ∨ i = 28 := by
    simp [boundaryY, hN, (labels i hi).2, exampleY, show i < 37 by omega]
    tauto
  have cut (i : ℕ) (hi : i < 36) (H : wordHeight exampleX exampleY i = 1) : IsCut A i := by
    refine ⟨hN.symm ▸ hi, ?_⟩
    change wordHeight (wordX A) (wordY A) i = 1
    rw [← H]
    refine sum_congr rfl fun x hx => ?_
    have h := labels x (by have := mem_range.1 hx; omega)
    rw [h.1, h.2]
  have H : CutGap A 16 9 := ⟨by decide, cut 15 (by decide) (by decide),
    cut 25 (by decide) (by decide)⟩
  have I := cut 9 (by decide) (by decide)
  have W : CutGap A 2 1 := ⟨by decide, cut 1 (by decide) (by decide),
    cut 3 (by decide) (by decide)⟩
  have S : CutGap A 22 1 := ⟨by decide, cut 21 (by decide) (by decide),
    cut 23 (by decide) (by decide)⟩
  let C := columnDifference hA hN 16 9 (4 : Fin 10)
  let B : PowerSeries HField := PowerSeries.mk C
  have actual (y : Fin 10) :
      coeff y.val B = kernelEntry hA hN (16 + y.val) 20 - kernelEntry hA hN y.val 4 := by
    rw [show B = PowerSeries.mk C from rfl, PowerSeries.coeff_mk]
    exact ite_eq_left (Nat.lt_succ_iff.1 y.isLt)
  have atFour : C 4 = -1 := by
    have hc := cut 4 (by decide) (by decide)
    have hc' := cut 20 (by decide) (by decide)
    have h := head_entry hA hN (G := 16) (n := 4) (by decide) H.before hc' (by decide)
      (4 : Fin 5) (4 : Fin 5)
    obtain ⟨L, block, entry⟩ := initial_entry hA hN hc (by decide) (4 : Fin 5)
    have s0 (i : Fin 5) : i ∉ initialS A 4 := by
      intro hi
      obtain ⟨hy, hn⟩ := (mem_filter.1 hi).2
      have e := (Y i.val (by omega)).1 hy
      have := i.isLt
      omega
    have iz : L *ᵥ columnForcing hA 4 (4 : Fin 5) = 0 := by
      funext i
      change ∑ j, L i j * columnForcing hA 4 (4 : Fin 5) j = 0
      exact sum_eq_zero fun j _ => by
        rw [show L i j = 0 by
          by_contra nz
          exact s0 i (block.support i j nz).1, zero_mul]
    let J := gapMask (n := 4) hA (s := 16) (by decide) H.before hc'
    have ys (i : Fin 5) : i ∈ J.S ↔ i = 4 := by
      change i ∈ gapS A 16 4 ↔ i = 4
      rw [gapS, mem_filter, Y _ (by have := i.isLt; omega)]
      have := i.isLt
      simp only [mem_univ, true_and, Fin.ext_iff]
      change (16 + i.val = 0 ∨ 16 + i.val = 6 ∨ 16 + i.val = 20 ∨
        16 + i.val = 22 ∨ 16 + i.val = 28) ↔ i.val = 4
      omega
    have test : (4 : Fin 5) ∈ J.P := mem_filter.2 ⟨mem_univ _, (X 20 (by decide)).2 (by decide)⟩
    have diag : J.inverse (4 : Fin 5) (4 : Fin 5) = 1 := by
      have e := J.isPaddedInverse.right 4 test 4 test
      rw [ite_eq_left rfl, mul_apply, sum_eq_single (4 : Fin 5)] at e
      · rw [heatSquare_apply] at e
        change algebraMap Lambda HField (hh 0) * J.inverse 4 4 = 1 at e
        rwa [hh, ite_eq_right (by decide : ¬ (0 : ℤ) < 0), Int.toNat_zero, hPos_zero,
          map_one, one_mul] at e
      · intro i _ hi
        rw [show J.inverse i 4 = 0 by
          by_contra nz
          exact hi ((ys i).1 (J.isPaddedInverse.support i 4 nz).1), mul_zero]
      · simp
    have U0 (B : Diagram) (hB : IsConnectedSkew B) : coeff 0 (uS hB)⁻¹ = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero, inv_one]
    have force (i : Fin 5) : columnForcing hA 4 (4 : Fin 5) i = if i = 4 then 1 else 0 := by
      rw [columnForcing, toep, of_apply]
      rcases eq_or_ne i 4 with rfl | hi
      · rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, U0]
      · rw [ite_eq_right hi, ite_eq_right]
        intro e
        exact hi (le_antisymm (Fin.le_last i) e)
    change kernelEntry hA hN 20 20 = (toep 4 (uS hA)⁻¹ *ᵥ -(J.inverse *ᵥ
      columnForcing hA 4 (4 : Fin 5))) 4 at h
    have solve (i : Fin 5) : (J.inverse *ᵥ columnForcing hA 4 (4 : Fin 5)) i =
        if i = 4 then 1 else 0 := by
      rw [mulVec, dotProduct, sum_eq_single (4 : Fin 5), force, ite_eq_left rfl, mul_one]
      · split_ifs with e
        · rwa [e]
        · by_contra nz
          exact e ((ys i).1 (J.isPaddedInverse.support i 4 nz).1)
      · intro j _ hj
        rw [force, ite_eq_right hj, mul_zero]
      · simp
    rw [mulVec, dotProduct, sum_eq_single (4 : Fin 5)] at h
    · rw [Pi.neg_apply, solve, ite_eq_left rfl, toep, of_apply, ite_eq_left le_rfl,
        Nat.sub_self, U0, one_mul] at h
      have zero := entry (4 : Fin 5)
      rw [iz, neg_zero, mulVec_zero, Pi.zero_apply] at zero
      change kernelEntry hA hN 4 4 = 0 at zero
      have e := actual (4 : Fin 10)
      change coeff 4 (PowerSeries.mk C) = kernelEntry hA hN 20 20 - kernelEntry hA hN 4 4 at e
      rwa [PowerSeries.coeff_mk, zero, sub_zero, h] at e
    · intro i _ hi
      rw [Pi.neg_apply, solve, ite_eq_right hi, neg_zero, mul_zero]
    · simp
  obtain ⟨d, hd, hu⟩ := column_differences hA hN H.pos H.before H.after (by decide) I
    (4 : Fin 10) B actual
  have ds (i : Fin 10) (h4 : i ≠ 4) (h6 : i ≠ 6) : d i = 0 := by
    apply hd.1
    rw [mem_union, gapS, initialS, mem_filter, mem_filter, Y _ (by have := i.isLt; omega),
      Y _ (by have := i.isLt; omega)]
    have h4' : i.val ≠ 4 := fun q => h4 (Fin.ext q)
    have h6' : i.val ≠ 6 := fun q => h6 (Fin.ext q)
    have := i.isLt
    omega
  have uz (i : ℕ) (pos : 0 < i) (le : i ≤ 7) (h6 : i ≠ 6) : coeff i (uS hA) = 0 := by
    rw [uS, PowerSeries.coeff_mk]
    apply (isInput_uA hA).support
    rw [Y _ (by omega)]
    omega
  have coeffEq (y : Fin 10) (le : y.val ≤ 7)
      (early : ∀ k, k + 6 = y.val → C k = 0) : C y.val = -d y := by
    have e := congrFun hu y
    change coeff y.val (uS hA * B) = -d y at e
    rw [PowerSeries.coeff_mul, sum_eq_single (0, y.val)] at e
    · rw [uS, PowerSeries.coeff_mk, uA_zero, one_mul] at e
      simpa only [B, PowerSeries.coeff_mk] using e
    · intro p hp ne
      have sum := mem_antidiagonal.1 hp
      have p0 : 0 < p.1 := by
        by_contra h
        exact ne (Prod.ext (by omega) (by omega))
      by_cases p6 : p.1 = 6
      · rw [show coeff p.2 B = C p.2 from PowerSeries.coeff_mk _ _,
          early p.2 (by omega), mul_zero]
      · rw [uz p.1 p0 (by omega) p6, zero_mul]
    · simp
  have early (y : ℕ) (le : y < 6) (ne : y ≠ 4) : C y = 0 := by
    let i : Fin 10 := ⟨y, by omega⟩
    exact (coeffEq i (by change y ≤ 7; omega) (fun k hk => by change k + 6 = y at hk; omega)).trans
      (by rw [ds _ (fun e => ne (congrArg Fin.val e)) (fun e => by
        have := congrArg Fin.val e
        change y = 6 at this
        omega), neg_zero])
  have d4 : d (4 : Fin 10) = 1 := by
    have e := coeffEq (4 : Fin 10) (by decide) (fun k hk => by change k + 6 = 4 at hk; omega)
    change C 4 = -d (4 : Fin 10) at e
    rw [atFour] at e
    exact neg_injective e.symm
  have d6 : d (6 : Fin 10) ≠ 0 := by
    intro zero
    have seven : (7 : Fin 10) ∈ gapP A 16 9 ∩ gapP A 0 9 :=
      mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, (X 23 (by decide)).2 (by decide)⟩,
        mem_filter.2 ⟨mem_univ _, (X 7 (by decide)).2 (by decide)⟩⟩
    have e := hd.2 7 seven
    rw [mulVec, dotProduct, sum_eq_single (4 : Fin 10)] at e
    · rw [d4, mul_one, heatSquare_apply] at e
      change algebraMap Lambda HField (hh 3) = 0 at e
      rw [hh, ite_eq_right (by decide : ¬ (3 : ℤ) < 0)] at e
      change hK 3 = 0 at e
      have nz : hK 3 ≠ 0 := by
        intro bad
        have der := dh_hK 3 3
        rw [bad, dh_zero, ite_eq_left (by decide)] at der
        exact zero_ne_one der
      exact nz e
    · intro i _ hi
      by_cases e : i = 6
      · rw [e, zero, mul_zero]
      · rw [ds i hi e, mul_zero]
    · simp
  have post : C 6 ≠ 0 := by
    have e := coeffEq (6 : Fin 10) (by decide) (fun k hk => early k (by
      change k + 6 = 6 at hk; omega) (by change k + 6 = 6 at hk; omega))
    change C 6 = -d (6 : Fin 10) at e
    rw [e]
    exact neg_ne_zero.mpr d6
  have ratio : columnRatio C 6 1 = 0 := by
    have e := coeffEq (7 : Fin 10) (by decide) (fun k hk => early k (by
      change k + 6 = 7 at hk; omega) (by change k + 6 = 7 at hk; omega))
    change C 7 = -d (7 : Fin 10) at e
    rw [ds 7 (by decide) (by decide), neg_zero] at e
    rw [columnRatio, show 6 + 1 = 7 by rfl, e, zero_div]
  have stop : ((W.mask hA).stopFrom (1 : Fin 2)).val < 3 ∧
      ((S.mask hA).stopFrom (1 : Fin 2)).val < 3 :=
    ⟨Nat.lt_succ_of_lt ((W.mask hA).stopFrom 1).isLt,
      Nat.lt_succ_of_lt ((S.mask hA).stopFrom 1).isLt⟩
  have lead : C 4 ≠ 0 := atFour.trans_ne (neg_ne_zero.mpr one_ne_zero)
  have seven : C 7 = 0 := by
    have e := coeffEq (7 : Fin 10) (by decide) (fun k hk => early k (by
      change k + 6 = 7 at hk; omega) (by change k + 6 = 7 at hk; omega))
    change C 7 = -d (7 : Fin 10) at e
    rw [e, ds 7 (by decide) (by decide), neg_zero]
  have nonempty : (S.mask hA).S.Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_univ _, (Y 22 (by decide)).2 (by decide)⟩⟩
  have turnedX : ∀ k ≤ 36, (k ∈ boundaryX T ↔ 36 - k ∈ boundaryY A) := by
    intro k hk
    rw [hTdef, mem_boundaryX_rotate hA₀, hN₀, twice]
    exact and_iff_right hk
  have turnedY : ∀ k ≤ 36, (k ∈ boundaryY T ↔ 36 - k ∈ boundaryX A) := by
    intro k hk
    rw [hTdef, mem_boundaryY_rotate hA₀, hN₀, twice]
    exact and_iff_right hk
  have Z : ZeroRows (isConnectedSkew_rotate hT) 36 (36 - 32) (36 - 8) (0 + 2) (S.mask hA)
      (W.mask hA) (1 : Fin 2) := by
    refine zeroRows_turn_of_whole_force_one hT hTN (G := 16) (n := 9) (M := 1) (R := 0)
      (dist := 2) (s := 32) (t := 8) H I (4 : Fin 10) (by decide) (by decide) (by decide) W S
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun x hx => by
        rw [Y _ (by change 16 + (4 + 2) + x ≤ 36; omega), Y _ (by change 4 + 2 + x ≤ 36; omega)]
        change (16 + (4 + 2) + x = 0 ∨ 16 + (4 + 2) + x = 6 ∨ 16 + (4 + 2) + x = 20 ∨
            16 + (4 + 2) + x = 22 ∨ 16 + (4 + 2) + x = 28) ↔
          (4 + 2 + x = 0 ∨ 4 + 2 + x = 6 ∨ 4 + 2 + x = 20 ∨ 4 + 2 + x = 22 ∨ 4 + 2 + x = 28)
        omega)
      (fun x hx => by
        rw [X _ (by change 16 + (4 + 2) + x ≤ 36; omega), X _ (by change 4 + 2 + x ≤ 36; omega)]
        change (16 + (4 + 2) + x = 7 ∨ 16 + (4 + 2) + x = 20 ∨ 16 + (4 + 2) + x = 23 ∨
            16 + (4 + 2) + x = 32 ∨ 16 + (4 + 2) + x = 36) ↔
          (4 + 2 + x = 7 ∨ 4 + 2 + x = 20 ∨ 4 + 2 + x = 23 ∨ 4 + 2 + x = 32 ∨ 4 + 2 + x = 36)
        omega)
      post lead early
      (fun u u0 u2 => by
        change u.val < 2 at u2
        have eq : u = (1 : Fin 2) := Fin.ext (by change u.val = 1; omega)
        subst u
        exact stop)
      (1 : Fin 2) (by decide) (by decide)
      (fun u u0 uo => by
        change u ≤ 1 at uo
        have eq : u = 1 := by omega
        subst u
        exact seven)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx h => ?_) (fun x hx h => ?_)
    · change x ≤ 3 at hx
      rw [turnedX _ (by omega), turnedX _ (by omega), Y _ (by omega), Y _ (by omega)]
      omega
    · change x ≤ 3 at hx
      rw [turnedY _ (by omega), turnedY _ (by omega), X _ (by omega), X _ (by omega)]
      omega
    · change x ≤ 1 at hx
      rw [turnedX _ (by omega), Y _ (by omega)] at h
      rw [turnedX _ (by omega), Y _ (by omega)]
      omega
    · change x ≤ 1 at hx
      rw [turnedY _ (by omega), X _ (by omega)] at h
      rw [turnedY _ (by omega), X _ (by omega)]
      omega
  have turnCut : ∀ p q, p + q + 1 = 36 → IsCut A p → IsCut T q := by
    intro p q pq c
    have c' : IsCut A₀ p := twice ▸ c
    exact Slab.isCut_rotate hA₀ hN₀ pq c'
  refine ⟨T, hT, hTN, S, nonempty, fun r r0 r4 => ?_⟩
  exact negative_of_turned_zeroRows (hX := hT) (hN := hTN) (s₁ := 32) (s₂ := 8) (s := 32) (t := 8)
    (Q := 3) (Or.inl ⟨rfl, rfl⟩) Z (by decide) (by decide) (by decide) (by decide)
    (turnCut 8 27 rfl (cut 8 (by decide) (by decide)))
    (turnCut 32 3 rfl (cut 32 (by decide) (by decide)))
    (turnCut 3 32 rfl (cut 3 (by decide) (by decide)))
    (turnCut 27 8 rfl (cut 27 (by decide) (by decide))) (by decide) r r0 r4

end Witness

end SkewExistenceAyb.DescLoad
