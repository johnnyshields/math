/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellWindows
import SkewExistenceAyb.Placements.Delay

/-!
# The delay argument on the cells of two words

The differences of the lower entries of the cells from the initial cell satisfy the block
triangularity and `eq:one-change` of `delay_stationary`, by `lem:slab-corner` at width `0`.  So at
displacement `0` the diagonal entries agree once `eq:delayed-row` and the step at delay `0` are
given.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix Finset

variable {N g H q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}

/-- The difference of the individual entry at `(r, j)` of the cell `k` from the initial cell. -/
noncomputable def cellDiff (g : ℕ) (h : Coequal F B N) (k : Fin M) (r j : ℕ) : HField :=
  SkewExistenceAyb.ent (cM h.left h.span_left) (k.val * g + r) (N - (k.val * g + j))
    - SkewExistenceAyb.ent (cM h.left h.span_left) r (N - j)

namespace AtStable

variable (S : AtStable g H q M h hr)
include S

/-- Strict entries agree on the cells (`P(g)`). -/
theorem cellDiff_strict (k : Fin M) {a b : ℕ} (a0 : 0 < a) (ab : a < b) (bg : b < g) :
    cellDiff g h k a b = 0 := by
  have room : k.val * g + g ≤ N := by
    rw [S.span, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ k.isLt
  have gN : g ≤ N := by
    rw [S.span]
    exact Nat.le_mul_of_pos_left g (Nat.pos_of_ne_zero (by have := k.isLt; omega))
  have off : ((a : ℤ) : ZMod g) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun c => by
      have := Nat.le_of_dvd a0 c
      omega
  have cast : (((k.val * g + a : ℕ) : ℤ) : ZMod g) = ((a : ℤ) : ZMod g) := by
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
  have same := S.same (b - a) (by omega) (by omega) (k.val * g + a : ℕ) (a : ℤ) (by omega)
    (by omega) (by omega) (by omega) cast (Or.inl (by rwa [cast]))
  rw [entry_cM (h := h) (hr := hr) (by omega), entry_cM (h := h) (hr := hr) (by omega),
    show k.val * g + a + (b - a) = k.val * g + b by omega, show a + (b - a) = b by omega] at same
  exact sub_eq_zero.2 same

/-- **Block triangularity and `eq:one-change`** for the differences of the cells. -/
theorem cellDiff_block (k : Fin M) :
    (∀ r j, 0 < j → j ≤ r → r < g → cellDiff g h k r j ≠ 0 →
      ∃ z, j ≤ z ∧ z ≤ r ∧ cellDiff g h k z z ≠ 0) ∧
    ∀ L r j, 0 < j → j ≤ r → r < g → r - j < L → cellDiff g h k r j ≠ 0 →
      (∀ z, 0 < z → z < g → cellDiff g h k z z ≠ 0 → L ∣ z) →
      ∀ z, j ≤ z → z ≤ r → cellDiff g h k z z ≠ 0 →
        cellDiff g h k r j * cellDiff g h k z z
          = cellDiff g h k r z * cellDiff g h k z j := by
  have M0 : 0 < M := by have := k.isLt; omega
  obtain ⟨E, hE, L₁, hL, s, w, -, ker, units, -⟩ := S.cell_data k.isLt
  obtain ⟨E₀, hE₀, L₀, hL₀, s₀, w₀, -, ker₀, units₀, -⟩ := S.cell_data M0
  have common : CommonUnits hE hE₀ (g - 1) :=
    ⟨fun m hm => (units.left m hm).trans (units₀.left m hm).symm,
      fun m hm => (units.right m hm).trans (units₀.right m hm).symm⟩
  have value : ∀ i j : Fin (g - 1),
      (wK w - wK w₀) i j = cellDiff g h k (i.val + 1) (j.val + 1) := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    change SkewExistenceAyb.ent (cM hE hL) (s + 1 + i.val) (L₁ - (s + 1 + j.val))
      - SkewExistenceAyb.ent (cM hE₀ hL₀) (s₀ + 1 + i.val) (L₀ - (s₀ + 1 + j.val)) = _
    have r1 := ker (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega) (by omega)
    have r0 := ker₀ (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega) (by omega)
    rw [zero_mul, zero_add, zero_add] at r0
    rw [show s + 1 + i.val = s + (i.val + 1) by omega,
      show s + 1 + j.val = s + (j.val + 1) by omega,
      show s₀ + 1 + i.val = s₀ + (i.val + 1) by omega,
      show s₀ + 1 + j.val = s₀ + (j.val + 1) by omega, r1, r0]
    rfl
  have vis : ∀ D φ : ℕ, (∀ z, 0 < z → z < g → cellDiff g h k z z ≠ 0 → D ∣ φ + (z - 1)) →
      CornersOnly w w₀ 0 D φ := by
    intro D φ on i j ij ne
    rw [value] at ne
    have hj := j.isLt
    have eq : i.val = j.val := by
      rcases (Fin.le_def.1 ij).lt_or_eq with lt | eq
      · exact absurd (S.cellDiff_strict k (by omega) (by omega) (by omega)) ne
      · exact eq
    refine ⟨by omega, ?_⟩
    rw [← eq] at ne
    have := on (i.val + 1) (by omega) (by omega) ne
    rwa [Nat.add_sub_cancel] at this
  have idx : ∀ r, 0 < r → r < g → ∃ i : Fin (g - 1), i.val + 1 = r := fun r r0 rg =>
    ⟨⟨r - 1, by omega⟩, by change r - 1 + 1 = r; omega⟩
  constructor
  · intro r j j0 jr rg ne
    obtain ⟨i, hi⟩ := idx r (by omega) rg
    obtain ⟨i', hi'⟩ := idx j j0 (by omega)
    have ne' : (wK w - wK w₀) i i' ≠ 0 := by rwa [value, hi, hi']
    obtain ⟨x, y, hy, -, h1, h2, h3⟩ :=
      (slab_corner w w₀ common (vis 1 0 fun _ _ _ _ => one_dvd _) ne').1
    have hx := x.isLt
    have yx : y = x := Fin.ext (by omega)
    rw [yx, value] at h3
    exact ⟨x.val + 1, by omega, by omega, h3⟩
  · intro L r j j0 jr rg len hne on z jz zr zne
    obtain ⟨i, hi⟩ := idx r (by omega) rg
    obtain ⟨i', hi'⟩ := idx j j0 (by omega)
    have vis' : CornersOnly w w₀ 0 L 1 := vis L 1 fun z z0 zg hz => by
      rw [show 1 + (z - 1) = z by omega]
      exact on z z0 zg hz
    have ne' : (wK w - wK w₀) i i' ≠ 0 := by rwa [value, hi, hi']
    obtain ⟨x, y, hy, -, -, -, id, -, -, -, uniq⟩ :=
      (slab_corner w w₀ common vis' ne').2 (by omega) (by omega)
    obtain ⟨iz, hz⟩ := idx z (by omega) (by omega)
    have e : iz = x := uniq iz (by
      rw [show 1 + iz.val = z by omega]
      exact on z (by omega) (by omega) zne) (by omega) (by omega)
    have yx : y = x := Fin.ext (by omega)
    rw [yx, ← e, value, value, value, value, hi, hi', hz] at id
    exact id

/-- **The diagonal entries agree** at displacement `0`, given the lists, `eq:delayed-row` at the
minimal delay in both orientations, and the step at delay `0`. -/
theorem diag_of_rows [NeZero g] (Fl : ℕ → ZMod g → HField)
    (skew : ∀ v < g, ∀ t : ZMod g, Fl v (-v - t) = -Fl v t)
    (grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (Fl v) x) →
      n < x.val)
    (full : ∀ x : ZMod g, (∀ v < g, Function.Periodic (Fl v) x) → x = 0)
    (row : ∀ (o : Bool) (k : Fin M) (n : ℕ), 0 < n → n < g →
      (∀ (k' : Fin M) r j, 0 < j → j ≤ r → r < g → cellDiff g h k' r j ≠ 0 →
        n ≤ r - j + min (delayAt Fl r) (delayAt Fl j)) →
      ∀ a, 0 < a → a + n < g → oriented g (cellDiff g h) o k a a ≠ 0 →
        ∀ t : ℕ, 0 < t → t + n < g → ¬(∀ v < n, Function.Periodic (Fl v) ((t : ZMod g) + n)) →
          oriented g (cellDiff g h) o k a a * (Fl n (t + a) - Fl n t)
            + ∑ v ∈ range n, oriented g (cellDiff g h) o k (a + n - v) a
              * (Fl v (t + (n - v : ℕ)) - Fl v t) = 0)
    (zero : ∀ (k : Fin M) a, 0 < a → a < g → cellDiff g h k a a ≠ 0 →
      Function.Periodic (Fl 0) (a : ZMod g)) :
    ∀ k < M, ∀ a, 0 < a → a < g →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + a))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - a) := by
  intro k hk a a0 ag
  exact sub_eq_zero.1 (delay_stationary Fl (cellDiff g h) skew grow full
    (fun k => (S.cellDiff_block k).1)
    (fun k L r j _ j0 jr rg len ne on => (S.cellDiff_block k).2 L r j j0 jr rg len ne on)
    row zero ⟨k, hk⟩ a a0 ag)

end AtStable

end SkewExistenceAyb.Placements

