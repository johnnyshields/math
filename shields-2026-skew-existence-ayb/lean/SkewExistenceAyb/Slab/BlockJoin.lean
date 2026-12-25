/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.ShortPieces
import SkewExistenceAyb.Slab.ShortSlab
import SkewExistenceAyb.Slab.Join

/-!
# The slab blocks joined to the chart

`lem:short-slab` over the blocks `(j b + c, (j + 1) b + c]`, each compared with one reference
block.  The corner at the head start is not varying: its agreement is part of the block data, and
`lem:positioned-row` treats the corners `0 < x < b`.

* `short_slab_inrange`: equal kernels from the row equations on the corners in range.
* `chart_of_slab_blocks`: the chart from the data of every block.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix

variable {N M n s s' b c d e φ m : ℕ} {A B F : Diagram}
  {hA : IsConnectedSkew A} {hN : span A = N} {hB : IsConnectedSkew B} {hM : span B = M}

/-- The varying corners in range. -/
abbrev RangeCorner (n b c d φ : ℕ) : Type :=
  {x : Corner n c d φ // 0 < φ + x.1.val ∧ φ + x.1.val < b}

/-- **`lem:short-slab` with the corners out of range already agreeing.** -/
theorem short_slab_inrange [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (w : Window hA hN s n) (w' : Window hB hM s' n) (hU : CommonUnits hA hB n)
    (vis : CornersOnly w w' c d φ)
    (out : ∀ x y : Fin n, y.val = x.val + c → d ∣ φ + x.val →
      ¬(0 < φ + x.val ∧ φ + x.val < b) → wK w x y = wK w' x y)
    (hreach : SlabStep b d c e Q b)
    (rows : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' →
      (∀ x : RangeCorner n b c d φ, cornerResp w w' c x.1.1.val 0 ≠ 0 → D ∣ φ + x.1.1.val) →
      RowEquations (ι := {x : RangeCorner n b c d φ // D ∣ φ + x.1.1.val}) c e D D' Q
        (fun x => φ + x.1.1.1.val) (fun x => cornerResp w w' c x.1.1.1.val)) :
    wK w = wK w' := by
  have zero : ∀ x : RangeCorner n b c d φ, cornerResp w w' c x.1.1.val 0 = 0 :=
    positioned_row_corners (ι := RangeCorner n b c d φ) (x := fun x => φ + x.1.1.val)
      (resp := fun x => cornerResp w w' c x.1.1.val) hQ (fun x => x.2.1) (fun x => x.2.2)
      (fun x => x.1.2.1) hreach rows
  refine wK_eq_of_corners w w' hU vis fun x y hy hx => ?_
  by_cases hr : 0 < φ + x.val ∧ φ + x.val < b
  swap
  · exact out x y hy hx hr
  have hxc : x.val + c < n := hy ▸ y.isLt
  have h := zero ⟨⟨x, hx, hxc⟩, hr⟩
  have hx0 : x.val + 0 < n := by omega
  rw [cornerResp, dite_eq_left ⟨hx0, hxc⟩, Matrix.sub_apply, sub_eq_zero] at h
  have e1 : (⟨x.val + 0, hx0⟩ : Fin n) = x := Fin.ext (Nat.add_zero _)
  have e2 : (⟨x.val + c, hxc⟩ : Fin n) = y := Fin.ext hy.symm
  rwa [e1, e2] at h

/-- The data of `lem:short-slab` for a block `w` against the reference block `wr`, other than the
lists. -/
def BlockData [NeZero b] {hF : IsConnectedSkew F} {sr : ℕ} (c d e : ℕ)
    (Q : ℕ → ZMod b → HField) (w : Window hF rfl s b) (wr : Window hF rfl sr b) : Prop :=
  CornersOnly w wr c d (c + 1) ∧
  (∀ x y : Fin b, y.val = x.val + c → d ∣ c + 1 + x.val →
    ¬(0 < c + 1 + x.val ∧ c + 1 + x.val < b) → wK w x y = wK wr x y) ∧
  ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' →
    (∀ x : RangeCorner b b c d (c + 1),
      cornerResp w wr c x.1.1.val 0 ≠ 0 → D ∣ c + 1 + x.1.1.val) →
    RowEquations (ι := {x : RangeCorner b b c d (c + 1) // D ∣ c + 1 + x.1.1.val}) c e D D' Q
      (fun x => c + 1 + x.1.1.1.val) (fun x => cornerResp w wr c x.1.1.1.val)

/-- **The chart from the slab blocks.**  Cuts after every head and after `b - 1`, the data of
`lem:short-slab` for every block, and the first head repeating give a chart at `b`. -/
theorem chart_of_slab_blocks [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (hreach : SlabStep b d c e Q b) (hF : IsConnectedSkew F) (hb : 2 ≤ b) (hm : 2 ≤ m)
    (hc : c < b) (hN : span F = m * b + c) (cuts : ∀ j < m, IsCut F (j * b + c))
    (cut1 : heightB F (b - 1) = 1) {sr : ℕ} (wr : Window hF rfl sr b)
    (data : ∀ j < m, ∀ w : Window hF rfl (j * b + c) b, BlockData c d e Q w wr)
    (head : ∀ ℓ i, 1 ≤ i → i ≤ c → word (wordX F) (wordY F) ℓ (i + b)
      = word (wordX F) (wordY F) ℓ i) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  have eq : ∀ j < m, ∀ w : Window hF rfl (j * b + c) b, wK w = wK wr := by
    intro j hj w
    obtain ⟨vis, out, rows⟩ := data j hj w
    exact short_slab_inrange hQ w wr (commonUnits_self hF b) vis out hreach rows
  refine chart_of_head_cuts hF hb hm hc hN cuts cut1 (fun j hj w w' => ?_) head
  have s1 : (j + 1) * b + c = j * b + c + b := by rw [Nat.succ_mul]; omega
  have h2 : ∀ w'' : Window hF rfl ((j + 1) * b + c) b, wK w'' = wK wr :=
    eq (j + 1) (by omega)
  rw [eq j (by omega) w]
  rw [s1] at h2
  exact (h2 w').symm

/-! ### A smallest instance -/

private def exLead (u : ℕ) (s : ZMod 2) : ℤ :=
  if u = 0 then (if s = 0 then 1 else -1) else 0

/-- **The hypotheses of `chart_of_slab_blocks` are satisfiable** (`b = d = 2`, `c = 1`, the row of
five cells, whose kernels vanish, and nonzero leading list). -/
theorem chart_of_slab_blocks_nonvacuous :
    ∃ (Q : ℕ → ZMod 2 → HField) (F : Diagram) (hF : IsConnectedSkew F) (wr : Window hF rfl 1 2),
      SlabLists 2 2 1 0 Q ∧ SlabStep 2 2 1 0 Q 2 ∧ span F = 2 * 2 + 1 ∧
      (∀ j < 2, IsCut F (j * 2 + 1)) ∧ heightB F (2 - 1) = 1 ∧
      (∀ j < 2, ∀ w : Window hF rfl (j * 2 + 1) 2, BlockData 1 2 0 Q w wr) ∧
      ∀ ℓ i, 1 ≤ i → i ≤ 1 → word (wordX F) (wordY F) ℓ (i + 2)
        = word (wordX F) (wordY F) ℓ i := by
  obtain ⟨F, hF, hs, cuts, cut1, blocks, head⟩ := chart_of_head_cuts_nonvacuous
  have cR : Sep hF rfl (1 + 2) := sep_of_isCut hF rfl (cuts 1 (by omega))
  have wr : Window hF rfl 1 2 :=
    ⟨by omega, sep_of_isCut hF rfl (cuts 0 (by omega)), cR⟩
  have w3 : Window hF rfl 3 2 := by
    have e : (3 + 2 : ℕ) = span F := by omega
    refine ⟨e.le, cR, ?_⟩
    rw [e]
    exact sep_end hF rfl
  have equal : ∀ j < 2, ∀ w : Window hF rfl (j * 2 + 1) 2, wK w = wK wr := by
    intro j hj w
    interval_cases j
    · rfl
    · exact (blocks 0 (by omega) wr w3).symm
  refine ⟨fun u s => (exLead u s : HField), F, hF, wr, ?_, SlabStep.base, hs, cuts, cut1,
    fun j hj w => ?_, head⟩
  · have h0 : ∀ s : ZMod 2, exLead 0 (1 - s) = -exLead 0 s := by decide
    have h2 : ∀ s : ZMod 2, exLead 0 (s + 2) = exLead 0 s := by decide
    have zero : ∀ u, 0 < u → ∀ t, exLead u t = 0 := fun u hu t => ite_eq_right hu.ne'
    refine ⟨by omega, dvd_rfl, by omega, fun s => ?_, fun u s hu _ _ => ?_, fun s => ?_,
      fun l hl => ?_, fun i h1 h2' => by omega, fun i h1 h2' => by omega⟩
    · have := congrArg (Int.cast : ℤ → HField) (h0 s)
      simpa using this
    · simp [zero u hu]
    · exact congrArg (Int.cast : ℤ → HField) (h2 s)
    · have h := Int.cast_injective (α := HField) (hl 0)
      rw [zero_add] at h
      have key : ∀ t : ZMod 2, exLead 0 t = exLead 0 0 → t = 0 := by decide
      exact (ZMod.natCast_eq_zero_iff _ _).1 (key _ h)
  · have e := equal j hj w
    refine ⟨fun a b _ hne => ?_, fun x y _ _ _ => by rw [e], fun D D' hD _ _ => ?_⟩
    · rw [e, sub_self] at hne
      exact absurd rfl hne
    have h2D : 2 ∣ D := (hD.dvd (b := 2) dvd_rfl).1
    have hD0 : D ≠ 0 := fun h0 => by
      have := (hD.dvd (b := 2) dvd_rfl).2
      rw [h0, zero_dvd_iff] at this
      omega
    have none : ∀ x : RangeCorner 2 2 1 2 (1 + 1), False := fun x => by
      have := x.2
      omega
    exact ⟨fun i => (none i.1).elim, fun i => (none i.1).elim, fun i => (none i.1).elim⟩

end SkewExistenceAyb.Slab
