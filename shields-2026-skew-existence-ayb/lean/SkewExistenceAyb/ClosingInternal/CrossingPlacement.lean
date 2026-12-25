/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.PositionedCrossing
import SkewExistenceAyb.ClosingInternal.TranslatesClosing
import SkewExistenceAyb.Slab.Cuts

/-!
# Placing the short slab comparisons

On the first step above the head, finish a common preceding tail after the last varying
corner, and finish a common following prefix before the first varying corner. These are
real weak windows: their ends are actual cuts and their masks follow from the retained
upper comparison on their complete squares (`subsec:intermediate-overshoot`).
-/

namespace SkewExistenceAyb.ClosingInternal

open Finset Matrix SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Slab SkewExistenceAyb.Placements SkewExistenceAyb.LastColumn
  SkewExistenceAyb.Forces

section CommonPieces

variable {A : Diagram} {M : ℕ} {hA : IsConnectedSkew A} {hM : span A = M}

/-- On an actual balanced cut window, the retained upper comparison determines both masks. -/
theorem common_piece_masks {s s' n : ℕ} (s0 : 0 < s) (s'0 : 0 < s')
    (before : IsCut A (s - 1)) (before' : IsCut A (s' - 1))
    (after : IsCut A (s + n)) (after' : IsCut A (s' + n))
    (upper : ∀ i j : ℕ, i ≤ j → j ≤ n →
      kernelEntry hA hM (s + i) (s + j) = kernelEntry hA hM (s' + i) (s' + j)) :
    gapS A s n = gapS A s' n ∧ gapP A s n = gapP A s' n := by
  have fit : s + n < M := hM ▸ after.1
  have fit' : s' + n < M := hM ▸ after'.1
  let w : Window hA hM (s - 1) (n + 1) :=
    ⟨by omega, sep_of_isCut hA hM before,
      sep_of_isCut hA hM ((show s + n = s - 1 + (n + 1) by omega) ▸ after)⟩
  let w' : Window hA hM (s' - 1) (n + 1) :=
    ⟨by omega, sep_of_isCut hA hM before',
      sep_of_isCut hA hM ((show s' + n = s' - 1 + (n + 1) by omega) ▸ after')⟩
  have eq (i j : Fin (n + 1)) (ij : i ≤ j) : (wK w - wK w') i j = 0 := by
    rw [Matrix.sub_apply, sub_eq_zero]
    change kernelEntry hA hM (s - 1 + 1 + i.val) (s - 1 + 1 + j.val) =
      kernelEntry hA hM (s' - 1 + 1 + i.val) (s' - 1 + 1 + j.val)
    rw [show s - 1 + 1 = s by omega, show s' - 1 + 1 = s' by omega]
    exact upper _ _ ij (by have := j.isLt; omega)
  have same := masks_eq_of_wK_eq w w' ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (wK_eq_of_corners w w' (c := 0) (D := 1) (φ := 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      (fun i j ij ne => (ne (eq i j ij)).elim)
      (fun i j e _ => sub_eq_zero.1 (eq i j (by rw [Fin.le_def]; omega))))
  constructor
  · have sL : Slab.wS w = gapS A s n := by
      simp only [Slab.wS, gapS, pos_val, show s - 1 + 1 = s by omega]
    have sR : Slab.wS w' = gapS A s' n := by
      simp only [Slab.wS, gapS, pos_val, show s' - 1 + 1 = s' by omega]
    rw [← sL, ← sR]
    exact same.1
  · have pL : wP w = gapP A s n := by
      refine filter_congr fun i _ => ?_
      simp only [pos_val, show s - 1 + 1 = s by omega, and_iff_left_iff_imp]
      exact fun _ e => by have := i.isLt; omega
    have pR : wP w' = gapP A s' n := by
      refine filter_congr fun i _ => ?_
      simp only [pos_val, show s' - 1 + 1 = s' by omega, and_iff_left_iff_imp]
      exact fun _ e => by have := i.isLt; omega
    rw [← pL, ← pR]
    exact same.2

/-- At literal head origins `Y,Y'`, every visible difference in the open slab is a corner
of width `c` whose start is on `D`. -/
def SlabCornersAt {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (Y Y' b c D : ℕ) : Prop :=
  ∀ i j : ℕ, c < i → i ≤ j → j < b →
    kernelEntry hA hM (Y + i) (Y + j) ≠ kernelEntry hA hM (Y' + i) (Y' + j) →
    j = i + c ∧ D ∣ i

/-- Transport the visible corner comparison of actual windows to period coordinates. -/
theorem slabCornersAt_of_windows {Y Y' b c D : ℕ}
    (w : Window hA hM (Y + c) (b - c - 1))
    (w' : Window hA hM (Y' + c) (b - c - 1))
    (vis : CornersOnly w w' c D (c + 1)) : SlabCornersAt hA hM Y Y' b c D := by
  intro i j ic ij jb ne
  let I : Fin (b - c - 1) := ⟨i - (c + 1), by omega⟩
  let J : Fin (b - c - 1) := ⟨j - (c + 1), by omega⟩
  have iv : c + 1 + I.val = i := by dsimp [I]; omega
  have jv : c + 1 + J.val = j := by dsimp [J]; omega
  have nz : (wK w - wK w') I J ≠ 0 := by
    apply sub_ne_zero.mpr
    change kernelEntry hA hM (Y + c + 1 + I.val) (Y + c + 1 + J.val) ≠
      kernelEntry hA hM (Y' + c + 1 + I.val) (Y' + c + 1 + J.val)
    rw [show Y + c + 1 + I.val = Y + i by omega, show Y + c + 1 + J.val = Y + j by omega,
      show Y' + c + 1 + I.val = Y' + i by omega, show Y' + c + 1 + J.val = Y' + j by omega]
    exact ne
  obtain ⟨e, d⟩ := vis I J (by change I.val ≤ J.val; omega) nz
  exact ⟨by omega, iv ▸ d⟩

/-- Cuts of the corner intervals on the actual compared slabs. Only nonzero visible
corners need these cuts. -/
def VaryingCornerCuts {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (Y Y' b c : ℕ) : Prop :=
  ∀ z, c < z → z + c < b →
    kernelEntry hA hM (Y + z) (Y + z + c) ≠ kernelEntry hA hM (Y' + z) (Y' + z + c) →
    IsCut A (Y + z - 1) ∧ IsCut A (Y' + z - 1) ∧
      IsCut A (Y + z + c) ∧ IsCut A (Y' + z + c)

/-- There is one common cut suffix of the open slabs containing every needed incoming
input. Cut after the last differing corner; if none differs, take the full slab. -/
theorem common_slab_suffix {Y Y' b c D : ℕ} (Db : D ∣ b) (cD : c + 1 < D) (Db' : D < b)
    (base : IsCut A (Y + c)) (base' : IsCut A (Y' + c))
    (last : IsCut A (Y + b - 1)) (last' : IsCut A (Y' + b - 1))
    (vis : SlabCornersAt hA hM Y Y' b c D) (real : VaryingCornerCuts hA hM Y Y' b c) :
    ∃ k, c ≤ k ∧ k ≤ b - D + c ∧ IsCut A (Y + k) ∧ IsCut A (Y' + k) ∧
      gapS A (Y + k + 1) (b - k - 2) = gapS A (Y' + k + 1) (b - k - 2) ∧
      gapP A (Y + k + 1) (b - k - 2) = gapP A (Y' + k + 1) (b - k - 2) := by
  classical
  let bad := (range b).filter fun z => c < z ∧ z + c < b ∧
    kernelEntry hA hM (Y + z) (Y + z + c) ≠ kernelEntry hA hM (Y' + z) (Y' + z + c)
  have bound (z : ℕ) (hz : z ∈ bad) : z + c ≤ b - D + c := by
    obtain ⟨_, cz, zb, ne⟩ := mem_filter.1 hz
    have Dz := (vis z (z + c) cz (by omega) zb (by simpa [add_assoc] using ne)).2
    have := Nat.le_of_dvd (show 0 < b - z by omega) (Nat.dvd_sub Db Dz)
    omega
  have choose_cut : ∃ k, c ≤ k ∧ k ≤ b - D + c ∧ IsCut A (Y + k) ∧ IsCut A (Y' + k) ∧
      ∀ z ∈ bad, z + c ≤ k := by
    by_cases live : bad.Nonempty
    · let z := bad.max' live
      have zb := max'_mem bad live
      obtain ⟨_, zc, zlt, ne⟩ := mem_filter.1 zb
      obtain ⟨_, _, cut, cut'⟩ := real z zc zlt ne
      exact ⟨z + c, by omega, bound z zb, by simpa [add_assoc] using cut,
        by simpa [add_assoc] using cut', fun t ht => Nat.add_le_add_right (le_max' _ _ ht) c⟩
    · exact ⟨c, le_rfl, by omega, base, base', fun z hz => (live ⟨z, hz⟩).elim⟩
  obtain ⟨k, ck, kb, cut, cut', no⟩ := choose_cut
  have len : k + 1 + (b - k - 2) = b - 1 := by omega
  refine ⟨k, ck, kb, cut, cut', common_piece_masks (hA := hA) (hM := hM) (by omega) (by omega)
    (by simpa using cut) (by simpa using cut')
    (by rwa [show Y + k + 1 + (b - k - 2) = Y + b - 1 by omega])
    (by rwa [show Y' + k + 1 + (b - k - 2) = Y' + b - 1 by omega]) ?_⟩
  intro i j ij jn
  by_contra ne
  have d := vis (k + 1 + i) (k + 1 + j) (by omega) (by omega) (by omega)
    (by simpa [add_assoc] using ne)
  have hz : k + 1 + i ∈ bad := by
    refine mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega, ?_⟩
    have e : Y + (k + 1 + i) + c = Y + k + 1 + j := by omega
    have e' : Y' + (k + 1 + i) + c = Y' + k + 1 + j := by omega
    rwa [e, e', ← add_assoc Y, ← add_assoc Y']
  have := no _ hz
  omega

/-- The common suffix supplies the actual preceding weak tail at every required depth.
The same fitted tail works simultaneously for all such input columns. -/
theorem seam_tail_of_slab_corners {Y Y' b c D : ℕ} (Db : D ∣ b) (Db' : D < b)
    (base : IsCut A (Y + c)) (base' : IsCut A (Y' + c))
    (last : IsCut A (Y + b - 1)) (last' : IsCut A (Y' + b - 1))
    (vis : SlabCornersAt hA hM Y Y' b c D) (real : VaryingCornerCuts hA hM Y Y' b c) :
    ∀ p, 0 < p → p + c < D → SeamTail A (Y + b) (Y' + b) p := by
  intro p p0 pc
  obtain ⟨k, ck, kb, cut, cut', s, t⟩ :=
    common_slab_suffix Db (by omega) Db' base base' last last' vis real
  let w := b - k - 2
  have len : w + 1 = b - k - 1 := by dsimp [w]; omega
  have one : Y + b - (w + 1) = Y + k + 1 := by omega
  have two : Y' + b - (w + 1) = Y' + k + 1 := by omega
  exact ⟨⟨w, by omega, by omega, by omega, by simpa [one] using cut, by simpa [two] using cut',
    by rwa [one, two], by rwa [one, two]⟩⟩

/-- The common following piece through depth `D-1`: before the first differing corner
there is a true stop on both diagrams. If all corners agree, the terminal slab cut is used. -/
theorem common_slab_prefix {Y Y' b c D : ℕ} (Db' : D < b) (cD : c + 1 < D)
    (base : IsCut A (Y + c)) (base' : IsCut A (Y' + c))
    (last : IsCut A (Y + b - 1)) (last' : IsCut A (Y' + b - 1))
    (vis : SlabCornersAt hA hM Y Y' b c D) (real : VaryingCornerCuts hA hM Y Y' b c) :
    ∃ n, D ≤ n + 1 ∧ n < b ∧ IsCut A (Y + n) ∧ IsCut A (Y' + n) ∧
      gapS A (Y + c + 1) (n - c - 1) = gapS A (Y' + c + 1) (n - c - 1) ∧
      gapP A (Y + c + 1) (n - c - 1) = gapP A (Y' + c + 1) (n - c - 1) := by
  classical
  let bad := (range b).filter fun z => c < z ∧ z + c < b ∧
    kernelEntry hA hM (Y + z) (Y + z + c) ≠ kernelEntry hA hM (Y' + z) (Y' + z + c)
  have choose_cut : ∃ z, D ≤ z ∧ z ≤ b ∧ IsCut A (Y + z - 1) ∧ IsCut A (Y' + z - 1) ∧
      ∀ t ∈ bad, z ≤ t := by
    by_cases live : bad.Nonempty
    · let z := bad.min' live
      have hz := min'_mem bad live
      obtain ⟨_, zc, zb, ne⟩ := mem_filter.1 hz
      have Dz := (vis z (z + c) zc (by omega) zb (by simpa [add_assoc] using ne)).2
      obtain ⟨cut, cut', _, _⟩ := real z zc zb ne
      exact ⟨z, Nat.le_of_dvd (by omega) Dz, by omega, cut, cut', fun t ht => min'_le _ _ ht⟩
    · exact ⟨b, by omega, le_rfl, last, last', fun t ht => (live ⟨t, ht⟩).elim⟩
  obtain ⟨z, dz, zb, cut, cut', no⟩ := choose_cut
  let n := z - 1
  have len : c + 1 + (n - c - 1) = n := by dsimp [n]; omega
  have cut₁ : IsCut A (Y + n) := by
    rwa [show Y + n = Y + z - 1 by dsimp [n]; omega]
  have cut₂ : IsCut A (Y' + n) := by
    rwa [show Y' + n = Y' + z - 1 by dsimp [n]; omega]
  refine ⟨n, by dsimp [n]; omega, by dsimp [n]; omega, cut₁, cut₂,
    common_piece_masks (hA := hA) (hM := hM) (by omega) (by omega)
      (by simpa using base) (by simpa using base')
      (by rwa [show Y + c + 1 + (n - c - 1) = Y + n by omega])
      (by rwa [show Y' + c + 1 + (n - c - 1) = Y' + n by omega]) ?_⟩
  intro i j ij jn
  by_contra ne
  have d := vis (c + 1 + i) (c + 1 + j) (by omega) (by omega) (by omega)
    (by simpa [add_assoc] using ne)
  have hz : c + 1 + i ∈ bad := by
    refine mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega, ?_⟩
    have e : Y + (c + 1 + i) + c = Y + c + 1 + j := by omega
    have e' : Y' + (c + 1 + i) + c = Y' + c + 1 + j := by omega
    rwa [e, e', ← add_assoc Y, ← add_assoc Y']
  have := no _ hz
  dsimp [n] at jn
  omega

/-- Geometry and the retained visible comparison for a pair of actual slabs. -/
structure PlacedSlabs {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (Y Y' b c D : ℕ) : Prop where
  /-- The real cut after the moving head. -/
  after : IsCut A (Y + c)
  /-- The real cut after the reference head. -/
  after' : IsCut A (Y' + c)
  /-- The end of the moving slab. -/
  stop : IsCut A (Y + b - 1)
  /-- The end of the reference slab. -/
  stop' : IsCut A (Y' + b - 1)
  /-- Only aligned corners can vary on the retained triangle. -/
  visible : SlabCornersAt hA hM Y Y' b c D
  /-- Each varying corner interval has the two actual cuts on both copies. -/
  corners : VaryingCornerCuts hA hM Y Y' b c

/-- The actual preceding tail, for either orientation of a fitted seam. -/
theorem PlacedSlabs.seamTail {Y Y' b c D : ℕ} (P : PlacedSlabs hA hM Y Y' b c D)
    (Db : D ∣ b) (proper : D < b) {p : ℕ} (p0 : 0 < p) (pc : p + c < D) :
    SeamTail A (Y + b) (Y' + b) p :=
  seam_tail_of_slab_corners Db proper P.after P.after' P.stop P.stop' P.visible P.corners p p0 pc

/-- The retained corner comparison forces the actual cuts on both sides of every varying
interval, by applying the common corner-cut theorem to each of the compared slabs. -/
theorem PlacedSlabs.of_windows {Y Y' b c D : ℕ} (cb : c + 1 < b) (cD : c < D)
    (after : IsCut A (Y + c)) (after' : IsCut A (Y' + c))
    (stop : IsCut A (Y + b - 1)) (stop' : IsCut A (Y' + b - 1))
    (vis : CornersOnly (openSlabWindow hA hM after stop cb)
      (openSlabWindow hA hM after' stop' cb) c D (c + 1)) : PlacedSlabs hA hM Y Y' b c D := by
  have grid := slabCornersAt_of_windows _ _ vis
  refine ⟨after, after', stop, stop', grid, ?_⟩
  intro z cz zb ne
  obtain ⟨_, dz⟩ := grid z (z + c) cz (by omega) zb (by simpa [add_assoc] using ne)
  let w := openSlabWindow hA hM after stop cb
  let w' := openSlabWindow hA hM after' stop' cb
  let i : Fin (b - c - 1) := ⟨z - (c + 1), by omega⟩
  let j : Fin (b - c - 1) := ⟨z + c - (c + 1), by omega⟩
  have iv : c + 1 + i.val = z := by dsimp [i]; omega
  have jv : c + 1 + j.val = z + c := by dsimp [j]; omega
  have nz : wK w i j ≠ wK w' i j := by
    change kernelEntry hA hM (Y + c + 1 + i.val) (Y + c + 1 + j.val) ≠
      kernelEntry hA hM (Y' + c + 1 + i.val) (Y' + c + 1 + j.val)
    simpa [add_assoc, show c + (1 + i.val) = z by omega,
      show c + (1 + j.val) = z + c by omega] using ne
  have self {s : ℕ} (w : Window hA hM s (b - c - 1)) : CornersOnly w w c D (c + 1) := by
    intro i j ij ne
    exact (ne (sub_self _)).elim
  have rev : CornersOnly w' w c D (c + 1) := by
    intro i j ij ne
    exact vis i j ij (fun e => ne (sub_eq_zero.2 (sub_eq_zero.1 e).symm))
  have stop₁ : IsCut A (Y + c + (b - c - 1)) := by
    rwa [show Y + c + (b - c - 1) = Y + b - 1 by omega]
  have stop₂ : IsCut A (Y' + c + (b - c - 1)) := by
    rwa [show Y' + c + (b - c - 1) = Y' + b - 1 by omega]
  have units : CommonUnits hA hA (b - c - 1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨l₁, r₁⟩ := corner_cuts w w' units cD vis after stop₁ after' stop₂
    (by omega) (iv.symm ▸ dz) nz w (self w) rev after stop₁
  obtain ⟨l₂, r₂⟩ := corner_cuts w w' units cD vis after stop₁ after' stop₂
    (by omega) (iv.symm ▸ dz) nz w' vis (self w') after' stop₂
  exact ⟨(show Y + c + i.val = Y + z - 1 by omega) ▸ l₁,
    (show Y' + c + i.val = Y' + z - 1 by omega) ▸ l₂,
    (show Y + c + 1 + j.val = Y + z + c by omega) ▸ r₁,
    (show Y' + c + 1 + j.val = Y' + z + c by omega) ▸ r₂⟩

/-- A shorter aligned window inherits the agreed masks of a longer one. It ends at a
cut on the moving domain whenever it ends at a cut on the reference domain. -/
theorem aligned_substop (hA : IsConnectedSkew A) {s s' n m : ℕ} (nm : n ≤ m)
    (s0 : 0 < s) (s'0 : 0 < s')
    (bf : IsCut A (s - 1)) (bf' : IsCut A (s' - 1))
    (af : IsCut A (s + m)) (af' : IsCut A (s' + m))
    (S : gapS A s m = gapS A s' m) (P : gapP A s m = gapP A s' m)
    (stop : IsCut A (s' + n)) :
    IsCut A (s + n) ∧ gapS A s n = gapS A s' n ∧ gapP A s n = gapP A s' n := by
  let i : Fin (m + 1) := ⟨n, by omega⟩
  have st := (gapMask_isStop_iff hA s'0 bf' af' i).2 stop
  have st' : (gapMask hA s0 bf af).IsStop i := by
    change ((gapS A s m).filter (· ≤ i)).card = ((gapP A s m).filter (· ≤ i)).card
    rw [S, P]
    exact st
  refine ⟨(gapMask_isStop_iff hA s0 bf af i).1 st', ?_, ?_⟩
  · ext j
    let j' : Fin (m + 1) := ⟨j.val, by have := j.isLt; omega⟩
    simpa only [gapS, mem_filter, mem_univ, true_and] using (Finset.ext_iff.1 S j')
  · ext j
    let j' : Fin (m + 1) := ⟨j.val, by have := j.isLt; omega⟩
    simpa only [gapP, mem_filter, mem_univ, true_and] using (Finset.ext_iff.1 P j')

/-- The two actual continuations stop at a single relative position. A reference stop on the
shorter prefix propagates to the longer one by equality of its masks through that position. -/
theorem synchronized_prefix {Y Y' b c D : ℕ}
    (one : PlacedSlabs hA hM Y 0 b c D) (two : PlacedSlabs hA hM Y' 0 b c D)
    (proper : D < b) (margin : c + 1 < D) :
    ∃ n, D ≤ n + 1 ∧ c < n ∧ IsCut A n ∧ IsCut A (Y + n) ∧ IsCut A (Y' + n) ∧
      (gapS A (Y + c + 1) (n - c - 1) = gapS A (c + 1) (n - c - 1) ∧
        gapP A (Y + c + 1) (n - c - 1) = gapP A (c + 1) (n - c - 1)) ∧
      (gapS A (Y' + c + 1) (n - c - 1) = gapS A (c + 1) (n - c - 1) ∧
        gapP A (Y' + c + 1) (n - c - 1) = gapP A (c + 1) (n - c - 1)) := by
  obtain ⟨n, nD, _, yn, zero, sn, pn⟩ := common_slab_prefix proper margin one.after one.after'
    one.stop one.stop' one.visible one.corners
  obtain ⟨m, mD, _, ym, zero', sm, pm⟩ := common_slab_prefix proper margin two.after two.after'
    two.stop two.stop' two.visible two.corners
  simp only [zero_add] at zero zero' sn pn sm pm
  have short {Z n m : ℕ} (P : PlacedSlabs hA hM Z 0 b c D) (cn : c < n) (nm : n ≤ m)
      (stop : IsCut A (Z + m)) (initStop : IsCut A m) (initSmall : IsCut A n)
      (s : gapS A (Z + c + 1) (m - c - 1) = gapS A (c + 1) (m - c - 1))
      (p : gapP A (Z + c + 1) (m - c - 1) = gapP A (c + 1) (m - c - 1)) :
      IsCut A (Z + n) ∧ gapS A (Z + c + 1) (n - c - 1) = gapS A (c + 1) (n - c - 1) ∧
        gapP A (Z + c + 1) (n - c - 1) = gapP A (c + 1) (n - c - 1) := by
    have l₁ : Z + c + 1 + (m - c - 1) = Z + m := by omega
    have l₂ : c + 1 + (m - c - 1) = m := by omega
    have l₃ : c + 1 + (n - c - 1) = n := by omega
    obtain ⟨e, s', p'⟩ := aligned_substop hA (by omega : n - c - 1 ≤ m - c - 1)
      (by omega) (by omega) (by simpa using P.after) (by simpa using P.after')
      (l₁.symm ▸ stop) (l₂.symm ▸ initStop) s p (l₃.symm ▸ initSmall)
    exact ⟨(show Z + c + 1 + (n - c - 1) = Z + n by omega) ▸ e, s', p'⟩
  by_cases nm : n ≤ m
  · obtain ⟨cut, s, p⟩ := short two (by omega) nm ym zero' zero sm pm
    exact ⟨n, nD, by omega, zero, yn, cut, ⟨sn, pn⟩, ⟨s, p⟩⟩
  · obtain ⟨cut, s, p⟩ := short one (by omega) (by omega) yn zero zero' sn pn
    exact ⟨m, mD, by omega, zero', cut, ym, ⟨s, p⟩, ⟨sm, pm⟩⟩

/-- The physical slabs touching the two actual copies of the head. The preceding pair is at
`Y-b` and `Y'-b`; the following comparisons use the literal first-slab reference. -/
structure PlacedSeam {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (Y Y' b c D : ℕ) : Prop where
  /-- There is a preceding period on the first placement. -/
  low : b ≤ Y
  /-- There is a preceding period on the second placement. -/
  low' : b ≤ Y'
  /-- The two preceding slabs on the actual diagram. -/
  preceding : PlacedSlabs hA hM (Y - b) (Y' - b) b c D
  /-- The first following slab agrees up to its allowed corners with the initial slab. -/
  following : PlacedSlabs hA hM Y 0 b c D
  /-- The second following slab agrees up to its allowed corners with the initial slab. -/
  following' : PlacedSlabs hA hM Y' 0 b c D
  /-- The retained comparison for the first head. -/
  visible : ∀ i j : ℕ, 0 < i → i ≤ j → j < c →
    kernelEntry hA hM (Y + i) (Y + j) = kernelEntry hA hM i j
  /-- The retained comparison for the second head. -/
  visible' : ∀ i j : ℕ, 0 < i → i ≤ j → j < c →
    kernelEntry hA hM (Y' + i) (Y' + j) = kernelEntry hA hM i j

/-- Derive the fitted seam solves: a synchronized common following prefix and the
common preceding suffix at every needed depth. -/
theorem PlacedSeam.headPair {Y Y' b c D : ℕ} (P : PlacedSeam hA hM Y Y' b c D)
    (Db : D ∣ b) (proper : D < b) (margin : c + 1 < D) :
    SeamHeadPair hA hM Y Y' c D := by
  obtain ⟨n, nD, cn, initialStop, stop, stop', ⟨s, p⟩, ⟨s', p'⟩⟩ :=
    synchronized_prefix P.following P.following' proper margin
  have e : Y - b + b = Y := Nat.sub_add_cancel P.low
  have e' : Y' - b + b = Y' := Nat.sub_add_cancel P.low'
  have head : SeamHead hA hM Y c n := ⟨by have := P.low; omega,
    by simpa [e] using P.preceding.stop, P.following.after, stop, hM ▸ stop.1, s, p, P.visible⟩
  have head' : SeamHead hA hM Y' c n := ⟨by have := P.low'; omega,
    by simpa [e'] using P.preceding.stop', P.following'.after, stop', hM ▸ stop'.1,
    s', p', P.visible'⟩
  exact ⟨by simpa using P.following.after', ⟨n, cn.le, nD, initialStop, head, head'⟩,
    fun a a0 aD => by simpa [e, e'] using P.preceding.seamTail Db proper a0 aD⟩

end CommonPieces

section SiteAssembly

variable {F G : Diagram} {l b c D H : ℕ} {h : Coequal F G l}
  {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {ι : Type*} {r : ι → ℕ → HField}

/-- The relative visible comparison has the same support on the physical cut squares. -/
theorem PlacedSlabs.physical {P : ℕ} (s : PlacedSlabs h.left h.span_left (H + P) P b c D)
    (cb : c + 1 < b) (cover : CoversSlabPair h H P b c D r) : PhysicalSlabPair h H P b c D r := by
  refine PhysicalSlabPair.of_cuts h cb s.after s.stop s.after' s.stop' ?_ cover
  intro i j ij diff
  have e : kernelEntry h.left h.span_left (H + P + c + 1 + i.val) (H + P + c + 1 + j.val) ≠
      kernelEntry h.left h.span_left (P + c + 1 + i.val) (P + c + 1 + j.val) :=
    sub_ne_zero.mp diff
  have ij' : i.val ≤ j.val := ij
  have jb := j.isLt
  obtain ⟨eq, dvd⟩ := s.visible (c + 1 + i.val) (c + 1 + j.val)
    (by omega) (by omega) (by omega) (by simpa [add_assoc] using e)
  exact ⟨by omega, dvd⟩

/-- In the unit-margin case the moved second arm has nonnegative upper reach. No incoming
tail or following continuation is used at a head: a preclosing column agrees by the
retained upper comparison, and the closing column is read from the actual response. -/
theorem unit_margin_arm_depths (h : Coequal F G l) (Db : D ∣ b) (eqD : D = c + 1)
    (fit : H + 3 * b + c ≤ l)
    (first : PhysicalSlabPair h H 0 b c D r) (second : PhysicalSlabPair h H b b c D r)
    (cut₁ : IsCut F (H + b - 1)) (cut₁' : IsCut F (b - 1))
    (cut₂ : IsCut F (H + 2 * b - 1)) (cut₂' : IsCut F (2 * b - 1))
    (after : IsCut F (H + b + c)) (after' : IsCut F (b + c))
    (visible : ∀ i j : ℕ, 0 < i → i ≤ j → j < c →
      kernelEntry h.left h.span_left (H + b + i) (H + b + j) = kernelEntry h.left h.span_left i j)
    (visible' : ∀ i j : ℕ, 0 < i → i ≤ j → j < c →
      kernelEntry h.left h.span_left (b + i) (b + j) = kernelEntry h.left h.span_left i j)
    (cover : CoversSeamHeads h.left h.span_left (H + b) b c D r) :
    ∀ i j a : ℕ, c < i → i < 2 * b → c < j → j ≤ i + c → i + c = j + a →
      a < D → ¬D ∣ i → originDiff h h hr hr H 0 i j ≠ 0 → SlabArmDepths r D i a := by
  intro i j a ci ib cj ji ha aD off ne
  have ij : i ≤ j := by omega
  have toKernel (x y : ℕ) (yl : y ≤ l) :
      (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kernelEntry h.left h.span_left x y := by
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - y) = _
    unfold cint kernelEntry
    rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - y).toNat = l - y by omega]
  have nonzero : kernelEntry h.left h.span_left (H + i) (H + j) ≠
      kernelEntry h.left h.span_left i j := by
    unfold originDiff at ne
    rw [Nat.cast_zero, zero_add, zero_add, ← Nat.cast_add, ← Nat.cast_add,
      toKernel _ _ (by omega), toKernel _ _ (by omega), sub_ne_zero] at ne
    exact ne
  have outside {k : ℕ} (cut : IsCut F (H + k)) (cut' : IsCut F k)
      (ik : i ≤ k) (kj : k < j) : False :=
    nonzero ((cM_eq_zero_of_cut h.left h.span_left cut (by omega) (by omega) (by omega)).trans
      (cM_eq_zero_of_cut h.left h.span_left cut' ik kj (by omega)).symm)
  have hb : 0 < b := by omega
  by_cases il : i < b
  · by_cases jl : j < b
    · exact slab_pair_depths h (dvd_zero D) first.moving first.reference first.corners first.covers
        (by omega) (by omega) (by omega) (by omega) ha aD nonzero
    · exact (outside (by simpa [Nat.add_sub_assoc hb] using cut₁) cut₁' (by omega) (by omega)).elim
  have bi : b < i := (by
    by_contra bi
    have e : i = b := by omega
    exact off (e ▸ Db))
  by_cases jHead : j ≤ b + c
  · have i₀ : 0 < i - b := by omega
    by_cases pre : j < b + c
    · exfalso
      apply nonzero
      have x := visible (i - b) (j - b) i₀ (by omega) (by omega)
      have y := visible' (i - b) (j - b) i₀ (by omega) (by omega)
      rw [show H + b + (i - b) = H + i by omega, show H + b + (j - b) = H + j by omega] at x
      rw [show b + (i - b) = i by omega, show b + (j - b) = j by omega] at y
      exact x.trans y.symm
    have jc : j = b + c := by omega
    have alpha : i % D = i - b := by
      conv_lhs => rw [show i = b + (i - b) by omega]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd Db, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    have ea : a = i - b := by omega
    unfold SlabArmDepths
    rw [alpha, ea]
    refine ⟨le_rfl, fun _ => ?_, by simp⟩
    obtain ⟨yes, yes'⟩ := cover _ i₀ (by omega)
    by_contra none
    have left : kernelEntry h.left h.span_left (H + b + (i - b)) (H + b + c) =
      kernelEntry h.left h.span_left (i - b) c := by_contra fun n => none (yes n)
    have right : kernelEntry h.left h.span_left (b + (i - b)) (b + c) =
      kernelEntry h.left h.span_left (i - b) c := by_contra fun n => none (yes' n)
    have equal := left.trans right.symm
    rw [show H + b + (i - b) = H + i by omega, show b + (i - b) = i by omega] at equal
    exact nonzero (by simpa [jc, add_assoc] using equal)
  by_cases jl : j < 2 * b
  · have iSlab : b + c < i := by
      by_contra n
      exact outside (by simpa [add_assoc] using after) after' (by omega) (by omega)
    exact slab_pair_depths h Db second.moving second.reference second.corners second.covers
      iSlab (by omega) (by omega) (by omega) ha aD nonzero
  · exact (outside (by simpa [Nat.add_sub_assoc (show 1 ≤ 2 * b by omega)] using cut₂)
      cut₂' (by omega) (by omega)).elim

/-- The actual slabs and the intervening head compared with those of the reference placement.
The wide seam requests actual weak pieces in both orientations. The unit margin requests only
the retained entries of the head; there is no unseen one-position continuation. -/
structure FittedSlabReference {F G : Diagram} {l : ℕ} (h : Coequal F G l)
    (H b c D : ℕ) {ι : Type*} (r : ι → ℕ → HField) : Prop where
  /-- The first pair of actual slabs. -/
  first : PlacedSlabs h.left h.span_left (H + 0) 0 b c D
  /-- The second pair of actual slabs. -/
  second : PlacedSlabs h.left h.span_left (H + b) b b c D
  /-- The measured columns in the first pair of slabs. -/
  firstCover : CoversSlabPair h H 0 b c D r
  /-- The measured columns in the second pair of slabs. -/
  secondCover : CoversSlabPair h H b b c D r
  /-- The measured columns at the intervening head. -/
  headCover : CoversSeamHeads h.left h.span_left (H + b) b c D r
  /-- The measured columns at the intervening head, in the turned domain. -/
  turnCover : CoversSeamHeads h.rot.left h.rot.span_left (l - (H + b + c)) (l - (b + c)) c D r
  /-- The two orientations of the actual seam with a nonempty continuation range. -/
  seam : c + 1 < D → PlacedSeam h.left h.span_left (H + b) b b c D ∧
    PlacedSeam h.rot.left h.rot.span_left (l - (H + b + c)) (l - (b + c)) b c D
  /-- At unit margin, comparison with the initial head suffices on the retained entries. -/
  unitMargin : D = c + 1 → ∀ i j, 0 < i → i ≤ j → j < c →
    kernelEntry h.left h.span_left (H + b + i) (H + b + j) = kernelEntry h.left h.span_left i j ∧
    kernelEntry h.left h.span_left (b + i) (b + j) = kernelEntry h.left h.span_left i j

/-- Produce the actual positioned equation after deriving the common preceding and following
pieces from the retained slab comparisons. -/
theorem positioned_site_of_placed_slabs {d D' x : ℕ} [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c 0 Q) (data : BoundaryRowData h h hr hr b c D Q)
    (slabs : SlabsAgree (h.board 0 hr) (h.board 0 hr) b c)
    (cD : c < D) (Db : D ∣ b) (proper : D < b)
    (fit : H + 3 * b + c ≤ l) (Hb : b ∣ H) (Dx : D ∣ x) (cx : c < x) (xb : x < b)
    (placed : FittedSlabReference h H b c D r) (site : ι)
    (response : ∀ j < D,
      r site j = kernelEntry h.left h.span_left (H + x + j) (H + x + c) -
        kernelEntry h.left h.span_left (x + j) (x + c)) :
    PositionedSite c 0 D D' Q x r site := by
  have first := placed.first.physical (by omega : c + 1 < b) placed.firstCover
  have second := placed.second.physical (by omega : c + 1 < b) placed.secondCover
  by_cases wide : c + 1 < D
  · obtain ⟨s, t⟩ := placed.seam wide
    exact actual_initial_slab_site hQ data slabs cD Db proper fit Hb Dx cx xb first second
      (s.headPair Db proper wide) (t.headPair Db proper wide) placed.headCover placed.turnCover
      site response
  have eqD : D = c + 1 := by omega
  have S : Slab.Initial.SlabDomains h h hr hr b c D b (H + c) c Q := by
    refine ⟨data.cuts, data.cuts', ⟨fun k hk => data.units.left k (by omega),
      fun k hk => data.units.right k (by omega)⟩, data.reads, data.reads', slabs, data.long,
      data.strips, by omega, le_rfl, by omega, by omega, by omega, by omega⟩
  refine positioned_initial_reference_site hQ S cD Db proper xb Dx cx (by omega) fit
    ((ZMod.natCast_eq_zero_iff _ _).2 Hb) site ?_ ?_
  · intro j jD
    have ent (x y : ℕ) (yl : y ≤ l) :
        (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kernelEntry h.left h.span_left x y := by
      change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - y) = _
      unfold cint kernelEntry
      rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - y).toNat = l - y by omega]
    rw [response j jD, originDiff, Nat.cast_zero, zero_add, zero_add,
      ← Nat.cast_add, ← Nat.cast_add, ent _ _ (by omega), ent _ _ (by omega),
      ← add_assoc, ← add_assoc]
  · refine unit_margin_arm_depths h Db eqD fit first second
      (by simpa using placed.first.stop) (by simpa using placed.first.stop')
      (by simpa [two_mul, add_assoc] using placed.second.stop)
      (by simpa [two_mul] using placed.second.stop') placed.second.after placed.second.after'
      (fun i j i0 ij jc => (placed.unitMargin eqD i j i0 ij jc).1)
      (fun i j i0 ij jc => (placed.unitMargin eqD i j i0 ij jc).2) placed.headCover

end SiteAssembly

section TwoInputs

/-- Physical data of the two windows in one orientation. When `D=c+1`, only the head
itself is needed; the following-slab premise is used at positive margin only. -/
structure HeadWindowFrames {F G : Diagram} {l : ℕ} (h : Coequal F G l)
    (b c D N q q' : ℕ) : Prop where
  /-- Actual cuts of the chart. -/
  cuts : HeadCuts F l b c
  /-- Aligned first origin. -/
  phase : ((q + 1 : ℕ) : ZMod b) = 0
  /-- Aligned second origin. -/
  phase' : ((q' + 1 : ℕ) : ZMod b) = 0
  /-- Left collar of the first window. -/
  low : 8 * b ≤ q
  /-- Left collar of the second window. -/
  low' : 8 * b ≤ q'
  /-- Right collar of the first window. -/
  room : q + N * b + 8 * b + c < l
  /-- Right collar of the second window. -/
  room' : q' + N * b + 8 * b + c < l
  /-- The retained visible comparisons of the first window. -/
  visible : HeadsAgainstInitial h.left h.span_left b c D N q
  /-- The retained visible comparisons of the second window. -/
  visible' : HeadsAgainstInitial h.left h.span_left b c D N q'
  /-- Actual following slabs for heads in either window, compared to the initial slab. -/
  following : c + 1 < D → ∀ a, a = q ∨ a = q' → ∀ H, b ∣ H → a + 1 ≤ H + 8 * b →
    H < a + 1 + (N * b + 8 * b) → PlacedSlabs h.left h.span_left H 0 b c D

/-- A family member is an actual varying slab column, in its own orientation.
The position and the response coefficients are read in that physical placement. -/
def SlabReferenceAt {F G : Diagram} {l : ℕ} (h : Coequal F G l)
    (b c D x : ℕ) {ι : Type*} (r : ι → ℕ → HField) (site : ι) : Prop :=
  ∃ H, H + 3 * b + c ≤ l ∧ b ∣ H ∧ FittedSlabReference h H b c D r ∧
    ∀ j < D, r site j = kernelEntry h.left h.span_left (H + x + j) (H + x + c) -
      kernelEntry h.left h.span_left (x + j) (x + c)

private theorem windows_of_zero_responses {F G : Diagram} {l b c D N q q' : ℕ} [NeZero b]
    {h : Coequal F G l} {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
    {ι : Type*} {r : ι → ℕ → HField} (cD : c < D) (proper : D < b)
    (w : HeadWindowFrames h b c D N q q') (cover : CoversReferenceWindows h b c D N q q' r)
    (zero : ∀ i j, 0 < j → j < D → r i j = 0) :
    RowsVanish (Near b N) b c (winDiff h h hr hr q q') D ∧
      CrossingClosing (Near b N) b c (winDiff h h hr hr q q') D := by
  have close (a : ℕ) (which : a = q ∨ a = q') (H : ℕ) (Hb : b ∣ H) (lo : a + 1 ≤ H + 8 * b)
      (hi : H < a + 1 + (N * b + 8 * b)) (i : ℕ) (i0 : 0 < i) (iD : i < D) :
      kernelEntry h.left h.span_left (H + i) (H + c) = kernelEntry h.left h.span_left i c := by
    obtain ⟨u, link⟩ := cover a which H Hb lo hi
    exact sub_eq_zero.1 ((link i i0 iD).symm.trans (zero u i i0 iD))
  by_cases margin : c + 1 < D
  · have cont (a : ℕ) (which : a = q ∨ a = q') (H : ℕ) (Hb : b ∣ H)
        (lo : a + 1 ≤ H + 8 * b) (hi : H < a + 1 + (N * b + 8 * b)) :
        HeadContinuation F H c D := by
      have P := w.following margin a which H Hb lo hi
      obtain ⟨n, nD, _, hstop, stop, s, p⟩ := common_slab_prefix proper margin P.after P.after'
        P.stop P.stop' P.visible P.corners
      exact ⟨n, nD, hstop.1, hstop, by simpa using stop, by simpa using s, by simpa using p⟩
    exact window_crossing_of_reference cD proper w.cuts w.phase w.phase' w.low w.low' w.room w.room'
      w.visible w.visible' (cont q (Or.inl rfl)) (cont q' (Or.inr rfl)) close
  have unit : D = c + 1 := by omega
  have one : HeadsClosing h.left h.span_left b c N q := by
    intro H Hb lo hi i i0 ic
    exact close q (Or.inl rfl) H Hb lo hi i i0 (by omega)
  have two : HeadsClosing h.left h.span_left b c N q' := by
    intro H Hb lo hi i i0 ic
    exact close q' (Or.inr rfl) H Hb lo hi i i0 (by omega)
  exact ⟨rowsVanish_of_upper w.cuts (Nat.pos_of_ne_zero (NeZero.ne b))
      w.phase w.phase' w.low w.low' w.room w.room'
      (headsUpper_of_closing cD w.visible one) (headsUpper_of_closing cD w.visible' two)
      (fun _ _ _ ic iD _ _ => by omega),
    crossingClosing_of_le (by rw [Nat.mod_eq_of_lt cD, unit])⟩

/-- Both real translate windows from the measured step and the physical comparisons.
The positioned rows of the slab sites are produced here, in both orientations, before
confinement on the common family. The actual rotated origins are used for the turned
output. -/
theorem actual_crossings_from_placed_slabs {F G : Diagram} {l b c d D D' N q q' : ℕ} [NeZero b]
    {h : Coequal F G l} {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
    {Q : ℕ → ZMod b → HField} {Head Forward Reverse : Type*}
    {x : Forward → ℕ} {x' : Reverse → ℕ} {r : Head ⊕ (Forward ⊕ Reverse) → ℕ → HField}
    (hQ : SlabLists b d c 0 Q) (cD : c < D) (proper : D < b)
    (step : SlabStep b d c 0 Q D) (DD' : D ∣ D')
    (data : BoundaryRowData h h hr hr b c D Q)
    (slabs : SlabsAgree (h.board 0 hr) (h.board 0 hr) b c)
    (dataT : BoundaryRowData h.rot h.rot (reach_rot hr) (reach_rot hr) b c D (fun u s => -Q u s))
    (slabsT : SlabsAgree (h.rot.board 0 (reach_rot hr)) (h.rot.board 0 (reach_rot hr)) b c)
    (head : ∀ i, BoundarySite c 0 D Q r (.inl i))
    (column : ∀ i, D ∣ x i ∧ c < x i ∧ x i < b)
    (column' : ∀ i, D ∣ x' i ∧ c < x' i ∧ x' i < b)
    (forward : ∀ i, SlabReferenceAt h b c D (x i) r (.inr (.inl i)))
    (reverse : ∀ i, SlabReferenceAt h.rot b c D (x' i) r (.inr (.inr i)))
    (w : HeadWindowFrames h b c D N q q')
    (cover : CoversReferenceWindows h b c D N q q' (fun i => r (.inl i)))
    (fit : q + (c + N * b) + 2 ≤ l) (fit' : q' + (c + N * b) + 2 ≤ l)
    (wT : HeadWindowFrames h.rot b c D N (l - (q + (c + N * b) + 2))
      (l - (q' + (c + N * b) + 2)))
    (coverT : CoversReferenceWindows h.rot b c D N (l - (q + (c + N * b) + 2))
      (l - (q' + (c + N * b) + 2)) (fun i => r (.inl i))) :
    (RowsVanish (Near b N) b c (winDiff h h hr hr q q') D ∧
      CrossingClosing (Near b N) b c (winDiff h h hr hr q q') D) ∧
    (RowsVanish (Near b N) b c (turned (c + N * b) (winDiff h h hr hr q q')) D ∧
      CrossingClosing (Near b N) b c (turned (c + N * b) (winDiff h h hr hr q q')) D) := by
  have Db := (step.dvd hQ.d_dvd).2
  have slab (i : Forward ⊕ Reverse) : PositionedSite c 0 D D' Q (Sum.elim x x' i) r (.inr i) := by
    cases i with
    | inl i =>
      obtain ⟨H, room, Hb, placed, response⟩ := forward i
      obtain ⟨Dx, cx, xb⟩ := column i
      exact positioned_site_of_placed_slabs hQ data slabs cD Db proper room Hb Dx cx xb placed
        (.inr (.inl i)) response
    | inr i =>
      obtain ⟨H, room, Hb, placed, response⟩ := reverse i
      obtain ⟨Dx, cx, xb⟩ := column' i
      exact positioned_site_of_negative_lists
        (positioned_site_of_placed_slabs hQ.neg dataT slabsT cD Db proper room Hb Dx cx xb placed
          (.inr (.inr i)) response)
  have grid (i : Forward ⊕ Reverse) : D ∣ Sum.elim x x' i := by
    cases i with
    | inl i => exact (column i).1
    | inr i => exact (column' i).1
  have priv (i : Forward ⊕ Reverse) : ((Sum.elim x x' i : ℕ) : ZMod b) ≠ 0 := by
    have bounds : 0 < Sum.elim x x' i ∧ Sum.elim x x' i < b := by
      cases i with
      | inl i => exact ⟨Nat.zero_lt_of_lt (column i).2.1, (column i).2.2⟩
      | inr i => exact ⟨Nat.zero_lt_of_lt (column' i).2.1, (column' i).2.2⟩
    intro z
    have dvd := (ZMod.natCast_eq_zero_iff _ _).1 z
    exact (not_le_of_gt bounds.2) (Nat.le_of_dvd bounds.1 dvd)
  have zero := mixed_reference_confine hQ cD step DD' head slab grid priv
  exact ⟨windows_of_zero_responses cD proper w cover (fun i => zero (.inl i)),
    turned_window_crossing_of_reference fit fit'
      (windows_of_zero_responses cD proper wT coverT (fun i => zero (.inl i)))⟩

end TwoInputs

end SkewExistenceAyb.ClosingInternal
