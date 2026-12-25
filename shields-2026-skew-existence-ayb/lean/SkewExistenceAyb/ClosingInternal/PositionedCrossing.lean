/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.CrossingSolve
import SkewExistenceAyb.Slab.Initial.Row

/-!
# Positioned slab equations against the initial reference

The compared slab windows start after the true after-cuts of the head and the initial head.
For `c < D`, every first term above grade `k` has reach strictly larger than `c`, so the
high-grade condition of the positioned equation follows from the upper comparison, including
when an actual input comes from outside the initial domain. The second arm is read in the
physical slabs or across the real intervening head.
-/

namespace SkewExistenceAyb.ClosingInternal

open Finset Matrix SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.LastColumn
  SkewExistenceAyb.Forces

/-- The two lengths of an adjusted short difference, with actual responses at the two
positive lengths. The first length is the least residue of the row. -/
def SlabArmDepths {ι : Type*} (r : ι → ℕ → HField) (D i a : ℕ) : Prop :=
  i % D ≤ a ∧ (0 < i % D → ∃ v, r v (i % D) ≠ 0) ∧
    (0 < a - i % D → ∃ v, r v (a - i % D) ≠ 0)

private theorem arm_depths_residues {b D x k u i : ℕ} [NeZero b] {s : ZMod b}
    {ι : Type*} {r : ι → ℕ → HField} (Db : D ∣ b) (Dx : D ∣ x) (D0 : 0 < D)
    (kD : k < D) (uk : u ≤ k) (phase : (i : ZMod b) = s + (x : ZMod b) + k)
    (depth : SlabArmDepths r D i (k - u)) :
    (s + (k : ZMod b)).val % D + (-s - (u : ZMod b)).val % D = k - u ∧
    (0 < (s + (k : ZMod b)).val % D → ∃ v, r v ((s + (k : ZMod b)).val % D) ≠ 0) ∧
    (0 < (-s - (u : ZMod b)).val % D → ∃ v, r v ((-s - (u : ZMod b)).val % D) ≠ 0) := by
  let π := ZMod.castHom Db (ZMod D)
  have πval (v : ZMod b) : ((v.val : ℕ) : ZMod D) = π v := by
    conv_rhs => rw [← ZMod.natCast_zmod_val v]
    rw [map_natCast]
  have πx : (x : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 Dx
  have πi : (i : ZMod D) = π s + k := by
    have e := congrArg π phase
    rwa [map_natCast, map_add, map_add, map_natCast, map_natCast, πx, add_zero] at e
  have first : (s + (k : ZMod b)).val % D = i % D := by
    refine (CharP.natCast_eq_natCast (ZMod D) D).1 ?_
    rw [πval, map_add, map_natCast, πi]
  have second : (-s - (u : ZMod b)).val % D = k - u - i % D := by
    have e : (((-s - (u : ZMod b)).val : ℕ) : ZMod D) = ((k - u - i % D : ℕ) : ZMod D) := by
      rw [πval, map_sub, map_neg, map_natCast, Nat.cast_sub depth.1, Nat.cast_sub uk,
        ZMod.natCast_mod, πi]
      ring
    exact Eq.trans ((CharP.natCast_eq_natCast (ZMod D) D).1 e) (Nat.mod_eq_of_lt (by omega))
  rw [first, second]
  exact ⟨by have := depth.1; omega, depth.2.1, depth.2.2⟩

section Equation

variable {F G : Diagram} {l b c d D D' n : ℕ} [NeZero b] {h : Coequal F G l}
  {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {Q : ℕ → ZMod b → HField} {ι : Type*} {r : ι → ℕ → HField}

/-- The positioned row for a slab corner compared with a corner of the actual first slab.
The shifted window starts at `c+1`, not at a fictitious interior origin `-1`. The only
response input is support of the adjusted short second arm; no high-grade first-grid input
is needed at `c < D`. -/
theorem positioned_initial_reference_site (hQ : SlabLists b d c 0 Q)
    {H x : ℕ} (S : Slab.Initial.SlabDomains h h hr hr b c D n (H + c) c Q)
    (cD : c < D) (Db : D ∣ b) (proper : D < b)
    (xb : x < b) (Dx : D ∣ x) (cx : c < x) (xn : x - (c + 1) + c < n)
    (room : H + 3 * b + c ≤ l) (phase : (H : ZMod b) = 0)
    (site : ι) (response : ∀ j < D,
      r site j = originDiff h h hr hr H 0 (x + j : ℕ) (x + c : ℕ))
    (shorter : ∀ i j a : ℕ, c < i → i < 2 * b → c < j → j ≤ i + c → i + c = j + a →
      a < D → ¬D ∣ i → originDiff h h hr hr H 0 i j ≠ 0 → SlabArmDepths r D i a) :
    PositionedSite c 0 D D' Q x r site := by
  classical
  have cb : c < b := by omega
  have D0 : 0 < D := by omega
  have twoD : 2 * D ≤ b := by
    obtain ⟨t, ht⟩ := Db
    have t2 : 2 ≤ t := by
      by_contra nt
      interval_cases t <;> simp at ht <;> omega
    rw [ht, mul_comm 2 D]
    exact Nat.mul_le_mul_left _ t2
  have margin : D ≤ b - x := Nat.le_of_dvd (by omega) (Nat.dvd_sub Db Dx)
  have ρ : c % D = c := Nat.mod_eq_of_lt cD
  intro k k0 kD
  let X := x - (c + 1)
  let Δ := originDiff h h hr hr H 0
  let arc (s : ZMod b) := s + (k : ZMod b) ∉ Slab.H b D ∧
    ∀ j, j + c ≤ k → s ≠ (((c : ℤ) - k + j : ℤ) : ZMod b)
  have phase₁ : ((H + c + 1 + X : ℕ) : ZMod b) = x := by
    rw [show H + c + 1 + X = H + x by dsimp [X]; omega, Nat.cast_add, phase, zero_add]
  have phase₀ : ((c + 1 + X : ℕ) : ZMod b) = x := by
    rw [show c + 1 + X = x by dsimp [X]; omega]
  have scalar (s : ZMod b) (hs : arc s) : ∃ t : ℕ, (t : ZMod b) = s ∧ t + k < b + c ∧
      0 = ∑ u ∈ range (k + 1), (Δ ((x : ℤ) + k - u) ((x : ℤ) + c)
          * (Q u (s + ((x : ZMod b) + k - u)) - Q u s)
        + Δ (x + k + t : ℕ) (x + c + t + u : ℕ) * (Q u ((x : ZMod b) + c) + Q u s)) := by
    have hx0 : 0 < x := by omega
    have s0 : s + (x : ZMod b) + k ≠ 0 := by
      intro e
      apply hs.1
      have w : s + (k : ZMod b) = -(x : ZMod b) := by linear_combination e
      rw [w]
      exact neg_mem ((mem_H_nat Db x).2 Dx)
    obtain ⟨t, ts, tb, _, eq⟩ := Slab.Initial.row_at_of_nonzero_direction hQ S cb D0 (by omega)
      (fun u ub v uv vc => by omega) (x := X) (k := k) xn kD phase₁ phase₀
      (X₀ := x) rfl hx0 (by omega) (by omega) (by dsimp [X]; omega) s0
      (fun cz => ⟨rfl, fun sz => hs.2 k (by omega) (by rw [cz, sz]; push_cast; ring)⟩)
      (fun j hj => by simpa only [Nat.cast_zero, sub_zero] using hs.2 j (by omega))
    refine ⟨t, by simpa using ts, tb, eq.trans (sum_congr rfl fun u hu => ?_)⟩
    have uk : u ≤ k := Nat.le_of_lt_succ (mem_range.1 hu)
    simp only [Nat.cast_zero, sub_zero, Δ, originDiff]
    have xval : (X : ℤ) = (x : ℤ) - (c + 1) := by
      dsimp [X]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast
    rw [xval]
    congr 1 <;> congr 1 <;> congr 1 <;> ring_nf
  choose t tres tbound eq using scalar
  let z (u : ℕ) := Δ ((x : ℤ) + k - u) ((x : ℤ) + c)
  let m (u : ℕ) (s : ZMod b) :=
    if hs : arc s then Δ (x + k + t s hs : ℕ) (x + c + t s hs + u : ℕ) else 0
  have high (u : ℕ) (ub : u < b) (ku : k < u) : z u = 0 := by
    have eq := ent_high_eq (h := h) (h' := h) (hreach := hr) (hreach' := hr) S.cuts S.cuts' cb
      S.slabs (x := (H : ℤ) + (x + k - u)) (x' := ((x : ℤ) + k - u)) (r := (c : ℤ) + u - k)
      (by push_cast; rw [phase, zero_add]) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold z Δ originDiff
    rw [Nat.cast_zero, zero_add, zero_add, sub_eq_zero]
    rw [show (H : ℤ) + (x + k - u) + ((c : ℤ) + u - k) = H + (x + c) by ring,
      show (x : ℤ) + k - u + ((c : ℤ) + u - k) = x + c by ring] at eq
    exact eq
  rw [ρ]
  refine ⟨c, z, m, by omega, ?_, fun u ub ku ne => (ne (high u ub ku)).elim, ?_, ?_⟩
  · intro u uk
    rw [response _ (by omega)]
    change Δ ((x : ℤ) + k - u) ((x : ℤ) + c) = Δ (x + (k - u) : ℕ) (x + c : ℕ)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub uk, add_sub_assoc]
  · intro u uk s ne
    by_cases hs : arc s
    swap
    · exact absurd (dite_eq_right hs) ne
    have em : m u s = Δ (x + k + t s hs : ℕ) (x + c + t s hs + u : ℕ) := dite_eq_left hs
    rw [em] at ne
    have iphase : ((x + k + t s hs : ℕ) : ZMod b) = s + x + k := by
      rw [Nat.cast_add, Nat.cast_add, tres s hs]
      ring
    have ioff : ¬D ∣ x + k + t s hs := by
      intro div
      have := sub_mem ((mem_H_nat Db _).2 div) ((mem_H_nat Db _).2 Dx)
      rw [iphase, show s + (x : ZMod b) + k - x = s + k by ring] at this
      exact hs.1 this
    have bound := tbound s hs
    exact arm_depths_residues Db Dx D0 kD uk iphase
      (shorter _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ioff ne)
  · intro s off allowed
    have hs : arc s := ⟨off, fun j hj => by simpa using allowed j hj⟩
    have e := eq s hs
    rw [sum_add_distrib] at e
    have first : ∑ u ∈ range (k + 1), z u * (Q u (s + ((x : ZMod b) + k - u)) - Q u s) =
        firstSum Q z (fun u => (x : ZMod b) + k - u) s := by
      exact sum_subset (range_mono (by omega)) fun u ub nu => by
        rw [mem_range] at ub nu
        rw [high u ub (by omega), zero_mul]
    rw [← first]
    simpa only [z, m, dite_eq_left hs, Nat.cast_zero, sub_zero] using e

end Equation

section PhysicalArms

variable {F G : Diagram} {l b c D : ℕ} {h : Coequal F G l}
  {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {ι : Type*} {r : ι → ℕ → HField}

private theorem kernel_transform (hA : IsConnectedSkew F) (hM : span F = l)
    {i j : ℕ} (iM : i ≤ l) (jM : j ≤ l) :
    kernelEntry (isConnectedSkew_rotate hA) (span_rotate.trans hM) (l - j) (l - i) =
      kernelEntry hA hM i j := by
  unfold kernelEntry
  rw [show l - (l - i) = i by omega, cM_rotate hA hM (span_rotate.trans hM)]
  rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega), transpose_apply]

private theorem actual_entry (h : Coequal F G l) (x y : ℕ) (yl : y ≤ l) :
    (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kernelEntry h.left h.span_left x y := by
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - y) = _
  unfold cint kernelEntry
  rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - y).toNat = l - y by omega]

/-- The actual column differences, and the turned column differences, of the varying starts
in one pair of slabs are included in the mixed response family. -/
def CoversSlabPair (h : Coequal F G l) (H P b c D : ℕ) (r : ι → ℕ → HField) : Prop :=
  ∀ z, c < z → z + c < b → D ∣ z → ∀ a, 0 < a → a < D →
    (kernelEntry h.left h.span_left (H + P + z + a) (H + P + z + c) ≠
      kernelEntry h.left h.span_left (P + z + a) (P + z + c) → ∃ t, r t a ≠ 0) ∧
    (kernelEntry h.rot.left h.rot.span_left (l - (H + P + z + c) + a) (l - (H + P + z)) ≠
      kernelEntry h.rot.left h.rot.span_left (l - (P + z + c) + a) (l - (P + z)) →
        ∃ t, r t a ≠ 0)

/-- The adjusted length split inside a pair of actual cut slabs. The right witness uses the
kernel of the actual rotated diagrams, in the rotated column of that very corner. -/
theorem slab_pair_depths {H P i j a : ℕ} (h : Coequal F G l) (DP : D ∣ P)
    (w : Window h.left h.span_left (H + P + c) (b - c - 1))
    (w' : Window h.left h.span_left (P + c) (b - c - 1))
    (visible : CornersOnly w w' c D (c + 1)) (cover : CoversSlabPair h H P b c D r)
    (il : P + c < i) (iu : i < P + b) (jl : P + c < j) (ju : j < P + b)
    (ha : i + c = j + a) (aD : a < D)
    (ne : kernelEntry h.left h.span_left (H + i) (H + j) ≠ kernelEntry h.left h.span_left i j) :
    SlabArmDepths r D i a := by
  let I : Fin (b - c - 1) := ⟨i - (P + c + 1), by omega⟩
  let J : Fin (b - c - 1) := ⟨j - (P + c + 1), by omega⟩
  have iv : P + c + 1 + I.val = i := by dsimp [I]; omega
  have jv : P + c + 1 + J.val = j := by dsimp [J]; omega
  have nonzero : (wK w - wK w') I J ≠ 0 := by
    apply sub_ne_zero.mpr
    change kernelEntry h.left h.span_left (H + P + c + 1 + I.val) (H + P + c + 1 + J.val) ≠
      kernelEntry h.left h.span_left (P + c + 1 + I.val) (P + c + 1 + J.val)
    simpa only [add_assoc, show H + (P + (c + (1 + I.val))) = H + i by omega,
      show H + (P + (c + (1 + J.val))) = H + j by omega,
      show P + (c + (1 + I.val)) = i by omega, show P + (c + (1 + J.val)) = j by omega] using ne
  obtain ⟨Z, Y, YZ, DZ, jZ, Zi, -, -, out, back, -⟩ :=
    (slab_corner w w' ⟨fun _ _ => rfl, fun _ _ => rfl⟩ visible nonzero).2 (by omega) (by omega)
  let z := c + 1 + Z.val
  have zc : c < z := by dsimp [z]; omega
  have zb : z + c < b := by
    have := Y.isLt
    dsimp [z]
    omega
  have Dz : D ∣ z := DZ
  have alpha : i % D = I.val - Z.val := by
    have e : i = (P + z) + (I.val - Z.val) := by dsimp [z]; omega
    rw [e, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_add DP Dz), zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  have beta : a - i % D = Y.val - J.val := by rw [alpha]; omega
  have sw := w.le
  have sw' := w'.le
  refine ⟨by omega, fun a0 => (cover z zc zb Dz _ a0 (by omega)).1 ?_,
    fun b0 => (cover z zc zb Dz _ b0 (by omega)).2 ?_⟩
  · apply sub_ne_zero.mp at out
    dsimp only [z]
    rw [alpha]
    convert out using 1 <;> congr 1 <;> omega
  · apply sub_ne_zero.mp at back
    rw [beta]
    have left (y : ℕ) (yl : y ≤ l) (Zl : H + P + z ≤ l) :
        kernelEntry h.rot.left h.rot.span_left (l - y) (l - (H + P + z)) =
          kernelEntry h.left h.span_left (H + P + z) y := kernel_transform h.left h.span_left Zl yl
    have right (y : ℕ) (yl : y ≤ l) (Zl : P + z ≤ l) :
        kernelEntry h.rot.left h.rot.span_left (l - y) (l - (P + z)) =
          kernelEntry h.left h.span_left (P + z) y := kernel_transform h.left h.span_left Zl yl
    rw [show l - (H + P + z + c) + (Y.val - J.val) = l - (H + j) by dsimp [z]; omega,
      show l - (P + z + c) + (Y.val - J.val) = l - j by dsimp [z]; omega,
      left _ (by omega) (by dsimp [z]; omega), right _ (by omega) (by dsimp [z]; omega)]
    convert back using 1 <;> congr 1 <;> omega

end PhysicalArms

section Seam

open SkewExistenceAyb.History

/-- A cut free head with a common following piece, placed at `Y` through its true stop `Y+n`.
The visible comparison keeps the opening row and closing column out of the hypothesis. -/
structure SeamHead {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (Y c n : ℕ) : Prop where
  /-- The head is not at the initial end. -/
  pos : 0 < Y
  /-- The cut before the head. -/
  before : IsCut A (Y - 1)
  /-- The cut after the head. -/
  after : IsCut A (Y + c)
  /-- The common following piece ends at a cut. -/
  stop : IsCut A (Y + n)
  /-- The final stop is proper. -/
  fits : Y + n < M
  /-- The proper following piece has the initial inputs. -/
  followingS : gapS A (Y + c + 1) (n - c - 1) = gapS A (c + 1) (n - c - 1)
  /-- The proper following piece has the initial tests. -/
  followingP : gapP A (Y + c + 1) (n - c - 1) = gapP A (c + 1) (n - c - 1)
  /-- The retained visible triangle of the head agrees with the initial triangle. -/
  visible : ∀ i j : ℕ, 0 < i → i ≤ j → j < c →
    kernelEntry hA hM (Y + i) (Y + j) = kernelEntry hA hM i j

private theorem above_cut {A : Diagram} {M k i j : ℕ} (hA : IsConnectedSkew A)
    (hM : span A = M) (cut : IsCut A k) (ik : i ≤ k) (kj : k < j) (jM : j ≤ M) :
    kernelEntry hA hM i j = 0 := cM_eq_zero_of_cut hA hM cut ik kj jM

/-- For the full continued window, visibility across the after-cut follows from lag and
visibility within the following piece follows from the common masks. -/
theorem SeamHead.continued_visible {A : Diagram} {M Y c n : ℕ}
    {hA : IsConnectedSkew A} {hM : span A = M} (head : SeamHead hA hM Y c n)
    (initial : IsCut A c) (initialStop : IsCut A n)
    {i j : ℕ} (i0 : 0 < i) (ij : i ≤ j) (jn : j ≤ n) (jc : j ≠ c) :
    kernelEntry hA hM (Y + i) (Y + j) = kernelEntry hA hM i j := by
  rcases lt_or_gt_of_ne jc with below | beyond
  · exact head.visible i j i0 ij below
  by_cases across : i ≤ c
  · exact (above_cut hA hM head.after (by omega) (by omega) (by have := head.fits; omega)).trans
      (above_cut hA hM initial across beyond (by have := head.fits; omega)).symm
  let m := n - c - 1
  have cm : c + 1 + m = n := by dsimp [m]; omega
  let a : Fin (m + 1) := ⟨i - (c + 1), by dsimp [m]; omega⟩
  let b : Fin (m + 1) := ⟨j - (c + 1), by dsimp [m]; omega⟩
  have bfY : IsCut A (Y + c + 1 - 1) := by simpa using head.after
  have bf₀ : IsCut A (c + 1 - 1) := by simpa using initial
  have afY : IsCut A (Y + c + 1 + m) := by
    rw [show Y + c + 1 + m = Y + n by omega]
    exact head.stop
  have af₀ : IsCut A (c + 1 + m) := by rwa [cm]
  have hy := head_entry hA hM (by omega) bfY afY (by have := head.fits; omega) b a
  have h0 := head_entry hA hM (by omega) bf₀ af₀ (by have := head.fits; omega) b a
  rw [SkewExistenceAyb.ForceInputs.inverse_congr
      (W := gapMask hA (by omega) bfY afY) (W' := gapMask hA (by omega) bf₀ af₀)
      head.followingS head.followingP, ← h0] at hy
  have av : c + 1 + a.val = i := by dsimp [a]; omega
  have bv : c + 1 + b.val = j := by dsimp [b]; omega
  rwa [show Y + c + 1 + a.val = Y + i by omega,
    show Y + c + 1 + b.val = Y + j by omega, av, bv] at hy

/-- A common preceding weak piece containing offset `p` before the opening in both actual
placements. The before-cuts are at its literal starts, not at the inputs of the compared entry. -/
structure SeamTail (A : Diagram) (Y Y' p : ℕ) : Prop where
  /-- The predecessor starts at the same relative place on both windows. -/
  exists_tail : ∃ w, p ≤ w + 1 ∧ w + 1 < Y ∧ w + 1 < Y' ∧
    IsCut A (Y - (w + 1) - 1) ∧ IsCut A (Y' - (w + 1) - 1) ∧
    gapS A (Y - (w + 1)) w = gapS A (Y' - (w + 1)) w ∧
    gapP A (Y - (w + 1)) w = gapP A (Y' - (w + 1)) w

/-- Crossing the before-cut on a strictly earlier column: equal closing responses at depth `a`
against the initial reference give equal physical crossings. All preceding load coefficients
are retained in the solve. -/
theorem incoming_seam_of_closed {A : Diagram} {M Y Y' c n p a : ℕ}
    {hA : IsConnectedSkew A} {hM : span A = M}
    (head : SeamHead hA hM Y c n) (head' : SeamHead hA hM Y' c n)
    (initial : IsCut A c) (initialStop : IsCut A n) (cn : c ≤ n)
    (tail : SeamTail A Y Y' p) (p0 : 0 < p) (a0 : 0 < a) (an : a ≤ n)
    (close : kernelEntry hA hM (Y + a) (Y + c) = kernelEntry hA hM a c)
    (close' : kernelEntry hA hM (Y' + a) (Y' + c) = kernelEntry hA hM a c) :
    kernelEntry hA hM (Y + a) (Y - p) = kernelEntry hA hM (Y' + a) (Y' - p) := by
  obtain ⟨w, pw, wY, wY', cut, cut', s, t⟩ := tail.exists_tail
  let R := Y - (w + 1)
  let R' := Y' - (w + 1)
  have RY : R + w + 1 = Y := by dsimp [R]; omega
  have R'Y' : R' + w + 1 = Y' := by dsimp [R']; omega
  have last : IsCut A (R + w) := by
    rw [show R + w = Y - 1 by omega]
    exact head.before
  have last' : IsCut A (R' + w) := by
    rw [show R' + w = Y' - 1 by omega]
    exact head'.before
  have fit : R + w + 1 + n < M := by rw [RY]; exact head.fits
  have fit' : R' + w + 1 + n < M := by rw [R'Y']; exact head'.fits
  let LoadsAgree (Y₁ Y₂ : ℕ) : Prop := ∀ (fit₁ : Y₁ + n < M) (fit₂ : Y₂ + n < M),
    let j₁ : Fin (M + 1) := ⟨Y₁ - p, by omega⟩
    let j₂ : Fin (M + 1) := ⟨Y₂ - p, by omega⟩
    gapLoad hA hM Y₁ n fit₁ (kernelLoad hA j₁) = gapLoad hA hM Y₂ n fit₂ (kernelLoad hA j₂) ∧
      ∀ a, earlierTerm hA hM Y₁ j₁ a = earlierTerm hA hM Y₂ j₂ a
  have loads : LoadsAgree (R + w + 1) (R' + w + 1) := fun _ _ =>
    common_tail_forcing (t := R) (t' := R') (w := w) (n := n)
      (p := p) hA hM (by dsimp [R]; omega) (by dsimp [R']; omega) cut cut'
      last last' fit fit' s t p0 pw
  rw [RY, R'Y'] at loads
  obtain ⟨load, early⟩ := loads head.fits head'.fits
  refine incoming_crossing_of_reference hA hM initialStop head.pos head.before head.stop head.fits
    head'.pos head'.before head'.stop head'.fits ⟨c, by omega⟩ ⟨a, by omega⟩
    (fun e => a0.ne' (congrArg Fin.val e)) ⟨Y - p, by have := head.fits; omega⟩
    ⟨Y' - p, by have := head'.fits; omega⟩ ?_ ?_ close close' load (early a)
  · intro i j ij i0 jc
    exact head.continued_visible initial initialStop (Nat.pos_of_ne_zero fun e => i0 (Fin.ext e))
      ij (by have := j.isLt; omega) (fun e => jc (Fin.ext e))
  · intro i j ij i0 jc
    exact head'.continued_visible initial initialStop (Nat.pos_of_ne_zero fun e => i0 (Fin.ext e))
      ij (by have := j.isLt; omega) (fun e => jc (Fin.ext e))

/-- Geometry for the two copies of the intervening head, in an actual orientation. A common
tail is used only for inputs strictly before the openings and within distance `D-c`. -/
structure SeamHeadPair {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (Y Y' c D : ℕ) : Prop where
  /-- The initial head ends at a real cut. -/
  initial : IsCut A c
  /-- Both head comparisons can continue through the tested range. -/
  continuation : ∃ n, c ≤ n ∧ D ≤ n + 1 ∧ IsCut A n ∧
    SeamHead hA hM Y c n ∧ SeamHead hA hM Y' c n
  /-- The preceding loads are read on common tails. -/
  tail : ∀ p, 0 < p → p + c < D → SeamTail A Y Y' p

/-- Membership in the mixed family of the two physical columns compared with the actual
initial reference. This records responses, not a rank bound on their difference. -/
def CoversSeamHeads {A : Diagram} {M : ℕ} (hA : IsConnectedSkew A) (hM : span A = M)
    (Y Y' c D : ℕ) {ι : Type*} (r : ι → ℕ → HField) : Prop :=
  ∀ a, 0 < a → a < D →
    (kernelEntry hA hM (Y + a) (Y + c) ≠ kernelEntry hA hM a c → ∃ t, r t a ≠ 0) ∧
    (kernelEntry hA hM (Y' + a) (Y' + c) ≠ kernelEntry hA hM a c → ∃ t, r t a ≠ 0)

/-- A nonzero short head crossing requires a response at its positive row depth. An
incoming column uses the preceding load; a column on the head uses the free-head solve. -/
theorem required_seam_response {A : Diagram} {M Y Y' c D a j j' : ℕ}
    {hA : IsConnectedSkew A} {hM : span A = M} {ι : Type*} {r : ι → ℕ → HField}
    (geom : SeamHeadPair hA hM Y Y' c D) (cover : CoversSeamHeads hA hM Y Y' c D r)
    (a0 : 0 < a) (aD : a < D) (jY : j ≤ Y + c) (same : (j : ℤ) - Y = (j' : ℤ) - Y')
    (short : (Y : ℤ) + a + c - j < D)
    (ne : kernelEntry hA hM (Y + a) j ≠ kernelEntry hA hM (Y' + a) j') : ∃ t, r t a ≠ 0 := by
  have ⟨left, right⟩ := cover a a0 aD
  by_contra h
  have close : kernelEntry hA hM (Y + a) (Y + c) = kernelEntry hA hM a c :=
    by_contra fun ne => h (left ne)
  have close' : kernelEntry hA hM (Y' + a) (Y' + c) = kernelEntry hA hM a c :=
    by_contra fun ne => h (right ne)
  obtain ⟨n, cn, Dn, stop, H, H'⟩ := geom.continuation
  apply ne
  by_cases incoming : j < Y
  · have p0 : 0 < Y - j := by omega
    have eq := incoming_seam_of_closed H H' geom.initial stop cn
      (geom.tail (Y - j) p0 (by omega)) p0 a0 (by omega) close close'
    rwa [show Y - (Y - j) = j by omega, show Y' - (Y - j) = j' by omega] at eq
  have one := free_crossing_of_common_following hA hM H.pos H.before H.after H.stop H.fits
    geom.initial stop cn H.followingS H.followingP H.visible (j := j - Y) a0 (by omega)
    (by omega) close
  have two := free_crossing_of_common_following hA hM H'.pos H'.before H'.after H'.stop H'.fits
    geom.initial stop cn H'.followingS H'.followingP H'.visible (j := j - Y) a0 (by omega)
    (by omega) close'
  rw [show Y + (j - Y) = j by omega] at one
  rw [show Y' + (j - Y) = j' by omega] at two
  exact one.trans two.symm

/-- A short second arm meeting the next head needs the two actual head responses on
the board and on its turn. The transported inputs on the turned board are `l-(H+i)`
and `l-i`, even when these lie strictly before the two turned openings. -/
theorem crossing_pair_depths {F G : Diagram} {l b c D H i j a : ℕ} (h : Coequal F G l)
    {ι : Type*} {r : ι → ℕ → HField} (Db : D ∣ b) (fit : H + 2 * b + c ≤ l)
    (head : SeamHeadPair h.left h.span_left (H + b) b c D)
    (turn : SeamHeadPair h.rot.left h.rot.span_left (l - (H + b + c)) (l - (b + c)) c D)
    (cover : CoversSeamHeads h.left h.span_left (H + b) b c D r)
    (cover' : CoversSeamHeads h.rot.left h.rot.span_left
      (l - (H + b + c)) (l - (b + c)) c D r)
    (bi : b < i) (ib : i < 2 * b) (jc : j ≤ b + c) (ha : i + c = j + a) (aD : a < D)
    (ne : kernelEntry h.left h.span_left (H + i) (H + j) ≠ kernelEntry h.left h.span_left i j) :
    SlabArmDepths r D i a := by
  have alpha : i % D = i - b := by
    conv_lhs => rw [show i = b + (i - b) by omega]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd Db, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have beta : a - i % D = b + c - j := by rw [alpha]; omega
  refine ⟨by omega, fun _ => ?_, fun p0 => ?_⟩
  · rw [alpha]
    refine required_seam_response head cover (j := H + j) (j' := j) (by omega) (by omega)
      (by omega) (by push_cast; ring) (by omega) ?_
    rwa [show H + b + (i - b) = H + i by omega, show b + (i - b) = i by omega]
  · rw [beta]
    refine required_seam_response turn cover' (j := l - (H + i)) (j' := l - i) (by omega)
      (by omega) (by omega) (by omega) (by omega) ?_
    rw [show l - (H + b + c) + (b + c - j) = l - (H + j) by omega,
      show l - (b + c) + (b + c - j) = l - j by omega,
      kernel_transform h.left h.span_left (by omega) (by omega),
      kernel_transform h.left h.span_left (by omega) (by omega)]
    exact ne

end Seam

section Dispatch

variable {F G : Diagram} {l b c D H : ℕ} {h : Coequal F G l}
  {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {ι : Type*} {r : ι → ℕ → HField}

/-- Two actual slab copies, including the complete visible comparison and the family coverage
on both orientations. -/
structure PhysicalSlabPair {F G : Diagram} {l : ℕ} (h : Coequal F G l)
    (H P b c D : ℕ) {ι : Type*} (r : ι → ℕ → HField) : Prop where
  /-- Separations around the moving slab. -/
  moving : Window h.left h.span_left (H + P + c) (b - c - 1)
  /-- Separations around the reference slab. -/
  reference : Window h.left h.span_left (P + c) (b - c - 1)
  /-- Visible differences are supported at the allowed corner starts. -/
  corners : CornersOnly moving reference c D (c + 1)
  /-- Both orientations' columns appear in the response family. -/
  covers : CoversSlabPair h H P b c D r

/-- Obtain the two physical slab windows from their true after-cuts and before-cuts. -/
theorem PhysicalSlabPair.of_cuts (h : Coequal F G l) {P : ℕ} (cb : c + 1 < b)
    (after : IsCut F (H + P + c)) (next : IsCut F (H + P + b - 1))
    (after' : IsCut F (P + c)) (next' : IsCut F (P + b - 1))
    (corner : CornersOnly (openSlabWindow h.left h.span_left after next cb)
      (openSlabWindow h.left h.span_left after' next' cb) c D (c + 1))
    (cover : CoversSlabPair h H P b c D r) : PhysicalSlabPair h H P b c D r :=
  ⟨_, _, corner, cover⟩

/-- Every nonzero moved second arm of the literal first-slab test is inside one of the two
actual slabs or crosses the intervening head. The other possibilities cross an after-cut
or a before-cut in the upper triangle and contribute zero on each diagram separately. -/
theorem initial_slab_arm_depths (h : Coequal F G l) (cuts : HeadCuts F l b c)
    (Db : D ∣ b) (cb : c < b) (fit : H + 3 * b + c ≤ l) (Hb : b ∣ H)
    (first : PhysicalSlabPair h H 0 b c D r) (second : PhysicalSlabPair h H b b c D r)
    (head : SeamHeadPair h.left h.span_left (H + b) b c D)
    (turn : SeamHeadPair h.rot.left h.rot.span_left (l - (H + b + c)) (l - (b + c)) c D)
    (cover : CoversSeamHeads h.left h.span_left (H + b) b c D r)
    (cover' : CoversSeamHeads h.rot.left h.rot.span_left
      (l - (H + b + c)) (l - (b + c)) c D r) :
    ∀ i j a : ℕ, c < i → i < 2 * b → c < j → j ≤ i + c → i + c = j + a →
      a < D → ¬D ∣ i → originDiff h h hr hr H 0 i j ≠ 0 → SlabArmDepths r D i a := by
  intro i j a ci ib cj ji ha aD off ne
  have jl : H + j ≤ l := by omega
  have diff : kernelEntry h.left h.span_left (H + i) (H + j) ≠
      kernelEntry h.left h.span_left i j := by
    unfold originDiff at ne
    have e (x : ℕ) : (0 : ℤ) + x = x := zero_add _
    rw [Nat.cast_zero, e i, e j, ← Nat.cast_add, ← Nat.cast_add,
      actual_entry h (H + i) (H + j) jl, actual_entry h i j (by omega), sub_ne_zero] at ne
    exact ne
  have before₁ : IsCut F (b - 1) := by simpa using cuts.before 1 (by omega) (by omega)
  have before₂ : IsCut F (2 * b - 1) := by simpa using cuts.before 2 (by omega) (by omega)
  have after₁ : IsCut F (b + c) := by simpa using cuts.after 1 (by omega)
  have move_before {t : ℕ} (t0 : 0 < t) (room : H + t * b + c ≤ l) :
      IsCut F (H + t * b - 1) := by
    obtain ⟨v, eq⟩ := Hb
    have e : (v + t) * b = H + t * b := by rw [add_mul, eq, mul_comm v b]
    have cut := cuts.before (v + t) (by omega) (by omega)
    rwa [e] at cut
  have before₁' : IsCut F (H + b - 1) := by
    simpa using move_before (t := 1) (by omega) (by simpa using (show H + b + c ≤ l by omega))
  have before₂' : IsCut F (H + 2 * b - 1) := move_before (t := 2) (by omega) (by omega)
  have after₁' : IsCut F (H + b + c) := by
    obtain ⟨v, eq⟩ := Hb
    have e : (v + 1) * b = H + b := by rw [add_mul, one_mul, eq, mul_comm v b]
    have cut := cuts.after (v + 1) (by omega)
    rwa [e] at cut
  have cut_zero {k : ℕ} (u : IsCut F k) (v : IsCut F (H + k)) (il : i ≤ k) (kj : k < j) :
      False := diff ((above_cut h.left h.span_left v (by omega) (by omega) jl).trans
        (above_cut h.left h.span_left u il kj (by omega)).symm)
  by_cases firstRow : i < b
  · by_cases firstCol : j < b
    · exact slab_pair_depths h (dvd_zero D) first.moving first.reference first.corners first.covers
        (by omega) (by omega) (by omega) (by omega) ha aD diff
    · exact (cut_zero before₁ (by simpa [Nat.add_sub_assoc (show 1 ≤ b by omega)] using before₁')
        (by omega) (by omega)).elim
  have bi : b < i := by
    by_contra nb
    have : i = b := by omega
    exact off (this ▸ Db)
  by_cases inHead : j ≤ b + c
  · exact crossing_pair_depths h Db (by omega) head turn cover cover' bi ib inHead ha aD diff
  by_cases inSlab : j < 2 * b
  · have ii : b + c < i := by
      by_contra ii
      exact cut_zero after₁ (by simpa [Nat.add_assoc] using after₁') (by omega) (by omega)
    exact slab_pair_depths h Db second.moving second.reference second.corners second.covers
      (by omega) (by omega) (by omega) (by omega) ha aD diff
  · exact (cut_zero before₂
      (by simpa [Nat.add_sub_assoc (show 1 ≤ 2 * b by omega)] using before₂')
      (by omega) (by omega)).elim

end Dispatch

/-- The positioned equation of an actual varying slab against its literal first-slab reference.
The second-arm support is derived from the cuts, the two physical slab pairs, and the free
head solves in both orientations. Only the physical placements, measured lists, and response
coverings are inputs; neither the first grid nor a `ShorterResponse` is assumed. -/
theorem actual_initial_slab_site {F G : Diagram} {l b c d D D' H x : ℕ} [NeZero b]
    {h : Coequal F G l} {hr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
    {Q : ℕ → ZMod b → HField} {ι : Type*} {r : ι → ℕ → HField} (hQ : SlabLists b d c 0 Q)
    (data : BoundaryRowData h h hr hr b c D Q)
    (slabs : SlabsAgree (h.board 0 hr) (h.board 0 hr) b c)
    (cD : c < D) (Db : D ∣ b) (proper : D < b)
    (fit : H + 3 * b + c ≤ l) (Hb : b ∣ H) (Dx : D ∣ x) (cx : c < x) (xb : x < b)
    (first : PhysicalSlabPair h H 0 b c D r) (second : PhysicalSlabPair h H b b c D r)
    (head : SeamHeadPair h.left h.span_left (H + b) b c D)
    (turn : SeamHeadPair h.rot.left h.rot.span_left (l - (H + b + c)) (l - (b + c)) c D)
    (cover : CoversSeamHeads h.left h.span_left (H + b) b c D r)
    (cover' : CoversSeamHeads h.rot.left h.rot.span_left
      (l - (H + b + c)) (l - (b + c)) c D r)
    (site : ι) (response : ∀ j < D,
      r site j = kernelEntry h.left h.span_left (H + x + j) (H + x + c) -
        kernelEntry h.left h.span_left (x + j) (x + c)) :
    PositionedSite c 0 D D' Q x r site := by
  have S : Slab.Initial.SlabDomains h h hr hr b c D b (H + c) c Q := by
    refine ⟨data.cuts, data.cuts', ⟨fun k hk => data.units.left k (by omega),
      fun k hk => data.units.right k (by omega)⟩, data.reads, data.reads', slabs, data.long,
      data.strips, by omega, le_rfl, by omega, by omega, by omega, by omega⟩
  refine positioned_initial_reference_site hQ S cD Db proper xb Dx cx (by omega) fit
    ((ZMod.natCast_eq_zero_iff _ _).2 Hb) site ?_
    (initial_slab_arm_depths h data.cuts Db (by omega) fit Hb first second head turn cover cover')
  intro j jD
  rw [response j jD, originDiff, Nat.cast_zero, zero_add, zero_add, ← Nat.cast_add, ← Nat.cast_add,
    actual_entry h _ _ (by omega), actual_entry h _ _ (by omega), ← add_assoc, ← add_assoc]

end SkewExistenceAyb.ClosingInternal
