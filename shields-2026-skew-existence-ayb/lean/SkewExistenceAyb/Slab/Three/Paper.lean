/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Three.Chart
import SkewExistenceAyb.Slab.Three.Small

/-!
# `lem:short-slab` with the placements of the lemma, from two slabs on

The lemma moves a slab without a following slab to a placement with the same complete square: the
last slab of the word to one with a successor, and on the turned heading the initial slab to one
with a predecessor.  No longer word is involved.

* `equal_slabs`: all slabs of one word are equal.
* `short_slab_of_end_placements`: the lemma for two words of at least two slabs.

With two slabs the placement hypothesis is already the conclusion.  With three or more the proof
also needs one of the two end slabs to have the square of a slab away from both ends; the case left
open is that in which the two end slabs are only placements of each other.
-/

namespace SkewExistenceAyb.Slab.Three

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix

variable {F G F' G' : Diagram} {l l' m m' n e b c d : ℕ}

/-- Slabs `i` and `j` of a word have the same complete square. -/
def SameSquare {E : Diagram} (hE : IsConnectedSkew E) {L : ℕ} (hL : span E = L) (b c i j : ℕ) :
    Prop :=
  ∀ (v : Window hE hL (i * b + c) (b - c - 1)) (w : Window hE hL (j * b + c) (b - c - 1)),
    wK v = wK w

/-- **The end placements** of a word of `m` slabs: the initial slab has the square of a later one,
the last slab that of an earlier one, and from three slabs on one of the two that of a slab away
from both ends. -/
structure EndPlacements {E : Diagram} (hE : IsConnectedSkew E) {L : ℕ} (hL : span E = L)
    (b c m : ℕ) : Prop where
  first : ∃ i, 1 ≤ i ∧ i < m ∧ SameSquare hE hL b c 0 i
  last : ∃ k, k + 2 ≤ m ∧ SameSquare hE hL b c (m - 1) k
  inner : 3 ≤ m → ∃ k, 1 ≤ k ∧ k + 2 ≤ m ∧
    (SameSquare hE hL b c 0 k ∨ SameSquare hE hL b c (m - 1) k)

private lemma slab_room {m j : ℕ} (hj : j < m) : (j + 1) * b + c ≤ m * b + c :=
  Nat.add_le_add_right (Nat.mul_le_mul_right b hj) c

/-- Ordered head bounds pass to another root with the same first head. -/
theorem headBounds_congr {R R' E : Diagram} {L : ℕ} (H : HeadBounds R E L b c)
    (first : ∀ k ≤ c, Letters R k R' k) (cR : c < span R) (cR' : c < span R') :
    HeadBounds R' E L b c := by
  intro g g1 gl t tc
  have B := H g g1 gl t tc
  have a := first t tc
  have Y : t ∈ boundaryY R ↔ t ∈ boundaryY R' := by
    unfold boundaryY
    rw [mem_filter, mem_filter, mem_range, mem_range, a.2]
    exact and_congr_left fun _ => by omega
  have X : t ∈ boundaryX R ↔ t ∈ boundaryX R' := by
    unfold boundaryX
    rw [mem_filter, mem_filter, mem_range, mem_range, a.1]
    exact and_congr_left fun _ => by omega
  exact ⟨fun x => Y.1 (B.1 x), fun x _ => B.2 (X.2 x) (by omega)⟩

/-- **All slabs of one word are equal** (`lem:short-slab`, one word). -/
theorem equal_slabs [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (h : Coequal F G l) (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (c0 : 0 < c) (hcd : c < d) (hcb : c < b) (hlm : l = m * b + c) (m2 : 2 ≤ m)
    (cuts : HeadCuts F l b c) (cutG : IsCut G (b - 1))
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ j j', j < m → j' < m →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h.left h.span_left (j' * b + c) (b - c - 1)), CornersOnly w w' c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (bounds : HeadBounds F F l b c) (rbounds : HeadBounds (rotate F) (rotate F) l b c)
    (place : EndPlacements h.left h.span_left b c m) :
    ∀ j j', j < m → j' < m → SameSquare h.left h.span_left b c j j' := by
  have slab : ∀ j < m, Window h.left h.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow cuts h.left h.span_left hcb j (hlm ▸ slab_room hj)
  rcases eq_or_lt_of_le m2 with two | three
  · -- two slabs: the initial one is placed at the other
    obtain ⟨i, i1, im, same⟩ := place.first
    obtain rfl : i = 1 := by omega
    intro j j' hj hj' v w
    have key : ∀ j < m, ∀ u : Window h.left h.span_left (j * b + c) (b - c - 1),
        wK u = wK (slab 0 (by omega)) := by
      intro j hj u
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · exact (same u (slab 1 (by omega))).trans
          (same (slab 0 (by omega)) (slab 1 (by omega))).symm
      obtain rfl : j = 1 := by omega
      exact (same (slab 0 (by omega)) u).symm
    exact (key j hj v).trans (key j' hj' w).symm
  -- at least three slabs
  have interior : ∀ j < m, ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m ∧ SameSquare h.left h.span_left b c j j₁ := by
    intro j hj
    by_cases mid : 1 ≤ j ∧ j + 2 ≤ m
    · exact ⟨j, mid.1, mid.2, fun v w => rfl⟩
    have ends : j = 0 ∨ j = m - 1 := by omega
    obtain ⟨i, i1, im, first⟩ := place.first
    obtain ⟨k, km, last⟩ := place.last
    obtain ⟨p, p1, pm, inner⟩ := place.inner three
    have P := slab p (by omega)
    have Z := slab 0 (by omega)
    have W := slab (m - 1) (by omega)
    have both : SameSquare h.left h.span_left b c 0 p ∨
        SameSquare h.left h.span_left b c (m - 1) p := inner
    have zero : ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m ∧ SameSquare h.left h.span_left b c 0 j₁ := by
      rcases both with z | w
      · exact ⟨p, p1, pm, z⟩
      by_cases im' : i + 2 ≤ m
      · exact ⟨i, i1, im', first⟩
      obtain rfl : i = m - 1 := by omega
      exact ⟨p, p1, pm, fun u v => (first u W).trans (w W v)⟩
    have top : ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m ∧ SameSquare h.left h.span_left b c (m - 1) j₁ := by
      rcases both with z | w
      swap
      · exact ⟨p, p1, pm, w⟩
      by_cases k1 : 1 ≤ k
      · exact ⟨k, k1, km, last⟩
      obtain rfl : k = 0 := by omega
      exact ⟨p, p1, pm, fun u v => (last u Z).trans (z Z v)⟩
    rcases ends with rfl | rfl
    · exact zero
    · exact top
  have placed : ∀ j < m, ∀ w : Window h.left h.span_left (j * b + c) (b - c - 1),
      ∃ j₁, 1 ≤ j₁ ∧ j₁ + 2 ≤ m ∧
        ∀ w₁ : Window h.left h.span_left (j₁ * b + c) (b - c - 1), wK w = wK w₁ := by
    intro j hj w
    obtain ⟨j₁, a, z, same⟩ := interior j hj
    exact ⟨j₁, a, z, fun w₁ => same w w₁⟩
  intro j j' hj hj' v w
  exact (short_slab (h := h) (h' := h) (hreach := hreach) (hreach' := hreach) hQ c0 hcd hcb hlm
    hlm (by omega) (by omega) cuts cuts cutG ⟨fun _ _ => rfl, fun _ _ => rfl⟩ reads reads upper
    hgrowth (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) bounds bounds rbounds rbounds placed
    placed hj hj' v w).1

/-- **`lem:short-slab` for two words of at least two slabs**, with the placements of the lemma at
the two ends: all slabs of both words have equal individual entries and ordered masks, and both
words have a proper chart at `b`. -/
theorem short_slab_of_end_placements [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) {h : Coequal F G l} {h' : Coequal F' G' l'}
    {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
    {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}
    (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (hlm : l = m * b + c) (hlm' : l' = m' * b + c) (m2 : 2 ≤ m) (m2' : 2 ≤ m')
    (cuts : HeadCuts F l b c) (cuts' : HeadCuts F' l' b c)
    (cutG : IsCut G (b - 1)) (cutG' : IsCut G' (b - 1))
    (units : CommonUnits h.left h'.left b)
    (reads : ReadsOff (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (reads' : ReadsOff (h'.board e hreach') b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (masks : ∀ (v : Window h.left h.span_left 0 (b - 1))
      (v' : Window h'.left h'.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ (v : Window h.rot.left h.rot.span_left 0 (b - 1))
      (v' : Window h'.rot.left h'.rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (bounds : HeadBounds F F l b c) (bounds' : HeadBounds F F' l' b c)
    (rbounds : HeadBounds (rotate F) (rotate F) l b c)
    (rbounds' : HeadBounds (rotate F) (rotate F') l' b c)
    (place : EndPlacements h.left h.span_left b c m)
    (place' : EndPlacements h'.left h'.span_left b c m') :
    (∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w') ∧
      HasChart F b ∧ HasChart F' b := by
  have hb : 0 < b := by omega
  have hd : d ≤ b := Nat.le_of_dvd hb hQ.d_dvd
  have hFl : span F = l := h.span_left
  have hF'l : span F' = l' := h'.span_left
  have mb := Nat.le_mul_of_pos_left b (show 0 < m by omega)
  have mb' := Nat.le_mul_of_pos_left b (show 0 < m' by omega)
  have slab : ∀ j < m, Window h.left h.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow cuts h.left h.span_left hcb j (hlm ▸ slab_room hj)
  have slab' : ∀ j < m', Window h'.left h'.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow cuts' h'.left h'.span_left hcb j (hlm' ▸ slab_room hj)
  have U : CommonUnits h.left h'.left (b - c - 1) :=
    ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩
  -- the first heads agree on both headings
  have head0 : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {L L' : ℕ}
      (hL : span A = L) (hL' : span B = L') (v : Window hA hL 0 (b - 1))
      (v' : Window hB hL' 0 (b - 1)), wS v = wS v' → wP v = wP v' → b - 1 < L → b - 1 < L' →
      ∀ k ≤ c, Letters A k B k := by
    intro A B hA hB L L' hL hL' v v' hS hP bl bl' k kc
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · have a := (closedWord_wordX_wordY hA).cap_zero
      have z := (closedWord_wordX_wordY hB).cap_zero
      exact ⟨a.2.trans z.2.symm, a.1.trans z.1.symm⟩
    have kb1 : k - 1 < b - 1 := by omega
    have e1 : 0 + 1 + (k - 1) = k := by omega
    have S := Finset.ext_iff.1 hS ⟨k - 1, kb1⟩
    have P := Finset.ext_iff.1 hP ⟨k - 1, kb1⟩
    unfold wS at S
    unfold wP at P
    rw [mem_filter, mem_filter] at S P
    simp only [mem_univ, true_and] at S P
    change (0 + 1 + (k - 1) ∈ boundaryY A ↔ 0 + 1 + (k - 1) ∈ boundaryY B) at S
    change (0 + 1 + (k - 1) ∈ boundaryX A ∧ 0 + 1 + (k - 1) ≠ L ↔
      0 + 1 + (k - 1) ∈ boundaryX B ∧ 0 + 1 + (k - 1) ≠ L') at P
    rw [e1] at S P
    have pA : k < span A + 1 := by omega
    have pB : k < span B + 1 := by omega
    unfold boundaryY at S
    unfold boundaryX at P
    rw [mem_filter, mem_filter, mem_range, mem_range] at S P
    have X : wordX A k = 1 ↔ wordX B k = 1 :=
      ⟨fun x => (P.1 ⟨⟨pA, x⟩, by omega⟩).1.2, fun x => (P.2 ⟨⟨pB, x⟩, by omega⟩).1.2⟩
    have Y : wordY A k = 1 ↔ wordY B k = 1 :=
      ⟨fun x => (S.1 ⟨pA, x⟩).2, fun x => (S.2 ⟨pB, x⟩).2⟩
    have bA := (closedWord_wordX_wordY hA).binary k k0 (by omega)
    have bB := (closedWord_wordX_wordY hB).binary k k0 (by omega)
    unfold Letters
    omega
  have win : ∀ {E : Diagram} (hE : IsConnectedSkew E) {L M : ℕ} (hL : span E = L),
      HeadCuts E L b c → L = M * b + c → 0 < M → Window hE hL 0 (b - 1) := by
    intro E hE L M hL H hLM M0
    have := Nat.le_mul_of_pos_left b M0
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ (H.fixed hb (by omega)).1
  have v := win h.left h.span_left cuts hlm (by omega)
  have v' := win h'.left h'.span_left cuts' hlm' (by omega)
  have rv := win h.rot.left h.rot.span_left (cuts.rotate h.left h.span_left hcb) hlm (by omega)
  have rv' := win h'.rot.left h'.rot.span_left (cuts'.rotate h'.left h'.span_left hcb) hlm'
    (by omega)
  have first : ∀ k ≤ c, Letters F k F' k :=
    head0 h.left h'.left h.span_left h'.span_left v v' (masks v v').1 (masks v v').2 (by omega)
      (by omega)
  have rfirst : ∀ k ≤ c, Letters (rotate F) k (rotate F') k :=
    head0 h.rot.left h'.rot.left h.rot.span_left h'.rot.span_left rv rv' (rmasks rv rv').1
      (rmasks rv rv').2 (by omega) (by omega)
  -- the bounds of the second word against its own first head
  have own : HeadBounds F' F' l' b c :=
    headBounds_congr bounds' first (by omega) (by omega)
  have rown : HeadBounds (rotate F') (rotate F') l' b c :=
    headBounds_congr rbounds' rfirst (by rw [span_rotate]; omega) (by rw [span_rotate]; omega)
  -- within each word
  have flat : ∀ {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B} {L L' s s' r : ℕ}
      {hL : span A = L} {hL' : span B = L'} (u : Window hA hL s r) (z : Window hB hL' s' r),
      CornersOnly u z c d (c + 1) → ∀ x y : Fin r, x ≤ y →
      ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) → wK u x y = wK z x y := by
    intro A B hA hB L L' s s' r hL hL' u z H x y xy nc
    by_contra c'
    exact nc (H x y xy (by rwa [Matrix.sub_apply, sub_ne_zero]))
  have corners : ∀ {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B}
      {L L' s s' r : ℕ} {hL : span A = L} {hL' : span B = L'} (u : Window hA hL s r)
      (z : Window hB hL' s' r), (∀ x y : Fin r, x ≤ y →
        ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) → wK u x y = wK z x y) →
      CornersOnly u z c d (c + 1) := by
    intro A B hA hB L L' s s' r hL hL' u z H x y xy ne
    by_contra c'
    exact ne (by rw [Matrix.sub_apply, H x y xy c', sub_self])
  have eqF := equal_slabs hQ h hreach c0 hcd hcb hlm m2 cuts cutG reads
    (fun j j' hj hj' w w' => corners w w' fun x y xy nc =>
      (flat w _ (upper j 0 hj (by omega) w (slab' 0 (by omega))) x y xy nc).trans
        (flat w' _ (upper j' 0 hj' (by omega) w' (slab' 0 (by omega))) x y xy nc).symm)
    hgrowth bounds rbounds place
  have eqF' := equal_slabs hQ h' hreach' c0 hcd hcb hlm' m2' cuts' cutG' reads'
    (fun j j' hj hj' w w' => corners w w' fun x y xy nc =>
      (flat _ w (upper 0 j (by omega) hj (slab 0 (by omega)) w) x y xy nc).symm.trans
        (flat _ w' (upper 0 j' (by omega) hj' (slab 0 (by omega)) w') x y xy nc))
    hgrowth own rown place'
  have u1 : CommonUnits h.left h'.left (b - 1) :=
    ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩
  have z0 : wK (slab 0 (by omega)) = wK (slab' 0 (by omega)) := by
    have a : Window h.left h.span_left (0 * b + c) (b - c - 1) := slab 0 (by omega)
    have a' : Window h'.left h'.span_left (0 * b + c) (b - c - 1) := slab' 0 (by omega)
    exact first_slab_eq (h := h) (h' := h') u1 v v' (masks v v').1 (masks v v').2 a a'
  have all : ∀ j j', j < m → j' < m' →
      ∀ (w : Window h.left h.span_left (j * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (j' * b + c) (b - c - 1)), wK w = wK w' := by
    intro j j' hj hj' w w'
    exact (eqF j 0 hj (by omega) w (slab 0 (by omega))).trans
      (z0.trans (eqF' 0 j' (by omega) hj' (slab' 0 (by omega)) w'))
  refine ⟨fun j j' hj hj' w w' => ⟨all j j' hj hj' w w',
    masks_eq_of_wK_eq w w' U (all j j' hj hj' w w')⟩,
    (chart_of_equal_slabs h.left hFl hlm m2 hcb (by omega) cuts bounds rbounds
      fun j j' hj hj' w w' => eqF j j' hj hj' w w').1,
    (chart_of_equal_slabs h'.left hF'l hlm' m2' hcb (by omega) cuts' own rown
      fun j j' hj hj' w w' => eqF' j j' hj hj' w w').1⟩

end SkewExistenceAyb.Slab.Three
