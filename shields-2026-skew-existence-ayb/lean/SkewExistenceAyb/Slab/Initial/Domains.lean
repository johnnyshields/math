/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Initial.Final

/-!
# The short slab with placements in other domains

`lem:short-slab` moves a slab "to such a placement with the same complete square, its true
preceding force and the same two low units through `b - 1`".  The placement may lie in another
domain, for instance an ambient word.  Here the hypotheses are about a family of domains, and a
placement is a slab of any member.  The complete square and the two low units are the hypotheses
of the placement.  The preceding force needs no hypothesis: the row equation at a placement is the
actual one of the domain containing it.

* `short_slab_of_domains`: all slabs of all the domains have equal kernels and masks, and each
  domain has a proper chart at `b`.
-/

namespace SkewExistenceAyb.Slab.Initial

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix
open SkewExistenceAyb.Slab.Three (blank_of_reads SameSquare chart_of_equal_slabs headBounds_congr
  Letters HasChart)
open PowerSeries (coeff)

/-- Two weak openings with the same masks give two words the same letters through the head. -/
private lemma head_letters {b c : ℕ} (hcb : c < b) :
    ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {L L' : ℕ}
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

/-- **`lem:short-slab` with placements in any domain of a family** (`0 < c < d`, `e < d`, either
sign of `c - e`).  The domains have at least two slabs, separated heads, partners cut before the
second head, the low units of the domain `i₀` through `b - 1`, its first head, ordered end bounds
against that head, the lists `eq:slab-period`, and slab comparisons with equal upper triangles off
the corners `(x, x + c)`.  Every slab has the complete square of a slab with a successor, in some
domain, and of a slab with a predecessor, in some domain.  Then all slabs of all the domains have
equal individual entries and ordered masks, and every domain has a proper chart at `b`. -/
theorem short_slab_of_domains {ι : Type*} {F G : ι → Diagram} {l m : ι → ℕ} {e b c d : ℕ}
    [NeZero b] {h : ∀ i, Coequal (F i) (G i) (l i)}
    {hreach : ∀ i x y, x + y + e < l i → SkewExistenceAyb.ent (h i).xM x y = 0}
    {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q) (i₀ : ι)
    (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (hlm : ∀ i, l i = m i * b + c) (m2 : ∀ i, 2 ≤ m i)
    (cuts : ∀ i, HeadCuts (F i) (l i) b c) (cutG : ∀ i, IsCut (G i) (b - 1))
    (units : ∀ i, CommonUnits (h i₀).left (h i).left b)
    (reads : ∀ i, ReadsOff ((h i).board e (hreach i)) b (((c : ℤ) - e : ℤ) : ZMod b) Q)
    (upper : ∀ i i' j j', j < m i → j' < m i' →
      ∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w' : Window (h i').left (h i').span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (masks : ∀ i, ∀ (v : Window (h i₀).left (h i₀).span_left 0 (b - 1))
      (v' : Window (h i).left (h i).span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ i, ∀ (v : Window (h i₀).rot.left (h i₀).rot.span_left 0 (b - 1))
      (v' : Window (h i).rot.left (h i).rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (bounds : ∀ i, HeadBounds (F i₀) (F i) (l i) b c)
    (rbounds : ∀ i, HeadBounds (rotate (F i₀)) (rotate (F i)) (l i) b c)
    (straight : ∀ i j, j < m i → ∃ i' j₁, j₁ + 2 ≤ m i' ∧
      ∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w₁ : Window (h i').left (h i').span_left (j₁ * b + c) (b - c - 1)), wK w = wK w₁)
    (turned : ∀ i j, j < m i → ∃ i' j₁, 1 ≤ j₁ ∧ j₁ < m i' ∧
      ∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w₁ : Window (h i').left (h i').span_left (j₁ * b + c) (b - c - 1)), wK w = wK w₁) :
    (∀ i i' j j', j < m i → j' < m i' →
      ∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w' : Window (h i').left (h i').span_left (j' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w') ∧
      ∀ i, HasChart (F i) b := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd : d ≤ b := Nat.le_of_dvd hb hQ.d_dvd
  have eb : e < b := lt_of_lt_of_le hQ.e_lt hd
  have mb : ∀ i, b + b ≤ m i * b := fun i => by
    have := Nat.mul_le_mul_right b (m2 i)
    omega
  have full : ∀ {k M : ℕ}, k < M → (k + 1) * b + c ≤ M * b + c := fun hk =>
    Nat.add_le_add_right (Nat.mul_le_mul_right b hk) c
  have complete : ∀ {i : ι} {k : ℕ}, (k + 1) * b + c ≤ l i → k < m i := fun {i k} hk => by
    by_contra c'
    have := Nat.mul_le_mul_right b (show m i + 1 ≤ k + 1 by omega)
    have := hlm i
    rw [Nat.add_mul (m i), one_mul] at *
    omega
  have S₀ : ∀ i k, k < m i → Window (h i).left (h i).span_left (k * b + c) (b - c - 1) :=
    fun i k hk => slabWindow (cuts i) (h i).left (h i).span_left hcb k (hlm i ▸ full hk)
  have pair : ∀ i i', CommonUnits (h i).left (h i').left b := fun i i' =>
    ⟨fun k hk => ((units i).left k hk).symm.trans ((units i').left k hk),
      fun k hk => ((units i).right k hk).symm.trans ((units i').right k hk)⟩
  have U : ∀ i i', CommonUnits (h i).left (h i').left (b - c - 1) := fun i i' =>
    ⟨fun k hk => (pair i i').left k (by omega), fun k hk => (pair i i').right k (by omega)⟩
  -- the first heads
  have win : ∀ i, Window (h i).left (h i).span_left 0 (b - 1) := fun i => by
    have := hlm i
    have := mb i
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ ((cuts i).fixed hb (by omega)).1
  have rwin : ∀ i, Window (h i).rot.left (h i).rot.span_left 0 (b - 1) := fun i => by
    have := hlm i
    have := mb i
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _
      (((cuts i).rotate (h i).left (h i).span_left hcb).fixed hb (by omega)).1
  have first : ∀ i, ∀ k ≤ c, Letters (F i₀) k (F i) k := fun i => by
    have := hlm i
    have := mb i
    have := hlm i₀
    have := mb i₀
    exact head_letters hcb (h i₀).left (h i).left (h i₀).span_left (h i).span_left (win i₀) (win i)
      (masks i _ _).1 (masks i _ _).2 (by omega) (by omega)
  have rfirst : ∀ i, ∀ k ≤ c, Letters (rotate (F i₀)) k (rotate (F i)) k := fun i => by
    have := hlm i
    have := mb i
    have := hlm i₀
    have := mb i₀
    exact head_letters hcb (h i₀).rot.left (h i).rot.left (h i₀).rot.span_left (h i).rot.span_left
      (rwin i₀) (rwin i) (rmasks i _ _).1 (rmasks i _ _).2 (by omega) (by omega)
  have long_span : ∀ i, c < span (F i) := fun i => by
    have e1 : span (F i) = l i := (h i).span_left
    have := hlm i
    have := mb i
    omega
  have own : ∀ i i', HeadBounds (F i) (F i') (l i') b c := fun i i' =>
    headBounds_congr (bounds i') (first i) (long_span i₀) (long_span i)
  have rown : ∀ i i', HeadBounds (rotate (F i)) (rotate (F i')) (l i') b c := fun i i' =>
    headBounds_congr (rbounds i') (rfirst i) (by rw [span_rotate]; exact long_span i₀)
      (by rw [span_rotate]; exact long_span i)
  have U' := U
  have blank := blank_of_reads (hlm i₀) (m2 i₀) hcb eb (cuts i₀) (cutG i₀) (reads i₀)
  -- every pair of slabs has the same kernel
  have key : ∀ i i' j j' (hj : j < m i) (hj' : j' < m i'),
      wK (S₀ i j hj) = wK (S₀ i' j' hj') := by
    intro i i' j j' hj hj'
    by_cases differ : ∃ (i i' : ι) (k k' : ℕ) (hk : k < m i) (hk' : k' < m i')
        (x y : Fin (b - c - 1)), y.val = x.val + c ∧ wK (S₀ i k hk) x y ≠ wK (S₀ i' k' hk') x y
    swap
    · refine wK_eq_of_corners (S₀ i j hj) (S₀ i' j' hj') (U i i') (upper i i' j j' hj hj' _ _)
        fun x y hy _ => ?_
      by_contra c'
      exact differ ⟨i, i', j, j', hj, hj', x, y, hy, c'⟩
    -- the residues of the varying corners
    classical
    set V : Finset ℕ := (range b).filter fun v => ∃ (i i' : ι) (k k' : ℕ) (hk : k < m i)
      (hk' : k' < m i') (x y : Fin (b - c - 1)), y.val = x.val + c ∧ c + 1 + x.val = v ∧
        wK (S₀ i k hk) x y ≠ wK (S₀ i' k' hk') x y with hV
    have inV : ∀ (i i' : ι) (k k' : ℕ) (hk : k < m i) (hk' : k' < m i') (x y : Fin (b - c - 1)),
        y.val = x.val + c → wK (S₀ i k hk) x y ≠ wK (S₀ i' k' hk') x y → c + 1 + x.val ∈ V := by
      intro i i' k k' hk hk' x y hy ne
      have := x.isLt
      exact mem_filter.2 ⟨mem_range.2 (by omega), i, i', k, k', hk, hk', x, y, hy, rfl, ne⟩
    have neV : V.Nonempty := by
      obtain ⟨i, i', k, k', hk, hk', x, y, hy, ne⟩ := differ
      exact ⟨_, inV i i' k k' hk hk' x y hy ne⟩
    obtain ⟨v₁, hv₁⟩ : ∃ v, v = V.min' neV := ⟨_, rfl⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v, v = V.max' neV := ⟨_, rfl⟩
    have v1V : v₁ ∈ V := hv₁ ▸ V.min'_mem neV
    have v2V : v₂ ∈ V := hv₂ ▸ V.max'_mem neV
    have v12 : v₁ ≤ v₂ := hv₁ ▸ V.min'_le _ v2V
    have corner : ∀ (i i' : ι) (k k' : ℕ) (hk : k < m i) (hk' : k' < m i')
        (x y : Fin (b - c - 1)), x ≤ y → wK (S₀ i k hk) x y ≠ wK (S₀ i' k' hk') x y →
          y.val = x.val + c ∧ d ∣ c + 1 + x.val :=
      fun i i' k k' hk hk' x y xy ne =>
        upper i i' k k' hk hk' _ _ x y xy (by rwa [Matrix.sub_apply, sub_ne_zero])
    have agree : ∀ {P M s t : ℕ} {A B : Diagram} {hA : IsConnectedSkew A} {hN : span A = P}
        {hB : IsConnectedSkew B} {hM : span B = M} {q : ℕ} (u : Window hA hN s q)
        (v : Window hB hM t q),
        (∀ x y : Fin q, x ≤ y → ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) →
          wK u x y = wK v x y) → CornersOnly u v c d (c + 1) := by
      intro P M s t A B hA hN hB hM q u v H x y xy ne
      by_contra c'
      exact ne (by rw [Matrix.sub_apply, H x y xy c', sub_self])
    have flat : ∀ (i i' : ι) (k k' : ℕ) (hk : k < m i) (hk' : k' < m i') (x y : Fin (b - c - 1)),
        x ≤ y → ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) →
          wK (S₀ i k hk) x y = wK (S₀ i' k' hk') x y := fun i i' k k' hk hk' x y xy nc => by
      by_contra c'
      exact nc (corner i i' k k' hk hk' x y xy c')
    have cutsV : ∀ v ∈ V, ∀ i k, k < m i →
        IsCut (F i) (k * b + v + c) ∧ IsCut (F i) (k * b + v - 1) := by
      intro v hv i k km
      obtain ⟨-, i₁, i₂, k₀, k₀', hk, hk', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
      have dx : d ∣ c + 1 + x.val :=
        (corner i₁ i₂ k₀ k₀' hk hk' x y (by rw [Fin.le_def]; omega) ne).2
      have edge : ∀ i k, k < m i →
          IsCut (F i) (k * b + c) ∧ IsCut (F i) (k * b + c + (b - c - 1)) := by
        intro i k hk
        have le := Nat.mul_le_mul_right b (show k + 1 ≤ m i by omega)
        rw [Nat.add_mul, one_mul] at le
        have := hlm i
        refine ⟨(cuts i).after k (by omega), ?_⟩
        have e1 : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
        have e2 : k * b + c + (b - c - 1) = (k + 1) * b - 1 := by omega
        rw [e2]
        exact (cuts i).before (k + 1) (by omega) (by omega)
      have e0 := edge i₁ k₀ hk
      have e0' := edge i₂ k₀' hk'
      have ed := edge i k km
      have H := corner_cuts (S₀ i₁ k₀ hk) (S₀ i₂ k₀' hk') (U i₁ i₂) hcd
        (upper i₁ i₂ k₀ k₀' hk hk' _ _) e0.1 e0.2 e0'.1 e0'.2 hy dx ne (S₀ i k km)
        (agree _ _ fun x y xy nc => (flat i₁ i₂ k₀ k₀' hk hk' x y xy nc).trans
          (flat i i₂ k k₀' km hk' x y xy nc).symm)
        (agree _ _ fun x y xy nc => (flat i i₂ k k₀' km hk' x y xy nc).symm) ed.1 ed.2
      constructor
      · have e1 : k * b + (c + 1 + x.val) + c = k * b + c + 1 + y.val := by omega
        rw [e1]
        exact H.2
      · have e1 : k * b + (c + 1 + x.val) - 1 = k * b + c + x.val := by omega
        rw [e1]
        exact H.1
    have slabs : ∀ i i',
        SlabsAgree ((h i).board e (hreach i)) ((h i').board e (hreach i')) b c := by
      intro i i' j j' x y hj hj' hx hy hxy
      change (j + 1) * b + c ≤ l i at hj
      change (j' + 1) * b + c ≤ l i' at hj'
      have v := slabWindow (cuts i) (h i).left (h i).span_left hcb j hj
      have v' := slabWindow (cuts i') (h i').left (h i').span_left hcb j' hj'
      set I : Fin (b - c - 1) := ⟨x - c - 1, by omega⟩ with hI
      set J : Fin (b - c - 1) := ⟨y - c - 1, by omega⟩ with hJ
      have H1 := board_ent_window (e := e) (hreach := hreach i) v I J
      have H2 := board_ent_window (e := e) (hreach := hreach i') v' I J
      have ei : I.val = x - c - 1 := rfl
      have ek : J.val = y - c - 1 := rfl
      rw [show ((j * b + x : ℕ) : ℤ) = ((j * b + c : ℕ) : ℤ) + 1 + I.val by omega,
        show ((j * b + y : ℕ) : ℤ) = ((j * b + c : ℕ) : ℤ) + 1 + J.val by omega,
        show ((j' * b + x : ℕ) : ℤ) = ((j' * b + c : ℕ) : ℤ) + 1 + I.val by omega,
        show ((j' * b + y : ℕ) : ℤ) = ((j' * b + c : ℕ) : ℤ) + 1 + J.val by omega, H1, H2]
      by_contra c'
      have := (upper i i' j j' (complete hj) (complete hj') v v' I J (by rw [Fin.le_def]; omega)
        (by rwa [Matrix.sub_apply, sub_ne_zero])).1
      omega
    have strips : ∀ i i', ∀ t : ℕ, 0 < t → t < b → ∀ x : ℤ, x < b →
        ((h i).board e (hreach i)).ent x t = ((h i').board e (hreach i')).ent x t ∧
        ((h i).board e (hreach i)).ent ((l i : ℤ) - t) ((l i : ℤ) - x)
          = ((h i').board e (hreach i')).ent ((l i' : ℤ) - t) ((l i' : ℤ) - x) := by
      intro i i' t t0 tb x xb
      have u : CommonUnits (h i).left (h i').left (b - 1) :=
        ⟨fun k hk => (pair i i').left k (by omega), fun k hk => (pair i i').right k (by omega)⟩
      have hS := (masks i (win i₀) (win i)).1.symm.trans (masks i' (win i₀) (win i')).1
      have hP := (masks i (win i₀) (win i)).2.symm.trans (masks i' (win i₀) (win i')).2
      have rS := (rmasks i (rwin i₀) (rwin i)).1.symm.trans (rmasks i' (rwin i₀) (rwin i')).1
      have rP := (rmasks i (rwin i₀) (rwin i)).2.symm.trans (rmasks i' (rwin i₀) (rwin i')).2
      refine ⟨strips_of_masks u (win i) (win i') hS hP t0 tb xb, ?_⟩
      have H := strips_of_masks (e := e) (hreach := reach_rot (hreach i))
        (hreach' := reach_rot (hreach i')) (CommonUnits.rotate u) (rwin i) (rwin i') rS rP t0 tb xb
      rwa [ent_board_rot, ent_board_rot] at H
    -- the placements
    let A : Type _ := {p : ι × ℕ // p.2 + 2 ≤ m p.1}
    have lt : ∀ a : A, a.1.2 < m a.1.1 := fun a => by have := a.2; omega
    set W : ∀ a : A × A, Window (h a.1.1.1).left (h a.1.1.1).span_left (a.1.1.2 * b + c)
        (b - c - 1) := fun a => S₀ _ _ (lt a.1) with hW
    set W' : ∀ a : A × A, Window (h a.2.1.1).left (h a.2.1.1).span_left (a.2.1.2 * b + c)
        (b - c - 1) := fun a => S₀ _ _ (lt a.2) with hW'
    have place : ∀ (i : ι) (k : ℕ) (hk : k < m i), ∃ a : A,
        wK (S₀ i k hk) = wK (S₀ _ _ (lt a)) := by
      intro i k hk
      obtain ⟨i', k₁, a1, e1⟩ := straight i k hk
      exact ⟨⟨(i', k₁), a1⟩, e1 _ _⟩
    have member : ∀ (i i' : ι) (k k' : ℕ) (hk : k < m i) (hk' : k' < m i'), ∃ a : A × A,
        wK (S₀ i k hk) = wK (W a) ∧ wK (S₀ i' k' hk') = wK (W' a) := by
      intro i i' k k' hk hk'
      obtain ⟨a, e1⟩ := place i k hk
      obtain ⟨a', e2⟩ := place i' k' hk'
      exact ⟨(a, a'), e1, e2⟩
    have T : ∀ a : A, ∃ i', ∃ t, 1 ≤ t ∧ t < m i' ∧
        ∀ w₁ : Window (h i').left (h i').span_left (t * b + c) (b - c - 1),
          wK (S₀ _ _ (lt a)) = wK w₁ := by
      intro a
      obtain ⟨i', t, t1, tm, e1⟩ := turned _ _ (lt a)
      exact ⟨i', t, t1, tm, fun w₁ => e1 _ w₁⟩
    choose σ τ τ1 τm τK using T
    have onD : ∀ D, D ∣ b → (∀ (i i' : ι) (k k' : ℕ) (hk : k < m i) (hk' : k' < m i')
        (x y : Fin (b - c - 1)), y.val = x.val + c →
          wK (S₀ i k hk) x y ≠ wK (S₀ i' k' hk') x y → D ∣ c + 1 + x.val) →
        ∀ v ∈ V, D ∣ v ∧ D ≤ v ∧ v + D ≤ b := by
      intro D Db conf v hv
      obtain ⟨vb, i₁, i₂, k₀, k₀', hk, hk', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
      rw [mem_range] at vb
      have dv := conf i₁ i₂ k₀ k₀' hk hk' x y hy ne
      have h1 := Nat.le_of_dvd (by omega) dv
      have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_sub Db dv)
      exact ⟨dv, h1, by omega⟩
    have domains : ∀ D < b, c < D → (∀ v ∈ V, D ∣ v ∧ D ≤ v ∧ v + D ≤ b) →
        ∀ i i' k k', k + 2 ≤ m i → k' + 2 ≤ m i' →
        SlabDomains (h i) (h i') (hreach i) (hreach i') b c D (b - c - 1) (k * b + c)
          (k' * b + c) Q := by
      intro D lt' cD on i i' k k' hk hk'
      have cutF : ∀ i k, (k + 1) * b + c ≤ l i → ∃ v, D ≤ v ∧ v + D ≤ b ∧
          IsCut (F i) (k * b + v + c) := fun i k hk =>
        ⟨v₁, (on v₁ v1V).2.1, (on v₁ v1V).2.2, (cutsV v₁ v1V i k (complete hk)).1⟩
      have m1 := Nat.mul_le_mul_right b hk
      have m1' := Nat.mul_le_mul_right b hk'
      have t1 := mb i
      have t1' := mb i'
      have := hlm i
      have := hlm i'
      rw [Nat.add_mul] at m1 m1'
      exact
        { cuts := cuts i
          cuts' := cuts i'
          units := pair i i'
          reads := reads i
          reads' := reads i'
          slabs := slabs i i'
          long := fun x r hr => ⟨long_of_slab_cuts (cuts i) hcb lt' (cutF i) x r hr,
            long_of_slab_cuts (cuts i') hcb lt' (cutF i') x r hr⟩
          strips := strips i i'
          low := by omega
          low' := by omega
          two := by omega
          two' := by omega
          room := by omega
          room' := by omega }
    have conf' : ∀ D, (∀ a : A × A, ∀ x y : Fin (b - c - 1), y.val = x.val + c →
          (wK (W a) - wK (W' a)) x y ≠ 0 → D ∣ c + 1 + x.val) →
        ∀ (i i' : ι) (k k' : ℕ) (hk : k < m i) (hk' : k' < m i') (x y : Fin (b - c - 1)),
          y.val = x.val + c → wK (S₀ i k hk) x y ≠ wK (S₀ i' k' hk') x y → D ∣ c + 1 + x.val := by
      intro D H i i' k k' hk hk' x y hy ne
      obtain ⟨a, e1, e2⟩ := member i i' k k' hk hk'
      rw [e1, e2] at ne
      exact H a x y hy (by rwa [Matrix.sub_apply, sub_ne_zero])
    have room : ∀ i t, 1 ≤ t → t < m i →
        (m i - 1 - t) * b + c + (b - c - 1) + b + c ≤ l i := by
      intro i t t1 tm
      have := Nat.mul_le_mul_right b (show m i - 1 - t + 2 ≤ m i by omega)
      rw [Nat.add_mul] at this
      have := hlm i
      omega
    have all : ∀ a : A × A, wK (W a) = wK (W' a) ∧ wS (W a) = wS (W' a)
        ∧ wP (W a) = wP (W' a) := by
      intro a
      refine short_slab_of_placed (α := A × A) (n := b - c - 1)
        (h := fun a => h a.1.1.1) (h' := fun a => h a.2.1.1) (hreach := fun a => hreach a.1.1.1)
        (hreach' := fun a => hreach a.2.1.1) (p := fun a => a.1.1.2 * b + c)
        (p' := fun a => a.2.1.2 * b + c) (g := fun a => (h (σ a.1)).rot)
        (g' := fun a => (h (σ a.2)).rot) (greach := fun a => reach_rot (hreach (σ a.1)))
        (greach' := fun a => reach_rot (hreach (σ a.2)))
        (q := fun a => (m (σ a.1) - 1 - τ a.1) * b + c)
        (q' := fun a => (m (σ a.2) - 1 - τ a.2) * b + c)
        hQ W W' (fun a => U _ _) c0 hcd hcb (fun a => upper _ _ _ _ (lt a.1) (lt a.2) _ _) hgrowth
        (fun D lt' hD conf a₀ => ?_) blank (fun a => ?_) (fun a => ?_) (fun a => ?_)
        (fun a => ?_) (fun a v x y => ?_) (fun a v x y => ?_) (fun a => ?_) (fun a => ?_)
        (by omega)
        (fun D lt' hD conf a₀ i k i0 k0 i1 ik kc out row ne => ?_)
        (fun D lt' hD conf a₀ i k i0 k0 i1 ik kc out row ne => ?_) a
      · -- the domains
        obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
        have cD : c < D := lt_of_lt_of_le hcd
          (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos Db hb) dD)
        have S := domains D lt' cD (onD D Db (conf' D conf))
        exact ⟨S _ _ _ _ a₀.1.2 a₀.2.2, (S _ _ 0 0 (m2 _) (m2 _)).turn hcb
          (by omega) (by omega) (room _ _ (τ1 a₀.1) (τm a₀.1)) (room _ _ (τ1 a₀.2) (τm a₀.2))⟩
      · push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      · push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      · push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      · push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      · have := τm a.1
        have := τ1 a.1
        have jk : (m (σ a.1) - 1 - τ a.1) + τ a.1 + 1 = m (σ a.1) := by omega
        rw [wK_rot_slab (e := e) (hlm _) hcb jk v (S₀ _ _ (τm a.1)) (hreach _) x y,
          τK a.1 (S₀ _ _ (τm a.1))]
      · have := τm a.2
        have := τ1 a.2
        have jk : (m (σ a.2) - 1 - τ a.2) + τ a.2 + 1 = m (σ a.2) := by omega
        rw [wK_rot_slab (e := e) (hlm _) hcb jk v (S₀ _ _ (τm a.2)) (hreach _) x y,
          τK a.2 (S₀ _ _ (τm a.2))]
      · exact slabWindow ((cuts _).rotate (h _).left (h _).span_left hcb) (h _).rot.left
          (h _).rot.span_left hcb _
          (hlm (σ a.1) ▸ full (show m (σ a.1) - 1 - τ a.1 < m (σ a.1) by have := τm a.1; omega))
      · exact slabWindow ((cuts _).rotate (h _).left (h _).span_left hcb) (h _).rot.left
          (h _).rot.span_left hcb _
          (hlm (σ a.2) ▸ full (show m (σ a.2) - 1 - τ a.2 < m (σ a.2) by have := τm a.2; omega))
      · -- off the compared windows, on the straight heading
        obtain ⟨⟨⟨ii, j₀⟩, h1⟩, ⟨⟨ii', j₀'⟩, h2⟩⟩ := a₀
        change j₀ + 2 ≤ m ii at h1
        change j₀' + 2 ≤ m ii' at h2
        change (((((j₀ * b + c : ℕ) : ℤ) + 1 + i : ℤ)) : ZMod b) ≠ 0 at row
        change diffB ((h ii).board e (hreach ii)) ((h ii').board e (hreach ii'))
          (j₀ * b + c) (j₀' * b + c) i k ≠ 0 at ne
        change ∃ (a : A × A) (I J : Fin (b - c - 1)) (s : ℤ), (I : ℤ) = i - s * b ∧
          (J : ℤ) = k - s * b ∧
          diffB ((h ii).board e (hreach ii)) ((h ii').board e (hreach ii'))
            (j₀ * b + c) (j₀' * b + c) i k = (wK (W a) - wK (W' a)) I J
        have bz : (0 : ℤ) < b := by exact_mod_cast hb
        by_cases common : ∃ q : ℤ, 0 ≤ i - q * b ∧ i - q * b < (b - c - 1 : ℕ) ∧
            0 ≤ k - q * b ∧ k - q * b < (b - c - 1 : ℕ)
        · obtain ⟨q, i2, i3, k2, k3⟩ := common
          have q0 : 0 ≤ q := by
            by_contra c'
            have : q * (b : ℤ) ≤ -1 * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            omega
          have q1 : q ≤ 1 := by
            by_contra c'
            have : 2 * (b : ℤ) ≤ q * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            omega
          obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, (k₁ : ℤ) = j₀ + q :=
            ⟨((j₀ : ℤ) + q).toNat, by omega⟩
          obtain ⟨k₁', hk₁'⟩ : ∃ k₁ : ℕ, (k₁ : ℤ) = j₀' + q :=
            ⟨((j₀' : ℤ) + q).toNat, by omega⟩
          have m1 : k₁ < m ii := by omega
          have m1' : k₁' < m ii' := by omega
          obtain ⟨a, e1, e2⟩ := member ii ii' k₁ k₁' m1 m1'
          obtain ⟨I, hI⟩ : ∃ I : Fin (b - c - 1), (I.val : ℤ) = i - q * b :=
            ⟨⟨(i - q * b).toNat, by omega⟩, by change (((i - q * b).toNat : ℕ) : ℤ) = _; omega⟩
          obtain ⟨J, hJ⟩ : ∃ J : Fin (b - c - 1), (J.val : ℤ) = k - q * b :=
            ⟨⟨(k - q * b).toNat, by omega⟩, by change (((k - q * b).toNat : ℕ) : ℤ) = _; omega⟩
          refine ⟨a, I, J, q, hI, hJ, ?_⟩
          have shift : ∀ (j j₁ : ℕ) (z : ℤ) (t : Fin (b - c - 1)), (j₁ : ℤ) = j + q →
              (t.val : ℤ) = z - q * b →
              ((j * b + c : ℕ) : ℤ) + 1 + z = ((j₁ * b + c : ℕ) : ℤ) + 1 + t.val := by
            intro j j₁ z t ej et
            push_cast
            rw [ej, et]
            ring
          unfold diffB
          rw [shift _ _ i I hk₁ hI, shift _ _ k J hk₁ hJ, shift _ _ i I hk₁' hI,
            shift _ _ k J hk₁' hJ, board_ent_window (S₀ ii k₁ m1),
            board_ent_window (S₀ ii' k₁' m1'),
            e1, e2]
          rfl
        refine absurd (sub_eq_zero.2 ?_) ne
        obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
        have Dpos : 0 < D := Nat.pos_of_dvd_of_pos Db hb
        have cD : c < D := lt_of_lt_of_le hcd (Nat.le_of_dvd Dpos dD)
        have on := onD D Db (conf' D conf)
        obtain ⟨on1, D1, D1'⟩ := on v₁ v1V
        obtain ⟨on2, D2, D2'⟩ := on v₂ v2V
        have inrange : ∀ v ∈ V, v₁ ≤ v ∧ v ≤ v₂ := fun v hv =>
          ⟨hv₁ ▸ V.min'_le _ hv, hv₂ ▸ V.le_max' _ hv⟩
        have D2 : 2 * D ≤ b := by
          obtain ⟨z, hz⟩ := Db
          have : 2 ≤ z := by
            by_contra c'
            have : z = 0 ∨ z = 1 := by omega
            rcases this with rfl | rfl <;> omega
          have := Nat.mul_le_mul_left D this
          omega
        refine straight_rest (v₁ := v₁) (v₂ := v₂) hcb (hlm ii) (hlm ii') (m2 ii) (m2 ii')
          (cuts ii) (cuts ii') (pair ii ii') cD D1 v12 D2'
          (fun j hj => ⟨(cutsV v₂ v2V ii j hj).1, (cutsV v₁ v1V ii j hj).2⟩)
          (fun j hj => ⟨(cutsV v₂ v2V ii' j hj).1, (cutsV v₁ v1V ii' j hj).2⟩)
          (fun k k' hk hk' u u' x y xy nexy => ?_) (own ii ii) (own ii ii') D2 h1 h2 i0 k0 i1 ik kc
          (fun z => row ?_) common
        · have cy := (corner ii ii' k k' hk hk' x y xy nexy).1
          have mem := inrange _ (inV ii ii' k k' hk hk' x y cy nexy)
          exact ⟨cy, mem⟩
        · push_cast at z ⊢
          rw [ZMod.natCast_self]
          linear_combination z
      · -- off the compared windows, on the turned heading
        have bz : (0 : ℤ) < b := by exact_mod_cast hb
        obtain ⟨ii, hii⟩ : ∃ x, x = σ a₀.1 := ⟨_, rfl⟩
        obtain ⟨ii', hii'⟩ : ∃ x, x = σ a₀.2 := ⟨_, rfl⟩
        obtain ⟨t, ht⟩ : ∃ x, x = τ a₀.1 := ⟨_, rfl⟩
        obtain ⟨t', ht'⟩ : ∃ x, x = τ a₀.2 := ⟨_, rfl⟩
        have t1 : 1 ≤ t := ht ▸ τ1 a₀.1
        have t2 : t < m ii := by rw [ht, hii]; exact τm a₀.1
        have t1' : 1 ≤ t' := ht' ▸ τ1 a₀.2
        have t2' : t' < m ii' := by rw [ht', hii']; exact τm a₀.2
        change (((((m (σ a₀.1) - 1 - τ a₀.1) * b + c : ℕ) : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0 at row
        change diffB ((h (σ a₀.1)).rot.board e (reach_rot (hreach (σ a₀.1))))
          ((h (σ a₀.2)).rot.board e (reach_rot (hreach (σ a₀.2))))
          ((m (σ a₀.1) - 1 - τ a₀.1) * b + c) ((m (σ a₀.2) - 1 - τ a₀.2) * b + c) i k ≠ 0 at ne
        change ∃ (a : A × A) (I J : Fin (b - c - 1)) (s : ℤ),
          (I : ℤ) = (b - c - 1 : ℕ) - 1 - (k - s * b) ∧
          (J : ℤ) = (b - c - 1 : ℕ) - 1 - (i - s * b) ∧
          diffB ((h (σ a₀.1)).rot.board e (reach_rot (hreach (σ a₀.1))))
            ((h (σ a₀.2)).rot.board e (reach_rot (hreach (σ a₀.2))))
            ((m (σ a₀.1) - 1 - τ a₀.1) * b + c) ((m (σ a₀.2) - 1 - τ a₀.2) * b + c) i k
              = (wK (W a) - wK (W' a)) I J
        rw [← hii, ← ht] at row
        rw [← hii, ← hii', ← ht, ← ht'] at ne ⊢
        by_cases common : ∃ q : ℤ, 0 ≤ i - q * b ∧ i - q * b < (b - c - 1 : ℕ) ∧
            0 ≤ k - q * b ∧ k - q * b < (b - c - 1 : ℕ)
        · obtain ⟨q, i2, i3, k2, k3⟩ := common
          have q0 : 0 ≤ q := by
            by_contra c'
            have : q * (b : ℤ) ≤ -1 * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            omega
          have q1 : q ≤ 1 := by
            by_contra c'
            have : 2 * (b : ℤ) ≤ q * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            omega
          obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, (n₁ : ℤ) = q := ⟨q.toNat, by omega⟩
          have n1 : n₁ ≤ 1 := by omega
          have m1 : t - n₁ < m ii := by omega
          have m1' : t' - n₁ < m ii' := by omega
          obtain ⟨a, e1, e2⟩ := member ii ii' (t - n₁) (t' - n₁) m1 m1'
          obtain ⟨I, hI⟩ : ∃ I : Fin (b - c - 1), (I.val : ℤ) = i - q * b :=
            ⟨⟨(i - q * b).toNat, by omega⟩, by change (((i - q * b).toNat : ℕ) : ℤ) = _; omega⟩
          obtain ⟨J, hJ⟩ : ∃ J : Fin (b - c - 1), (J.val : ℤ) = k - q * b :=
            ⟨⟨(k - q * b).toNat, by omega⟩, by change (((k - q * b).toNat : ℕ) : ℤ) = _; omega⟩
          have hI' := I.isLt
          have hJ' := J.isLt
          refine ⟨a, ⟨b - c - 1 - 1 - J.val, by omega⟩, ⟨b - c - 1 - 1 - I.val, by omega⟩, q,
            ?_, ?_, ?_⟩
          · change (((b - c - 1 - 1 - J.val : ℕ)) : ℤ) = _
            omega
          · change (((b - c - 1 - 1 - I.val : ℕ)) : ℤ) = _
            omega
          have jk : (m ii - 1 - t + n₁) + (t - n₁) + 1 = m ii := by omega
          have jk' : (m ii' - 1 - t' + n₁) + (t' - n₁) + 1 = m ii' := by omega
          have u := slabWindow ((cuts ii).rotate (h ii).left (h ii).span_left hcb) (h ii).rot.left
            (h ii).rot.span_left hcb (m ii - 1 - t + n₁) (hlm ii ▸ full (by omega))
          have u' := slabWindow ((cuts ii').rotate (h ii').left (h ii').span_left hcb)
            (h ii').rot.left (h ii').rot.span_left hcb (m ii' - 1 - t' + n₁)
            (hlm ii' ▸ full (by omega))
          have shift : ∀ (j : ℕ) (z : ℤ) (t : Fin (b - c - 1)), (t.val : ℤ) = z - q * b →
              ((j * b + c : ℕ) : ℤ) + 1 + z = (((j + n₁) * b + c : ℕ) : ℤ) + 1 + t.val := by
            intro j z t et
            push_cast
            rw [hn₁, et]
            ring
          unfold diffB
          rw [shift _ i I hI, shift _ k J hJ, shift _ i I hI, shift _ k J hJ,
            board_ent_window u, board_ent_window u',
            wK_rot_slab (e := e) (hlm ii) hcb jk u (S₀ _ _ m1) (hreach ii) I J,
            wK_rot_slab (e := e) (hlm ii') hcb jk' u' (S₀ _ _ m1') (hreach ii') I J, e1, e2]
          rfl
        refine absurd (sub_eq_zero.2 ?_) ne
        obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
        have Dpos : 0 < D := Nat.pos_of_dvd_of_pos Db hb
        have cD : c < D := lt_of_lt_of_le hcd (Nat.le_of_dvd Dpos dD)
        have on := onD D Db (conf' D conf)
        obtain ⟨on1, D1, D1'⟩ := on v₁ v1V
        obtain ⟨on2, D2, D2'⟩ := on v₂ v2V
        have inrange : ∀ v ∈ V, v₁ ≤ v ∧ v ≤ v₂ := fun v hv =>
          ⟨hv₁ ▸ V.min'_le _ hv, hv₂ ▸ V.le_max' _ hv⟩
        have D2 : 2 * D ≤ b := by
          obtain ⟨z, hz⟩ := Db
          have : 2 ≤ z := by
            by_contra c'
            have : z = 0 ∨ z = 1 := by omega
            rcases this with rfl | rfl <;> omega
          have := Nat.mul_le_mul_left D this
          omega
        have low : ∀ {E : Diagram} (hE : IsConnectedSkew E) {L M : ℕ} (hL : span E = L),
            L = M * b + c →
            (∀ j, j < M → IsCut E (j * b + v₂ + c) ∧ IsCut E (j * b + v₁ - 1)) →
            (∀ j, j < M → IsCut E (j * b + v₁ + c) ∧ IsCut E (j * b + v₂ - 1)) →
            ∀ j, j < M → IsCut (SkewGluing.rotate E) (j * b + (b - v₁) + c) ∧
              IsCut (SkewGluing.rotate E) (j * b + (b - v₂) - 1) := by
          intro E hE L M hL hLM lo hi j hj
          have e1 : M * b = j * b + (M - 1 - j) * b + b := by
            have : M = j + (M - 1 - j) + 1 := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mul, Nat.add_mul, one_mul]
          have j2 : M - 1 - j < M := by omega
          have := (on v₁ v1V).2
          have := (on v₂ v2V).2
          exact ⟨isCut_rotate hE hL (by omega) (lo _ j2).2,
            isCut_rotate hE hL (by omega) (lo _ j2).1⟩
        have both : ∀ {E : Diagram} {M : ℕ},
            (∀ v ∈ V, ∀ j, j < M → IsCut E (j * b + v + c) ∧ IsCut E (j * b + v - 1)) →
            (∀ j, j < M → IsCut E (j * b + v₂ + c) ∧ IsCut E (j * b + v₁ - 1)) ∧
            (∀ j, j < M → IsCut E (j * b + v₁ + c) ∧ IsCut E (j * b + v₂ - 1)) := fun H =>
          ⟨fun j hj => ⟨(H v₂ v2V j hj).1, (H v₁ v1V j hj).2⟩,
            fun j hj => ⟨(H v₁ v1V j hj).1, (H v₂ v2V j hj).2⟩⟩
        have B := both fun v hv => cutsV v hv ii
        have B' := both fun v hv => cutsV v hv ii'
        refine straight_rest (e := e) (h := (h ii).rot) (h' := (h ii').rot)
          (hreach := reach_rot (hreach ii)) (hreach' := reach_rot (hreach ii')) (D := D)
          (v₁ := b - v₂) (v₂ := b - v₁) (j := m ii - 1 - t) (j' := m ii' - 1 - t') (i := i) (k := k)
          hcb (hlm ii) (hlm ii') (m2 ii) (m2 ii')
          ((cuts ii).rotate (h ii).left (h ii).span_left hcb)
          ((cuts ii').rotate (h ii').left (h ii').span_left hcb) (CommonUnits.rotate (pair ii ii'))
          cD (by omega) (by omega) (by omega)
          (low (h ii).left (h ii).span_left (hlm ii) B.1 B.2)
          (low (h ii').left (h ii').span_left (hlm ii') B'.1 B'.2)
          (fun k k' hk hk' u u' x y xy nexy => by
            have jk : k + (m ii - 1 - k) + 1 = m ii := by omega
            have jk' : k' + (m ii' - 1 - k') + 1 = m ii' := by omega
            have r1 := wK_rot_slab (e := e) (hlm ii) hcb jk u (S₀ ii _
              (show m ii - 1 - k < m ii by omega))
              (hreach ii) x y
            have r2 := wK_rot_slab (e := e) (hlm ii') hcb jk' u' (S₀ ii' _
              (show m ii' - 1 - k' < m ii' by omega))
              (hreach ii') x y
            rw [r1, r2] at nexy
            have := x.isLt
            have := y.isLt
            have xy' := Fin.le_def.1 xy
            have cy := corner ii ii' (m ii - 1 - k) (m ii' - 1 - k') (by omega) (by omega)
              ⟨b - c - 1 - 1 - y.val, by omega⟩ ⟨b - c - 1 - 1 - x.val, by omega⟩ (by
                rw [Fin.le_def]
                change b - c - 1 - 1 - y.val ≤ b - c - 1 - 1 - x.val
                omega) nexy
            have mem := inrange _ (inV ii ii' (m ii - 1 - k) (m ii' - 1 - k') (by omega) (by omega)
              ⟨b - c - 1 - 1 - y.val, by omega⟩ ⟨b - c - 1 - 1 - x.val, by omega⟩ cy.1 nexy)
            have c1 := cy.1
            change b - c - 1 - 1 - x.val = b - c - 1 - 1 - y.val + c at c1
            change v₁ ≤ c + 1 + (b - c - 1 - 1 - y.val) ∧ c + 1 + (b - c - 1 - 1 - y.val) ≤ v₂
              at mem
            exact ⟨by omega, by omega, by omega⟩)
          (rown ii ii) (rown ii ii') D2 (by omega) (by omega) i0 k0 i1 ik kc
          (fun z => row (by
            push_cast at z ⊢
            rw [ZMod.natCast_self]
            linear_combination z))
          common
    obtain ⟨a, e1, e2⟩ := member i i' j j' hj hj'
    exact e1.trans ((all a).1.trans e2.symm)
  have result : ∀ i i' j j', j < m i → j' < m i' →
      ∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w' : Window (h i').left (h i').span_left (j' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := fun i i' j j' hj hj' w w' => by
    have eq : wK w = wK w' := key i i' j j' hj hj'
    exact ⟨eq, masks_eq_of_wK_eq w w' (U i i') eq⟩
  refine ⟨result, fun i => ?_⟩
  have := hlm i
  have := mb i
  exact (chart_of_equal_slabs (h i).left (h i).span_left (hlm i) (m2 i) hcb (by omega) (cuts i)
    (own i i) (rown i i) fun j j' hj hj' w w' => (result i i j j' hj hj' w w').1).1

end SkewExistenceAyb.Slab.Initial
