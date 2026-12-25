/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Window.Family
import SkewExistenceAyb.Slab.Window.Rest
import SkewExistenceAyb.Slab.Initial.Final
import SkewExistenceAyb.Slab.Three.Small

/-!
# The short slab with placements read on windows

`lem:short-slab` moves a slab "to such a placement with the same complete square, its true
preceding force and the same two low units through `b - 1`".  Here a placement is a slab `j` of a
coequal pair whose hypotheses are asked only on the window of the slabs `0, ..., M - 1`, at the
reflections of that window, and on the end strips, where `M >= j + 2`, so that the window runs
through the slab after the placement.  No placement is asked of the domain's other slabs.

The placements of the turned heading are given in domains of their own, the half turns in the
applications: a slab there has the square of a compared slab reflected in the antidiagonal.

The compared slabs are a family `τ` of slabs of the straight domains.  Each needs one placement on
each heading, followed by a slab which has again the square of a compared slab.

* `window_cuts`: a corner at which two slabs differ cuts every slab of every window.
* `short_slab_of_windows`: all compared slabs have equal kernels and masks.
* `chart_of_windows`: a domain all of whose slabs are compared has a proper chart at `b`.
-/

namespace SkewExistenceAyb.Slab.Window

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix
open SkewExistenceAyb.Slab.Three (chart_of_equal_slabs headBounds_congr Letters HasChart
  first_slab_eq)
open SkewExistenceAyb.Slab.Initial (Pairs)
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

/-- The reflection of a square in the antidiagonal. -/
def anti {n : ℕ} (A : Matrix (Fin n) (Fin n) HField) : Matrix (Fin n) (Fin n) HField :=
  Matrix.of fun x y => A ⟨n - 1 - y.val, by omega⟩ ⟨n - 1 - x.val, by omega⟩

/-- **The zeros at missing positions**, from one cut before the second head and the lists at the
first two slabs. -/
theorem blank_of_window {F G : Diagram} {l e b c W : ℕ} {h : Coequal F G l}
    {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
    {Q : ℕ → ZMod b → HField} (long : 2 * b + c ≤ l) (win : 2 * b ≤ W) (hcb : c < b)
    (eb : e < b) (cut1 : IsCut F (b - 1)) (cutG : IsCut G (b - 1))
    (reads : ReadsNear (h.board e hreach) b (((c : ℤ) - e : ℤ) : ZMod b) Q W) :
    ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0 := by
  intro u hu v uv ve
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i + v = b + u := ⟨b + u - v, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j + i + e = l + u := ⟨l + u - e - i, by omega⟩
  have res : (i : ZMod b) - u = -(v : ZMod b) := by
    have z := congrArg (Nat.cast : ℕ → ZMod b) hi
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add] at z
    linear_combination z
  have inonzero : (i : ZMod b) ≠ 0 := by
    intro z
    rw [ZMod.natCast_eq_zero_iff] at z
    have : i = 0 := by
      have h1 : i < b := by omega
      exact Nat.eq_zero_of_dvd_of_lt z h1
    omega
  have il : i ≤ l := by omega
  have r := reads u hu i il (Or.inl (show i ≤ W by omega)) (show u ≤ i + e by omega)
    (show i + e ≤ l + u by omega) fun c' => inonzero c'.2.2
  rw [res] at r
  rw [← r]
  -- the arm is an interval crossing the cut before the second head, on both words
  have hs := h.span_left
  have hs' := h.span_right
  have arm : (h.board e hreach).arm u i = SkewExistenceAyb.ent h.xM i j := by
    change armF (SkewExistenceAyb.ent h.xM) l e u i = _
    rw [armF, ite_eq_left (by omega), show l + u - e - i = j by omega]
  have zero : ∀ {E : Diagram} (hE : IsConnectedSkew E) (hl : span E = l), IsCut E (b - 1) →
      SkewExistenceAyb.ent (cM hE hl) i j = 0 := by
    intro E hE hl cut
    have := cM_eq_zero_of_cut hE hl cut (i := i) (j := l - j) (by omega) (by omega) (by omega)
    rwa [show l - (l - j) = j by omega] at this
  have sub : SkewExistenceAyb.ent h.xM i j = SkewExistenceAyb.ent (cM h.right h.span_right) i j
      - SkewExistenceAyb.ent (cM h.left h.span_left) i j := by
    unfold SkewExistenceAyb.ent
    by_cases hij : i < l + 1 ∧ j < l + 1
    · rw [dite_eq_left hij, dite_eq_left hij, dite_eq_left hij]
      rfl
    · rw [dite_eq_right hij, dite_eq_right hij, dite_eq_right hij, sub_zero]
  rw [arm, sub, zero h.right h.span_right cutG, zero h.left h.span_left cut1, sub_zero]

/-- **A corner at which two slabs of the windows differ cuts every slab of every window.** -/
theorem window_cuts {ι : Type*} {F G : ι → Diagram} {l M : ι → ℕ} {b c d : ℕ}
    {h : ∀ i, Coequal (F i) (G i) (l i)} (hcb : c < b) (hcd : c < d)
    (cuts : ∀ i, WCuts (F i) (l i) b c (M i))
    (U : ∀ i i', CommonUnits (h i).left (h i').left (b - c - 1))
    (upper : ∀ i i' j j', j < M i → j' < M i' →
      ∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w' : Window (h i').left (h i').span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (S : ∀ i k, k < M i → Window (h i).left (h i).span_left (k * b + c) (b - c - 1))
    {i₁ i₂ : ι} {k₁ k₂ : ℕ} (hk₁ : k₁ < M i₁) (hk₂ : k₂ < M i₂) {x y : Fin (b - c - 1)}
    (hy : y.val = x.val + c) (ne : wK (S i₁ k₁ hk₁) x y ≠ wK (S i₂ k₂ hk₂) x y)
    (i : ι) (k : ℕ) (km : k < M i) :
    IsCut (F i) (k * b + (c + 1 + x.val) + c) ∧ IsCut (F i) (k * b + (c + 1 + x.val) - 1) := by
  have xy : x ≤ y := by
    rw [Fin.le_def]
    omega
  have corner : ∀ (i i' : ι) (k k' : ℕ) (hk : k < M i) (hk' : k' < M i')
      (x y : Fin (b - c - 1)), x ≤ y → wK (S i k hk) x y ≠ wK (S i' k' hk') x y →
        y.val = x.val + c ∧ d ∣ c + 1 + x.val :=
    fun i i' k k' hk hk' x y xy ne =>
      upper i i' k k' hk hk' _ _ x y xy (by rwa [Matrix.sub_apply, sub_ne_zero])
  have agree : ∀ {P R s t : ℕ} {A B : Diagram} {hA : IsConnectedSkew A} {hN : span A = P}
      {hB : IsConnectedSkew B} {hM : span B = R} {q : ℕ} (u : Window hA hN s q)
      (v : Window hB hM t q),
      (∀ x y : Fin q, x ≤ y → ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) →
        wK u x y = wK v x y) → CornersOnly u v c d (c + 1) := by
    intro P M s t A B hA hN hB hM q u v H x y xy ne
    by_contra c'
    exact ne (by rw [Matrix.sub_apply, H x y xy c', sub_self])
  have flat : ∀ (i i' : ι) (k k' : ℕ) (hk : k < M i) (hk' : k' < M i') (x y : Fin (b - c - 1)),
      x ≤ y → ¬(y.val = x.val + c ∧ d ∣ c + 1 + x.val) →
        wK (S i k hk) x y = wK (S i' k' hk') x y := fun i i' k k' hk hk' x y xy nc => by
    by_contra c'
    exact nc (corner i i' k k' hk hk' x y xy c')
  have dx : d ∣ c + 1 + x.val := (corner i₁ i₂ k₁ k₂ hk₁ hk₂ x y xy ne).2
  have edge : ∀ i k, k < M i →
      IsCut (F i) (k * b + c) ∧ IsCut (F i) (k * b + c + (b - c - 1)) := by
    intro i k hk
    have le := Nat.mul_le_mul_right b (show k + 1 ≤ M i by omega)
    rw [Nat.add_mul, one_mul] at le
    have := (cuts i).room
    refine ⟨(cuts i).after k (by omega) (by omega), ?_⟩
    have e1 : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
    have e2 : k * b + c + (b - c - 1) = (k + 1) * b - 1 := by omega
    rw [e2]
    exact (cuts i).before (k + 1) (by omega) hk
  have e0 := edge i₁ k₁ hk₁
  have e0' := edge i₂ k₂ hk₂
  have ed := edge i k km
  have H := corner_cuts (S i₁ k₁ hk₁) (S i₂ k₂ hk₂) (U i₁ i₂) hcd
    (upper i₁ i₂ k₁ k₂ hk₁ hk₂ _ _) e0.1 e0.2 e0'.1 e0'.2 hy dx ne (S i k km)
    (agree _ _ fun x y xy nc => (flat i₁ i k₁ k hk₁ km x y xy nc))
    (agree _ _ fun x y xy nc => (flat i₂ i k₂ k hk₂ km x y xy nc)) ed.1 ed.2
  constructor
  · have e1 : k * b + (c + 1 + x.val) + c = k * b + c + 1 + y.val := by omega
    rw [e1]
    exact H.2
  · have e1 : k * b + (c + 1 + x.val) - 1 = k * b + c + x.val := by omega
    rw [e1]
    exact H.1

section

variable {α : Type*} {A A' B B' C C' E E' : α → Diagram}
  {L L' L₂ L₂' p p' q q' N N' K K' : α → ℕ} {n e b c d D : ℕ}
  {h : ∀ a, Coequal (A a) (A' a) (L a)} {h' : ∀ a, Coequal (B a) (B' a) (L' a)}
  {hreach : ∀ a i j, i + j + e < L a → SkewExistenceAyb.ent (h a).xM i j = 0}
  {hreach' : ∀ a i j, i + j + e < L' a → SkewExistenceAyb.ent (h' a).xM i j = 0}
  {g : ∀ a, Coequal (C a) (C' a) (L₂ a)} {g' : ∀ a, Coequal (E a) (E' a) (L₂' a)}
  {greach : ∀ a i j, i + j + e < L₂ a → SkewExistenceAyb.ent (g a).xM i j = 0}
  {greach' : ∀ a i j, i + j + e < L₂' a → SkewExistenceAyb.ent (g' a).xM i j = 0}

/-- **The descent with separate domains on the two headings.** -/
theorem short_slab_of_placed [NeZero b] {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (w : ∀ a, Window (h a).left (h a).span_left (p a) n)
    (w' : ∀ a, Window (h' a).left (h' a).span_left (p' a) n)
    (hU : ∀ a, CommonUnits (h a).left (h' a).left n)
    (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    (vis : ∀ a, CornersOnly (w a) (w' a) c d (c + 1))
    (hgrowth : SlabStep b d c e Q b)
    (domains : ∀ D < b, SlabStep b d c e Q D →
      (∀ a, ∀ x y : Fin n, y.val = x.val + c → (wK (w a) - wK (w' a)) x y ≠ 0 →
        D ∣ c + 1 + x.val) →
      ∀ a, SlabDomains (h a) (h' a) (hreach a) (hreach' a) b c D n (p a) (p' a) (N a) (N' a) Q ∧
        SlabDomains (g a) (g' a) (greach a) (greach' a) b c D n (q a) (q' a) (K a) (K' a)
          fun u s => -Q u s)
    (blank : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    (phase : ∀ a, ((p a + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (phase' : ∀ a, ((p' a + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (tphase : ∀ a, ((q a + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (tphase' : ∀ a, ((q' a + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (turn : ∀ a (v : Window (g a).left (g a).span_left (q a) n) (x y : Fin n),
      wK v x y = wK (w a) ⟨n - 1 - y.val, by omega⟩ ⟨n - 1 - x.val, by omega⟩)
    (turn' : ∀ a (v : Window (g' a).left (g' a).span_left (q' a) n) (x y : Fin n),
      wK v x y = wK (w' a) ⟨n - 1 - y.val, by omega⟩ ⟨n - 1 - x.val, by omega⟩)
    (tw : ∀ a, Window (g a).left (g a).span_left (q a) n)
    (tw' : ∀ a, Window (g' a).left (g' a).span_left (q' a) n)
    (hn : n + c + 1 = b)
    (outside : ∀ D < b, SlabStep b d c e Q D →
      (∀ a, ∀ x y : Fin n, y.val = x.val + c → (wK (w a) - wK (w' a)) x y ≠ 0 →
        D ∣ c + 1 + x.val) →
      ∀ a₀, ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → i < n + b → (c : ℤ) - D < j - i → j - i ≤ c →
      ¬(i < n ∧ j < n) → (((p a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0 →
      diffB ((h a₀).board e (hreach a₀)) ((h' a₀).board e (hreach' a₀)) (p a₀) (p' a₀) i j ≠ 0 →
      ∃ (a : α) (I J : Fin n) (s : ℤ), (I : ℤ) = i - s * b ∧ (J : ℤ) = j - s * b ∧
        diffB ((h a₀).board e (hreach a₀)) ((h' a₀).board e (hreach' a₀)) (p a₀) (p' a₀) i j
          = (wK (w a) - wK (w' a)) I J)
    (toutside : ∀ D < b, SlabStep b d c e Q D →
      (∀ a, ∀ x y : Fin n, y.val = x.val + c → (wK (w a) - wK (w' a)) x y ≠ 0 →
        D ∣ c + 1 + x.val) →
      ∀ a₀, ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → i < n + b → (c : ℤ) - D < j - i → j - i ≤ c →
      ¬(i < n ∧ j < n) → (((q a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0 →
      diffB ((g a₀).board e (greach a₀)) ((g' a₀).board e (greach' a₀)) (q a₀) (q' a₀) i j ≠ 0 →
      ∃ (a : α) (I J : Fin n) (s : ℤ), (I : ℤ) = n - 1 - (j - s * b) ∧
        (J : ℤ) = n - 1 - (i - s * b) ∧
        diffB ((g a₀).board e (greach a₀)) ((g' a₀).board e (greach' a₀)) (q a₀) (q' a₀) i j
          = (wK (w a) - wK (w' a)) I J)
    (a : α) : wK (w a) = wK (w' a) ∧ wS (w a) = wS (w' a) ∧ wP (w a) = wP (w' a) := by
  have hrange : ∀ x : Corner n c d (c + 1), 0 < c + 1 + x.1.val ∧ c + 1 + x.1.val < b := by
    intro x
    have := x.2.2
    omega
  refine short_slab_family hQ w w' hU hcd vis hrange hgrowth (fun D D' hD _ conf a₀ => ?_) a
  obtain ⟨hdD, hDb⟩ := hD.dvd hQ.d_dvd
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hcD : c < D := lt_of_lt_of_le hcd
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hDb hb) hdD)
  rcases lt_or_eq_of_le (Nat.le_of_dvd hb hDb) with lt | rfl
  · obtain ⟨S, T⟩ := domains D lt hD conf a₀
    have heD : e < D := lt_of_lt_of_le hQ.e_lt
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hDb hb) hdD)
    exact subtracted_of_placements hQ w w' a₀ S T c0 hcb heD hcD hDb lt hn blank (phase a₀)
      (phase' a₀) (tphase a₀) (tphase' a₀) (turn a₀) (turn' a₀) (tw a₀) (tw' a₀)
      (outside D lt hD conf a₀) (toutside D lt hD conf a₀)
  intro i hi
  refine absurd hi fun dv => ?_
  have inside : 0 < famCol D i ∧ famCol D i < D := by
    rcases i with x | x
    · exact hrange x
    · have := hrange x
      change 0 < D - (c + 1 + x.1.val) ∧ D - (c + 1 + x.1.val) < D
      omega
  have := Nat.le_of_dvd inside.1 dv
  omega

end

/-- The hypotheses on the windows of one heading give the domains of any two placements, once a
residue `v` cuts every slab of every window. -/
theorem window_domains {ι : Type*} {F G : ι → Diagram} {l M : ι → ℕ} {e b c d D v : ℕ}
    {h : ∀ i, Coequal (F i) (G i) (l i)}
    {hreach : ∀ i x y, x + y + e < l i → SkewExistenceAyb.ent (h i).xM x y = 0}
    {Q : ℕ → ZMod b → HField} (hcb : c < b) (M2 : ∀ i, 2 ≤ M i)
    (cuts : ∀ i, WCuts (F i) (l i) b c (M i))
    (units : ∀ i i', CommonUnits (h i).left (h i').left b)
    (reads : ∀ i, ReadsNear ((h i).board e (hreach i)) b (((c : ℤ) - e : ℤ) : ZMod b) Q
      (M i * b + c))
    (upper : ∀ i i' j j', j < M i → j' < M i' →
      ∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w' : Window (h i').left (h i').span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (masks : ∀ i i', ∀ (w : Window (h i).left (h i).span_left 0 (b - 1))
      (w' : Window (h i').left (h i').span_left 0 (b - 1)), wS w = wS w' ∧ wP w = wP w')
    (rmasks : ∀ i i', ∀ (w : Window (h i).rot.left (h i).rot.span_left 0 (b - 1))
      (w' : Window (h i').rot.left (h i').rot.span_left 0 (b - 1)), wS w = wS w' ∧ wP w = wP w')
    (D0 : D < b) (D1 : D ≤ v) (v2 : v + D ≤ b)
    (low : ∀ i k, k < M i → IsCut (F i) (k * b + v + c))
    (i i' : ι) (j j' : ℕ) (hj : j + 2 ≤ M i) (hj' : j' + 2 ≤ M i') :
    SlabDomains (h i) (h i') (hreach i) (hreach i') b c D (b - c - 1) (j * b + c) (j' * b + c)
      (M i) (M i') Q := by
  have hb : 0 < b := by omega
  have room : ∀ i, 2 * b + c ≤ l i := fun i => by
    have := Nat.mul_le_mul_right b (M2 i)
    have := (cuts i).room
    omega
  have slab : ∀ i k, k < M i → Window (h i).left (h i).span_left (k * b + c) (b - c - 1) :=
    fun i k hk => slabWindow_w (cuts i) (h i).left (h i).span_left hcb k hk
  have win : ∀ i, Window (h i).left (h i).span_left 0 (b - 1) := fun i => by
    have := room i
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    have c5 : b - 1 = 1 * b - 1 := by rw [one_mul]
    exact sep_of_isCut _ _ (c5 ▸ (cuts i).before 1 le_rfl (cuts i).one)
  have rwin : ∀ i, Window (h i).rot.left (h i).rot.span_left 0 (b - 1) := fun i => by
    have := room i
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ (isCut_rotate (h i).left (h i).span_left (p := l i - b) (q := b - 1)
      (by omega) (cuts i).far)
  have slabs : SlabsAgreeW ((h i).board e (hreach i)) ((h i').board e (hreach i')) b c (M i)
      (M i') := by
    intro k k' x y hk hk' hx hy hxy
    have w := slab i k hk
    have w' := slab i' k' hk'
    set I : Fin (b - c - 1) := ⟨x - c - 1, by omega⟩ with hI
    set J : Fin (b - c - 1) := ⟨y - c - 1, by omega⟩ with hJ
    have H1 := board_ent_window (e := e) (hreach := hreach i) w I J
    have H2 := board_ent_window (e := e) (hreach := hreach i') w' I J
    have ei : I.val = x - c - 1 := rfl
    have ek : J.val = y - c - 1 := rfl
    rw [show ((k * b + x : ℕ) : ℤ) = ((k * b + c : ℕ) : ℤ) + 1 + I.val by omega,
      show ((k * b + y : ℕ) : ℤ) = ((k * b + c : ℕ) : ℤ) + 1 + J.val by omega,
      show ((k' * b + x : ℕ) : ℤ) = ((k' * b + c : ℕ) : ℤ) + 1 + I.val by omega,
      show ((k' * b + y : ℕ) : ℤ) = ((k' * b + c : ℕ) : ℤ) + 1 + J.val by omega, H1, H2]
    by_contra c'
    have := (upper i i' k k' hk hk' w w' I J (by rw [Fin.le_def]; omega)
      (by rwa [Matrix.sub_apply, sub_ne_zero])).1
    omega
  have strips : ∀ t : ℕ, 0 < t → t < b → ∀ x : ℤ, x < b →
      ((h i).board e (hreach i)).ent x t = ((h i').board e (hreach i')).ent x t ∧
      ((h i).board e (hreach i)).ent ((l i : ℤ) - t) ((l i : ℤ) - x)
        = ((h i').board e (hreach i')).ent ((l i' : ℤ) - t) ((l i' : ℤ) - x) := by
    intro t t0 tb x xb
    have u : CommonUnits (h i).left (h i').left (b - 1) :=
      ⟨fun k hk => (units i i').left k (by omega), fun k hk => (units i i').right k (by omega)⟩
    refine ⟨strips_of_masks u (win i) (win i') (masks i i' _ _).1 (masks i i' _ _).2 t0 tb xb,
      ?_⟩
    have H := strips_of_masks (e := e) (hreach := reach_rot (hreach i))
      (hreach' := reach_rot (hreach i')) (CommonUnits.rotate u) (rwin i) (rwin i')
      (rmasks i i' _ _).1 (rmasks i i' _ _).2 t0 tb xb
    rwa [ent_board_rot, ent_board_rot] at H
  have m1 := Nat.mul_le_mul_right b hj
  have m1' := Nat.mul_le_mul_right b hj'
  have t1 := Nat.mul_le_mul_right b (M2 i)
  have t1' := Nat.mul_le_mul_right b (M2 i')
  rw [Nat.add_mul] at m1 m1'
  exact
    { cuts := cuts i
      cuts' := cuts i'
      units := units i i'
      reads := reads i
      reads' := reads i'
      slabs := slabs
      long := fun x r hr hx => long_w (cuts i) hcb D0 (fun k hk => ⟨v, D1, v2, low i k hk⟩)
        x r hr hx
      long' := fun x r hr hx => long_w (cuts i') hcb D0 (fun k hk => ⟨v, D1, v2, low i' k hk⟩)
        x r hr hx
      strips := strips
      low := by omega
      low' := by omega
      two := M2 i
      two' := M2 i'
      room := by omega
      room' := by omega }

/-- **`lem:short-slab` with placements read on windows** (`0 < c < d`, `e < d`, either sign of
`c - e`).  `F i` are the domains of the straight heading and `F' k` those of the turned one, each
with its window `M`; the lists on the turned heading are `-Q`.  The compared slabs are the slabs
`tj t` of `F (ti t)`.  Each has the complete square of a slab `j` of a domain whose window has at
least `j + 2` slabs, followed there by the square of a compared slab, on the straight heading, and
the same reflected on the turned heading.  Then all compared slabs have equal individual entries
and ordered masks.  A domain all of whose slabs are compared has a proper chart at `b`. -/
theorem short_slab_of_windows {ι κ τ : Type*} {F G : ι → Diagram} {l M : ι → ℕ}
    {F' G' : κ → Diagram} {l' M' : κ → ℕ} {e b c d : ℕ} [NeZero b]
    {h : ∀ i, Coequal (F i) (G i) (l i)}
    {hreach : ∀ i x y, x + y + e < l i → SkewExistenceAyb.ent (h i).xM x y = 0}
    {h' : ∀ k, Coequal (F' k) (G' k) (l' k)}
    {hreach' : ∀ k x y, x + y + e < l' k → SkewExistenceAyb.ent (h' k).xM x y = 0}
    {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q) (i₀ : ι) (k₀ : κ)
    (c0 : 0 < c) (hcd : c < d) (hcb : c < b)
    -- the domains of the straight heading
    (M2 : ∀ i, 2 ≤ M i) (cuts : ∀ i, WCuts (F i) (l i) b c (M i))
    (cutG : IsCut (G i₀) (b - 1))
    (units : ∀ i, CommonUnits (h i₀).left (h i).left b)
    (reads : ∀ i, ReadsNear ((h i).board e (hreach i)) b (((c : ℤ) - e : ℤ) : ZMod b) Q
      (M i * b + c))
    (upper : ∀ i i' j j', j < M i → j' < M i' →
      ∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w' : Window (h i').left (h i').span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (masks : ∀ i, ∀ (v : Window (h i₀).left (h i₀).span_left 0 (b - 1))
      (v' : Window (h i).left (h i).span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (rmasks : ∀ i, ∀ (v : Window (h i₀).rot.left (h i₀).rot.span_left 0 (b - 1))
      (v' : Window (h i).rot.left (h i).rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (bounds : ∀ i, HeadBounds (F i₀) (F i) (M i * b + c) b c)
    -- the domains of the turned heading
    (N2 : ∀ k, 2 ≤ M' k) (tcuts : ∀ k, WCuts (F' k) (l' k) b c (M' k))
    (tunits : ∀ k, CommonUnits (h' k₀).left (h' k).left b)
    (treads : ∀ k, ReadsNear ((h' k).board e (hreach' k)) b (((c : ℤ) - e : ℤ) : ZMod b)
      (fun u s => -Q u s) (M' k * b + c))
    (tupper : ∀ k k' j j', j < M' k → j' < M' k' →
      ∀ (w : Window (h' k).left (h' k).span_left (j * b + c) (b - c - 1))
        (w' : Window (h' k').left (h' k').span_left (j' * b + c) (b - c - 1)),
        CornersOnly w w' c d (c + 1))
    (tmasks : ∀ k, ∀ (v : Window (h' k₀).left (h' k₀).span_left 0 (b - 1))
      (v' : Window (h' k).left (h' k).span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (trmasks : ∀ k, ∀ (v : Window (h' k₀).rot.left (h' k₀).rot.span_left 0 (b - 1))
      (v' : Window (h' k).rot.left (h' k).rot.span_left 0 (b - 1)), wS v = wS v' ∧ wP v = wP v')
    (tbounds : ∀ k, HeadBounds (F' k₀) (F' k) (M' k * b + c) b c)
    (hgrowth : SlabStep b d c e Q b)
    -- the compared slabs and their placements
    (ti : τ → ι) (tj : τ → ℕ) (tlt : ∀ t, tj t < M (ti t))
    (base : ∃ t, ∀ (w : Window (h i₀).left (h i₀).span_left (0 * b + c) (b - c - 1))
      (w₀ : Window (h (ti t)).left (h (ti t)).span_left (tj t * b + c) (b - c - 1)),
      wK w = wK w₀)
    (tbase : ∃ t, ∀ (v : Window (h' k₀).left (h' k₀).span_left (0 * b + c) (b - c - 1))
      (w₀ : Window (h (ti t)).left (h (ti t)).span_left (tj t * b + c) (b - c - 1)),
      wK v = anti (wK w₀))
    (straight : ∀ t, ∃ i j, j + 2 ≤ M i ∧
      (∀ (w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1))
        (w₀ : Window (h (ti t)).left (h (ti t)).span_left (tj t * b + c) (b - c - 1)),
        wK w = wK w₀) ∧
      ∃ s, ∀ (w : Window (h i).left (h i).span_left ((j + 1) * b + c) (b - c - 1))
        (w₀ : Window (h (ti s)).left (h (ti s)).span_left (tj s * b + c) (b - c - 1)),
        wK w = wK w₀)
    (turned : ∀ t, ∃ k j, j + 2 ≤ M' k ∧
      (∀ (v : Window (h' k).left (h' k).span_left (j * b + c) (b - c - 1))
        (w₀ : Window (h (ti t)).left (h (ti t)).span_left (tj t * b + c) (b - c - 1)),
        wK v = anti (wK w₀)) ∧
      ∃ s, ∀ (v : Window (h' k).left (h' k).span_left ((j + 1) * b + c) (b - c - 1))
        (w₀ : Window (h (ti s)).left (h (ti s)).span_left (tj s * b + c) (b - c - 1)),
        wK v = anti (wK w₀)) :
    (∀ t t', ∀ (w : Window (h (ti t)).left (h (ti t)).span_left (tj t * b + c) (b - c - 1))
        (w' : Window (h (ti t')).left (h (ti t')).span_left (tj t' * b + c) (b - c - 1)),
        wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w') ∧
      ∀ i, l i = M i * b + c → (∀ j < M i, ∃ t, ti t = i ∧ tj t = j) →
        HeadBounds (rotate (F i)) (rotate (F i)) (l i) b c → HasChart (F i) b := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd : d ≤ b := Nat.le_of_dvd hb hQ.d_dvd
  have eb : e < b := lt_of_lt_of_le hQ.e_lt hd
  have room : ∀ i, 2 * b + c ≤ l i := fun i => by
    have := Nat.mul_le_mul_right b (M2 i)
    have := (cuts i).room
    omega
  have troom : ∀ k, 2 * b + c ≤ l' k := fun k => by
    have := Nat.mul_le_mul_right b (N2 k)
    have := (tcuts k).room
    omega
  have S : ∀ i k, k < M i → Window (h i).left (h i).span_left (k * b + c) (b - c - 1) :=
    fun i k hk => slabWindow_w (cuts i) (h i).left (h i).span_left hcb k hk
  have S' : ∀ i k, k < M' i → Window (h' i).left (h' i).span_left (k * b + c) (b - c - 1) :=
    fun i k hk => slabWindow_w (tcuts i) (h' i).left (h' i).span_left hcb k hk
  have pair : ∀ i i', CommonUnits (h i).left (h i').left b := fun i i' =>
    ⟨fun k hk => ((units i).left k hk).symm.trans ((units i').left k hk),
      fun k hk => ((units i).right k hk).symm.trans ((units i').right k hk)⟩
  have tpair : ∀ i i', CommonUnits (h' i).left (h' i').left b := fun i i' =>
    ⟨fun k hk => ((tunits i).left k hk).symm.trans ((tunits i').left k hk),
      fun k hk => ((tunits i).right k hk).symm.trans ((tunits i').right k hk)⟩
  have U : ∀ i i', CommonUnits (h i).left (h i').left (b - c - 1) := fun i i' =>
    ⟨fun k hk => (pair i i').left k (by omega), fun k hk => (pair i i').right k (by omega)⟩
  have U' : ∀ i i', CommonUnits (h' i).left (h' i').left (b - c - 1) := fun i i' =>
    ⟨fun k hk => (tpair i i').left k (by omega), fun k hk => (tpair i i').right k (by omega)⟩
  have c5 : b - 1 = 1 * b - 1 := by rw [one_mul]
  -- the initial heads
  have win : ∀ i, Window (h i).left (h i).span_left 0 (b - 1) := fun i => by
    have := room i
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ (c5 ▸ (cuts i).before 1 le_rfl (cuts i).one)
  have rwin : ∀ i, Window (h i).rot.left (h i).rot.span_left 0 (b - 1) := fun i => by
    have := room i
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ (isCut_rotate (h i).left (h i).span_left (p := l i - b) (q := b - 1)
      (by omega) (cuts i).far)
  have twin : ∀ i, Window (h' i).left (h' i).span_left 0 (b - 1) := fun i => by
    have := troom i
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ (c5 ▸ (tcuts i).before 1 le_rfl (tcuts i).one)
  have trwin : ∀ i, Window (h' i).rot.left (h' i).rot.span_left 0 (b - 1) := fun i => by
    have := troom i
    refine ⟨by omega, sep_zero _ _, ?_⟩
    rw [Nat.zero_add]
    exact sep_of_isCut _ _ (isCut_rotate (h' i).left (h' i).span_left (p := l' i - b)
      (q := b - 1) (by omega) (tcuts i).far)
  have mpair : ∀ i i', ∀ (w : Window (h i).left (h i).span_left 0 (b - 1))
      (w' : Window (h i').left (h i').span_left 0 (b - 1)), wS w = wS w' ∧ wP w = wP w' :=
    fun i i' w w' => ⟨(masks i (win i₀) w).1.symm.trans (masks i' (win i₀) w').1,
      (masks i (win i₀) w).2.symm.trans (masks i' (win i₀) w').2⟩
  have rmpair : ∀ i i', ∀ (w : Window (h i).rot.left (h i).rot.span_left 0 (b - 1))
      (w' : Window (h i').rot.left (h i').rot.span_left 0 (b - 1)), wS w = wS w' ∧ wP w = wP w' :=
    fun i i' w w' => ⟨(rmasks i (rwin i₀) w).1.symm.trans (rmasks i' (rwin i₀) w').1,
      (rmasks i (rwin i₀) w).2.symm.trans (rmasks i' (rwin i₀) w').2⟩
  have tmpair : ∀ i i', ∀ (w : Window (h' i).left (h' i).span_left 0 (b - 1))
      (w' : Window (h' i').left (h' i').span_left 0 (b - 1)), wS w = wS w' ∧ wP w = wP w' :=
    fun i i' w w' => ⟨(tmasks i (twin k₀) w).1.symm.trans (tmasks i' (twin k₀) w').1,
      (tmasks i (twin k₀) w).2.symm.trans (tmasks i' (twin k₀) w').2⟩
  have trmpair : ∀ i i', ∀ (w : Window (h' i).rot.left (h' i).rot.span_left 0 (b - 1))
      (w' : Window (h' i').rot.left (h' i').rot.span_left 0 (b - 1)),
      wS w = wS w' ∧ wP w = wP w' :=
    fun i i' w w' => ⟨(trmasks i (trwin k₀) w).1.symm.trans (trmasks i' (trwin k₀) w').1,
      (trmasks i (trwin k₀) w).2.symm.trans (trmasks i' (trwin k₀) w').2⟩
  have blank : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0 := by
    have := Nat.mul_le_mul_right b (M2 i₀)
    have cut1 : IsCut (F i₀) (b - 1) := c5 ▸ (cuts i₀).before 1 le_rfl (cuts i₀).one
    exact blank_of_window (W := M i₀ * b + c) (room i₀) (by omega) hcb eb cut1 cutG (reads i₀)
  -- the first heads
  have first : ∀ i, ∀ k ≤ c, Letters (F i₀) k (F i) k := fun i => by
    have := room i
    have := room i₀
    exact head_letters hcb (h i₀).left (h i).left (h i₀).span_left (h i).span_left (win i₀) (win i)
      (masks i _ _).1 (masks i _ _).2 (by omega) (by omega)
  have tfirst : ∀ i, ∀ k ≤ c, Letters (F' k₀) k (F' i) k := fun i => by
    have := troom i
    have := troom k₀
    exact head_letters hcb (h' k₀).left (h' i).left (h' k₀).span_left (h' i).span_left (twin k₀)
      (twin i) (tmasks i _ _).1 (tmasks i _ _).2 (by omega) (by omega)
  have long_span : ∀ i, c < span (F i) := fun i => by
    have e1 : span (F i) = l i := (h i).span_left
    have := room i
    omega
  have tlong_span : ∀ i, c < span (F' i) := fun i => by
    have e1 : span (F' i) = l' i := (h' i).span_left
    have := troom i
    omega
  have own : ∀ i i', HeadBounds (F i) (F i') (M i' * b + c) b c := fun i i' =>
    headBounds_congr (bounds i') (first i) (long_span i₀) (long_span i)
  have town : ∀ i i', HeadBounds (F' i) (F' i') (M' i' * b + c) b c := fun i i' =>
    headBounds_congr (tbounds i') (tfirst i) (tlong_span k₀) (tlong_span i)
  -- the compared squares
  have T : ∀ t, Window (h (ti t)).left (h (ti t)).span_left (tj t * b + c) (b - c - 1) :=
    fun t => S _ _ (tlt t)
  have init : ∀ i (w : Window (h i).left (h i).span_left (0 * b + c) (b - c - 1)),
      ∃ t, wK w = wK (T t) := by
    intro i w
    obtain ⟨t, ht⟩ := base
    have w₀ : Window (h i₀).left (h i₀).span_left (0 * b + c) (b - c - 1) :=
      S i₀ 0 (by have := M2 i₀; omega)
    have u1 : CommonUnits (h i).left (h i₀).left (b - 1) :=
      ⟨fun k hk => (pair i i₀).left k (by omega), fun k hk => (pair i i₀).right k (by omega)⟩
    refine ⟨t, (first_slab_eq (h := h i) (h' := h i₀) u1 (win i) (win i₀) (mpair _ _ _ _).1
      (mpair _ _ _ _).2 w w₀).trans (ht w₀ (T t))⟩
  have tinit : ∀ i (v : Window (h' i).left (h' i).span_left (0 * b + c) (b - c - 1)),
      ∃ t, wK v = anti (wK (T t)) := by
    intro i v
    obtain ⟨t, ht⟩ := tbase
    have v₀ : Window (h' k₀).left (h' k₀).span_left (0 * b + c) (b - c - 1) :=
      S' k₀ 0 (by have := N2 k₀; omega)
    have u1 : CommonUnits (h' i).left (h' k₀).left (b - 1) :=
      ⟨fun k hk => (tpair i k₀).left k (by omega), fun k hk => (tpair i k₀).right k (by omega)⟩
    refine ⟨t, (first_slab_eq (h := h' i) (h' := h' k₀) u1 (twin i) (twin k₀) (tmpair _ _ _ _).1
      (tmpair _ _ _ _).2 v v₀).trans (ht v₀ (T t))⟩
  -- the placements
  choose σ p pm psq succ psucc using straight
  choose κ' q qm qsq tsucc qsucc using turned
  have key : ∀ t t', wK (T t) = wK (T t') := by
    intro t t'
    by_cases differ : ∃ (t t' : τ) (x y : Fin (b - c - 1)),
        y.val = x.val + c ∧ wK (T t) x y ≠ wK (T t') x y
    swap
    · refine wK_eq_of_corners (T t) (T t') (U _ _)
        (upper _ _ _ _ (tlt t) (tlt t') _ _) fun x y hy _ => ?_
      by_contra c'
      exact differ ⟨t, t', x, y, hy, c'⟩
    classical
    set V : Finset ℕ := (range b).filter fun v => ∃ (t t' : τ) (x y : Fin (b - c - 1)),
      y.val = x.val + c ∧ c + 1 + x.val = v ∧ wK (T t) x y ≠ wK (T t') x y with hV
    have inV : ∀ (t t' : τ) (x y : Fin (b - c - 1)), y.val = x.val + c →
        wK (T t) x y ≠ wK (T t') x y → c + 1 + x.val ∈ V := by
      intro t t' x y hy ne
      have := x.isLt
      exact mem_filter.2 ⟨mem_range.2 (by omega), t, t', x, y, hy, rfl, ne⟩
    have neV : V.Nonempty := by
      obtain ⟨t, t', x, y, hy, ne⟩ := differ
      exact ⟨_, inV t t' x y hy ne⟩
    obtain ⟨v₁, hv₁⟩ : ∃ v, v = V.min' neV := ⟨_, rfl⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v, v = V.max' neV := ⟨_, rfl⟩
    have v1V : v₁ ∈ V := hv₁ ▸ V.min'_mem neV
    have v2V : v₂ ∈ V := hv₂ ▸ V.max'_mem neV
    have v12 : v₁ ≤ v₂ := hv₁ ▸ V.min'_le _ v2V
    have inrange : ∀ v ∈ V, v₁ ≤ v ∧ v ≤ v₂ := fun v hv =>
      ⟨hv₁ ▸ V.min'_le _ hv, hv₂ ▸ V.le_max' _ hv⟩
    have corner : ∀ (t t' : τ) (x y : Fin (b - c - 1)), x ≤ y →
        wK (T t) x y ≠ wK (T t') x y → y.val = x.val + c ∧ d ∣ c + 1 + x.val :=
      fun t t' x y xy ne =>
        upper _ _ _ _ (tlt t) (tlt t') _ _ x y xy (by rwa [Matrix.sub_apply, sub_ne_zero])
    have cutsV : ∀ v ∈ V, ∀ i k, k < M i →
        IsCut (F i) (k * b + v + c) ∧ IsCut (F i) (k * b + v - 1) := by
      intro v hv i k km
      obtain ⟨-, t, t', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
      exact window_cuts (G := G) (h := h) hcb hcd cuts U upper S (tlt t) (tlt t') hy ne i k km
    -- the same corner on the turned heading
    have turnV : ∀ v ∈ V, ∀ i k, k < M' i →
        IsCut (F' i) (k * b + (b - v) + c) ∧ IsCut (F' i) (k * b + (b - v) - 1) := by
      intro v hv i k km
      obtain ⟨-, t, t', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
      have := x.isLt
      have := y.isLt
      have m1 : q t < M' (κ' t) := by have := qm t; omega
      have m2 : q t' < M' (κ' t') := by have := qm t'; omega
      set I : Fin (b - c - 1) := ⟨b - c - 1 - 1 - y.val, by omega⟩ with hI
      set J : Fin (b - c - 1) := ⟨b - c - 1 - 1 - x.val, by omega⟩ with hJ
      have e1 : (⟨b - c - 1 - 1 - J.val, by omega⟩ : Fin (b - c - 1)) = x := by
        ext
        change b - c - 1 - 1 - (b - c - 1 - 1 - x.val) = x.val
        omega
      have e2 : (⟨b - c - 1 - 1 - I.val, by omega⟩ : Fin (b - c - 1)) = y := by
        ext
        change b - c - 1 - 1 - (b - c - 1 - 1 - y.val) = y.val
        omega
      have ne' : wK (S' _ _ m1) I J ≠ wK (S' _ _ m2) I J := by
        rw [qsq t (S' _ _ m1) (T t), qsq t' (S' _ _ m2) (T t')]
        change wK (T t) ⟨b - c - 1 - 1 - J.val, _⟩ ⟨b - c - 1 - 1 - I.val, _⟩
          ≠ wK (T t') ⟨b - c - 1 - 1 - J.val, _⟩ ⟨b - c - 1 - 1 - I.val, _⟩
        rw [e1, e2]
        exact ne
      have hy' : J.val = I.val + c := by
        change b - c - 1 - 1 - x.val = b - c - 1 - 1 - y.val + c
        omega
      have H := window_cuts (G := G') (h := h') hcb hcd tcuts U' tupper S' m1 m2 hy' ne' i k km
      have ev : c + 1 + I.val = b - (c + 1 + x.val) := by
        change c + 1 + (b - c - 1 - 1 - y.val) = b - (c + 1 + x.val)
        omega
      rwa [ev] at H
    have onD : ∀ D, D ∣ b → (∀ (t t' : τ) (x y : Fin (b - c - 1)), y.val = x.val + c →
        wK (T t) x y ≠ wK (T t') x y → D ∣ c + 1 + x.val) →
        ∀ v ∈ V, D ∣ v ∧ D ≤ v ∧ v + D ≤ b := by
      intro D Db conf v hv
      obtain ⟨vb, t, t', x, y, hy, rfl, ne⟩ := mem_filter.1 hv
      rw [mem_range] at vb
      have dv := conf t t' x y hy ne
      have h1 := Nat.le_of_dvd (by omega) dv
      have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_sub Db dv)
      exact ⟨dv, h1, by omega⟩
    -- the members of the family
    have m1 : ∀ a : τ × τ, p a.1 < M (σ a.1) ∧ p a.2 < M (σ a.2) := fun a => by
      have := pm a.1
      have := pm a.2
      omega
    set W : ∀ a : τ × τ, Window (h (σ a.1)).left (h (σ a.1)).span_left (p a.1 * b + c)
        (b - c - 1) := fun a => S _ _ (m1 a).1 with hW
    set W' : ∀ a : τ × τ, Window (h (σ a.2)).left (h (σ a.2)).span_left (p a.2 * b + c)
        (b - c - 1) := fun a => S _ _ (m1 a).2 with hW'
    have eW : ∀ a, wK (W a) = wK (T a.1) := fun a => psq a.1 (W a) (T a.1)
    have eW' : ∀ a, wK (W' a) = wK (T a.2) := fun a => psq a.2 (W' a) (T a.2)
    have conf' : ∀ D, (∀ a : τ × τ, ∀ x y : Fin (b - c - 1), y.val = x.val + c →
          (wK (W a) - wK (W' a)) x y ≠ 0 → D ∣ c + 1 + x.val) →
        ∀ (t t' : τ) (x y : Fin (b - c - 1)), y.val = x.val + c →
          wK (T t) x y ≠ wK (T t') x y → D ∣ c + 1 + x.val := by
      intro D H t t' x y hy ne
      refine H (t, t') x y hy ?_
      rw [eW, eW', Matrix.sub_apply, sub_ne_zero]
      exact ne
    have all : ∀ a : τ × τ, wK (W a) = wK (W' a) ∧ wS (W a) = wS (W' a)
        ∧ wP (W a) = wP (W' a) := by
      intro a
      refine short_slab_of_placed (α := τ × τ) (n := b - c - 1)
        (h := fun a => h (σ a.1)) (h' := fun a => h (σ a.2)) (hreach := fun a => hreach (σ a.1))
        (hreach' := fun a => hreach (σ a.2)) (p := fun a => p a.1 * b + c)
        (p' := fun a => p a.2 * b + c) (g := fun a => h' (κ' a.1)) (g' := fun a => h' (κ' a.2))
        (greach := fun a => hreach' (κ' a.1)) (greach' := fun a => hreach' (κ' a.2))
        (q := fun a => q a.1 * b + c) (q' := fun a => q a.2 * b + c)
        (N := fun a => M (σ a.1)) (N' := fun a => M (σ a.2)) (K := fun a => M' (κ' a.1))
        (K' := fun a => M' (κ' a.2))
        hQ W W' (fun a => U _ _) c0 hcd hcb
        (fun a => upper _ _ _ _ (m1 a).1 (m1 a).2 _ _) hgrowth
        (fun D lt hD conf a₀ => ?_) blank (fun a => ?_) (fun a => ?_) (fun a => ?_)
        (fun a => ?_) (fun a v x y => ?_) (fun a v x y => ?_) (fun a => ?_) (fun a => ?_)
        (by omega)
        (fun D lt hD conf a₀ i k i0 k0 i1 ik kc out row ne => ?_)
        (fun D lt hD conf a₀ i k i0 k0 i1 ik kc out row ne => ?_) a
      · -- the domains
        obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
        obtain ⟨-, D1, D1'⟩ := onD D Db (conf' D conf) v₁ v1V
        refine ⟨window_domains hcb M2 cuts pair reads upper mpair rmpair lt D1 D1'
            (fun i k hk => (cutsV v₁ v1V i k hk).1) _ _ _ _ (pm a₀.1) (pm a₀.2),
          window_domains (v := b - v₂) hcb N2 tcuts tpair treads tupper tmpair trmpair lt ?_ ?_
            (fun i k hk => (turnV v₂ v2V i k hk).1) _ _ _ _ (qm a₀.1) (qm a₀.2)⟩
        · have := (onD D Db (conf' D conf) v₂ v2V).2.2
          omega
        · have := (onD D Db (conf' D conf) v₂ v2V).2.1
          have := (mem_filter.1 v2V).1
          rw [mem_range] at this
          omega
      · push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      · push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      · push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      · push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add]
      · rw [eW]
        exact congrFun (congrFun (qsq a.1 v (T a.1)) x) y
      · rw [eW']
        exact congrFun (congrFun (qsq a.2 v (T a.2)) x) y
      · exact S' _ _ (by have := qm a.1; omega)
      · exact S' _ _ (by have := qm a.2; omega)
      · -- off the compared windows, on the straight heading
        have bz : (0 : ℤ) < b := by exact_mod_cast hb
        obtain ⟨t, t'⟩ := a₀
        change (((((p t * b + c : ℕ) : ℤ) + 1 + i : ℤ)) : ZMod b) ≠ 0 at row
        change diffB ((h (σ t)).board e (hreach (σ t))) ((h (σ t')).board e (hreach (σ t')))
          (p t * b + c) (p t' * b + c) i k ≠ 0 at ne
        change ∃ (a : τ × τ) (I J : Fin (b - c - 1)) (s : ℤ), (I : ℤ) = i - s * b ∧
          (J : ℤ) = k - s * b ∧
          diffB ((h (σ t)).board e (hreach (σ t))) ((h (σ t')).board e (hreach (σ t')))
            (p t * b + c) (p t' * b + c) i k = (wK (W a) - wK (W' a)) I J
        have h1 := pm t
        have h2 := pm t'
        by_cases common : ∃ n₁ : ℤ, 0 ≤ i - n₁ * b ∧ i - n₁ * b < (b - c - 1 : ℕ) ∧
            0 ≤ k - n₁ * b ∧ k - n₁ * b < (b - c - 1 : ℕ)
        · obtain ⟨z, i2, i3, k2, k3⟩ := common
          have z0 : 0 ≤ z := by
            by_contra c'
            have : z * (b : ℤ) ≤ -1 * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            omega
          have z1 : z ≤ 1 := by
            by_contra c'
            have : 2 * (b : ℤ) ≤ z * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            omega
          -- the slab `p t + z` of the placement domain has the square of a compared slab
          have at_z : ∀ t : τ, ∃ (k₁ : ℕ) (hk : k₁ < M (σ t)) (u : τ),
              (k₁ : ℤ) = p t + z ∧ wK (S _ _ hk) = wK (T u) := by
            intro t
            have := pm t
            rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
            · exact ⟨p t, by omega, t, by omega, psq t _ _⟩
            · exact ⟨p t + 1, by omega, succ t, by omega, psucc t _ _⟩
          obtain ⟨k₁, m₁, u, hk₁, e1⟩ := at_z t
          obtain ⟨k₁', m₁', u', hk₁', e2⟩ := at_z t'
          obtain ⟨I, hI⟩ : ∃ I : Fin (b - c - 1), (I.val : ℤ) = i - z * b :=
            ⟨⟨(i - z * b).toNat, by omega⟩, by change (((i - z * b).toNat : ℕ) : ℤ) = _; omega⟩
          obtain ⟨J, hJ⟩ : ∃ J : Fin (b - c - 1), (J.val : ℤ) = k - z * b :=
            ⟨⟨(k - z * b).toNat, by omega⟩, by change (((k - z * b).toNat : ℕ) : ℤ) = _; omega⟩
          refine ⟨(u, u'), I, J, z, hI, hJ, ?_⟩
          have shift : ∀ (j j₁ : ℕ) (x : ℤ) (t : Fin (b - c - 1)), (j₁ : ℤ) = j + z →
              (t.val : ℤ) = x - z * b →
              ((j * b + c : ℕ) : ℤ) + 1 + x = ((j₁ * b + c : ℕ) : ℤ) + 1 + t.val := by
            intro j j₁ x t ej et
            push_cast
            rw [ej, et]
            ring
          unfold diffB
          rw [shift _ _ i I hk₁ hI, shift _ _ k J hk₁ hJ, shift _ _ i I hk₁' hI,
            shift _ _ k J hk₁' hJ, board_ent_window (S _ _ m₁), board_ent_window (S _ _ m₁'),
            e1, e2, eW, eW']
          rfl
        refine absurd (sub_eq_zero.2 ?_) ne
        obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
        have Dpos : 0 < D := Nat.pos_of_dvd_of_pos Db hb
        have cD : c < D := lt_of_lt_of_le hcd (Nat.le_of_dvd Dpos dD)
        have on := onD D Db (conf' D conf)
        obtain ⟨-, D1, -⟩ := on v₁ v1V
        obtain ⟨-, -, D2'⟩ := on v₂ v2V
        refine straight_rest (v₁ := v₁) (v₂ := v₂) (j := p t) (j' := p t') hcb (M2 _) (M2 _)
          (cuts _) (cuts _) (pair _ _) cD D1 v12 D2'
          (fun j hj => ⟨(cutsV v₂ v2V _ j hj).1, (cutsV v₁ v1V _ j hj).2⟩)
          (fun j hj => ⟨(cutsV v₂ v2V _ j hj).1, (cutsV v₁ v1V _ j hj).2⟩)
          h1 h2 (fun k₂ k₂' hk hk' al al' w w' x y xy nexy => ?_) (own _ _) (own _ _) i0 k0 i1
          ik kc (fun z => row ?_) common
        · have sq : ∀ (t : τ) (k₂ : ℕ) (hk : k₂ < M (σ t)),
              k₂ = 0 ∨ k₂ = p t ∨ k₂ = p t + 1 →
              ∀ w : Window (h (σ t)).left (h (σ t)).span_left (k₂ * b + c) (b - c - 1),
                ∃ u, wK w = wK (T u) := by
            intro t k₂ hk al w
            rcases al with rfl | rfl | rfl
            · exact init _ w
            · exact ⟨t, psq t w _⟩
            · exact ⟨succ t, psucc t w _⟩
          obtain ⟨u, e1⟩ := sq t k₂ hk al w
          obtain ⟨u', e2⟩ := sq t' k₂' hk' al' w'
          rw [e1, e2] at nexy
          have cy := corner u u' x y xy nexy
          exact ⟨cy.1, inrange _ (inV u u' x y cy.1 nexy)⟩
        · push_cast at z ⊢
          rw [ZMod.natCast_self]
          linear_combination z
      · -- off the compared windows, on the turned heading
        have bz : (0 : ℤ) < b := by exact_mod_cast hb
        obtain ⟨t, t'⟩ := a₀
        change (((((q t * b + c : ℕ) : ℤ) + 1 + i : ℤ)) : ZMod b) ≠ 0 at row
        change diffB ((h' (κ' t)).board e (hreach' (κ' t))) ((h' (κ' t')).board e (hreach' (κ' t')))
          (q t * b + c) (q t' * b + c) i k ≠ 0 at ne
        change ∃ (a : τ × τ) (I J : Fin (b - c - 1)) (s : ℤ),
          (I : ℤ) = (b - c - 1 : ℕ) - 1 - (k - s * b) ∧
          (J : ℤ) = (b - c - 1 : ℕ) - 1 - (i - s * b) ∧
          diffB ((h' (κ' t)).board e (hreach' (κ' t))) ((h' (κ' t')).board e (hreach' (κ' t')))
            (q t * b + c) (q t' * b + c) i k = (wK (W a) - wK (W' a)) I J
        have h1 := qm t
        have h2 := qm t'
        by_cases common : ∃ n₁ : ℤ, 0 ≤ i - n₁ * b ∧ i - n₁ * b < (b - c - 1 : ℕ) ∧
            0 ≤ k - n₁ * b ∧ k - n₁ * b < (b - c - 1 : ℕ)
        · obtain ⟨z, i2, i3, k2, k3⟩ := common
          have z0 : 0 ≤ z := by
            by_contra c'
            have : z * (b : ℤ) ≤ -1 * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            omega
          have z1 : z ≤ 1 := by
            by_contra c'
            have : 2 * (b : ℤ) ≤ z * b := mul_le_mul_of_nonneg_right (by omega) bz.le
            omega
          have at_z : ∀ t : τ, ∃ (k₁ : ℕ) (hk : k₁ < M' (κ' t)) (u : τ),
              (k₁ : ℤ) = q t + z ∧ wK (S' _ _ hk) = anti (wK (T u)) := by
            intro t
            have := qm t
            rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
            · exact ⟨q t, by omega, t, by omega, qsq t _ _⟩
            · exact ⟨q t + 1, by omega, tsucc t, by omega, qsucc t _ _⟩
          obtain ⟨k₁, m₁, u, hk₁, e1⟩ := at_z t
          obtain ⟨k₁', m₁', u', hk₁', e2⟩ := at_z t'
          obtain ⟨I, hI⟩ : ∃ I : Fin (b - c - 1), (I.val : ℤ) = i - z * b :=
            ⟨⟨(i - z * b).toNat, by omega⟩, by change (((i - z * b).toNat : ℕ) : ℤ) = _; omega⟩
          obtain ⟨J, hJ⟩ : ∃ J : Fin (b - c - 1), (J.val : ℤ) = k - z * b :=
            ⟨⟨(k - z * b).toNat, by omega⟩, by change (((k - z * b).toNat : ℕ) : ℤ) = _; omega⟩
          have hI' := I.isLt
          have hJ' := J.isLt
          refine ⟨(u, u'), ⟨b - c - 1 - 1 - J.val, by omega⟩, ⟨b - c - 1 - 1 - I.val, by omega⟩,
            z, ?_, ?_, ?_⟩
          · change (((b - c - 1 - 1 - J.val : ℕ)) : ℤ) = _
            omega
          · change (((b - c - 1 - 1 - I.val : ℕ)) : ℤ) = _
            omega
          have shift : ∀ (j j₁ : ℕ) (x : ℤ) (t : Fin (b - c - 1)), (j₁ : ℤ) = j + z →
              (t.val : ℤ) = x - z * b →
              ((j * b + c : ℕ) : ℤ) + 1 + x = ((j₁ * b + c : ℕ) : ℤ) + 1 + t.val := by
            intro j j₁ x t ej et
            push_cast
            rw [ej, et]
            ring
          unfold diffB
          rw [shift _ _ i I hk₁ hI, shift _ _ k J hk₁ hJ, shift _ _ i I hk₁' hI,
            shift _ _ k J hk₁' hJ, board_ent_window (S' _ _ m₁), board_ent_window (S' _ _ m₁'),
            e1, e2, eW, eW']
          rfl
        refine absurd (sub_eq_zero.2 ?_) ne
        obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
        have Dpos : 0 < D := Nat.pos_of_dvd_of_pos Db hb
        have cD : c < D := lt_of_lt_of_le hcd (Nat.le_of_dvd Dpos dD)
        have on := onD D Db (conf' D conf)
        obtain ⟨-, D1, D1'⟩ := on v₁ v1V
        obtain ⟨-, D2, D2'⟩ := on v₂ v2V
        have v2b : v₂ < b := mem_range.1 (mem_filter.1 v2V).1
        refine straight_rest (e := e) (v₁ := b - v₂) (v₂ := b - v₁) (j := q t) (j' := q t') hcb
          (N2 _) (N2 _) (tcuts _) (tcuts _) (tpair _ _) cD (by omega) (by omega) (by omega)
          (fun j hj => ⟨(turnV v₁ v1V _ j hj).1, (turnV v₂ v2V _ j hj).2⟩)
          (fun j hj => ⟨(turnV v₁ v1V _ j hj).1, (turnV v₂ v2V _ j hj).2⟩)
          h1 h2 (fun k₂ k₂' hk hk' al al' w w' x y xy nexy => ?_) (town _ _) (town _ _) i0 k0 i1
          ik kc (fun z => row ?_) common
        · have sq : ∀ (t : τ) (k₂ : ℕ) (hk : k₂ < M' (κ' t)),
              k₂ = 0 ∨ k₂ = q t ∨ k₂ = q t + 1 →
              ∀ w : Window (h' (κ' t)).left (h' (κ' t)).span_left (k₂ * b + c) (b - c - 1),
                ∃ u, wK w = anti (wK (T u)) := by
            intro t k₂ hk al w
            rcases al with rfl | rfl | rfl
            · exact tinit _ w
            · exact ⟨t, qsq t w _⟩
            · exact ⟨tsucc t, qsucc t w _⟩
          obtain ⟨u, e1⟩ := sq t k₂ hk al w
          obtain ⟨u', e2⟩ := sq t' k₂' hk' al' w'
          rw [e1, e2] at nexy
          have := x.isLt
          have := y.isLt
          have xy' := Fin.le_def.1 xy
          change wK (T u) ⟨b - c - 1 - 1 - y.val, _⟩ ⟨b - c - 1 - 1 - x.val, _⟩
            ≠ wK (T u') ⟨b - c - 1 - 1 - y.val, _⟩ ⟨b - c - 1 - 1 - x.val, _⟩ at nexy
          have cy := corner u u' _ _ (by
            rw [Fin.le_def]
            change b - c - 1 - 1 - y.val ≤ b - c - 1 - 1 - x.val
            omega) nexy
          have mem := inrange _ (inV u u' _ _ cy.1 nexy)
          have c1 := cy.1
          change b - c - 1 - 1 - x.val = b - c - 1 - 1 - y.val + c at c1
          change v₁ ≤ c + 1 + (b - c - 1 - 1 - y.val) ∧ c + 1 + (b - c - 1 - 1 - y.val) ≤ v₂
            at mem
          exact ⟨by omega, by omega, by omega⟩
        · push_cast at z ⊢
          rw [ZMod.natCast_self]
          linear_combination z
    have H := (all (t, t')).1
    rwa [eW, eW'] at H
  have result : ∀ t t', ∀ (w : Window (h (ti t)).left (h (ti t)).span_left (tj t * b + c)
        (b - c - 1))
      (w' : Window (h (ti t')).left (h (ti t')).span_left (tj t' * b + c) (b - c - 1)),
      wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' := fun t t' w w' => by
    have eq : wK w = wK w' := key t t'
    exact ⟨eq, masks_eq_of_wK_eq w w' (U _ _) eq⟩
  refine ⟨result, fun i hl all rbounds => ?_⟩
  have hc : HeadCuts (F i) (l i) b c :=
    { form := (cuts i).form
      before := fun j j1 hj => (cuts i).before j j1 (by
        by_contra c'
        have := Nat.mul_le_mul_right b (show M i + 1 ≤ j by omega)
        rw [Nat.add_mul] at this
        omega)
      after := fun j hj => (cuts i).after j (by
        by_contra c'
        have := Nat.mul_le_mul_right b (show M i ≤ j by omega)
        omega) hj }
  have bnd : HeadBounds (F i) (F i) (l i) b c := hl ▸ own i i
  have := room i
  have sq : ∀ j, j < M i → ∀ w : Window (h i).left (h i).span_left (j * b + c) (b - c - 1),
      ∃ t, wK w = wK (T t) := by
    intro j hj w
    obtain ⟨t, rfl, rfl⟩ := all j hj
    exact ⟨t, rfl⟩
  refine (chart_of_equal_slabs (h i).left (h i).span_left hl (M2 i) hcb (by omega) hc bnd rbounds
    fun j j' hj hj' w w' => ?_).1
  obtain ⟨t, e1⟩ := sq j hj w
  obtain ⟨t', e2⟩ := sq j' hj' w'
  rw [e1, e2]
  exact key t t'

end SkewExistenceAyb.Slab.Window
