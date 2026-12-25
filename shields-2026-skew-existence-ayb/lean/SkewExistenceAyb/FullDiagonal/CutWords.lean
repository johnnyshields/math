/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.CutWindow
import SkewExistenceAyb.FullDiagonal.PostInputs
import SkewExistenceAyb.FullDiagonal.WordData
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.Induction.Heights
import SkewExistenceAyb.Prefix.Inputs
import SkewExistenceAyb.Prefix.Principal

/-!
# `P(g)` for two words, on intervals touching the word

`shields-2026-skew-existence-ayb.tex`, `subsec:full-read`: the hypotheses of
`FullDiagonal/CutWindow.lean` for a coequal pair.

* `window_cut_of_words`: both transfer equations, `eq:transfer-contact` included.
* `exists_shift`: a first diagonal `q` whose signal vanishes below `g` makes the word of `F`
  repeat at distance `q` up to a cut at or beyond `g - 1`.
* `arc_shift`: hence the entries near the start are invariant under translation by `q`.
* `placement_of_shift`: every interval touching the word has a placement `g` away from both ends
  with the same residue and the same entry.

**Differs from the paper's route.**  The entries near the ends are compared through the local
block of an item and its translate, so one window serves both headings.
-/

namespace SkewExistenceAyb.FullDiagonal.Cut

open Finset SkewExistenceAyb SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

variable {d g H N q : ℕ} {A B : Diagram}

/-! ### The entries of one diagram -/

/-- The individual entry `c(y, y + T)` of a diagram of span `N`, zero off the word. -/
noncomputable def arc (hA : IsConnectedSkew A) (hN : span A = N) (T : ℕ) (y : ℤ) : HField :=
  cint (SkewExistenceAyb.ent (cM hA hN)) y ((N : ℤ) - (y + T))

theorem arc_outside (hA : IsConnectedSkew A) (hN : span A = N) {T : ℕ} {y : ℤ}
    (c : ¬(0 ≤ y ∧ y + T ≤ N)) : arc hA hN T y = 0 :=
  ite_eq_right (by omega)

theorem arc_nat (hA : IsConnectedSkew A) (hN : span A = N) {T i : ℕ} (h : i + T ≤ N) :
    arc hA hN T i = SkewExistenceAyb.ent (cM hA hN) i (N - (i + T)) := by
  rw [arc, cint, ite_eq_left (by omega)]
  congr 1
  omega

/-- An interval meeting a cut has no entry. -/
theorem arc_cut (hA : IsConnectedSkew A) (hN : span A = N) {T i c : ℕ} (h : i + T ≤ N)
    (hc : IsCut A c) (h1 : i ≤ c) (h2 : c < i + T) : arc hA hN T i = 0 := by
  rw [arc_nat hA hN h]
  exact cM_eq_zero_of_cut hA hN hc h1 h2 h

/-- Heights repeat with the letters after a cut. -/
theorem heightB_shift {D : Diagram} {a n : ℕ} (ha : heightB A a = 1)
    (w : ∀ k, 1 ≤ k → k ≤ n → wordX D k = wordX A (a + k) ∧ wordY D k = wordY A (a + k)) :
    ∀ k ≤ n, heightB D k = heightB A (a + k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.add_zero, ha]
    unfold heightB
    rw [wordHeight, Finset.sum_range_one, wordY_zero, wordX_zero, sub_zero]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    unfold heightB at h1 ⊢
    rw [show a + (k + 1) = a + k + 1 by omega, wordHeight_succ, wordHeight_succ, h1,
      (w (k + 1) (by omega) hk).1, (w (k + 1) (by omega) hk).2,
      show a + (k + 1) = a + k + 1 by omega]

theorem heightB_words {D : Diagram} {n : ℕ}
    (w : ∀ k ≤ n, wordX D k = wordX A k ∧ wordY D k = wordY A k) :
    ∀ k ≤ n, heightB D k = heightB A k := by
  intro k hk
  simp only [heightB, wordHeight]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [(w i (by omega)).1, (w i (by omega)).2]

/-- **Translation near the start.**  When the word repeats at distance `q` up to a cut `L - 1`
with `g ≤ L`, an interval of reach at most `g` starting below `g` has the same entry as its
translate by `q`. -/
theorem arc_shift (hA : IsConnectedSkew A) (hN : span A = N) (q0 : 0 < q) (hgq : g ≤ q)
    (room : q + 2 * g ≤ N) {L : ℕ} (gL : g ≤ L) (LN : L + q ≤ N) (cutL : IsCut A (L - 1))
    (words : ∀ k, 1 ≤ k → k < L → wordX A (q + k) = wordX A k ∧ wordY A (q + k) = wordY A k)
    (cq : IsCut A q) (cq1 : IsCut A (q - 1)) {T : ℕ} {y : ℤ} (T1 : 1 ≤ T) (Tg : T ≤ g)
    (lo : -(T : ℤ) ≤ y) (hi : y < g) : arc hA hN T y = arc hA hN T (y + q) := by
  have cut0 : IsCut A 0 := by
    refine ⟨by omega, ?_⟩
    unfold heightB
    rw [wordHeight, Finset.sum_range_one, wordY_zero, wordX_zero, sub_zero]
  have hL : ∀ k < L, heightB A (q + k) = heightB A k := by
    intro k hk
    have := heightB_shift (A := A) (D := A) (a := q) (n := k) cq.2
      (fun j j1 j2 => ⟨(words j j1 (by omega)).1.symm, (words j j1 (by omega)).2.symm⟩) k le_rfl
    exact this.symm
  have shiftCut : ∀ c < L, heightB A c = 1 → IsCut A (q + c) := fun c hc e =>
    ⟨by omega, by rw [hL c hc, e]⟩
  rcases lt_trichotomy y 0 with y0 | rfl | y0
  · rw [arc_outside hA hN (by omega)]
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = y + q := ⟨(y + q).toNat, by omega⟩
    rw [← hz]
    rcases lt_or_ge 0 (y + T) with c | c
    · rw [arc_cut hA hN (by omega) cq (by omega) (by omega)]
    · rw [arc_cut hA hN (by omega) cq1 (by omega) (by omega)]
  · rw [zero_add]
    have z := arc_cut hA hN (T := T) (i := 0) (by omega) cut0 le_rfl (by omega)
    rw [Nat.cast_zero] at z
    rw [z, arc_cut hA hN (by omega) cq le_rfl (by omega)]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le y0.le
  have i0 : 0 < i := by omega
  have ig : i < g := by omega
  rw [← Nat.cast_add]
  by_cases ex : ∃ c, i ≤ c ∧ c < i + T ∧ heightB A c = 1
  · obtain ⟨c, c1, c2, c3⟩ := ex
    obtain ⟨c', d1, d2, d3, d4⟩ : ∃ c', i ≤ c' ∧ c' < i + T ∧ c' < L ∧ heightB A c' = 1 := by
      rcases lt_or_ge c L with h | h
      · exact ⟨c, c1, c2, h, c3⟩
      · exact ⟨L - 1, by omega, by omega, by omega, cutL.2⟩
    rw [arc_cut hA hN (by omega) ⟨by omega, d4⟩ d1 d2,
      arc_cut hA hN (by omega) (shiftCut c' d3 d4) (by omega) (by omega)]
  have nocut : ∀ c, i ≤ c → c < i + T → heightB A c ≠ 1 := fun c c1 c2 e =>
    ex ⟨c, c1, c2, e⟩
  have iT : i + T ≤ L - 1 := by
    by_contra c
    exact nocut (L - 1) (by omega) (by omega) cutL.2
  obtain ⟨P, hP, Ps, Pw, -⟩ := exists_prefix hA cutL
  have hP' : ∀ k ≤ L - 1, heightB P k = heightB A k := heightB_words Pw
  obtain ⟨s, l, D, hD, -, si, il⟩ := exists_item_cover hP (m := i) (by omega)
    (by rw [hP' i (by omega)]; exact nocut i le_rfl (by omega))
  have sl := hD.lt_span
  have s1 := hD.one_le
  have fit : i + T ≤ s + l := by
    by_contra c
    refine nocut (s + l) (by omega) (by omega) ?_
    rw [← hP' (s + l) (by omega)]
    exact hD.cut_right.2
  have cl : heightB A (s - 1) = 1 := by
    rw [← hP' (s - 1) (by omega)]
    exact hD.cut_left.2
  have cr : heightB A (s + l) = 1 := by
    rw [← hP' (s + l) (by omega)]
    exact hD.cut_right.2
  have here : ItemOf A s l D :=
    { connected := hD.connected
      span_eq := hD.span_eq
      one_le := s1
      cut_left := ⟨by omega, cl⟩
      cut_right := ⟨by omega, cr⟩
      wordX_eq := fun k hk => (hD.wordX_eq k hk).trans (Pw (s + k) (by omega)).1
      wordY_eq := fun k hk => (hD.wordY_eq k hk).trans (Pw (s + k) (by omega)).2 }
  have there : ItemOf A (q + s) l D :=
    { connected := hD.connected
      span_eq := hD.span_eq
      one_le := by omega
      cut_left := by
        rw [show q + s - 1 = q + (s - 1) by omega]
        exact shiftCut (s - 1) (by omega) cl
      cut_right := by
        rw [show q + s + l = q + (s + l) by omega]
        exact shiftCut (s + l) (by omega) cr
      wordX_eq := fun k hk => by
        rw [here.wordX_eq k hk, show q + s + k = q + (s + k) by omega]
        exact (words (s + k) (by omega) (by omega)).1.symm
      wordY_eq := fun k hk => by
        rw [here.wordY_eq k hk, show q + s + k = q + (s + k) by omega]
        exact (words (s + k) (by omega) (by omega)).2.symm }
  have e1 := here.local_block hA hN (x := i - s) (y := s + l - (i + T)) (by omega) (by omega)
  have e2 := there.local_block hA hN (x := i - s) (y := s + l - (i + T)) (by omega) (by omega)
  rw [arc_nat hA hN (by omega), arc_nat hA hN (by omega)]
  rw [show s + (i - s) = i by omega,
    show N - (s + l - (s + l - (i + T))) = N - (i + T) by omega] at e1
  rw [show q + s + (i - s) = q + i by omega,
    show N - (q + s + l - (s + l - (i + T))) = N - (q + i + T) by omega] at e2
  rw [show i + q = q + i by omega]
  exact e1.trans e2.symm

/-! ### The repetition of the word -/

/-- **The word repeats at distance `q`.**  A first diagonal `q` with `R[q+s] = 0` for
`0 < s < g` makes the word of `F` after `q` follow the word of `F` up to a cut `L - 1` with
`g ≤ L`. -/
theorem exists_shift {h : Coequal A B N} (H : ActiveFirst h q) {P : ℕ} (hPq : P ∣ q)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → P ∣ i) (g0 : 0 < g) (gP : g ≤ P)
    (hR : ∀ s, 0 < s → s < g → coeff (q + s) h.ratio = 0) :
    ∃ L, g ≤ L ∧ L + q ≤ N ∧ IsCut A (L - 1) ∧
      (∀ k, 1 ≤ k → k < L → wordX A (q + k) = wordX A k ∧ wordY A (q + k) = wordY A k) ∧
      IsCut A q ∧ IsCut A (q - 1) := by
  have q0 := H.pos
  have Pq : P ≤ q := Nat.le_of_dvd q0 hPq
  have hA := h.span_left
  obtain ⟨twop, -, uAne, -, cq1, cq, -, -⟩ := H.lag
  have cqh : heightB A q = 1 := cq.2
  -- a cut at `N - q - 1`, from the turned pair
  have cutN : IsCut A (N - q - 1) := by
    have c := H.rot.lag.2.2.2.2.2.1.2
    change heightB (rotate A) q = 1 at c
    rw [Induction.heightB_rotate h.left (by omega), hA] at c
    exact ⟨by omega, by rw [show N - q - 1 = N - 1 - q by omega]; exact c⟩
  obtain ⟨n, E, hE, gn, qnN, cut, Es, Ew, -, hQ⟩ :=
    H.post_word_above hPq grid (c := g - 1) (by omega) (by omega)
  have Eh : ∀ j ≤ n, heightB E j = heightB A (q + j) := heightB_shift cqh Ew
  have last : heightB A (q + (N - 1 - q)) = 1 := by
    rw [show q + (N - 1 - q) = N - 1 by omega, ← hA]
    exact (closedWord_wordX_wordY h.left).height_pred
  obtain ⟨D, hD, Ds, Dw⟩ := exists_post (a := q) (n := N - 1 - q) h.left cqh last (by omega)
  have Ds' : span D = N - q := by omega
  obtain ⟨Q, hQc, Qs, Qw, Qu⟩ := exists_prefix h.left cutN
  have Qs' : span Q = N - q := by omega
  by_cases tr : IsTranslate Q D
  · refine ⟨N - q, by omega, by omega, cutN, fun k k1 k2 => ?_, cq, cq1⟩
    have w := words_of_isTranslate hQc tr (k := k) (by omega)
    have d := Dw k k1 (by omega)
    have p := Qw k (by omega)
    exact ⟨(d.1.symm.trans w.1).trans p.1, (d.2.symm.trans w.2).trans p.2⟩
  obtain ⟨l, l1, lN, lcut, lw, lu, a, -, hne, -⟩ :=
    first_difference_unconditional hQc hD Qs' Ds' tr
  have lc : l - 1 ≤ N - q - 1 := by omega
  have Qh := heightB_words Qw
  have cutA : IsCut A (l - 1) := ⟨by omega, by rw [← Qh (l - 1) lc]; exact lcut.2⟩
  have words : ∀ k, 1 ≤ k → k < l →
      wordX A (q + k) = wordX A k ∧ wordY A (q + k) = wordY A k := by
    intro k k1 k2
    have d := Dw k k1 (by omega)
    have w := lw k k2
    have p := Qw k (by omega)
    exact ⟨(d.1.symm.trans w.1).trans p.1, (d.2.symm.trans w.2).trans p.2⟩
  refine ⟨l, ?_, by omega, cutA, words, cq, cq1⟩
  by_contra short
  -- the two words have the same potentials below `g`
  have cF : PowerSeries.constantCoeff (uS h.left) = 1 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have low : ∀ t < g, coeff t (uS hE * (uS h.left)⁻¹) = if t = 0 then 1 else 0 := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_inv, cF, uS, PowerSeries.constantCoeff_mk, uA_zero, inv_one,
        mul_one]
    rw [ite_eq_right t0.ne']
    have e := hQ t (by omega)
    rw [hR t t0 ht, ite_eq_right (by omega), zero_add] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (sub_ne_zero.2 (Ne.symm uAne))
  have EF : ∀ t < g, uA hE t = uA h.left t := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [uA_zero, uA_zero]
    have s0 : 0 < g - 1 := by omega
    have c := coeff_of_quot (A := uS hE) cF s0 fun t ht => low t (by omega)
    rcases lt_or_eq_of_le (show t ≤ g - 1 by omega) with h1 | h1
    · have := c.1 t h1
      rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
    · have := c.2
      rw [low (g - 1) (by omega), ite_eq_right s0.ne', sub_eq_zero] at this
      rw [h1]
      rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  have DE : ∀ k ≤ n, uA hD k = uA hE k := by
    refine Induction.uA_eq_of_cut hE hD (c := n) (by omega) (by omega) ?_ fun k hk => ?_
    · rw [Eh n le_rfl]
      exact cut
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · exact ⟨by rw [wordX_zero, wordX_zero], by rw [wordY_zero, wordY_zero]⟩
    have d := Dw k k0 (by omega)
    have e := Ew k k0 hk
    exact ⟨d.1.trans e.1.symm, d.2.trans e.2.symm⟩
  have same : uA hD l = uA hQc l := by
    rw [DE l (by omega), EF l (by omega), Qu l (by omega)]
  refine hne ?_
  rw [same, sub_self]
  exact dh_zero _

/-! ### The placement lemma -/

/-- **The placement lemma.**  With translation by `q` near both ends, every interval touching the
word has a placement `g` away from both ends with the same residue modulo `g` and the same
entry. -/
theorem placement_of_shift [NeZero g] {c : ℕ → ℤ → HField} (gq : g ∣ q) (room : q + 4 * g ≤ N)
    (q0 : 0 < q)
    (L : ∀ (T : ℕ) (y : ℤ), 1 ≤ T → T ≤ g → -(T : ℤ) ≤ y → y < g → c T y = c T (y + q))
    (R : ∀ (T : ℕ) (y : ℤ), 1 ≤ T → T ≤ g → y ≤ N → (N : ℤ) - g < y + T → c T y = c T (y - q)) :
    ∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Inner g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ c T z = c T y := by
  intro T y T1 Tg v
  unfold Valid at v
  have gq' : g ≤ q := Nat.le_of_dvd q0 gq
  have qz : ((q : ℤ) : ZMod g) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact gq
  have up : ∀ z : ℤ, ((z + q : ℤ) : ZMod g) = z := fun z => by rw [Int.cast_add, qz, add_zero]
  have down : ∀ z : ℤ, ((z - q : ℤ) : ZMod g) = z := fun z => by rw [Int.cast_sub, qz, sub_zero]
  unfold Inner
  by_cases inner : (g : ℤ) ≤ y ∧ y + T + g ≤ N
  · exact ⟨y, inner, rfl, rfl⟩
  by_cases low : y < g
  · have e1 := L T y T1 Tg v.1 low
    by_cases a : y + q < g
    · have e2 := L T (y + q) T1 Tg (by omega) a
      exact ⟨y + q + q, by omega, by rw [up, up], (e1.trans e2).symm⟩
    · exact ⟨y + q, by omega, up y, e1.symm⟩
  have e1 := R T y T1 Tg v.2 (by omega)
  by_cases a : (N : ℤ) - g < y - q + T
  · have e2 := R T (y - q) T1 Tg (by omega) a
    exact ⟨y - q - q, by omega, by rw [down, down], (e1.trans e2).symm⟩
  · exact ⟨y - q, by omega, down y, e1.symm⟩

/-! ### The transfer equations of two words -/

variable [NeZero g] {h : Coequal A B N}
  {hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.xM i j = 0}
  {F : ℕ → ZMod g → HField}

omit [NeZero g] in
theorem entry_arc (T : ℕ) (y : ℤ) : entry h hreach T y = arc h.left h.span_left T y := rfl

omit [NeZero g] in
theorem big_of_words (W : WordLists h hreach F) (T : ℕ) (y : ℤ) (hT : g < T) :
    entry h hreach T y = 0 := by
  by_cases c : 0 ≤ y ∧ y + T ≤ N
  · exact W.large T y hT c
  · exact arc_outside h.left h.span_left c

/-- **Both transfer equations for two words.** -/
theorem window_cut_of_words (hdg : d ∣ g) (W : WordLists h hreach F) (hHg : H < g)
    (hN : (N : ZMod g) = 0) : Window hdg H N F (entry h hreach) :=
  ⟨fun _ _ _ _ h1 h2 h3 h4 iy iy' e _ xs xT =>
    difference_of_words W hHg h1 h2 h3 h4 iy iy' e hN xs (Or.inl xT),
    fun _ _ _ _ h1 h2 h3 h4 iy iy' e _ xs _ c1 c2 =>
    difference_of_words W hHg h1 h2 h3 h4 iy iy' e hN xs (Or.inr ⟨c1, c2⟩)⟩

omit [NeZero g] in
/-- The transfer equations are linear in the profiles, so the sign is immaterial. -/
theorem window_neg (hdg : d ∣ g) {c : ℕ → ℤ → HField} (E : Window hdg H N (fun u z => -F u z) c) :
    Window hdg H N F c := by
  have e1 : ∀ T y y' s, wsum1 (fun u z => -F u z) c T y y' s = -wsum1 F c T y y' s := by
    intro T y y' s
    unfold wsum1
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  have e2 : ∀ T y y' s, wsum2 H (fun u z => -F u z) c T y y' s = -wsum2 H F c T y y' s := by
    intro T y y' s
    unfold wsum2
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  constructor
  · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
    have := E.difference T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
    rwa [e1, e2, ← neg_add, neg_eq_zero] at this
  · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT a b
    have := E.contact T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT a b
    rwa [e1, e2, ← neg_add, neg_eq_zero] at this

/-- **`P(g)` for two words.**  From the lists of the pair, the translation by `q` near both ends
of the pair and the chain of growth steps from `d` to `g`, two placements of an interval of reach
at most `g` with an endpoint off `g` have the same individual entry. -/
theorem reading_of_shift [NeZero d] (W : WordLists h hreach F) (hdg : d ∣ g)
    (B₀ : ZMod d → HField) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B₀ (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B₀ (-H - i) = -B₀ i) (hblank : ∀ k ≤ H, B₀ (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B₀ (j + s) = B₀ j) → s = 0) (hN : (N : ZMod g) = 0)
    (gq : g ∣ q) (q0 : 0 < q) (room : q + 4 * g ≤ N)
    (L : ∀ (T : ℕ) (y : ℤ), 1 ≤ T → T ≤ g → -(T : ℤ) ≤ y → y < g →
      entry h hreach T y = entry h hreach T (y + q))
    (R : ∀ (T : ℕ) (y : ℤ), 1 ≤ T → T ≤ g → -(T : ℤ) ≤ y → y < g →
      entry h.rot (reach_rot hreach) T y = entry h.rot (reach_rot hreach) T (y + q))
    (n : ℕ) (δ : ℕ → ℕ) (δ0 : δ 0 = d) (δn : δ n = g) (hδ : ∀ i ≤ n, δ i ∣ g)
    (step : ∀ i < n, δ i ∣ δ (i + 1))
    (per : ∀ i (hi : i < n), ∀ s < δ i, ∀ z w : ZMod g,
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
      (s ≠ H ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ i (hi : i < n), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
      (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
        (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ H) → F s (z + w) = F s z) →
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0) :
    ∀ T, 1 ≤ T → T ≤ g →
      FullDiagonal.Same (dvd_refl g) N (entry h hreach) T := by
  have Hg : H < g := lt_of_lt_of_le hHd
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) hdg)
  have turned : entry h.rot (reach_rot hreach) = turn N (entry h hreach) := by
    funext T y
    exact entry_rot T y
  have E' : Window hdg H N F (turn N (entry h hreach)) :=
    window_neg hdg (turned ▸ window_cut_of_words hdg W.rot Hg hN)
  have move := placement_of_shift (c := entry h hreach) gq room q0 L fun T y T1 Tg yN far => by
    have e := R T (N - y - T) T1 Tg (by omega) (by omega)
    rw [turned] at e
    change entry h hreach T (N - (N - y - T) - T)
      = entry h hreach T (N - (N - y - T + q) - T) at e
    rwa [show (N : ℤ) - (N - y - T) - T = y by ring,
      show (N : ℤ) - (N - y - T + q) - T = y - q by ring] at e
  have P := wzero_off_g hdg B₀ hHd hF0 hodd hblank hper W.refl hN
    (window_cut_of_words hdg W Hg hN) (big_of_words W) E' move
    (fun h0 T t1 t2 ih y y' iy iy' e hx hxT => by
      subst h0
      refine idem_of_words_near W hdg B₀ hF0 hN t1 t2 (fun T' a b y y' v v' e off => ?_)
        y y' iy iy' e hx hxT
      refine ih T' a b y y' ?_ ?_ e off
      all_goals
        unfold FullDiagonal.Valid at v v'
        unfold Valid
        omega)
    n δ δ0 δn hδ step per grow
  intro T t1 t2 y y' v v' e off
  refine P T t1 t2 y y' ?_ ?_ e off
  all_goals
    unfold FullDiagonal.Valid at v v'
    unfold Valid
    omega

end SkewExistenceAyb.FullDiagonal.Cut
