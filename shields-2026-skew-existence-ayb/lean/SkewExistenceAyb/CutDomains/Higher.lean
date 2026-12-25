/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Strips
import SkewExistenceAyb.CutDomains.Identity

/-!
# The terms of positive grade, and `eq:cut-difference` between an item and the word

On the lower comparison of `lem:two-cuts`:

* `long_zero_closing`, `long_zero_opening`: a long entry with a private endpoint which is within `b`
  of that end of every item containing the interval vanishes.
* `large_grade_zero`: in a domain where no wide item strictly contains the placement, the terms of
  grade `u ≥ b - T` of `eq:padded-arms` vanish.
* `item_arm`: the differentiated values of an item are those of the word.
* `item_word_identity`: the first identity of `eq:cut-difference` for a placement in an item and one
  in the word, from the two families of moving products at the grades `0 < u < b - T` only.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c i v x y j h₀ T u : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- The data of a wide item of the word which contains a given interval. -/
private theorem wide_item (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (w : Wide F (b + c) y j a l) :
    b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧ a + l < N ∧
      ∃ E E', ∃ M : Matched (D := E) (D' := E') h a l,
        (∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0) ∧
          ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0 := by
  have alN : a + l < N := h.span_left ▸ w.2.1
  have hD := itemWord_spec h.left w.1 w.2.1
  obtain ⟨ha, hl, long, ν1, μ1⟩ := lower_alignment L cb N2 least hD w.1 w.2.2.1
  have rr : h.ReachLE 0 := fun i j _ _ ij => hreach i j (by omega)
  obtain ⟨E', M, -⟩ := h.reach_match_item rr hD w.1 (by have := w.2.2.1; omega)
  exact ⟨ha, hl, long, alN, _, E', M, ν1, μ1⟩

/-- A long entry with private column, within `b` of the closing of every item around it. -/
theorem long_zero_closing (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (yj : y + b ≤ j) (jN : j ≤ N) (j1 : (j : ZMod b) ≠ c)
    (near : ∀ a l, Wide F (b + c) y j a l → a + l < j + b) :
    SkewExistenceAyb.ent (cM h.left h.span_left) y (N - j) = 0 := by
  have b0 : 0 < b := by omega
  have zero := canon_large_zero L cb N2 least yj jN (Or.inr j1)
  by_cases wide : ∃ al : ℕ × ℕ, Wide F (b + c) y j al.1 al.2
  swap
  · rwa [domEntry_root h.left h.span_left fun a l w => wide ⟨(a, l), w⟩] at zero
  obtain ⟨⟨a, l⟩, w⟩ := wide
  have nr := near a l w
  obtain ⟨ha, hl, long, alN, E, E', M, ν1, μ1⟩ := wide_item L cb N2 least w
  have ay := w.2.2.2.1
  have ja := w.2.2.2.2
  try dsimp only at ay ja nr
  have ja' : j < a + l := lt_of_le_of_ne ja fun e => j1 (by
    rw [e, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 ha, hl, zero_add])
  rcases eq_or_lt_of_le ay with e | e
  · have block := M.left.local_block h.left h.span_left (x := 0) (y := l - (j - a)) (by omega)
      (by omega)
    rw [show a + 0 = y by omega, show a + l - (l - (j - a)) = j by omega] at block
    rw [block, range_one, sum_singleton]
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    rcases Nat.eq_zero_or_pos q with q0 | q0
    · rw [q0, Nat.sub_zero, μ1 _ (by omega) (by omega), mul_zero, zero_mul]
    rw [ent_cM_row_zero M.left.connected M.left.span_eq, ite_eq_right (fun e => q0.ne' e.2),
      sub_zero, mul_zero]
  have := kernel_eq_domEntry (h := h) (hreach := hreach) (a := a) (l := l) (x := y - a)
    (j := j - a) L cb N2 least w.1 alN w.2.2.1 (by omega) (by omega) (by omega) (by omega)
  rw [show a + (y - a) = y by omega, show a + (j - a) = j by omega] at this
  rw [this, zero]

/-- A long entry with private row, within `b` of the opening of every item around it. -/
theorem long_zero_opening (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (yj : y + b ≤ j) (jN : j ≤ N) (y1 : (y : ZMod b) ≠ 0)
    (near : ∀ a l, Wide F (b + c) y j a l → y < a + b) :
    SkewExistenceAyb.ent (cM h.left h.span_left) y (N - j) = 0 := by
  have b0 : 0 < b := by omega
  have zero := canon_large_zero L cb N2 least yj jN (Or.inl y1)
  by_cases wide : ∃ al : ℕ × ℕ, Wide F (b + c) y j al.1 al.2
  swap
  · rwa [domEntry_root h.left h.span_left fun a l w => wide ⟨(a, l), w⟩] at zero
  obtain ⟨⟨a, l⟩, w⟩ := wide
  have nr := near a l w
  obtain ⟨ha, hl, long, alN, E, E', M, ν1, μ1⟩ := wide_item L cb N2 least w
  have ay := w.2.2.2.1
  have ja := w.2.2.2.2
  try dsimp only at ay ja nr
  have ay' : a < y := lt_of_le_of_ne ay fun e => y1 (by
    rw [← e, (ZMod.natCast_eq_zero_iff _ _).2 ha])
  rcases eq_or_lt_of_le ja with e | e
  · have block := M.left.local_block h.left h.span_left (x := y - a) (y := 0) (by omega)
      (by omega)
    rw [show a + (y - a) = y by omega, show a + l - 0 = j by omega] at block
    rw [block]
    refine sum_eq_zero fun p hp => ?_
    rw [range_one, sum_singleton]
    rw [mem_range] at hp
    rcases Nat.eq_zero_or_pos p with p0 | p0
    · rw [p0, Nat.sub_zero, ν1 _ (by omega) (by omega), zero_mul, zero_mul]
    rw [ent_cM_col_zero M.left.connected M.left.span_eq, ite_eq_right (fun e => p0.ne' e.1),
      sub_zero, mul_zero]
  have := kernel_eq_domEntry (h := h) (hreach := hreach) (a := a) (l := l) (x := y - a)
    (j := j - a) L cb N2 least w.1 alN w.2.2.1 (by omega) (by omega) (by omega) (by omega)
  rw [show a + (y - a) = y by omega, show a + (j - a) = j by omega] at this
  rw [this, zero]

/-- **The terms of grade `u ≥ b - T` vanish** in a domain where no wide item strictly contains
`[x, x + h₀ + T]`. -/
theorem large_grade_zero (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (hb : h₀ ≤ b) (h0 : 0 < h₀) (Tb : T < b)
    (fit : x + h₀ + T < N) (x2 : (x : ZMod b) + T ≠ c) (land : (x : ZMod b) + h₀ ≠ 0)
    (outer : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      ¬(a < x ∧ x + h₀ + T < a + l))
    (uT : b ≤ u + T) :
    (h.board 0 hreach).armsZ (x : ℕ) T h₀ (x + h₀) (x + T) u = 0 := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have az : ∀ y j a l, Wide F (b + c) y j a l →
      (a : ZMod b) = 0 ∧ (l : ZMod b) = c ∧ a + l < N := by
    intro y j a l w
    obtain ⟨ha, hl, -, alN, -⟩ := wide_item L cb N2 least w
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).2 ha, hl, alN⟩
  have board : ∀ p q : ℕ, q ≤ N →
      (h.board 0 hreach).ent p q = SkewExistenceAyb.ent (cM h.left h.span_left) p (N - q) := by
    intro p q qN
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) p ((N : ℤ) - q) = _
    rw [cint, ite_eq_left (by omega), show ((p : ℤ)).toNat = p by omega,
      show ((N : ℤ) - q).toNat = N - q by omega]
  have lN : (h.board 0 hreach).l = N := rfl
  have e0 : (h.board 0 hreach).e = 0 := rfl
  -- the first moving entry
  have m1 : (h.board 0 hreach).ent ((x : ℤ) - u) (x + T : ℕ) = 0 := by
    rcases lt_or_ge x u with q | q
    · exact ent_neg (by omega)
    rw [show (x : ℤ) - u = ((x - u : ℕ) : ℤ) by omega, board _ _ (by omega)]
    have j1 : ((x + T : ℕ) : ZMod b) ≠ c := by rwa [Nat.cast_add]
    refine long_zero_closing L cb N2 least (by omega) (by omega) j1 fun a l w => ?_
    obtain ⟨z, lc, alN⟩ := az (x - u) (x + T) a l w
    have ay := w.2.2.2.1
    have ja := w.2.2.2.2
    try dsimp only at ay ja
    have out : a + l ≤ x + h₀ + T := by
      by_contra n
      exact outer a l w.1 alN w.2.2.1 ⟨by
        refine lt_of_le_of_ne (by omega) fun e => ?_
        have u0 : u = 0 := by omega
        omega, by omega⟩
    refine lt_of_le_of_ne (by omega) fun q' => j1 ?_
    have : ((a + l : ℕ) : ZMod b) = ((x + T + b : ℕ) : ZMod b) := by rw [q']
    rwa [Nat.cast_add, Nat.cast_add (x + T), z, lc, self, zero_add, add_zero, eq_comm] at this
  -- the second moving entry
  have m2 : (h.board 0 hreach).ent (x + h₀ : ℕ) (((x + T : ℕ) : ℤ) + h₀ - 0 + u) = 0 := by
    rcases lt_or_ge N (x + T + h₀ + u) with q | q
    · exact ent_past (by rw [lN]; omega)
    rw [show ((x + T : ℕ) : ℤ) + h₀ - 0 + u = ((x + T + h₀ + u : ℕ) : ℤ) by push_cast; ring,
      board _ _ q]
    have y1 : ((x + h₀ : ℕ) : ZMod b) ≠ 0 := by rwa [Nat.cast_add]
    refine long_zero_opening L cb N2 least (by omega) q y1 fun a l w => ?_
    obtain ⟨z, -, alN⟩ := az (x + h₀) (x + T + h₀ + u) a l w
    have ay := w.2.2.2.1
    have ja := w.2.2.2.2
    try dsimp only at ay ja
    have xa : x ≤ a := by
      by_contra n
      refine outer a l w.1 alN w.2.2.1 ⟨by omega, ?_⟩
      have u0 : 0 < u := by omega
      omega
    refine lt_of_le_of_ne (by omega) fun q' => y1 ?_
    have : ((x + h₀ : ℕ) : ZMod b) = ((a + b : ℕ) : ZMod b) := by rw [q']
    rwa [Nat.cast_add a, z, self, add_zero] at this
  -- the fixed entries
  have f1 : (h.board 0 hreach).ent ((h₀ : ℤ) - T - u) h₀ = 0 := by
    rcases lt_or_ge ((h₀ : ℤ) - T - u) 0 with q | q
    · exact ent_neg q
    rw [show (h₀ : ℤ) - T - u = ((0 : ℕ) : ℤ) by omega, board _ _ (by omega)]
    exact ent_cM_row_zero h.left h.span_left _
  have f2 : (h.board 0 hreach).ent ((N : ℤ) - h₀) ((N : ℤ) - h₀ + T + u) = 0 := by
    rcases lt_or_ge (N : ℤ) ((N : ℤ) - h₀ + T + u) with q | q
    · exact ent_past (by rw [lN]; exact q)
    rw [show (N : ℤ) - h₀ = ((N - h₀ : ℕ) : ℤ) by omega,
      show ((N - h₀ : ℕ) : ℤ) + T + u = (N : ℤ) by omega, board _ _ le_rfl, Nat.sub_self]
    exact ent_cM_col_zero h.left h.span_left _
  unfold Board.armsZ
  rw [e0, lN, Nat.cast_zero, m1, m2, f1, f2]
  ring

/-- **The differentiated values of an item are those of the word.** -/
theorem item_arm (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (M : Matched (D := D) (D' := D') h a l)
    (ha : b ∣ a) (hl : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (vb : v < b)
    (V : Valid l b c v x) (V' : Valid N b c v i) (e : (x : ZMod b) = i) :
    (M.coequal.board 0 (item_reach hreach M)).arm v x = (h.board 0 hreach).arm v i := by
  have b0 : 0 < b := by omega
  have hN := M.lt_top
  have reach := item_reach hreach M
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have L' : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, W⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) L.odd hl
  obtain ⟨r, vr, rv, re, -⟩ := exists_rep vb V.le
  have dv : ∀ j : ℕ, (j : ZMod b) = r → b ∣ j → b ∣ x := fun j ej d =>
    (ZMod.natCast_eq_zero_iff x b).1
      (re ▸ ej ▸ (ZMod.natCast_eq_zero_iff j b).2 d)
  have Vr : Valid l b c v r :=
    { le := vr.le
      fit := by omega
      diag := fun v0 => ⟨by omega, by omega, fun c0 d => (V.diag v0).2.2 c0 (dv r rfl d)⟩
      joint := fun c0 vc d => V.joint c0 vc (dv r rfl d) }
  have ar : ((a + r : ℕ) : ZMod b) = r := by rw [Nat.cast_add, az, zero_add]
  have Va : Valid N b c v (a + r) :=
    { le := by omega
      fit := by omega
      diag := fun v0 => ⟨by omega, by omega, fun c0 d => (V.diag v0).2.2 c0 (dv _ ar d)⟩
      joint := fun c0 vc d => V.joint c0 vc (dv _ ar d) }
  have entry : ∀ (Bd : Board HField), Bd.e = 0 → ∀ j, v ≤ j → j ≤ Bd.l →
      Bd.X j (Bd.l - (j - v)) = Bd.arm v j := by
    intro Bd e0 j vj jl
    unfold Board.arm armF
    rw [e0, ite_eq_left (by omega), show Bd.l + v - 0 - j = Bd.l - (j - v) by omega]
  have h1 := entry (M.coequal.board 0 reach) rfl r Vr.le Vr.fit
  change SkewExistenceAyb.ent M.coequal.xM r (l - (r - v)) = _ at h1
  have h2 := entry (h.board 0 hreach) rfl (a + r) Va.le Va.fit
  change SkewExistenceAyb.ent h.xM (a + r) (N - (a + r - v)) = _ at h2
  rw [arm_congr L' vb V Vr re.symm, ← arm_congr L vb Va V' (by rw [ar, re, e]), ← h1, ← h2,
    ← xM_item_agree hreach M ν1 μ1 (by omega) (x := r) (j := r - v) (by omega) (by omega)
      (by omega) (by omega), show a + (r - v) = a + r - v by omega]

/-- **`eq:cut-difference` between a placement in an item and one in the word**, conditional on the
two families of moving products at the grades `0 < u < b - T`. -/
theorem item_word_identity (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l)
    (ha : b ∣ a) (hl : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    {x₁ x₂ : ℕ} (e : (x₁ : ZMod b) = x₂) (Tb : T < b) (x0 : 0 < x₁) (y0 : 0 < x₂)
    (x1 : (x₁ : ZMod b) ≠ 0) (x2 : (x₁ : ZMod b) + T ≠ c) (h0 : 0 < h₀)
    (hb : h₀ < b ∨ h₀ = b ∧ 0 < T ∧ 0 < c) (fit₁ : x₁ + h₀ + T < l) (fit₂ : x₂ + h₀ + T < N)
    (land : (x₁ : ZMod b) + h₀ ≠ 0)
    (diagonal : 0 < T ∨ heightB F h₀ ≠ 1 ∧ heightB (SkewGluing.rotate F) h₀ ≠ 1)
    (outer₁ : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
      b + c < l' → ¬(a' < x₁ ∧ x₁ + h₀ + T < a' + l'))
    (outer₂ : ∀ a' l', IsPositiveItem (wordX F) (wordY F) a' (a' + l') → a' + l' < N →
      b + c < l' → ¬(a' < x₂ ∧ x₂ + h₀ + T < a' + l'))
    (moving₁ : ∀ u, 0 < u → u + T < b →
      ((M.coequal.board 0 (item_reach hreach M)).arm u (x₁ + h₀)
          + (M.coequal.board 0 (item_reach hreach M)).arm u (l - h₀))
        * (M.coequal.board 0 (item_reach hreach M)).ent ((x₁ : ℤ) - u) (x₁ + T : ℕ)
      = ((h.board 0 hreach).arm u (x₂ + h₀) + (h.board 0 hreach).arm u (N - h₀))
        * (h.board 0 hreach).ent ((x₂ : ℤ) - u) (x₂ + T : ℕ))
    (moving₂ : ∀ u, 0 < u → u + T < b →
      ((M.coequal.board 0 (item_reach hreach M)).arm u (l - (x₁ + T))
          + (M.coequal.board 0 (item_reach hreach M)).arm u (l - h₀))
        * (M.coequal.board 0 (item_reach hreach M)).ent (x₁ + h₀ : ℕ) (x₁ + T + h₀ + u : ℕ)
      = ((h.board 0 hreach).arm u (N - (x₂ + T)) + (h.board 0 hreach).arm u (N - h₀))
        * (h.board 0 hreach).ent (x₂ + h₀ : ℕ) (x₂ + T + h₀ + u : ℕ)) :
    (B ((x₁ : ZMod b) + h₀) - B h₀)
        * ((M.coequal.board 0 (item_reach hreach M)).ent x₁ (x₁ + T : ℕ)
          - (h.board 0 hreach).ent x₂ (x₂ + T : ℕ))
      + (B ((x₁ : ZMod b) + T) + B h₀)
        * ((M.coequal.board 0 (item_reach hreach M)).ent (x₁ + h₀ : ℕ) (x₁ + h₀ + T : ℕ)
          - (h.board 0 hreach).ent (x₂ + h₀ : ℕ) (x₂ + h₀ + T : ℕ)) = 0 := by
  have b0 : 0 < b := by omega
  have hN := M.lt_top
  have hle : h₀ ≤ b := by
    rcases hb with d | d
    exacts [d.le, d.1.le]
  have reach := item_reach hreach M
  have L' : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, W⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) L.odd hl
  have lN : (h.board 0 hreach).l = N := rfl
  have ll : (M.coequal.board 0 reach).l = l := rfl
  have x2' : (x₂ : ZMod b) + T ≠ c := by rwa [← e]
  have land' : (x₂ : ZMod b) + h₀ ≠ 0 := by rwa [← e]
  have nd : ∀ p : ℕ, (p : ZMod b) ≠ 0 → ¬b ∣ p := fun p ne d =>
    ne ((ZMod.natCast_eq_zero_iff p b).2 d)
  -- the closing columns are private
  have closeClass : ∀ n q : ℕ, (n : ZMod b) = c → q ≤ n → (q : ZMod b) ≠ c →
      ((n - q : ℕ) : ZMod b) ≠ 0 := by
    intro n q nc qn qc z
    rw [Nat.cast_sub qn, nc, sub_eq_zero] at z
    exact qc z.symm
  -- the derivatives
  have deriv : (M.coequal.board 0 reach).deriv (x₁ + h₀) (l - (x₁ + T)) (l - h₀)
      = (h.board 0 hreach).deriv (x₂ + h₀) (N - (x₂ + T)) (N - h₀) := by
    rcases lt_or_ge h₀ T with q | q
    · have z1 : SkewExistenceAyb.ent M.coequal.xM (x₁ + h₀) (l - (x₁ + T)) = 0 :=
        reach _ _ (by omega)
      have z2 : SkewExistenceAyb.ent h.xM (x₂ + h₀) (N - (x₂ + T)) = 0 := hreach _ _ (by omega)
      change (∑ n ∈ Ico 1 l, _ * dh n.toPNat' (SkewExistenceAyb.ent M.coequal.xM _ _))
        = ∑ n ∈ Ico 1 N, _ * dh n.toPNat' (SkewExistenceAyb.ent h.xM _ _)
      rw [z1, z2, sum_eq_zero, sum_eq_zero]
      all_goals
        intro n _
        rw [show ∀ m : ℕ+, dh m (0 : HField) = 0 from fun m => map_zero (dhHom m), mul_zero]
    have V : Valid l b c (h₀ - T) (x₁ + h₀) :=
      { le := by omega
        fit := by omega
        diag := fun _ => ⟨by omega, by omega, fun _ => nd _ (by rwa [Nat.cast_add])⟩
        joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) }
    have V' : Valid N b c (h₀ - T) (x₂ + h₀) :=
      { le := by omega
        fit := by omega
        diag := fun _ => ⟨by omega, by omega, fun _ => nd _ (by rwa [Nat.cast_add])⟩
        joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) }
    have := deriv_reference L cb N2 least M ha hl long ν1 μ1 (v := h₀ - T) (x := x₁ + h₀)
      (i := x₂ + h₀) (t := h₀) (by omega) V V' (by rw [Nat.cast_add, Nat.cast_add, e]) (by omega)
      h0 (by omega) (by
        rcases Nat.eq_zero_or_pos T with T0 | T0
        · refine Or.inr ?_
          rw [show x₁ + h₀ - (h₀ - T) = x₁ by omega]
          exact nd _ x1
        · exact Or.inl (by omega))
    rwa [show x₁ + h₀ - (h₀ - T) = x₁ + T by omega,
      show x₂ + h₀ - (h₀ - T) = x₂ + T by omega] at this
  -- the fixed entries of every grade
  have opening : ∀ u : ℕ, (0 < T ∨ 0 < u ∨ heightB F h₀ ≠ 1) →
      (M.coequal.board 0 reach).ent ((h₀ : ℤ) - T - u) h₀
        = (h.board 0 hreach).ent ((h₀ : ℤ) - T - u) h₀ := by
    intro u strict
    rcases lt_or_ge ((h₀ : ℤ) - T - u) 0 with q | q
    · rw [ent_neg q, ent_neg q]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, (h₀ : ℤ) - T - u = p := ⟨((h₀ : ℤ) - T - u).toNat, by omega⟩
    rw [hp]
    have s := strip_entry L cb least M (by omega) ν1 μ1 (x := p) (j := h₀) (by omega) (by omega)
      hle (by
        rcases lt_or_ge p h₀ with q' | q'
        · exact Or.inl q'
        have : p = h₀ := by omega
        refine Or.inr (this ▸ ?_)
        rcases strict with s | s | s
        · omega
        · omega
        · exact s)
    change cint (SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq)) p ((l : ℤ) - h₀)
      = cint (SkewExistenceAyb.ent (cM h.left h.span_left)) p ((N : ℤ) - h₀)
    rw [cint, cint, ite_eq_left (by omega), ite_eq_left (by omega),
      show ((p : ℤ)).toNat = p by omega, show ((l : ℤ) - h₀).toNat = l - h₀ by omega,
      show ((N : ℤ) - h₀).toNat = N - h₀ by omega]
    exact s
  have closing : ∀ u : ℕ, (0 < T ∨ 0 < u ∨ heightB (SkewGluing.rotate F) h₀ ≠ 1) →
      (M.coequal.board 0 reach).ent ((l : ℤ) - h₀) ((l : ℤ) - h₀ + T + u)
        = (h.board 0 hreach).ent ((N : ℤ) - h₀) ((N : ℤ) - h₀ + T + u) := by
    intro u strict
    rcases lt_or_ge (h₀ : ℤ) (T + u) with q | q
    · rw [ent_past (by rw [ll]; omega), ent_past (by rw [lN]; omega)]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, p + T + u = h₀ := ⟨h₀ - T - u, by omega⟩
    have hN' : b ∣ N - (a + l) := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub hN.le, Nat.cast_add, show (N : ZMod b) = c from L.span,
        (ZMod.natCast_eq_zero_iff _ _).2 ha, hl, zero_add, sub_self]
    have U := Offsets.commonUnits_item (g := b) (n := b) M.left h.left ν1 μ1 le_rfl
    have s := strip_of_units (b := b) (x := p) (j := h₀) (isConnectedSkew_rotate h.left)
      (isConnectedSkew_rotate M.left.connected) (span_rotate.trans h.span_left)
      (span_rotate.trans M.left.span_eq) (by omega) (by omega)
      (fun t ht => (U.right t ht).symm) (fun t ht => (U.rotate.right t ht).symm)
      (fun s w pos sw sb => by
        by_contra n
        obtain ⟨E, hE⟩ := exists_itemWord h.rot.left pos
          (by rw [h.rot.span_left]; exact sw)
        obtain ⟨d, -⟩ := wide_alignment (h := h.rot) (hreach := reach_rot hreach) L.turned cb
          (fun p hp => least p fun z => neg_injective (hp z)) hE pos (by omega)
        have := pos.one_le
        have := Nat.le_of_dvd (by omega) d
        omega)
      (by omega) (by omega) hle (by
        rcases lt_or_ge p h₀ with q' | q'
        · exact Or.inl q'
        have : p = h₀ := by omega
        refine Or.inr (this ▸ ?_)
        rcases strict with s | s | s
        · omega
        · omega
        · exact this ▸ s)
    rw [cM_rotate_ent M.left.connected M.left.span_eq,
      cM_rotate_ent h.left h.span_left] at s
    change cint (SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq)) ((l : ℤ) - h₀)
        ((l : ℤ) - ((l : ℤ) - h₀ + T + u))
      = cint (SkewExistenceAyb.ent (cM h.left h.span_left)) ((N : ℤ) - h₀)
        ((N : ℤ) - ((N : ℤ) - h₀ + T + u))
    rw [cint, cint, ite_eq_left (by omega), ite_eq_left (by omega),
      show ((l : ℤ) - h₀).toNat = l - h₀ by omega, show ((N : ℤ) - h₀).toNat = N - h₀ by omega,
      show ((l : ℤ) - ((l : ℤ) - h₀ + T + u)).toNat = p by omega,
      show ((N : ℤ) - ((N : ℤ) - h₀ + T + u)).toNat = p by omega]
    exact s
  -- the terms of positive grade
  have term : ∀ u, 0 < u → u + T < b →
      (M.coequal.board 0 reach).armsZ (x₁ : ℕ) T h₀ (x₁ + h₀) (x₁ + T) u
        = (h.board 0 hreach).armsZ (x₂ : ℕ) T h₀ (x₂ + h₀) (x₂ + T) u := by
    intro u u0 uT
    have fixed₁ : (M.coequal.board 0 reach).arm u (l - (x₁ + T))
          * (M.coequal.board 0 reach).ent ((h₀ : ℤ) - T - u) h₀
        = (h.board 0 hreach).arm u (N - (x₂ + T))
          * (h.board 0 hreach).ent ((h₀ : ℤ) - T - u) h₀ := by
      rw [opening u (Or.inr (Or.inl u0))]
      rcases lt_or_ge ((h₀ : ℤ) - T - u) 1 with q | q
      · have : (h.board 0 hreach).ent ((h₀ : ℤ) - T - u) h₀ = 0 := by
          rcases lt_or_ge ((h₀ : ℤ) - T - u) 0 with q' | q'
          · exact ent_neg q'
          rw [show (h₀ : ℤ) - T - u = 0 by omega]
          change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) 0 ((N : ℤ) - h₀) = 0
          rw [cint, ite_eq_left (by omega), Int.toNat_zero]
          exact ent_cM_row_zero h.left h.span_left _
        rw [this, mul_zero, mul_zero]
      have V : Valid l b c u (l - (x₁ + T)) :=
        { le := by omega
          fit := by omega
          diag := fun z => by omega
          joint := fun _ _ => nd _ (closeClass l _ hl (by omega) (by rwa [Nat.cast_add])) }
      have V' : Valid N b c u (N - (x₂ + T)) :=
        { le := by omega
          fit := by omega
          diag := fun z => by omega
          joint := fun _ _ => nd _ (closeClass N _ L.span (by omega) (by rwa [Nat.cast_add])) }
      rw [item_arm L cb N2 M ha hl long ν1 μ1 (by omega) V V' (by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hl,
          show (N : ZMod b) = c from L.span, Nat.cast_add, Nat.cast_add, e])]
    have fixed₂ : (M.coequal.board 0 reach).arm u (x₁ + h₀)
          * (M.coequal.board 0 reach).ent ((l : ℤ) - h₀) ((l : ℤ) - h₀ + T + u)
        = (h.board 0 hreach).arm u (x₂ + h₀)
          * (h.board 0 hreach).ent ((N : ℤ) - h₀) ((N : ℤ) - h₀ + T + u) := by
      rw [closing u (Or.inr (Or.inl u0))]
      rcases lt_or_ge (h₀ : ℤ) (T + u + 1) with q | q
      · have : (h.board 0 hreach).ent ((N : ℤ) - h₀) ((N : ℤ) - h₀ + T + u) = 0 := by
          rcases lt_or_ge (h₀ : ℤ) (T + u) with q' | q'
          · exact ent_past (by rw [lN]; omega)
          rw [show (N : ℤ) - h₀ + T + u = N by omega]
          change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) ((N : ℤ) - h₀)
            ((N : ℤ) - N) = 0
          rw [cint, ite_eq_left (by omega), sub_self, Int.toNat_zero]
          exact ent_cM_col_zero h.left h.span_left _
        rw [this, mul_zero, mul_zero]
      have V : Valid l b c u (x₁ + h₀) :=
        { le := by omega
          fit := by omega
          diag := fun z => by omega
          joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) }
      have V' : Valid N b c u (x₂ + h₀) :=
        { le := by omega
          fit := by omega
          diag := fun z => by omega
          joint := fun _ _ => nd _ (by rwa [Nat.cast_add]) }
      rw [item_arm L cb N2 M ha hl long ν1 μ1 (by omega) V V'
        (by rw [Nat.cast_add, Nat.cast_add, e])]
    have m1 := moving₁ u u0 uT
    have m2 := moving₂ u u0 uT
    unfold Board.armsZ
    rw [show (M.coequal.board 0 reach).e = 0 from rfl, show (h.board 0 hreach).e = 0 from rfl,
      ll, lN, Nat.cast_zero,
      show ((x₁ + T : ℕ) : ℤ) + h₀ - 0 + u = ((x₁ + T + h₀ + u : ℕ) : ℤ) by push_cast; ring,
      show ((x₂ + T : ℕ) : ℤ) + h₀ - 0 + u = ((x₂ + T + h₀ + u : ℕ) : ℤ) by push_cast; ring,
      m1, m2, fixed₁, fixed₂]
  have higher : ∑ u ∈ Ico 1 ((M.coequal.board 0 reach).l + 1),
        (M.coequal.board 0 reach).armsZ (x₁ : ℕ) T h₀ (x₁ + h₀) (x₁ + T) u
      = ∑ u ∈ Ico 1 ((h.board 0 hreach).l + 1),
        (h.board 0 hreach).armsZ (x₂ : ℕ) T h₀ (x₂ + h₀) (x₂ + T) u := by
    rw [ll, lN, ← sum_subset (Ico_subset_Ico_right (show b - T ≤ l + 1 by omega)),
      ← sum_subset (Ico_subset_Ico_right (show b - T ≤ N + 1 by omega))]
    · refine sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      exact term u (by omega) (by omega)
    · intro u hu hu'
      rw [mem_Ico] at hu hu'
      exact large_grade_zero L cb N2 least hle h0 Tb fit₂ x2' land' outer₂ (by omega)
    · intro u hu hu'
      rw [mem_Ico] at hu hu'
      exact large_grade_zero (h := M.coequal) (hreach := reach) L' cb (by omega) least hle h0 Tb
        fit₁ x2 land outer₁ (by omega)
  have o := opening 0 (by
    rcases diagonal with d | d
    exacts [Or.inl d, Or.inr (Or.inr d.1)])
  have k := closing 0 (by
    rcases diagonal with d | d
    exacts [Or.inl d, Or.inr (Or.inr d.2)])
  rw [Nat.cast_zero, sub_zero] at o
  rw [Nat.cast_zero, add_zero, add_zero] at k
  exact two_domain_identity (B₁ := M.coequal.board 0 reach) (B₂ := h.board 0 hreach) L' L e
    x0 y0 x2 h0 hb (by rw [ll]; exact fit₁) (by rw [lN]; exact fit₂) land
    (by rw [ll, lN]; exact deriv) (by rw [o]) (by rw [ll, lN, k]) higher

end SkewExistenceAyb.CutDomains
