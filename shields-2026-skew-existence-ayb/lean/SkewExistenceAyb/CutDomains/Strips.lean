/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Placement
import SkewExistenceAyb.Slab.Words

/-!
# The end strips and the diagonals of the domains

On the lower comparison of `lem:two-cuts` (`subsec:full-domains`, "the fixed end entries agree"):

* `strip_entry`: an item with gauges one below `b` has the word's entries on the intervals which
  close by `b`, diagonal ones included off the cuts.
* `item_diag_near`: a private diagonal entry of the item, within `b` of either end, is that of the
  word at the offset of the item.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' A E : Diagram} {N a l b c x j : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- **The strip at the opening**, the closing column `b` and the diagonal off the cuts included: two
words with equal potentials below `b` from both ends, the first with every item opening below `b`
of width below `b`, have the same entry at `(x, j)`, `x ≤ j ≤ b`, `x < b`. -/
theorem strip_of_units (hA : IsConnectedSkew A) (hD : IsConnectedSkew D) (hAN : span A = N)
    (hDl : span D = l) (lN : l ≤ N) (bl : b < l)
    (u : ∀ t < b, uA hD t = uA hA t)
    (urot : ∀ t < b, uA (isConnectedSkew_rotate hD) t = uA (isConnectedSkew_rotate hA) t)
    (al : ∀ s w, IsPositiveItem (wordX A) (wordY A) s (s + w) → s + w < N → s < b → w < b)
    (xj : x ≤ j) (xb : x < b) (jb : j ≤ b) (off : x < j ∨ heightB A x ≠ 1) :
    SkewExistenceAyb.ent (cM hD hDl) x (l - j) = SkewExistenceAyb.ent (cM hA hAN) x (N - j) := by
  obtain ⟨L, bL, Ll, Lcut, words⟩ := exists_common_prefix hA hD hAN hDl lN bl.le u
  have heights : ∀ k < L, heightB D k = heightB A k := fun k hk =>
    Cut.heightB_words (n := L - 1) (fun i hi => words i (by omega)) k (by omega)
  have cutA : IsCut A (L - 1) := ⟨by omega, by rw [← heights _ (by omega)]; exact Lcut⟩
  by_cases ex : ∃ e, x ≤ e ∧ e < j ∧ heightB A e = 1
  · obtain ⟨e, e1, e2, e3⟩ := ex
    have cD : IsCut D e := ⟨by omega, by rw [heights e (by omega)]; exact e3⟩
    rw [cM_eq_zero_of_cut hD hDl cD e1 e2 (by omega),
      cM_eq_zero_of_cut hA hAN ⟨by omega, e3⟩ e1 e2 (by omega)]
  have nocut : heightB A x ≠ 1 := by
    rcases off with q | q
    · exact fun e => ex ⟨x, le_rfl, q, e⟩
    · exact q
  obtain ⟨P, hP, Ps, Pw, -⟩ := exists_prefix hA cutA
  have Ph : ∀ k ≤ L - 1, heightB P k = heightB A k := Cut.heightB_words Pw
  obtain ⟨s, w, E, hE, pos, sx, xs⟩ := exists_item_cover hP (m := x) (by omega)
    (by rw [Ph x (by omega)]; exact nocut)
  have sw := hE.lt_span
  have s1 := hE.one_le
  have fit : j ≤ s + w := by
    by_contra q
    refine ex ⟨s + w, by omega, by omega, ?_⟩
    rw [← Ph (s + w) (by omega)]
    exact hE.cut_right.2
  have cl : heightB A (s - 1) = 1 := by
    rw [← Ph (s - 1) (by omega)]
    exact hE.cut_left.2
  have cr : heightB A (s + w) = 1 := by
    rw [← Ph (s + w) (by omega)]
    exact hE.cut_right.2
  have wb : w < b := by
    have I : IsPositiveItem (wordX A) (wordY A) s (s + w) := by
      refine ⟨s1, pos.lt, cl, cr, fun k k1 k2 => ?_⟩
      have := pos.above k k1 k2
      change 1 < heightB P k at this
      rw [Ph k (by omega)] at this
      exact this
    exact al s w I (by omega) (by omega)
  have inA : ItemOf A s w E :=
    { connected := hE.connected
      span_eq := hE.span_eq
      one_le := s1
      cut_left := ⟨by omega, cl⟩
      cut_right := ⟨by omega, cr⟩
      wordX_eq := fun k hk => (hE.wordX_eq k hk).trans (Pw (s + k) (by omega)).1
      wordY_eq := fun k hk => (hE.wordY_eq k hk).trans (Pw (s + k) (by omega)).2 }
  have inD : ItemOf D s w E :=
    { connected := hE.connected
      span_eq := hE.span_eq
      one_le := s1
      cut_left := ⟨by omega, by rw [heights _ (by omega)]; exact cl⟩
      cut_right := ⟨by omega, by rw [heights _ (by omega)]; exact cr⟩
      wordX_eq := fun k hk => (inA.wordX_eq k hk).trans (words (s + k) (by omega)).1.symm
      wordY_eq := fun k hk => (inA.wordY_eq k hk).trans (words (s + k) (by omega)).2.symm }
  have e1 := inD.local_block hD hDl (x := x - s) (y := s + w - j) (by omega) (by omega)
  have e2 := inA.local_block hA hAN (x := x - s) (y := s + w - j) (by omega) (by omega)
  rw [show s + (x - s) = x by omega, show l - (s + w - (s + w - j)) = l - j by omega] at e1
  rw [show s + (x - s) = x by omega, show N - (s + w - (s + w - j)) = N - j by omega] at e2
  rw [e1, e2]
  have series : ∀ {P Q : PowerSeries HField}, PowerSeries.constantCoeff P = 1 →
      PowerSeries.constantCoeff Q = 1 → (∀ t < b, coeff t P = coeff t Q) →
      ∀ (R : PowerSeries HField), ∀ t < b, coeff t (R * P⁻¹) = coeff t (R * Q⁻¹) := by
    intro P Q hP hQ h R t ht
    have agr : Agree (b - 1) P Q := fun i hi => h i (by omega)
    have inv := agr.inv (by rw [hP]; exact one_ne_zero) (by rw [hQ]; exact one_ne_zero)
    exact (Agree.mul (fun i _ => rfl) inv) t (by omega)
  have one : ∀ {C : Diagram} (hC : IsConnectedSkew C), PowerSeries.constantCoeff (uS hC) = 1 :=
    fun hC => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have ν : ∀ t < b, coeff t (inD.nu hD) = coeff t (inA.nu hA) := by
    refine series (one hD) (one hA) (fun t ht => ?_) _
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, u t ht]
  have μ : ∀ t < b, coeff t (inD.mu hD) = coeff t (inA.mu hA) := by
    refine series (one _) (one _) (fun t ht => ?_) _
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, urot t ht]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rw [mem_range] at hp hq
  rw [ν (x - s - p) (by omega), μ (s + w - j - q) (by omega)]

/-- **The strip entries of a domain and of an item**: the item's entry at `(x, j)`, `x ≤ j ≤ b`,
`x < b`, is that of the word, off the diagonal cuts. -/
theorem strip_entry (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l) (bl : b < l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (xj : x ≤ j) (xb : x < b)
    (jb : j ≤ b) (off : x < j ∨ heightB F x ≠ 1) :
    SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x (l - j)
      = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - j) := by
  have U := Offsets.commonUnits_item (g := b) (n := b) M.left h.left ν1 μ1 le_rfl
  have hN := M.lt_top
  refine strip_of_units h.left M.left.connected h.span_left M.left.span_eq (by omega) bl
    (fun t ht => (U.left t ht).symm) (fun t ht => (U.right t ht).symm)
    (fun s w pos sw sb => ?_) xj xb jb off
  by_contra n
  obtain ⟨E, hE⟩ := exists_itemWord h.left pos (by rw [h.span_left]; exact sw)
  obtain ⟨d, -⟩ := wide_alignment L cb least hE pos (by omega)
  have := pos.one_le
  have := Nat.le_of_dvd (by omega) d
  omega

/-- **A private diagonal entry near either end of an item is intrinsic.** -/
theorem item_diag_near (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l)
    (ha : b ∣ a) (hl : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (x0 : 0 < x) (xl : x < l) (x1 : (x : ZMod b) ≠ 0) (x2 : (x : ZMod b) ≠ c)
    (near : x < b ∨ l - x < b) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + x))
      = SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x (l - x) := by
  have b0 : 0 < b := by omega
  have reach := item_reach hreach M
  have L' : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, W⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) L.odd hl
  -- the long entries of the item at the private position `x` vanish
  have long0 : ∀ p j : ℕ, p + b ≤ j → j ≤ l → p = x ∨ j = x →
      SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) p (l - j) = 0 := by
    intro p j pj jl e
    have z := canon_large_zero (h := M.coequal) (hreach := reach) L' cb (by omega) least
      (x := p) (j := j) pj jl (by
        rcases e with e | e
        · exact Or.inl (by rw [e]; exact x1)
        · exact Or.inr (by rw [e]; exact x2))
    rwa [domEntry_root M.coequal.left M.coequal.span_left fun a2 l2 w => ?_] at z
    have item := w.1
    have a21 := item.one_le
    have lt := w.2.1
    have wl := w.2.2.1
    have ap := w.2.2.2.1
    have ja := w.2.2.2.2
    try dsimp only at a21 lt wl ap ja
    obtain ⟨E, hE⟩ := exists_itemWord M.coequal.left item lt
    obtain ⟨d, q⟩ := wide_alignment L' cb least hE item (by omega)
    have az : (a2 : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
    have lt' : a2 + l2 < l := M.coequal.span_left ▸ lt
    have rest : b ∣ l - (a2 + l2) := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub lt'.le, Nat.cast_add, hl, az, q, zero_add, sub_self]
    have := Nat.le_of_dvd (by omega) d
    have := Nat.le_of_dvd (by omega) rest
    rcases e with e | e <;> omega
  have block := M.left.local_block h.left h.span_left (x := x) (y := l - x) xl.le (by omega)
  rw [show a + l - (l - x) = a + x by omega] at block
  have ν0 : coeff 0 (M.left.nu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1]
  have μ0 : coeff 0 (M.left.mu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).2]
  rw [block, sum_eq_single_of_mem x (self_mem_range_succ _),
    sum_eq_single_of_mem (l - x) (self_mem_range_succ _), Nat.sub_self, Nat.sub_self, ν0, μ0,
    one_mul, one_mul, ite_eq_right (fun e => x0.ne' e.1), sub_zero]
  · intro q hq ne
    rw [mem_range] at hq
    rcases lt_or_ge (l - x - q) b with s | s
    · rw [μ1 _ (by omega) s, mul_zero, zero_mul]
    rw [ite_eq_right (fun e => x0.ne' e.1), sub_zero]
    have z := long0 x (l - q) (by omega) (by omega) (Or.inl rfl)
    rw [show l - (l - q) = q by omega] at z
    rw [z, mul_zero]
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    rcases lt_or_ge (x - p) b with s | s
    · rw [ν1 _ (by omega) s, zero_mul, zero_mul]
    have xb : ¬x < b := by omega
    have yb := near.resolve_left xb
    rcases eq_or_lt_of_le (show q ≤ l - x by omega) with q' | q'
    · rw [q', long0 p x (by omega) xl.le (Or.inr rfl), ite_eq_right (fun e => by omega),
        sub_zero, mul_zero]
    · rw [μ1 _ (by omega) (by omega), mul_zero, zero_mul]

end SkewExistenceAyb.CutDomains
