/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Chain
import SkewExistenceAyb.Slab.SeparatedHeads
import SkewExistenceAyb.Prefix.Post

/-!
# The cuts between heads and slabs, from the confinement

A positive item crossing the position before a head, `i b - 1`, or the position after it,
`i b + c`, has a nonzero extreme entry.  Unless it is an aligned leaf or wider, the confinement of
`prop:upper-chain` carries that entry by multiples of `b` to an interval crossing one of the two
end cuts, where it vanishes.

* `item_no_crossing`: no positive item of width at most `b + c`, other than an aligned leaf,
  contains a separation.
* `headCuts_of_confined`: `HeadCuts` for a word without wider items and without aligned leaves.
* `Short.confined_of_end_items`: the confinement from the end items.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- The confinement at the step `b`: a difference of translated entries lies on an interval of a
grid, or on an aligned start at a reach above `c` and congruent to it. -/
def Confined (h : Coequal F₀ G l) (b c : ℕ) : Prop :=
  ∀ y T : ℕ, 0 < y → y + b + T < l → 0 < T → cI h y (y + T) ≠ cI h (y + b) (y + b + T) →
    (∃ D, D ∣ b ∧ D ∣ y ∧ T = c % D) ∨ (b ∣ y ∧ c < T ∧ T % b = c % b)

/-- The confinement at one reach `w`. -/
def ConfinedAt (h : Coequal F₀ G l) (b c w : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y + b + w < l → cI h y (y + w) ≠ cI h (y + b) (y + b + w) →
    (∃ D, D ∣ b ∧ D ∣ y ∧ w = c % D) ∨ (b ∣ y ∧ c < w ∧ w % b = c % b)

lemma Confined.at {h : Coequal F₀ G l} (conf : Confined h b c) {w : ℕ} (w0 : 0 < w) :
    ConfinedAt h b c w := fun y y0 yl ne => conf y w y0 yl w0 ne

/-- An entry outside the exceptional intervals has the same value at all translates by multiples
of `b` inside the word. -/
lemma translate_eq (h : Coequal F₀ G l) {a w : ℕ} (conf : ConfinedAt h b c w)
    (h1 : ∀ D, D ∣ b → D ∣ a → w ≠ c % D) (h2 : b ∣ a → c < w → w % b ≠ c % b)
    {x y : ℕ} (x0 : 0 < x) (y0 : 0 < y) (xl : x + w < l) (yl : y + w < l)
    (hx : (x : ZMod b) = a) (hy : (y : ZMod b) = a) : cI h x (x + w) = cI h y (y + w) := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this y0 x0 yl xl hy hx (by omega)).symm
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hxy).1
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.trans hy.symm))
  have ey : y = x + n * b := by rw [Nat.mul_comm]; omega
  have step : ∀ j, j ≤ n → cI h x (x + w) = cI h (x + j * b) (x + j * b + w) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have jb : j * b + b ≤ n * b := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right b hj
      rw [ih (by omega), Nat.succ_mul, ← Nat.add_assoc]
      by_contra hne
      have za : ((x + j * b : ℕ) : ZMod b) = a := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hx]
      have res : ∀ D, D ∣ b → D ∣ x + j * b → D ∣ a := fun D hD dz => by
        have e : ((x + j * b : ℕ) : ZMod D) = a := by
          have := congrArg (ZMod.castHom hD (ZMod D)) za
          rwa [map_natCast, map_natCast] at this
        rw [(ZMod.natCast_eq_zero_iff _ _).2 dz] at e
        exact (ZMod.natCast_eq_zero_iff _ _).1 e.symm
      rcases conf (x + j * b) (by omega) (by omega) hne with ⟨D, hD, dz, hw⟩ | ⟨dz, hw, hm⟩
      · exact h1 D hD (res D hD dz) hw
      · exact h2 (res b dvd_rfl dz) hw hm
  rw [ey]
  exact step n le_rfl

/-- **No short item contains a separation of a head.**  The end cuts are before `A` and at
`l - A'`, with margins `b`: an aligned item of width at least `b` contains separations of both
kinds, and is taken across the cut at the other end. -/
theorem item_no_crossing [NeZero b] (h : Coequal F₀ G l) (hcb : c < b)
    (hlc : (l : ZMod b) = c)
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + b + c ≤ l)
    (hsum' : A' + b + c ≤ l)
    {a w : ℕ} {E : Diagram} (hE : ItemOf F₀ a w E) (w0 : 0 < w) (hw : w ≤ b + c)
    (conf : ConfinedAt h b c w)
    (leaf : b ∣ a → w ≠ b + c) :
    (∀ i, a ≤ i * b - 1 → i * b - 1 < a + w → 0 < i → False) ∧
      (∀ i, a ≤ i * b + c → i * b + c < a + w → False) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have a1 := hE.one_le
  have wl : a + w < l := h.span_left ▸ hE.lt_span
  have ne : cI h a (a + w) ≠ 0 := hE.extreme_ne_zero h.left h.span_left
  -- an interval of the grid contains no separation
  have nex2 : b ∣ a → c < w → w % b ≠ c % b := by
    intro da cw e
    have : b + c ≤ w := by
      have h1 : (w - c) % b = 0 := Nat.sub_mod_eq_zero_of_mod_eq e
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
      omega
    exact leaf da (by omega)
  have cut0 : ∀ a' C : ℕ, IsCut F₀ C → a' ≤ C → C < a' + w → a' + w ≤ l → cI h a' (a' + w) = 0 :=
    fun a' C hC h1 h2 h3 => cM_eq_zero_of_cut h.left h.span_left hC h1 h2 h3
  have first : ¬(b ∣ a ∧ b ≤ w) →
      ∀ i, a ≤ i * b - 1 → i * b - 1 < a + w → 0 < i → False := by
    intro open2 i h1 h2 i0
    -- the first separation after `a`
    set i₀ := a / b + 1 with hi₀
    have split := Nat.div_add_mod a b
    have ml := Nat.mod_lt a hb0
    have e0 : i₀ * b = b * (a / b) + b := by rw [hi₀, Nat.add_mul, one_mul, Nat.mul_comm]
    have le0 : i₀ ≤ i := by
      have : a < i * b := by
        have := Nat.mul_pos i0 hb0
        omega
      have := (Nat.div_lt_iff_lt_mul hb0).2 this
      omega
    have le1 := Nat.mul_le_mul_right b le0
    set t := i₀ * b - a with ht
    have t1 : 0 < t := by omega
    have tb : t ≤ b := by omega
    have tw : t ≤ w := by omega
    have tA : t < A := by
      rcases lt_or_eq_of_le (tb.trans hbA) with h3 | h3
      · exact h3
      exfalso
      have tbb : t = b := by omega
      have da : b ∣ a := ⟨a / b, by omega⟩
      exact open2 ⟨da, by omega⟩
    have nex1 : ∀ D, D ∣ b → D ∣ a → w ≠ c % D := by
      intro D hD da e
      have D0 : 0 < D := Nat.pos_of_dvd_of_pos hD hb0
      have dt : D ∣ t := by
        rw [ht]
        exact Nat.dvd_sub (hD.trans (Nat.dvd_mul_left _ _)) da
      have := Nat.le_of_dvd t1 dt
      have := Nat.mod_lt c D0
      omega
    have cast : (((A - t : ℕ)) : ZMod b) = a := by
      rw [Nat.cast_sub tA.le, (ZMod.natCast_eq_zero_iff _ _).2 hA, ht,
        Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self, mul_zero]
      ring
    have e := translate_eq h conf nex1 nex2 (x := a) (y := A - t) (by omega) (by omega) wl
      (by omega) rfl cast
    exact ne (e.trans (cut0 (A - t) (A - 1) cutA (by omega) (by omega) (by omega)))
  have second : ¬(b ∣ l - (a + w) ∧ b ≤ w) →
      ∀ i, a ≤ i * b + c → i * b + c < a + w → False := by
    intro close2 i h1 h2
    -- the last separation before `a + w`
    set j := (a + w - 1 - c) / b with hj
    have split := Nat.div_add_mod (a + w - 1 - c) b
    have ml := Nat.mod_lt (a + w - 1 - c) hb0
    rw [← hj, Nat.mul_comm] at split
    have le0 : i ≤ j := by
      rw [hj, Nat.le_div_iff_mul_le hb0]
      omega
    have le1 := Nat.mul_le_mul_right b le0
    set k := j * b + c with hk
    set t := a + w - k with ht
    have t1 : 0 < t := by omega
    have tb : t ≤ b := by omega
    have tw : t ≤ w := by omega
    have AL : A' ≤ l := by omega
    have C : IsCut F₀ (l - A') := by
      have h2 : 1 ≤ A' := by omega
      refine ⟨by rw [h.span_left]; omega, ?_⟩
      have h3 := cutA'.1
      rw [span_rotate, h.span_left] at h3
      have h4 := cutA'.2
      rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left] at h4
      rwa [show l - 1 - (A' - 1) = l - A' by omega] at h4
    have kb : (k : ZMod b) = c := by
      rw [hk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    have Cb : ((l - A' : ℕ) : ZMod b) = c := by
      rw [Nat.cast_sub AL, hlc, (ZMod.natCast_eq_zero_iff _ _).2 hA', sub_zero]
    have tA : t < A' := by
      rcases lt_or_eq_of_le (tb.trans hbA') with h3 | h3
      · exact h3
      exfalso
      have tbb : t = b := by omega
      have da : b ∣ l - (a + w) := by
        refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
        rw [Nat.cast_sub wl.le, hlc, show a + w = k + b by omega, Nat.cast_add, kb,
          ZMod.natCast_self, add_zero, sub_self]
      exact close2 ⟨da, by omega⟩
    have nex1 : ∀ D, D ∣ b → D ∣ a → w ≠ c % D := by
      intro D hD da e
      have D0 : 0 < D := Nat.pos_of_dvd_of_pos hD hb0
      have m := Nat.mod_lt c D0
      -- `k - a` is congruent to `w` modulo `D`, so it is at least `w`
      have ka : ((k - a : ℕ) : ZMod D) = ((w : ℕ) : ZMod D) := by
        have k' := congrArg (ZMod.castHom hD (ZMod D)) kb
        rw [map_natCast, map_natCast] at k'
        rw [Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff a D).2 da, sub_zero, k', e,
          ZMod.natCast_mod]
      rw [CharP.natCast_eq_natCast (ZMod D) D] at ka
      unfold Nat.ModEq at ka
      rw [Nat.mod_eq_of_lt (show w < D by omega)] at ka
      have := Nat.mod_le (k - a) D
      omega
    set y := l - A' + t - w with hy
    have cast : (y : ZMod b) = a := by
      have e1 : y + w = l - A' + t := by omega
      have e2 : a + w = k + t := by omega
      have := congrArg (fun n : ℕ => (n : ZMod b)) e1
      have := congrArg (fun n : ℕ => (n : ZMod b)) e2
      simp only [Nat.cast_add, Cb, kb] at *
      linear_combination ‹(y : ZMod b) + w = _› - ‹(a : ZMod b) + w = _›
    have e := translate_eq h conf nex1 nex2 (x := a) (y := y) (by omega) (by omega) wl
      (by omega) rfl cast
    exact ne (e.trans (cut0 y (l - A') C (by omega) (by omega) (by omega)))
  -- an aligned item of width at least `b` at one end is not aligned at the other
  have both : b ∣ a → b ≤ w → ¬b ∣ l - (a + w) := by
    intro da bw e
    have e' := (ZMod.natCast_eq_zero_iff _ _).2 e
    rw [Nat.cast_sub wl.le, hlc, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 da, zero_add,
      sub_eq_zero] at e'
    have m := (ZMod.natCast_eq_natCast_iff _ _ _).1 e'
    have : w % b = c % b := m.symm
    exact nex2 da (by omega) this
  by_cases o : b ∣ a ∧ b ≤ w
  · have c2 := second fun q => both o.1 o.2 q.1
    obtain ⟨k, hk⟩ := o.1
    exact (c2 k (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega)).elim
  by_cases q : b ∣ l - (a + w) ∧ b ≤ w
  swap
  · exact ⟨first o, second q⟩
  have c1 := first o
  obtain ⟨n, hn⟩ := q.1
  obtain ⟨m, hm⟩ : ∃ m, l = m * b + c := by
    have e : ((l - c : ℕ) : ZMod b) = 0 := by
      rw [Nat.cast_sub (by omega), hlc, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 e
    exact ⟨m, by rw [Nat.mul_comm]; omega⟩
  have nm : n < m := by
    by_contra c'
    have := Nat.mul_le_mul_left b (show m ≤ n by omega)
    rw [Nat.mul_comm b m] at this
    omega
  have e1 : (m - n) * b = l - c - b * n := by
    rw [Nat.sub_mul, Nat.mul_comm n]
    omega
  exact (c1 (m - n) (by omega) (by omega) (by omega)).elim

/-- **The heads are separated** in a word whose items have width at most `b + c` and which has no
aligned leaf. -/
theorem headCuts_of_confined [NeZero b] (h : Coequal F₀ G l) (conf : Confined h b c) (hcb : c < b)
    (hlc : (l : ZMod b) = c)
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + b + c ≤ l)
    (hsum' : A' + b + c ≤ l)
    (narrow : ∀ a w, IsPositiveItem (wordX F₀) (wordY F₀) a (a + w) → a + w < l →
      w ≤ b + c ∧ (b ∣ a → w ≠ b + c)) :
    HeadCuts F₀ l b c := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have cut : ∀ k < l, (∀ a w E, ItemOf F₀ a w E → IsPositiveItem (wordX F₀) (wordY F₀) a (a + w) →
    a ≤ k →
      k < a + w → False) → IsCut F₀ k := by
    intro k hk no
    refine ⟨by rw [h.span_left]; exact hk, ?_⟩
    by_contra hne
    obtain ⟨a, w, E, hE, pos, ak, kw⟩ := exists_item_cover h.left
      (by rw [h.span_left]; exact hk) hne
    exact no a w E hE pos ak kw
  have cross : ∀ a w E, ItemOf F₀ a w E → IsPositiveItem (wordX F₀) (wordY F₀) a (a + w) →
      0 < w →
      (∀ i, a ≤ i * b - 1 → i * b - 1 < a + w → 0 < i → False) ∧
        (∀ i, a ≤ i * b + c → i * b + c < a + w → False) := fun a w E hE pos w0 => by
    have n := narrow a w pos (h.span_left ▸ hE.lt_span)
    exact item_no_crossing h hcb hlc cutA cutA' hA hA' hbA hbA' hsum hsum' hE w0 n.1
      (conf.at w0) n.2
  refine ⟨?_, fun i i1 il => ?_, fun i il => ?_⟩
  · have e : ((l - c : ℕ) : ZMod b) = 0 := by
      have cl : c ≤ l := by omega
      rw [Nat.cast_sub cl, hlc, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 e
    exact ⟨m, by rw [Nat.mul_comm]; omega⟩
  · have := Nat.mul_le_mul_right b i1
    refine cut _ (by omega) fun a w E hE pos h1 h2 => ?_
    exact (cross a w E hE pos (by omega)).1 i h1 h2 i1
  · refine cut _ il fun a w E hE pos h1 h2 => ?_
    exact (cross a w E hE pos (by omega)).2 i h1 h2

/-- The confinement for a pair with a positive item at each end and a grid chain reaching `b`. -/
theorem Short.confined_of_end_items [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' K K' : ℕ} {E E' : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' K' E') (hn' : b ≤ K')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (hUt' : ∀ k < b, uA (isConnectedSkew_rotate hI'.connected) k
      = uA (isConnectedSkew_rotate h.rot.left) k)
    (width' : ∀ a e, IsPositiveItem (wordX E') (wordY E') a e → a < b → e < K' → e - a ≤ b + c)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (hDb : Grid c d F b) : Confined h b c := by
  intro y T hy hyl hT hne
  rcases Short.upper_chain_of_end_items_all L hdb' hcb h hreach hlc periodic hI hn hU hUt width
      hI' hn' hU' hUt' width' hA hA' hbA hbA' hsum hDb hDb y T hy hyl hT hne with
    ⟨D', h1, -, -, h2, h3⟩ | ⟨h1, -, h2, h3⟩
  · exact Or.inl ⟨D', h1, (ZMod.natCast_eq_zero_iff _ _).1 h3, h2⟩
  · rw [Nat.mod_eq_of_lt hcb] at h1
    refine Or.inr ⟨(ZMod.natCast_eq_zero_iff _ _).1 h2, h1, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h3

end SkewExistenceAyb.Tests
