/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.TranslatesEnds

/-!
# The rows below `D` past the head width, and the crossing closing column

For `c < D`, `rowsVanish_of_closing` gives `RowsVanish` for the difference of two translates and
its turn from: the comparisons of the heads with the initial head on the inner positions, the same
on the closing column, and the rows `c < i < D` (`LowerRows`).  On the rows `0 < i ≤ c` the
entries below the diagonal follow from `lem:head-rank`.  `crossingClosing_of_le` is the range in
which `CrossingClosing` asks nothing.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words SkewExistenceAyb.LastColumn Finset Matrix

variable {F G : Diagram} {l b c d D N n p q q' : ℕ} {h : Coequal F G l}
  {hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}

/-- **The rows `0 < i ≤ c` of a head are those of the initial head**, below the diagonal too, when
they agree on and above the diagonal. -/
theorem initial_rows_of_upper {A : Diagram} {M H : ℕ} (hA : IsConnectedSkew A) (hN : span A = M)
    (H0 : 0 < H) (cut₀ : IsCut A (H - 1)) (cut₁ : IsCut A (H + c)) (Hc : H + c < M)
    (cut : IsCut A c)
    (upper : ∀ i j : ℕ, 0 < i → i ≤ j → j ≤ c →
      kernelEntry hA hN (H + i) (H + j) = kernelEntry hA hN i j)
    {i j : ℕ} (i0 : 0 < i) (ic : i ≤ c) (jc : j ≤ c) :
    kernelEntry hA hN (H + i) (H + j) = kernelEntry hA hN i j := by
  obtain ⟨X, diff, least⟩ := initial_head_minimal hA hN H0 cut₀ cut₁ Hc cut
  set W : Matrix (Fin (c + 1)) (Fin (c + 1)) HField :=
    Matrix.of fun i j => if i = 0 then 0 else X i j with hW
  have le : W.rank ≤ (0 : Matrix (Fin (c + 1)) (Fin (c + 1)) HField).rank := by
    refine least 0 fun a a' aa => ?_
    change (0 : HField) = W a a'
    rw [hW, of_apply]
    split_ifs with z
    · rfl
    have a0 : 0 < a.val := Nat.pos_of_ne_zero fun q => z (Fin.ext q)
    have := diff a a'
    rw [sub_eq_zero.2 (upper a.val a'.val a0 aa (by omega)), eq_comm, neg_eq_zero] at this
    exact this.symm
  rw [rank_zero, Nat.le_zero] at le
  have zero : W = 0 := by
    have r : LinearMap.range W.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 le
    rw [LinearMap.range_eq_bot] at r
    ext a a'
    have := congrFun (LinearMap.congr_fun r (Pi.single a' 1)) a
    simpa using this
  have e := congrFun (congrFun zero ⟨i, by omega⟩) ⟨j, by omega⟩
  have ne : (⟨i, by omega⟩ : Fin (c + 1)) ≠ 0 := fun q => by
    have := congrArg Fin.val q
    simp only [Fin.val_zero] at this
    omega
  rw [hW, of_apply, ite_eq_right ne, Matrix.zero_apply] at e
  have := diff ⟨i, by omega⟩ ⟨j, by omega⟩
  rw [e, neg_zero, sub_eq_zero] at this
  exact this

/-- Every head meeting the rows near the window at `q` agrees with the initial head on and above
the diagonal of its positive rows. -/
def HeadsUpper {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ} (hN : span A = m)
    (b c N q : ℕ) : Prop :=
  ∀ H : ℕ, b ∣ H → q + 1 ≤ H + 8 * b → H < q + 1 + (N * b + 8 * b) →
    ∀ i j : ℕ, 0 < i → i ≤ j → j ≤ c →
      kernelEntry hA hN (H + i) (H + j) = kernelEntry hA hN i j

/-- Every head meeting the rows near the window at `q` has the closing column of the initial
head. -/
def HeadsClosing {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ} (hN : span A = m)
    (b c N q : ℕ) : Prop :=
  ∀ H : ℕ, b ∣ H → q + 1 ≤ H + 8 * b → H < q + 1 + (N * b + 8 * b) →
    ∀ i : ℕ, 0 < i → i ≤ c →
      kernelEntry hA hN (H + i) (H + c) = kernelEntry hA hN i c

theorem headsUpper_of_closing {A : Diagram} {hA : IsConnectedSkew A} {m : ℕ} {hN : span A = m}
    (cD : c < D) (a : HeadsAgainstInitial hA hN b c D N q) (e : HeadsClosing hA hN b c N q) :
    HeadsUpper hA hN b c N q := by
  intro H bH lo hi i j i0 ij jc
  rcases jc.lt_or_eq with lt | rfl
  swap
  · exact e H bH lo hi i i0 ij
  by_contra ne
  have := Nat.le_of_dvd i0 ((a H bH lo hi).1 i j i0 ij lt ne).1
  omega

/-- The rows `c < i < D` past each head, on the columns of the head. -/
def LowerRows (R : ℤ → Prop) (b c : ℕ) (Δ : ℤ → ℤ → HField) (D : ℕ) : Prop :=
  ∀ i j : ℤ, R i → (c : ℤ) < i % b → i % b < D → i - i % b ≤ j → j - (i - i % b) ≤ (c % D : ℕ) →
    Δ i j = 0

/-- `RowsVanish` for two windows from the upper comparisons of the heads and the rows past the head
width. -/
theorem rowsVanish_of_upper (heads : HeadCuts F l b c) (hb : 0 < b)
    (phase : ((q + 1 : ℕ) : ZMod b) = 0) (phase' : ((q' + 1 : ℕ) : ZMod b) = 0)
    (low : 8 * b ≤ q) (low' : 8 * b ≤ q')
    (room : q + N * b + 8 * b + c < l) (room' : q' + N * b + 8 * b + c < l)
    (up : HeadsUpper h.left h.span_left b c N q) (up' : HeadsUpper h.left h.span_left b c N q')
    (lower : LowerRows (Near b N) b c (winDiff h h hreach hreach q q') D) :
    RowsVanish (Near b N) b c (winDiff h h hreach hreach q q') D := by
  intro i j ni i0 iD lo hi
  by_cases past : (c : ℤ) < i % b
  · exact lower i j ni past iD lo hi
  have bZ : (0 : ℤ) < b := by exact_mod_cast hb
  have ib := Int.emod_lt_of_pos i bZ
  have dm := Int.emod_add_mul_ediv i b
  have ρc : c % D ≤ c := Nat.mod_le _ _
  set z : ℤ := i - i % b with hz
  have bz : (b : ℤ) ∣ z := ⟨i / b, by omega⟩
  have zlo : -(8 * b : ℤ) ≤ z := by
    have h8 : (-8 : ℤ) ≤ i / b := (Int.le_ediv_iff_mul_le bZ).2 (by have := ni.1; omega)
    have := mul_le_mul_of_nonneg_left h8 bZ.le
    omega
  have zhi : z < ((N * b : ℕ) : ℤ) + 8 * b := by
    have := ni.2
    omega
  obtain ⟨H, hH, H0, cut0, cut1, Hc, bH, lo8, hi8⟩ :=
    head_of_window heads phase low room bz zlo zhi
  obtain ⟨H', hH', H0', cut0', cut1', Hc', bH', lo8', hi8'⟩ :=
    head_of_window heads phase' low' room' bz zlo zhi
  have cut : IsCut F c := by
    have := heads.after 0 (by omega)
    simpa using this
  obtain ⟨α, hα⟩ : ∃ α : ℕ, (α : ℤ) = i % b := ⟨(i % b).toNat, by omega⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, (β : ℤ) = j - z := ⟨(j - z).toNat, by omega⟩
  have one := initial_rows_of_upper h.left h.span_left H0 cut0 cut1 Hc cut (up H bH lo8 hi8)
    (i := α) (j := β) (by omega) (by omega) (by omega)
  have two := initial_rows_of_upper h.left h.span_left H0' cut0' cut1' Hc' cut
    (up' H' bH' lo8' hi8') (i := α) (j := β) (by omega) (by omega) (by omega)
  have ent : ∀ x y : ℕ, y ≤ l →
      (h.board 0 hreach).ent x y = kernelEntry h.left h.span_left x y := by
    intro x y yl
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - y) = _
    unfold cint kernelEntry
    rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - y).toNat = l - y by omega]
  unfold winDiff
  rw [show (q : ℤ) + 1 + i = ((H + α : ℕ) : ℤ) by omega,
    show (q : ℤ) + 1 + j = ((H + β : ℕ) : ℤ) by omega,
    show (q' : ℤ) + 1 + i = ((H' + α : ℕ) : ℤ) by omega,
    show (q' : ℤ) + 1 + j = ((H' + β : ℕ) : ℤ) by omega,
    ent _ _ (by omega), ent _ _ (by omega)]
  exact sub_eq_zero.2 (one.trans two.symm)

/-- **The rows of `TranslateEndInputs` at `c < D`**, for the difference and its turn. -/
theorem rowsVanish_of_closing [NeZero b] (heads : HeadCuts F l b c)
    (headsT : HeadCuts (SkewGluing.rotate F) l b c) (cD : c < D)
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (low : 8 * b ≤ p)
    (room : p + N * b + 10 * b + c + n * b < l)
    (cmp : ∀ s : ℕ, s = p ∨ s = p + n * b →
      HeadsAgainstInitial h.left h.span_left b c D N s ∧ HeadsClosing h.left h.span_left b c N s)
    (cmpT : ∀ s : ℕ, s = l - (p + (c + N * b + 1) + 1) ∨
        s = l - (p + n * b + (c + N * b + 1) + 1) →
      HeadsAgainstInitial h.rot.left h.rot.span_left b c D N s ∧
        HeadsClosing h.rot.left h.rot.span_left b c N s)
    (lower : LowerRows (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D)
    (lowerT : LowerRows (Near b N) b c (turned (c + N * b)
      (winDiff h h hreach hreach p (p + n * b))) D) :
    RowsVanish (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
      RowsVanish (Near b N) b c (turned (c + N * b)
        (winDiff h h hreach hreach p (p + n * b))) D := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have phase' : ((p + n * b + 1 : ℕ) : ZMod b) = 0 := by
    rw [show p + n * b + 1 = p + 1 + n * b by omega, Nat.cast_add, phase, zero_add,
      Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have phaseT : ∀ s : ℕ, ((s + 1 : ℕ) : ZMod b) = 0 → s + (c + N * b) + 2 ≤ l →
      ((l - (s + (c + N * b + 1) + 1) + 1 : ℕ) : ZMod b) = 0 := by
    intro s hs' le
    have hl : (l : ZMod b) = c := by
      obtain ⟨m, hm⟩ := heads.form
      rw [hm]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    have e1 : l - (s + (c + N * b + 1) + 1) + 1 + (s + 1) + (c + N * b) = l := by omega
    generalize l - (s + (c + N * b + 1) + 1) + 1 = m at e1 ⊢
    generalize s + 1 = t at hs' e1
    have := congrArg (Nat.cast : ℕ → ZMod b) e1
    rw [Nat.cast_add, Nat.cast_add, hs', add_zero, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero, hl] at this
    linear_combination this
  have turn : winDiff h.rot h.rot (reach_rot hreach) (reach_rot hreach)
      (l - (p + (c + N * b + 1) + 1)) (l - (p + n * b + (c + N * b + 1) + 1)) (e := 0)
      = turned (c + N * b) (winDiff h h hreach hreach p (p + n * b)) :=
    winDiff_rot (by omega) (by omega)
  have a := cmp p (Or.inl rfl)
  have a' := cmp _ (Or.inr rfl)
  have t := cmpT _ (Or.inl rfl)
  have t' := cmpT _ (Or.inr rfl)
  refine ⟨rowsVanish_of_upper heads hb phase phase' low (by omega) (by omega) (by omega)
    (headsUpper_of_closing cD a.1 a.2) (headsUpper_of_closing cD a'.1 a'.2) lower, ?_⟩
  rw [← turn] at lowerT ⊢
  exact rowsVanish_of_upper headsT hb (phaseT p phase (by omega)) (phaseT _ phase' (by omega))
    (by omega) (by omega) (by omega) (by omega) (headsUpper_of_closing cD t.1 t.2)
    (headsUpper_of_closing cD t'.1 t'.2) lowerT

/-- `CrossingClosing` asks nothing when `D ≤ c mod D + 1`. -/
theorem crossingClosing_of_le {R : ℤ → Prop} {Δ : ℤ → ℤ → HField} (le : D ≤ c % D + 1) :
    CrossingClosing R b c Δ D := fun _ _ _ _ _ _ => by omega

end SkewExistenceAyb.ClosingInternal
