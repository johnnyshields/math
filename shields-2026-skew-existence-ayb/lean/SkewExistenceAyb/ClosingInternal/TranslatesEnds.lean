/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Ends
import SkewExistenceAyb.ClosingInternal.Translates
import SkewExistenceAyb.ClosingInternal.BoundaryRows

/-!
# The internal comparisons of two translates, against the initial head

`internal_vanish_translates_ends`: as `internal_vanish_translates`, with no input on the opening row
of a head or on its closing column from the diagonal up.  For `D ≤ c` the rows below `D` of a head
and of its turn come from the comparisons of each head with the initial head
(`boundary_rows_agree`).  For `c < D` they are inputs.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words SkewExistenceAyb.LastColumn Finset

variable {F G : Diagram} {l b c d D N n p q q' : ℕ} {h : Coequal F G l}
  {hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {Q : ℕ → ZMod b → HField}

/-- The head at `H` compared with the initial head: inner support on `D` and nested entries. -/
def AgainstInitial {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ} (hN : span A = m)
    (c D H : ℕ) : Prop :=
  (∀ i j : ℕ, 0 < i → i ≤ j → j < c →
    kernelEntry hA hN (H + i) (H + j) ≠ kernelEntry hA hN i j → D ∣ i ∧ D ∣ c - j) ∧
  (∀ i j : ℕ, i + c % D < j → j ≤ c →
    kernelEntry hA hN (H + i) (H + j) ≠ kernelEntry hA hN i j → D ∣ i)

/-- `AgainstInitial` for every head meeting the rows near the `N` periods of the window at `q`. -/
def HeadsAgainstInitial {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ} (hN : span A = m)
    (b c D N q : ℕ) : Prop :=
  ∀ H : ℕ, b ∣ H → q + 1 ≤ H + 8 * b → H < q + 1 + (N * b + 8 * b) → AgainstInitial hA hN c D H

/-- The head of the window at `q` which starts `z` after it, `b ∣ z`. -/
theorem head_of_window (heads : HeadCuts F l b c)
    (phase : ((q + 1 : ℕ) : ZMod b) = 0) (low : 8 * b ≤ q) (room : q + N * b + 8 * b + c < l)
    {z : ℤ} (bz : (b : ℤ) ∣ z) (zlo : -(8 * b : ℤ) ≤ z) (zhi : z < ((N * b : ℕ) : ℤ) + 8 * b) :
    ∃ H : ℕ, (H : ℤ) = q + 1 + z ∧ 0 < H ∧ IsCut F (H - 1) ∧ IsCut F (H + c) ∧ H + c < l ∧
      b ∣ H ∧ q + 1 ≤ H + 8 * b ∧ H < q + 1 + (N * b + 8 * b) := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, (H : ℤ) = q + 1 + z := ⟨((q : ℤ) + 1 + z).toNat, by omega⟩
  have bs : b ∣ q + 1 := (ZMod.natCast_eq_zero_iff _ _).1 phase
  have bH : b ∣ H := by
    refine Int.natCast_dvd_natCast.1 ?_
    rw [hH]
    exact dvd_add (by exact_mod_cast Int.natCast_dvd_natCast.2 bs) bz
  have H0 : 0 < H := by omega
  have Hc : H + c < l := by omega
  obtain ⟨t, ht⟩ := bH
  have t1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with q0 | q0
    · rw [q0, mul_zero] at ht
      omega
    · exact q0
  have e : t * b = H := by rw [ht, mul_comm]
  refine ⟨H, hH, H0, ?_, ?_, Hc, ⟨t, ht⟩, by omega, by omega⟩
  · have := heads.before t t1 (by omega)
    rwa [e] at this
  · have := heads.after t (by omega)
    rwa [e] at this

/-- The rows below `D` of the difference of two windows vanish up to the column `c mod D`, from the
comparisons of the heads with the initial head. -/
theorem rowsVanish_of_heads (heads : HeadCuts F l b c) (hb : 0 < b) (Dc : D ≤ c)
    (phase : ((q + 1 : ℕ) : ZMod b) = 0) (phase' : ((q' + 1 : ℕ) : ZMod b) = 0)
    (low : 8 * b ≤ q) (low' : 8 * b ≤ q')
    (room : q + N * b + 8 * b + c < l) (room' : q' + N * b + 8 * b + c < l)
    (cmp : HeadsAgainstInitial h.left h.span_left b c D N q)
    (cmp' : HeadsAgainstInitial h.left h.span_left b c D N q') :
    RowsVanish (Near b N) b c (winDiff h h hreach hreach q q') D := by
  intro i j ni i0 iD lo hi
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
  obtain ⟨H, hH, H0, cut0, cut1, Hc, bH, lo8, hi8⟩ := head_of_window heads phase low room bz zlo zhi
  obtain ⟨H', hH', H0', cut0', cut1', Hc', bH', lo8', hi8'⟩ :=
    head_of_window heads phase' low' room'
    bz zlo zhi
  obtain ⟨g, k⟩ := cmp H bH lo8 hi8
  obtain ⟨g', k'⟩ := cmp' H' bH' lo8' hi8'
  have cl : c < l := by omega
  have cut : IsCut F c := by
    have := heads.after 0 (by omega)
    simpa using this
  obtain ⟨α, hα⟩ : ∃ α : ℕ, (α : ℤ) = i % b := ⟨(i % b).toNat, by omega⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, (β : ℤ) = j - z := ⟨(j - z).toNat, by omega⟩
  have βc : β ≤ c := by omega
  have agree := boundary_rows_agree (G := H) (G' := H') h.left h.span_left cut Dc
    (fun K hK => by
      rcases hK with rfl | rfl
      exacts [⟨H0, cut0, cut1, Hc, g, k⟩, ⟨H0', cut0', cut1', Hc', g', k'⟩])
    (i := α) (j := β) (by omega) (by omega) βc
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
  exact sub_eq_zero.2 agree

/-- The inputs for two translates `p` and `p + n b` of one domain, with no input on the opening row
or the closing column of a head.  `Δ` is the difference of the two windows. -/
structure TranslateEndInputs (h : Coequal F G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (b c d N n p : ℕ) [NeZero b] (Q : ℕ → ZMod b → HField) : Prop where
  lists : SlabLists b d c 0 Q
  cb : c < b
  growth : SlabStep b d c 0 Q b
  letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0
  phase : ((p + 1 : ℕ) : ZMod b) = 0
  /-- `eq:nested-intervals`. -/
  nested : NestedUpper h b c d (atPos Q)
  low : 8 * b ≤ p
  room : p + N * b + 10 * b + c + n * b < l
  /-- The two ends agree: near the `N` periods the difference vanishes outside them. -/
  ends : ∀ i j : ℤ, Near b N i → -(b : ℤ) ≤ j - i →
    winDiff h h hreach hreach p (p + n * b) i j ≠ 0 → 0 ≤ i ∧ i < (N * b : ℕ)
  /-- The support on `d` at reaches up to `c mod d`. -/
  short : ∀ i j : ℤ, Near b N i → Inner b c i j → j - i ≤ (c % d : ℕ) →
    winDiff h h hreach hreach p (p + n * b) i j ≠ 0 → (d : ℤ) ∣ i ∧ (d : ℤ) ∣ c - j
  steps : ∀ D D', SlabStep b d c 0 Q D → IsSucc c 0 Q D D' → D < b →
    PGrid (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D →
    SlabDomains h h hreach hreach b c (D + (c - c % D)) ((N + 4) * b) p (p + n * b) Q ∧
    SlabDomains h.rot h.rot (reach_rot hreach) (reach_rot hreach) b c (D + (c - c % D))
      ((N + 4) * b) (l - (p + (c + N * b + 1) + 1)) (l - (p + n * b + (c + N * b + 1) + 1))
      (fun u s => -Q u s) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.board 0 hreach).arm u (l - c) = -Q u ((c : ZMod b) - (0 : ℕ))) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.rot.board 0 (reach_rot hreach)).arm u (l - c) = Q u ((c : ZMod b) - (0 : ℕ))) ∧
    /- the heads of both windows against the initial head, and of both turned windows -/
    (D ≤ c →
      HeadsAgainstInitial h.left h.span_left b c D N p ∧
      HeadsAgainstInitial h.left h.span_left b c D N (p + n * b) ∧
      HeadsAgainstInitial h.rot.left h.rot.span_left b c D N (l - (p + (c + N * b + 1) + 1)) ∧
      HeadsAgainstInitial h.rot.left h.rot.span_left b c D N
        (l - (p + n * b + (c + N * b + 1) + 1))) ∧
    (c < D →
      RowsVanish (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
      RowsVanish (Near b N) b c (turned (c + N * b)
        (winDiff h h hreach hreach p (p + n * b))) D) ∧
    CrossingClosing (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
    CrossingClosing (Near b N) b c (turned (c + N * b)
      (winDiff h h hreach hreach p (p + n * b))) D

/-- The inputs for two translates give the inputs of the comparisons over all periods. -/
theorem endInputs_of_translates [NeZero b]
    (I : TranslateEndInputs h hreach b c d N n p Q) :
    EndInputs h h hreach hreach b c d N p (p + n * b) Q := by
  obtain ⟨hQ, cb, growth, letters, phase, nested, low, room, ends, short, steps⟩ := I
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have phase' : ((p + n * b + 1 : ℕ) : ZMod b) = 0 := by
    rw [show p + n * b + 1 = p + 1 + n * b by omega, Nat.cast_add, phase, zero_add,
      Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have nb : ((n * b : ℕ) : ℤ) = n * b := by push_cast; rfl
  have far : ∀ i j : ℤ, Near b N i → j - i ≤ c → (p : ℤ) + 1 + j + n * b + b < l := by
    intro i j ni reach
    have := ni.2
    omega
  refine ⟨hQ, cb, growth, letters, phase, phase', ends, fun i j ni hij ne => ?_,
    fun D D' hD hs ltD grid => ?_⟩
  · by_cases s : j - i ≤ (c % d : ℕ)
    · exact short i j ni hij s ne
    have reach : j - i ≤ b := by
      have := Int.emod_nonneg i (show (b : ℤ) ≠ 0 by omega)
      rcases hij.2 with ⟨a, t⟩ | ⟨a, t⟩ <;> omega
    refine base_of_translates (R := 8 * b) h hreach hQ nested phase low ?_ ?_ (by omega) ne
    · have := ni.1
      omega
    · have small : j - i + i % b < b := by
        rcases hij.2 with ⟨-, t⟩ | ⟨-, t⟩ <;> omega
      have := ni.2
      have := Int.emod_nonneg i (show (b : ℤ) ≠ 0 by omega)
      omega
  obtain ⟨S, T, free, free', cmp, short', cr, cr'⟩ := steps D D' hD hs ltD grid
  have turn : winDiff h.rot h.rot (reach_rot hreach) (reach_rot hreach)
      (l - (p + (c + N * b + 1) + 1)) (l - (p + n * b + (c + N * b + 1) + 1)) (e := 0)
      = turned (c + N * b) (winDiff h h hreach hreach p (p + n * b)) :=
    winDiff_rot (by omega) (by omega)
  have rows : RowsVanish (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
      RowsVanish (Near b N) b c (turned (c + N * b)
        (winDiff h h hreach hreach p (p + n * b))) D := by
    by_cases Dc : D ≤ c
    swap
    · exact short' (by omega)
    obtain ⟨a, a', t, t'⟩ := cmp Dc
    have phaseT : ∀ s : ℕ, ((s + 1 : ℕ) : ZMod b) = 0 → s + (c + N * b) + 2 ≤ l →
        ((l - (s + (c + N * b + 1) + 1) + 1 : ℕ) : ZMod b) = 0 := by
      intro s hs' le
      have hl : (l : ZMod b) = c := by
        obtain ⟨m, hm⟩ := S.cuts.form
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
    refine ⟨rowsVanish_of_heads S.cuts hb Dc phase phase' low (by omega) (by omega)
      (by omega) a a', ?_⟩
    rw [← turn]
    exact rowsVanish_of_heads T.cuts hb Dc (phaseT p phase (by omega))
      (phaseT _ phase' (by omega)) (by omega) (by omega) (by omega) (by omega) t t'
  refine ⟨Nat.zero_le _, S, T, fun u ub u0 z => ⟨free u ub u0 z, free u ub u0 z⟩,
    fun u ub u0 z => ⟨free' u ub u0 z, free' u ub u0 z⟩, fun i j ni reach near' ne => ?_,
    rows.1, rows.2, cr, cr'⟩
  refine higher_of_translates (R := 8 * b) h hreach hQ nested phase low hD hs i j ?_
    (far i j ni near') reach near' ne
  have := ni.1
  omega

/-- **The internal comparisons of two translates**, with no input on the opening row or the closing
column of a head. -/
theorem internal_vanish_translates_ends [NeZero b]
    (I : TranslateEndInputs h hreach b c d N n p Q) {i j : ℤ} (nr : Near b N i)
    (hij : Inner b c i j) : winDiff h h hreach hreach p (p + n * b) i j = 0 :=
  internal_vanish_ends (endInputs_of_translates I) nr hij

end SkewExistenceAyb.ClosingInternal
