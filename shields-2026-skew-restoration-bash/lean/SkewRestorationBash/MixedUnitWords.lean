/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitBirth
import SkewRestorationBash.PlacedPrimeStart
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRestorationBash.MixedUnitPrivateTranslate
import SkewRestorationBash.BalancedBirthTarget

/-!
# Scalar-unit starts through the closed words of a source

A scalar-unit start of a connected diagram `F` at `0 < y < span F` is a position that is both a row
flag and a column flag, at label height one: `X_F(y) = Y_F(y) = 1` and `h_F(y) = 1`
(`unit_start_iff_words`).  A unit is a proper row `i` with `ξ_{i+1} = ζ_i`; the label height
`1 + #{ζ ≤ y} - #{ξ ≤ y}` (`unit_height_formula`) counts the flags below `y`, and two strictly
decreasing flag lists put `y` at positions `a`, `b` with height `1 + a - b`.

With the periodic words of a source and the height-one cuts before each `j p + w + 1`, the heights
agree through the private windows (`hwd_window_eq`), so the unit pattern of the first private window
is that of the last (`unit_translate_of_grid`), and with `unit_priv_of_translate` the first private
windows of the two readings reflect (`unit_priv_of_grid`): the `priv` field of `SourceStartLists`
for the unit starts.  `UnitCapHeadRelation` states the two remaining fields, and
`unit_source_lists_of_grid` assembles `SourceStartLists` from the grid and that relation.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod

attribute [local instance] Classical.propDecidable

/-- The label height of a profile at a content `0 ≤ c < ξ_0`, in terms of the proper flags. -/
theorem unit_height_formula {n : ℕ} (P : SkewGluing.Profile n) {c : ℤ} (h0 : 0 ≤ c)
    (hc : c < P.xi 0) :
    SkewRibbonPeriod.height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c =
      ((Finset.univ.filter fun i : Fin n => P.zeta i.castSucc ≤ c).card : ℤ) + 1 -
        (Finset.univ.filter fun i : Fin n => P.xi i.succ ≤ c).card := by
  unfold SkewRibbonPeriod.height
  rw [card_image_filter_le P.zeta_strictAnti, card_image_filter_le P.xi_strictAnti,
    card_filter_castSucc_last, card_filter_zero_succ, P.zeta_last,
    ite_eq_left_iff.mpr (fun h => absurd h0 h), ite_eq_right_iff.mpr (fun h => by omega)]
  ring

theorem strictAnti_card_le {n : ℕ} {f : Fin n → ℤ} (hf : StrictAnti f) (a : Fin n) :
    (Finset.univ.filter fun i : Fin n => f i ≤ f a).card = n - a.val := by
  have : (Finset.univ.filter fun i : Fin n => f i ≤ f a) = Finset.Ici a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    exact hf.le_iff_ge
  rw [this, Fin.card_Ici]


/-- A scalar-unit start lies below the span: it is a flag `ξ_{i+1}` of the profile. -/
theorem unit_start_lt_span {F : SkewGluing.Diagram} (hF : IsConnectedSkew F) {y : ℤ}
    (hy : y ∈ mixedUnitStarts F) : y < (span F : ℤ) := by
  classical
  set P := (cellProfile F).2 with hP
  have htop : (span F : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hF
  unfold mixedUnitStarts cornerOfDiagram at hy
  rw [Finset.mem_sort, unit_start_set_eq] at hy
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  have h1 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
  rw [htop]
  have hi' : P.xi i.succ = P.zeta i.castSucc := hi
  change P.zeta i.castSucc < P.xi 0
  rw [← hi']
  exact h1

/-- **A scalar-unit start is a position that is both a row and a column flag, at label height
one.**  For `0 < y < span F`: `y` is a unit start of `F` exactly when `X_F(y) = Y_F(y) = 1` and
`h_F(y) = 1`.  A unit is a proper row `i` with `ξ_{i+1} = ζ_i`; at its value both flags are
present, and the label height `1 + #{ζ ≤ y} - #{ξ ≤ y}` is one exactly when the two flags have the
same index. -/
theorem unit_start_iff_words {F : SkewGluing.Diagram} (hF : IsConnectedSkew F) {y : ℤ}
    (hy0 : 0 < y) (hy : y < (span F : ℤ)) :
    y ∈ mixedUnitStarts F ↔ Xw F y = 1 ∧ Yw F y = 1 ∧ hwd F y = 1 := by
  classical
  set n := (cellProfile F).1 with hn
  set P := (cellProfile F).2 with hP
  have hmem : y ∈ mixedUnitStarts F ↔
      ∃ i : Fin n, P.xi i.succ = P.zeta i.castSucc ∧ P.zeta i.castSucc = y := by
    unfold mixedUnitStarts cornerOfDiagram
    rw [Finset.mem_sort, unit_start_set_eq]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
  have hw := diagram_flag_words hF hy0 hy
  have htop : (span F : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hF
  have hheight : hwd F y =
      ((Finset.univ.filter fun i : Fin n => P.zeta i.castSucc ≤ y).card : ℤ) + 1 -
        (Finset.univ.filter fun i : Fin n => P.xi i.succ ≤ y).card := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hy0.le
    rw [hwd_eq_height hF hy0.le hy, height_eq_labels hF (k := k) (by exact_mod_cast hy)]
    exact unit_height_formula P (by positivity) (by rw [← htop]; exact hy)
  have hxi : StrictAnti fun i : Fin n => P.xi i.succ := fun a b hab =>
    P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hab)
  have hze : StrictAnti fun i : Fin n => P.zeta i.castSucc := fun a b hab =>
    P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hab)
  rw [hmem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨hw.1.mp ⟨i, hi⟩, hw.2.mp ⟨i, rfl⟩, ?_⟩
    rw [hheight]
    have h1 := strictAnti_card_le hze i
    have h2 : (Finset.univ.filter fun j : Fin n => P.xi j.succ ≤ P.zeta i.castSucc).card =
        n - i.val := by
      rw [← hi]
      exact strictAnti_card_le hxi i
    rw [h1, h2]
    have := i.isLt
    push_cast [Nat.cast_sub this.le]
    ring
  · rintro ⟨hX, hY, hH⟩
    obtain ⟨a, ha⟩ := hw.1.mpr hX
    obtain ⟨b, hb⟩ := hw.2.mpr hY
    have h1 : (Finset.univ.filter fun j : Fin n => P.zeta j.castSucc ≤ y).card = n - b.val := by
      rw [← hb]
      exact strictAnti_card_le hze b
    have h2 : (Finset.univ.filter fun j : Fin n => P.xi j.succ ≤ y).card = n - a.val := by
      rw [← ha]
      exact strictAnti_card_le hxi a
    rw [hheight, h1, h2] at hH
    have hb' := b.isLt
    have ha' := a.isLt
    have hab : a = b := by
      apply Fin.ext
      omega
    subst hab
    exact ⟨a, ha.trans hb.symm, hb⟩


/-- Equal words over a window and equal heights at the position before it give equal heights
throughout. -/
theorem hwd_window_eq (F : SkewGluing.Diagram) {a b d : ℕ} (hh : hwd F (a : ℤ) = hwd F (b : ℤ))
    (hw : ∀ t, t < d → Xw F ((a + 1 + t : ℕ) : ℤ) = Xw F ((b + 1 + t : ℕ) : ℤ) ∧
      Yw F ((a + 1 + t : ℕ) : ℤ) = Yw F ((b + 1 + t : ℕ) : ℤ)) :
    ∀ t, t < d → hwd F ((a + 1 + t : ℕ) : ℤ) = hwd F ((b + 1 + t : ℕ) : ℤ) := by
  intro t
  induction t with
  | zero =>
    intro ht
    have h1 := hwd_succ F (k := (a : ℤ)) (by positivity)
    have h2 := hwd_succ F (k := (b : ℤ)) (by positivity)
    have e := hw 0 ht
    simp only [add_zero, Nat.cast_add, Nat.cast_one] at e ⊢
    rw [h1, h2, hh, e.1, e.2]
  | succ t ih =>
    intro ht
    have h1 := hwd_succ F (k := ((a + 1 + t : ℕ) : ℤ)) (by positivity)
    have h2 := hwd_succ F (k := ((b + 1 + t : ℕ) : ℤ)) (by positivity)
    have e := hw (t + 1) ht
    have e1 : ((a + 1 + (t + 1) : ℕ) : ℤ) = ((a + 1 + t : ℕ) : ℤ) + 1 := by push_cast; ring
    have e2 : ((b + 1 + (t + 1) : ℕ) : ℤ) = ((b + 1 + t : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e1, e2] at e ⊢
    rw [h1, h2, ih (by omega), e.1, e.2]

/-- **The unit pattern of the last private window is that of the first.**  For a source of span
`M p + w` with genuine cuts before each `j p + w + 1` and the same closed words in every private
window, a position of the first private window is a unit start exactly when its translate by
`(M - 1) p` is. -/
theorem unit_translate_of_grid {F : SkewGluing.Diagram} (hF : IsConnectedSkew F) {M p w : ℕ}
    (hS : span F = M * p + w) (hM : 1 ≤ M) (hwp : w < p)
    (hcut : ∀ j, j < M → HasPhysicalSquareCutBefore F (j * p + w + 1))
    (hwords : ∀ j, j < M → ∀ i, i < p - w - 1 →
      Xw F ((w + 1 + j * p + i : ℕ) : ℤ) = Xw F ((w + 1 + i : ℕ) : ℤ) ∧
        Yw F ((w + 1 + j * p + i : ℕ) : ℤ) = Yw F ((w + 1 + i : ℕ) : ℤ)) :
    ∀ y : ℤ, (w : ℤ) + 1 ≤ y → y < (p : ℤ) →
      (y ∈ mixedUnitStarts F ↔ y + (((M - 1) * p : ℕ) : ℤ) ∈ mixedUnitStarts F) := by
  intro y hy1 hy2
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, y = ((w + 1 + i : ℕ) : ℤ) := ⟨(y - (w + 1)).toNat, by omega⟩
  have hi : i < p - w - 1 := by omega
  have hMp : M * p = (M - 1) * p + p := by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    simp [Nat.add_mul]
  have hSz : span F = (M - 1) * p + p + w := by omega
  have hp0 : 0 < p := by omega
  -- the heights before the two windows
  have hA : hwd F (w : ℤ) = 1 := by
    have := hcut 0 (by omega)
    simp only [zero_mul, zero_add] at this
    exact (physical_square_cut_after_iff_word_height hF (w := w) (by omega)).mp this
  have hB : hwd F (((M - 1) * p + w : ℕ) : ℤ) = 1 := by
    have := hcut (M - 1) (by omega)
    exact (physical_square_cut_after_iff_word_height hF (w := (M - 1) * p + w) (by omega)).mp this
  have hwin := hwd_window_eq F (a := w) (b := (M - 1) * p + w) (d := p - w - 1)
    (by rw [hA, hB]) (by
      intro t ht
      have h := hwords (M - 1) (by omega) t ht
      have e1 : w + 1 + (M - 1) * p + t = (M - 1) * p + w + 1 + t := by ring
      rw [e1] at h
      exact ⟨h.1.symm, h.2.symm⟩) i hi
  have hpos1 : (0 : ℤ) < ((w + 1 + i : ℕ) : ℤ) := by positivity
  have hlt1 : ((w + 1 + i : ℕ) : ℤ) < (span F : ℤ) := by
    have : w + 1 + i < span F := by omega
    exact_mod_cast this
  have e2 : ((w + 1 + i : ℕ) : ℤ) + (((M - 1) * p : ℕ) : ℤ) =
      (((M - 1) * p + w + 1 + i : ℕ) : ℤ) := by push_cast; ring
  have hpos2 : (0 : ℤ) < ((w + 1 + i : ℕ) : ℤ) + (((M - 1) * p : ℕ) : ℤ) := by positivity
  have hlt2 : ((w + 1 + i : ℕ) : ℤ) + (((M - 1) * p : ℕ) : ℤ) < (span F : ℤ) := by
    rw [e2]
    have : (M - 1) * p + w + 1 + i < span F := by omega
    exact_mod_cast this
  rw [unit_start_iff_words hF hpos1 hlt1, unit_start_iff_words hF hpos2 hlt2, e2]
  have h := hwords (M - 1) (by omega) i hi
  have e3 : w + 1 + (M - 1) * p + i = (M - 1) * p + w + 1 + i := by ring
  rw [e3] at h
  rw [h.1, h.2, ← hwin]

/-- **The first private windows of the two readings of a source reflect.**  The `priv` field of
`SourceStartLists` for the unit starts, from the grid data of the source. -/
theorem unit_priv_of_grid {N : ℕ} {ω : MarkedInner} {D : Diagram}
    (g : OrdinarySourceGrid (N := N) ω D) (hF : IsConnectedSkew (ω.compose D)) :
    (mixedUnitStarts (ω.compose D)).filter
        (fun x => decide (((ω.width : ℕ) : ℤ) + 1 ≤ x ∧ x < ((ω.period.toNat : ℕ) : ℤ))) =
      mixedBirthReflect (((ω.period.toNat : ℕ) : ℤ) + ω.width - 0)
        ((mixedUnitStarts (rotate (ω.compose D))).filter
          (fun x => decide (((ω.width : ℕ) : ℤ) + 1 ≤ x ∧
            x < ((ω.period.toNat : ℕ) : ℤ)))) := by
  have hS : span (ω.compose D) = span D * ω.period.toNat + ω.width := by
    have := g.hN
    have h2 := g.hNF
    omega
  exact unit_priv_of_translate hF hS (by have := g.hM; omega)
    (unit_translate_of_grid hF hS (by have := g.hM; omega) g.hp
      (fun j hj => by simpa [Nat.add_assoc] using g.cF.2 j hj)
      (fun j hj i hi => g.hWordsF j hj i hi))

/-- **The cap-head relation of the unit starts of a source.**  The two relations of the head
windows to the caps: the unit starts of the cap window `[1, w]` of one reading are a suffix of the
reflection about `p + w` of the unit starts of the head window `[p, p + w]` of the other, up to a
unit at `0`. -/
def UnitCapHeadRelation (p w : ℕ) (F : Diagram) : Prop :=
  ((mixedBirthReflect ((p : ℤ) + w - 0)
          ((mixedUnitStarts F).filter (fun x => decide ((p : ℤ) ≤ x ∧ x < (p : ℤ) + w + 1))) =
        0 :: (mixedUnitStarts (rotate F)).filter (fun x => decide (x < (w : ℤ) + 1))) ∨
      ∃ early : List ℤ, (mixedUnitStarts (rotate F)).filter (fun x => decide (x < (w : ℤ) + 1)) =
        early ++ mixedBirthReflect ((p : ℤ) + w - 0)
          ((mixedUnitStarts F).filter (fun x => decide ((p : ℤ) ≤ x ∧ x < (p : ℤ) + w + 1)))) ∧
    ((mixedBirthReflect ((p : ℤ) + w - 0)
          ((mixedUnitStarts (rotate F)).filter
            (fun x => decide ((p : ℤ) ≤ x ∧ x < (p : ℤ) + w + 1))) =
        0 :: (mixedUnitStarts F).filter (fun x => decide (x < (w : ℤ) + 1))) ∨
      ∃ early : List ℤ, (mixedUnitStarts F).filter (fun x => decide (x < (w : ℤ) + 1)) =
        early ++ mixedBirthReflect ((p : ℤ) + w - 0)
          ((mixedUnitStarts (rotate F)).filter
            (fun x => decide ((p : ℤ) ≤ x ∧ x < (p : ℤ) + w + 1))))

/-- **The window data of the unit starts of a source, from the grid data and the cap-head
relation.** -/
theorem unit_source_lists_of_grid {N : ℕ} {ω : MarkedInner} {D : Diagram}
    (g : OrdinarySourceGrid (N := N) ω D) (hF : IsConnectedSkew (ω.compose D))
    (hsuf : UnitCapHeadRelation ω.period.toNat ω.width (ω.compose D)) :
    SourceStartLists (ω.period.toNat : ℤ) (ω.width : ℤ) 0
      (mixedUnitStarts (rotate (ω.compose D))) (mixedUnitStarts (ω.compose D)) :=
  mixed_unit_source_lists g.hp (unit_priv_of_grid g hF) hsuf.1 hsuf.2

end SkewRestorationBash
