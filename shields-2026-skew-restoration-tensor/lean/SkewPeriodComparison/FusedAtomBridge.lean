-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/FusedAtomBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/FusedAtomBridge.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/FusedAtomBridge.lean (dependency closure of the cell admission)
import SkewPeriodComparison.AtomInventory
import SkewPeriodComparison.FusionWindows
import SkewRibbonPeriod.Empty.SeamWords
import SkewRibbonPeriod.Aligned.RibbonImage.Cuts
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Atom spans of an empty ribbon composition

The normalized content cuts in `sec:lcm` are read from the boundary word and diagonal heights.
Contents, and hence the atom spans, are read from southwest to northeast (the reverse of profile
row order).
-/

namespace SkewPeriodComparison.FusedAtomBridge

open Finset SkewGluing SkewRibbonPeriod
open SkewPeriodComparison.AtomInventory
open SkewClassInflation (ConnectedProfile gluingProfile gluingProfileEquiv ofGluingProfile
  profileCells profileCells_connected profileCells_span)

/-- An interior content step which has no east edge. Unlike `ribbonCuts`, the range uses the
span, not the area, so the definition also applies to a nonribbon inner or composite. -/
def InteriorCut (S : Diagram) (k : ℕ) : Prop :=
  0 < k ∧ k < span S ∧
    ¬ ∃ x ∈ S, content x = minContent S + ((k : ℤ) - 1) ∧ x + (0, 1) ∈ S

private theorem no_east_iff {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ}
    (hk : 0 < k) (hN : k < span S) :
    (¬ ∃ x ∈ S, content x = minContent S + ((k : ℤ) - 1) ∧ x + (0, 1) ∈ S) ↔
      wordA S k = 1 ∧ SkewGluing.height S (minContent S + k) = 1 := by
  let t : ℤ := minContent S + k
  have hs := isConnectedSkew_iff_diagonal.mp hS
  have hspan := span_eq_of_isConnectedSkew hS
  have ht : t ∈ contents S := hs.mem_contents_iff.mpr (by dsimp [t]; constructor <;> omega)
  have hp : t - 1 ∈ contents S := hs.mem_contents_iff.mpr (by dsimp [t]; constructor <;> omega)
  have heq : minContent S + ((k : ℤ) - 1) = t - 1 := by dsimp [t]; ring
  rw [heq]
  change _ ↔ bitA S t = 1 ∧ SkewGluing.height S t = 1
  have hb : bitA S t = 0 ∨ bitA S t = 1 := by
    simpa using (hs.2.2.2.1 t ht hp).1
  have hlo := diagLo_le_diagHi ht
  have hb' : diagLo S (t - 1) - diagLo S t = 0 ∨
      diagLo S (t - 1) - diagLo S t = 1 := hb
  have hedge (h : diagLo S (t - 1) ≤ diagHi S t) :
      ∃ x ∈ S, content x = t - 1 ∧ x + (0, 1) ∈ S := by
    let r := diagLo S (t - 1)
    have hr : (r, r + t) ∈ S := hs.mem_iff.mpr ⟨ht, by dsimp [r]; omega, h⟩
    refine ⟨(r, r + (t - 1)), diagLo_mem hp, by simp [content], ?_⟩
    simpa only [Prod.mk_add_mk, add_zero, add_assoc, sub_add_cancel] using hr
  constructor
  · intro h
    have hh : diagHi S t < diagLo S (t - 1) := lt_of_not_ge fun h' => h (hedge h')
    clear h hedge
    unfold bitA SkewGluing.height
    omega
  · rintro ⟨ha, hh⟩ ⟨⟨r, s⟩, hx, hc, hx'⟩
    have h₁ := diagLo_le hx hc
    have h₂ : r ≤ diagHi S t := le_diagHi (show (r, s + 1) ∈ S by simpa using hx') (by
      change s - r = t - 1 at hc
      omega)
    unfold bitA at ha
    unfold SkewGluing.height at hh
    omega

/-- At an internal step, the lower boundary goes north and the new diagonal is a singleton
exactly when a zero gap cuts the diagram there. -/
theorem interiorCut_iff_word {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ} :
    InteriorCut S k ↔ 0 < k ∧ k < span S ∧
      wordA S k = 1 ∧ SkewGluing.height S (minContent S + k) = 1 := by
  constructor
  · rintro ⟨h₀, h₁, h⟩
    exact ⟨h₀, h₁, (no_east_iff hS h₀ h₁).mp h⟩
  · rintro ⟨h₀, h₁, h⟩
    exact ⟨h₀, h₁, (no_east_iff hS h₀ h₁).mpr h⟩

private theorem ribbon_height {D : Diagram} (hD : GaugeExample.IsRibbon D) {j : ℕ}
    (hj : j < span D) : SkewGluing.height D (minContent D + j) = 1 := by
  let k : ℤ := minContent D + j
  have hs := isConnectedSkew_iff_diagonal.mp hD.1
  have hspan := span_eq_of_isConnectedSkew hD.1
  have hk : k ∈ contents D := hs.mem_contents_iff.mpr (by dsimp [k]; constructor <;> omega)
  have he := IsRibbon.content_injOn hD (diagLo_mem hk) (diagHi_mem hk)
    (by simp [content])
  have hr := congrArg Prod.fst he
  change diagLo D k = diagHi D k at hr
  change diagHi D k - diagLo D k + 1 = 1
  omega

private theorem span_inner {ω : MarkedInner} (h : ω.IsLegalEmpty) :
    span ω.E = ω.period.toNat := by
  have hs := h.1.1.span_eq
  have hw := h.width_zero
  have hp := h.1.period_toNat_cast
  unfold MarkedInner.widthZ at hw
  have : (span ω.E : ℤ) = ω.period.toNat := by rw [hp]; omega
  exact_mod_cast this

/-- Away from a copy junction, the normalized content cuts are precisely the cuts of the inner
at the residual content. -/
theorem interiorCut_compose_off {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) {x : ℕ} (hx : x < span (ω.compose D))
    (hr : x % ω.period.toNat ≠ 0) :
    InteriorCut (ω.compose D) x ↔ InteriorCut ω.E (x % ω.period.toNat) := by
  have hp := period_toNat_pos_of_empty h
  have hr₀ := Nat.pos_of_ne_zero hr
  have h₀ : 0 < x := hr₀.trans_le (Nat.mod_le _ _)
  have hr₁ := Nat.mod_lt x hp
  have hx' : x < span D * ω.period.toNat := by rwa [span_compose_empty h hD.1] at hx
  have hj : x / ω.period.toNat < span D :=
    Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hx')
  have he := Nat.div_add_mod' x ω.period.toNat
  have hh := height_compose_empty' h hD.1 hr₁ hj
  rw [he, ribbon_height hD hj, sub_add_cancel] at hh
  rw [interiorCut_iff_word (h.1.isConnectedSkew_compose hD.1), interiorCut_iff_word h.1.1.1,
    wordA_compose_empty_off h hD.1 h₀ hx hr, hh, span_inner h]
  simp only [h₀, hx, hr₀, hr₁, true_and]

/-- At an internal copy junction, a cut survives exactly at a vertical edge of the outer
ribbon. `ribbonCuts` is indexed southwest to northeast. -/
theorem interiorCut_compose_join {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) {j : ℕ} (hj₀ : 0 < j) (hj₁ : j < span D) :
    InteriorCut (ω.compose D) (j * ω.period.toNat) ↔ j ∈ ribbonCuts D := by
  have hp := period_toNat_pos_of_empty h
  have h₀ := Nat.mul_pos hj₀ hp
  have hN : j * ω.period.toNat < span (ω.compose D) := by
    rw [span_compose_empty h hD.1]
    exact Nat.mul_lt_mul_of_pos_right hj₁ hp
  have hh := height_compose_empty' h hD.1 (a := 0) hp hj₁
  simp only [Nat.add_zero, Nat.cast_zero] at hh
  rw [ribbon_height hD hj₁, SkewRibbonPeriod.Response.height_zero h.1.1.1] at hh
  have hh' : SkewGluing.height (ω.compose D)
      (minContent (ω.compose D) + (↑(j * ω.period.toNat) : ℤ)) = 1 := by omega
  have he : j ∈ ribbonCuts D ↔ InteriorCut D j := by
    rw [mem_ribbonCuts, IsRibbon.card_eq_span hD]
    exact and_assoc
  rw [he, interiorCut_iff_word (h.1.isConnectedSkew_compose hD.1), interiorCut_iff_word hD.1,
    (word_compose_empty_join h hD.1 hj₀ hj₁).1, hh', ribbon_height hD hj₁]
  simp only [h₀, hN, hj₀, hj₁, true_and, and_true]

/-! ### Positive blocks and their content boundaries -/

/-- Content cuts, including both endpoints. -/
def ContentCut (S : Diagram) (k : ℕ) : Prop :=
  k = 0 ∨ k = span S ∨ InteriorCut S k

private theorem contentCut_translate {S : Diagram} (hS : IsConnectedSkew S)
    (v : ℤ × ℤ) (k : ℕ) : ContentCut (translate v S) k ↔ ContentCut S k := by
  unfold ContentCut
  rw [interiorCut_iff_word (isConnectedSkew_translate v hS), interiorCut_iff_word hS,
    span_translate]
  by_cases h₀ : 0 < k <;> by_cases h₁ : k < span S
  · rw [wordA_translate hS v (by exact_mod_cast h₀) (by exact_mod_cast h₁),
      height_translate_at hS v h₁]
  all_goals simp [h₀, h₁]

/-- Span in the nonnegative normalization of a connected profile. -/
def atomSpan (X : ConnectedProfile) : ℕ := (X.2.xi 0).toNat

theorem atomSpan_cast (X : ConnectedProfile) :
    (atomSpan X : ℤ) = X.2.xi 0 :=
  Int.toNat_of_nonneg (X.2.xi_pos 0).le

theorem atomSpan_pos (X : ConnectedProfile) : 0 < atomSpan X := by
  have h := X.2.xi_pos 0
  have he := atomSpan_cast X
  omega

theorem atomSpan_cells (X : ConnectedProfile) : span (profileCells X.2) = atomSpan X := by
  have hs := profileCells_span X.2
  have he := atomSpan_cast X
  omega

private def Crosses {n : ℕ} (P : SkewClassInflation.Profile n) (t : ℤ) : Prop :=
  ∃ i, P.zeta i < t ∧ t < P.xi i

private theorem contentCut_cells (X : ConnectedProfile) (k : ℕ) :
    ContentCut (profileCells X.2) k ↔ k ≤ atomSpan X ∧ ¬ Crosses X.2 k := by
  have hmin : minContent (profileCells X.2) = 0 := minContent_cells (gluingProfile X.2)
  have hcross : (∃ x ∈ profileCells X.2, content x = (k : ℤ) - 1 ∧
      x + (0, 1) ∈ profileCells X.2) ↔ Crosses X.2 k :=
    sameRow_cells_iff (gluingProfile X.2) k
  unfold ContentCut InteriorCut
  rw [atomSpan_cells X, hmin, zero_add, hcross]
  constructor
  · rintro (rfl | rfl | ⟨h₀, h₁, h⟩)
    · refine ⟨Nat.zero_le _, ?_⟩
      rintro ⟨i, hi, -⟩
      have := X.2.zeta_nonneg i
      omega
    · refine ⟨le_rfl, ?_⟩
      rintro ⟨i, -, hi⟩
      have := X.2.xi_strictAnti.antitone (Fin.zero_le i)
      rw [atomSpan_cast] at hi
      omega
    · exact ⟨h₁.le, h⟩
  · rintro ⟨h₁, h⟩
    by_cases h₀ : k = 0
    · exact Or.inl h₀
    by_cases hN : k = atomSpan X
    · exact Or.inr (Or.inl hN)
    exact Or.inr (Or.inr ⟨by omega, by omega, h⟩)

private theorem interiorCut_cells_seam (X : ConnectedProfile) {k : ℕ}
    (hk : InteriorCut (profileCells X.2) k) :
    ∃ j : Fin X.1, X.2.g j = 0 ∧ X.2.zeta j.castSucc = (k : ℤ) := by
  obtain ⟨h₀, h₁, hw, -⟩ := (interiorCut_iff_word (profileCells_connected X.2)).mp hk
  have hs := profileCells_span X.2
  change wordA (gluingProfile X.2).cells k = 1 at hw
  rw [wordA_cells_eq (gluingProfile X.2) (by exact_mod_cast h₀)
    (by change (k : ℤ) < X.2.xi 0; rw [← hs]; exact_mod_cast h₁)] at hw
  change (if ∃ i, X.2.zeta i = (k : ℤ) then (1 : ℤ) else 0) = 1 at hw
  have hz : ∃ i, X.2.zeta i = (k : ℤ) := by
    by_contra hn
    rw [ite_eq_right hn] at hw
    norm_num at hw
  obtain ⟨i, hi⟩ := hz
  have hn : i ≠ Fin.last X.1 := by
    rintro rfl
    rw [X.2.zeta_last] at hi
    omega
  let j := i.castPred hn
  have hj : j.castSucc = i := by simp [j]
  have hno := ((contentCut_cells X k).mp (Or.inr (Or.inr hk))).2
  have hz' : X.2.zeta j.succ < (k : ℤ) := by
    rw [← hi, ← hj]
    exact X.2.zeta_strictAnti (by simp [Fin.lt_def])
  have hxi : X.2.xi j.succ ≤ (k : ℤ) := le_of_not_gt fun h' => hno ⟨j.succ, hz', h'⟩
  have hg := X.2.xi_succ_sub_zeta_castSucc j
  rw [hj, hi] at hg
  exact ⟨j, by omega, by rw [hj, hi]⟩

private theorem crosses_atomJoin (X Y : ConnectedProfile) (k : ℤ) :
    Crosses (atomJoin X Y).2 k ↔ Crosses Y.2 k ∨ Crosses X.2 (k - Y.2.xi 0) := by
  rcases X with ⟨n, P⟩
  rcases Y with ⟨m, Q⟩
  change Crosses (SkewClassInflation.Profile.zeroJoin P Q) k ↔
    Crosses Q k ∨ Crosses P (k - Q.xi 0)
  unfold Crosses
  have hleft (i : Fin (n + 1)) :
      (SkewClassInflation.Profile.zeroJoin P Q).zeta ⟨i.val, by omega⟩ =
        P.zeta i + Q.xi 0 ∧
      (SkewClassInflation.Profile.zeroJoin P Q).xi ⟨i.val, by omega⟩ =
        P.xi i + Q.xi 0 := by
    constructor
    · simpa only [SkewClassInflation.Profile.zeroJoin, Nat.cast_zero, sub_zero] using
        SkewClassInflation.Profile.join_zeta_left P Q 0 (P.r_pos _) (Q.r_pos _) i
    · simpa only [SkewClassInflation.Profile.zeroJoin, Nat.cast_zero, sub_zero] using
        SkewClassInflation.Profile.join_xi_left P Q 0 (P.r_pos _) (Q.r_pos _) i
  have hright (i : Fin (m + 1)) :
      (SkewClassInflation.Profile.zeroJoin P Q).zeta ⟨n + 1 + i.val, by omega⟩ = Q.zeta i ∧
      (SkewClassInflation.Profile.zeroJoin P Q).xi ⟨n + 1 + i.val, by omega⟩ = Q.xi i :=
    ⟨SkewClassInflation.Profile.join_zeta_right P Q 0 (P.r_pos _) (Q.r_pos _) i,
     SkewClassInflation.Profile.join_xi_right P Q 0 (P.r_pos _) (Q.r_pos _) i⟩
  constructor
  · rintro ⟨i, hz, hx⟩
    by_cases h : i.val < n + 1
    · let j : Fin (n + 1) := ⟨i.val, h⟩
      have e : (⟨j.val, by omega⟩ : Fin (n + m + 2)) = i := Fin.ext rfl
      obtain ⟨hζ, hξ⟩ := hleft j
      rw [e] at hζ hξ
      exact Or.inr ⟨j, by omega, by omega⟩
    · let j : Fin (m + 1) := ⟨i.val - (n + 1), by omega⟩
      have e : (⟨n + 1 + j.val, by omega⟩ : Fin (n + m + 2)) = i :=
        Fin.ext (by dsimp [j]; omega)
      obtain ⟨hζ, hξ⟩ := hright j
      rw [e] at hζ hξ
      exact Or.inl ⟨j, by omega, by omega⟩
  · rintro (⟨j, hj₀, hj₁⟩ | ⟨j, hj₀, hj₁⟩)
    · obtain ⟨hζ, hξ⟩ := hright j
      exact ⟨⟨n + 1 + j.val, by omega⟩, by rw [hζ]; exact hj₀, by rw [hξ]; exact hj₁⟩
    · obtain ⟨hζ, hξ⟩ := hleft j
      exact ⟨⟨j.val, by omega⟩, by rw [hζ]; omega, by rw [hξ]; omega⟩

private theorem atomSpan_join (X Y : ConnectedProfile) :
    atomSpan (atomJoin X Y) = atomSpan X + atomSpan Y := by
  have h : ((atomSpan (atomJoin X Y) : ℕ) : ℤ) =
      ((atomSpan X + atomSpan Y : ℕ) : ℤ) := by
    rw [Nat.cast_add, atomSpan_cast, atomSpan_cast, atomSpan_cast]
    have hjoin := SkewClassInflation.Profile.join_xi_left X.2 Y.2 0
      (X.2.r_pos _) (Y.2.r_pos _) 0
    rw [show (⟨(0 : Fin (X.1 + 1)).val, _⟩ : Fin (X.1 + Y.1 + 2)) = 0
      from Fin.ext rfl] at hjoin
    simpa only [atomJoin, SkewClassInflation.Profile.zeroJoin, Nat.cast_zero, sub_zero] using! hjoin
  exact_mod_cast h

private theorem contentCut_positive (X : ConnectedProfile) (hX : PositiveBlock X) (k : ℕ) :
    ContentCut (profileCells X.2) k ↔ k = 0 ∨ k = atomSpan X := by
  unfold ContentCut
  rw [atomSpan_cells]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨j, hj, -⟩ := interiorCut_cells_seam X h
      exact False.elim ((ne_of_gt (hX j)) hj)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private theorem contentCut_atomJoin (X Y : ConnectedProfile) (hX : PositiveBlock X) (k : ℕ) :
    ContentCut (profileCells (atomJoin X Y).2) k ↔
      ContentCut (profileCells Y.2) k ∨ k = atomSpan X + atomSpan Y := by
  rw [contentCut_cells (atomJoin X Y), atomSpan_join, crosses_atomJoin, ← atomSpan_cast Y]
  by_cases hk : k ≤ atomSpan Y
  · have h : ¬ Crosses X.2 ((k : ℤ) - atomSpan Y) := by
      rintro ⟨i, hi, -⟩
      have := X.2.zeta_nonneg i
      omega
    have hp := atomSpan_pos X
    rw [contentCut_cells Y]
    simp [h, hk, show k ≤ atomSpan X + atomSpan Y by omega,
      show k ≠ atomSpan X + atomSpan Y by omega]
  · have h : ¬ Crosses Y.2 k := by
      rintro ⟨i, -, hi⟩
      have hξ := Y.2.xi_strictAnti.antitone (Fin.zero_le i)
      rw [← atomSpan_cast Y] at hξ
      omega
    have he : ((k - atomSpan Y : ℕ) : ℤ) = (k : ℤ) - atomSpan Y := by omega
    rw [← he, not_or]
    simp only [h, not_false_eq_true, true_and]
    have he' :
        (k ≤ atomSpan X + atomSpan Y ∧ ¬ Crosses X.2 (↑(k - atomSpan Y) : ℤ)) ↔
          ContentCut (profileCells X.2) (k - atomSpan Y) := by
      rw [contentCut_cells X, show k ≤ atomSpan X + atomSpan Y ↔
        k - atomSpan Y ≤ atomSpan X by omega]
    rw [he', contentCut_positive X hX, contentCut_cells Y]
    simp [hk, show k - atomSpan Y ≠ 0 by omega,
      show k - atomSpan Y = atomSpan X ↔ k = atomSpan X + atomSpan Y by omega]

/-- The atom spans in increasing normalized content, opposite to the row order of `atomFold`. -/
def spanWord (X : ConnectedProfile) (L : List ConnectedProfile) : List ℕ :=
  ((X :: L).map atomSpan).reverse

private theorem spanWord_cons (X Y : ConnectedProfile) (L : List ConnectedProfile) :
    spanWord X (Y :: L) = spanWord Y L ++ [atomSpan X] := by
  simp [spanWord]

private theorem spanWord_sum (X : ConnectedProfile) (L : List ConnectedProfile) :
    (spanWord X L).sum = atomSpan (atomFold X L) := by
  induction L generalizing X with
  | nil => simp [spanWord, atomFold]
  | cons Y L ih =>
    rw [spanWord_cons, List.sum_append, ih, atomFold, atomSpan_join]
    simp [Nat.add_comm]

private theorem spanWord_getD_pos (X : ConnectedProfile) (L : List ConnectedProfile) {i : ℕ}
    (hi : i < (spanWord X L).length) : 0 < (spanWord X L).getD i 0 := by
  have hm : (spanWord X L).getD i 0 ∈ spanWord X L := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  rw [spanWord, List.mem_reverse, List.mem_map] at hm
  obtain ⟨Z, -, hZ⟩ := hm
  exact hZ ▸ atomSpan_pos Z

/-- The geometric cut positions of a profile are the prefix sums of its atom spans. -/
theorem contentCut_atomFold (X : ConnectedProfile) (L : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (k : ℕ) :
    ContentCut (profileCells (atomFold X L).2) k ↔
      ∃ i ≤ (spanWord X L).length, ((spanWord X L).take i).sum = k := by
  induction L generalizing X with
  | nil =>
    rw [atomFold, contentCut_positive X (hX X (by simp))]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [spanWord], by simp⟩
      · exact ⟨1, by simp [spanWord], by simp [spanWord]⟩
    · rintro ⟨i, hi, hk⟩
      simp [spanWord] at hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl (by simpa using hk.symm)
      · exact Or.inr (by simpa [spanWord] using hk.symm)
  | cons Y L ih =>
    rw [atomFold, contentCut_atomJoin X _ (hX X (by simp)),
      ih Y (fun Z hZ => hX Z (List.mem_cons_of_mem _ hZ)), spanWord_cons, ← spanWord_sum]
    set w := spanWord Y L
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · refine ⟨i, by simp; omega, ?_⟩
        rw [List.take_append_of_le_length hi]
      · refine ⟨(w ++ [atomSpan X]).length, le_rfl, ?_⟩
        rw [List.take_of_length_le le_rfl, List.sum_append]
        simp [Nat.add_comm]
    · rintro ⟨i, hi, hk⟩
      by_cases h : i ≤ w.length
      · rw [List.take_append_of_le_length h] at hk
        exact Or.inl ⟨i, h, hk⟩
      · have hi' : i = (w ++ [atomSpan X]).length := by simp at hi ⊢; omega
        rw [hi', List.take_length, List.sum_append] at hk
        exact Or.inr (by simpa [Nat.add_comm] using hk.symm)

/-! ### Virtual cut coordinates -/

/-- Copy junction indices with a horizontal edge in the outer ribbon. -/
noncomputable def horizontalEdges (D : Diagram) : Finset ℕ :=
  Ioo 0 (span D) \ ribbonCuts D

theorem horizontalEdges_subset (D : Diagram) : horizontalEdges D ⊆ Ioo 0 (span D) :=
  sdiff_subset

private theorem contentCut_compose_block {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) {j r : ℕ} (hj : j < span D) (hr : r < ω.period.toNat) :
    ContentCut (ω.compose D) (j * ω.period.toNat + r) ↔
      (r = 0 ∧ j ∉ horizontalEdges D) ∨ InteriorCut ω.E r := by
  have hp := period_toNat_pos_of_empty h
  have hlt : j * ω.period.toNat + r < span (ω.compose D) := by
    rw [span_compose_empty h hD.1]
    have hh := Nat.mul_le_mul_right ω.period.toNat (show j + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at hh
    omega
  by_cases h₀ : r = 0
  · subst r
    have hno : ¬ InteriorCut ω.E 0 := by simp [InteriorCut]
    simp only [Nat.add_zero, eq_self_iff_true, true_and, hno, or_false] at hlt ⊢
    by_cases hj₀ : j = 0
    · subst j
      simp [ContentCut, horizontalEdges, Finset.mem_Ioo]
    · have hj' := Nat.pos_of_ne_zero hj₀
      have hn := mul_ne_zero hj₀ hp.ne'
      unfold ContentCut
      rw [interiorCut_compose_join h hD hj' hj]
      simp [hn, hlt.ne, horizontalEdges, Finset.mem_Ioo, hj', hj]
  · have hmod : (j * ω.period.toNat + r) % ω.period.toNat = r := Nat.mul_add_mod_of_lt hr
    unfold ContentCut
    rw [interiorCut_compose_off h hD hlt (by rwa [hmod]), hmod]
    simp [hlt.ne, h₀]

private theorem isCut_block {A c : ℕ} {F : Finset ℕ} {j i : ℕ}
    (hj : j < c) (hi : i < A) :
    FusionWindows.IsCut A c F (j * A + i) ↔ i ≠ 0 ∨ j ∉ F := by
  have hlt : j * A + i < c * A := by
    have h := Nat.mul_le_mul_right A (show j + 1 ≤ c by omega)
    rw [Nat.add_mul, one_mul] at h
    omega
  refine ⟨?_, fun h => ⟨hlt.le, ?_⟩⟩
  · intro h
    by_cases hi' : i = 0
    · exact Or.inr fun hjF => h.2 j hjF (by simp [hi'])
    · exact Or.inl hi'
  · intro k hk he
    have h₀ : i = 0 := by
      have he' := congrArg (fun t : ℕ => t % A) he
      have hleft : (k * A) % A = 0 := by simp
      rw [hleft, Nat.mul_add_mod_of_lt hi] at he'
      exact he'.symm
    have he' : k * A = j * A := by simpa [h₀] using he
    have hA : 0 < A := by omega
    have hkj : k = j := (mul_left_injective₀ hA.ne') he'
    subst k
    exact h.elim (fun h' => h' h₀) (fun h' => h' hk)

/-- Cumulative content of the repeated inner span word before virtual position `z`. -/
def virtualContent (w : List ℕ) (z : ℕ) : ℕ :=
  FusionWindows.span (fun i => w.getD i 0) w.length 0 z

private theorem prefix_as_span (w : List ℕ) {i : ℕ} (hi : i ≤ w.length) :
    virtualContent w i = (w.take i).sum := by
  induction i with
  | zero => simp [virtualContent, FusionWindows.span]
  | succ i ih =>
    have hlt : i < w.length := by omega
    rw [virtualContent, FusionWindows.span_add (x := 0) (y := i) (z := i + 1) _
      (Nat.zero_le _) (Nat.le_succ _), FusionWindows.span_one,
      Nat.mod_eq_of_lt hlt, List.take_succ_eq_append_getElem hlt, List.sum_append]
    change virtualContent w i + w.getD i 0 = _
    rw [ih hlt.le, List.getD_eq_getElem _ _ hlt]
    simp

private theorem virtualContent_strictMono (w : List ℕ)
    (hw : ∀ i < w.length, 0 < w.getD i 0) (hA : 0 < w.length) :
    StrictMono (virtualContent w) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold virtualContent
  rw [FusionWindows.span_add (y := i) _ (Nat.zero_le _) (Nat.le_succ _),
    FusionWindows.span_one]
  have := hw (i % w.length) (Nat.mod_lt _ hA)
  omega

private theorem virtualContent_block (w : List ℕ) (hA : 0 < w.length) (j : ℕ) {i : ℕ}
    (hi : i ≤ w.length) :
    virtualContent w (j * w.length + i) = j * w.sum + (w.take i).sum := by
  let e : ℕ → ℕ := fun i => w.getD i 0
  have htotal (x : ℕ) : FusionWindows.span e w.length x (x + w.length) = w.sum := by
    rw [FusionWindows.span_period e hA, ← FusionWindows.span_period e hA 0, zero_add]
    simpa only [virtualContent, List.take_length] using prefix_as_span w le_rfl
  have hblocks : FusionWindows.span e w.length 0 (j * w.length) = j * w.sum := by
    calc
      _ = ∑ k ∈ range j, FusionWindows.span e w.length (0 + k * w.length)
          (0 + k * w.length + w.length) := by
            simpa only [zero_add] using FusionWindows.span_blocks (A := w.length) e w.length 0 j
      _ = j * w.sum := by simp [htotal]
  have htail : FusionWindows.span e w.length (j * w.length) (j * w.length + i) =
      (w.take i).sum := by
    simpa only [zero_add, Nat.add_comm i (j * w.length)] using
      (FusionWindows.span_shift (A := w.length) e 0 i j).trans (prefix_as_span w hi)
  change FusionWindows.span e w.length 0 (j * w.length + i) = _
  rw [FusionWindows.span_add e (Nat.zero_le (j * w.length)) (Nat.le_add_right _ _),
    hblocks, htail]

/-- The canonical cell profile, read in the determinant profile interface used by `atomFold`. -/
noncomputable def diagramProfile (D : Diagram) : ConnectedProfile :=
  ⟨(cellProfile D).1, ofGluingProfile (cellProfile D).2⟩

/-- The profile conversion preserves the normalized cell diagram, not just its span. -/
theorem profileCells_diagramProfile (D : Diagram) :
    profileCells (diagramProfile D).2 = (cellProfile D).2.cells :=
  congrArg SkewGluing.Profile.cells
    ((gluingProfileEquiv (cellProfile D).1).right_inv (cellProfile D).2)

/-- A connected diagram and the cell diagram of its atom fold have the same span and cuts. -/
theorem spanWord_profile {E : Diagram} (hE : IsConnectedSkew E)
    (X : ConnectedProfile) (L : List ConnectedProfile) (hX : ∀ Z ∈ X :: L, PositiveBlock Z)
    (hfold : atomFold X L = diagramProfile E) :
    (spanWord X L).sum = span E ∧
      ∀ k, ContentCut E k ↔ ∃ i ≤ (spanWord X L).length, ((spanWord X L).take i).sum = k := by
  obtain ⟨v, hv⟩ := hE.exists_translate_cells
  rw [← profileCells_diagramProfile E, ← hfold] at hv
  constructor
  · rw [hv, span_translate, atomSpan_cells, spanWord_sum]
  · intro k
    rw [hv, contentCut_translate (profileCells_connected (atomFold X L).2),
      contentCut_atomFold X L hX]

/-- The content cuts of the actual composite are the cumulative spans at exactly the surviving
virtual cuts, with both endpoints included. -/
theorem contentCut_compose {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D)
    (X : ConnectedProfile) (L : List ConnectedProfile) (hX : ∀ Z ∈ X :: L, PositiveBlock Z)
    (hfold : atomFold X L = diagramProfile ω.E) (k : ℕ) :
    ContentCut (ω.compose D) k ↔
      ∃ z, FusionWindows.IsCut (spanWord X L).length (span D) (horizontalEdges D) z ∧
        virtualContent (spanWord X L) z = k := by
  let w := spanWord X L
  let c := span D
  let F := horizontalEdges D
  let p := ω.period.toNat
  have hp : 0 < p := period_toNat_pos_of_empty h
  have hA : 0 < w.length := by simp [w, spanWord]
  obtain ⟨hw, hcuts⟩ := spanWord_profile h.1.1.1 X L hX hfold
  have hsum : w.sum = p := hw.trans (span_inner h)
  have hN : span (ω.compose D) = c * p := span_compose_empty h hD.1
  have hF : F ⊆ Ioo 0 c := horizontalEdges_subset D
  have hmon := virtualContent_strictMono w (fun _ => spanWord_getD_pos X L) hA
  have hblock (j : ℕ) {i : ℕ} (hi : i ≤ w.length) :
      virtualContent w (j * w.length + i) = j * p + (w.take i).sum := by
    rw [virtualContent_block w hA j hi, hsum]
  have htop : virtualContent w (c * w.length) = c * p := by
    simpa using hblock c (i := 0) (Nat.zero_le _)
  have hres (i : ℕ) (hi : i < w.length) :
      (w.take i).sum < p ∧ ((w.take i).sum = 0 ↔ i = 0) := by
    have h₁ := hmon hi
    have h₂ : virtualContent w 0 = 0 := by simp [virtualContent, FusionWindows.span]
    rw [prefix_as_span w hi.le, prefix_as_span w (i := w.length) le_rfl,
      List.take_length, hsum] at h₁
    refine ⟨h₁, ?_⟩
    constructor
    · intro hzero
      exact hmon.injective ((prefix_as_span w hi.le).trans (hzero.trans h₂.symm))
    · rintro rfl
      simp
  have hstep (j i : ℕ) (hj : j < c) (hi : i < w.length) :
      ContentCut (ω.compose D) (j * p + (w.take i).sum) ↔
        FusionWindows.IsCut w.length c F (j * w.length + i) := by
    obtain ⟨hr, hr₀⟩ := hres i hi
    rw [contentCut_compose_block h hD hj hr, isCut_block hj hi, hr₀]
    by_cases hi₀ : i = 0
    · subst i
      simp [InteriorCut, F]
    · have hne : (w.take i).sum ≠ 0 := fun hz => hi₀ (hr₀.mp hz)
      have hcut : InteriorCut ω.E (w.take i).sum := by
        have hc := (hcuts (w.take i).sum).mpr ⟨i, hi.le, rfl⟩
        unfold ContentCut at hc
        have hlt : (w.take i).sum < span ω.E := by simpa only [span_inner h] using hr
        exact (hc.resolve_left hne).resolve_left hlt.ne
      simp [hi₀, hcut]
  constructor
  · intro hk
    have hkle : k ≤ c * p := by
      rw [← hN]
      rcases hk with h₀ | htop' | hinside
      · omega
      · omega
      · exact hinside.2.1.le
    by_cases he : k = c * p
    · exact ⟨c * w.length, FusionWindows.isCut_top hA hF, htop.trans he.symm⟩
    let j := k / p
    let r := k % p
    have hr : r < p := Nat.mod_lt k hp
    have hj : j < c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have heq : j * p + r = k := Nat.div_add_mod' k p
    have hcut := (contentCut_compose_block h hD hj hr).mp (by rwa [heq])
    have hinner : ContentCut ω.E r := by
      rcases hcut with ⟨h₀, -⟩ | hh
      · exact Or.inl h₀
      · exact Or.inr (Or.inr hh)
    obtain ⟨i, hi, hi'⟩ := (hcuts r).mp hinner
    change i ≤ w.length at hi
    change (w.take i).sum = r at hi'
    have hilt : i < w.length := by
      by_contra hn
      have he' : i = w.length := le_antisymm hi (le_of_not_gt hn)
      rw [he', List.take_length, hsum] at hi'
      exact hr.ne hi'.symm
    have hc : ContentCut (ω.compose D) (j * p + (w.take i).sum) := by rwa [hi', heq]
    exact ⟨j * w.length + i, (hstep j i hj hilt).mp hc, (hblock j hi).trans (by rw [hi', heq])⟩
  · rintro ⟨z, hz, rfl⟩
    by_cases he : z = c * w.length
    · exact Or.inr (Or.inl (by rw [he, htop, hN]))
    let j := z / w.length
    let i := z % w.length
    have hi : i < w.length := Nat.mod_lt _ hA
    have hzle : z ≤ c * w.length := hz.1
    have hj : j < c := Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]
      exact lt_of_le_of_ne hzle he)
    have heq : j * w.length + i = z := Nat.div_add_mod' z w.length
    rw [← heq, hblock j hi.le]
    exact (hstep j i hj hi).mpr (by rwa [heq])

/-! ### The ordered span word -/

private def wordBoundaries (w : List ℕ) : List ℕ :=
  (List.range (w.length + 1)).map fun i => (w.take i).sum

private theorem mem_wordBoundaries (w : List ℕ) (k : ℕ) :
    k ∈ wordBoundaries w ↔ ∃ i ≤ w.length, (w.take i).sum = k := by
  simp only [wordBoundaries, List.mem_map, List.mem_range, Nat.lt_succ_iff]

private theorem sorted_wordBoundaries (w : List ℕ)
    (hw : ∀ i < w.length, 0 < w.getD i 0) :
    (wordBoundaries w).SortedLT := by
  by_cases hA : 0 < w.length
  · have hm := virtualContent_strictMono w hw hA
    apply List.Pairwise.sortedLT
    rw [wordBoundaries, List.pairwise_map]
    have hs := (List.sortedLT_range (w.length + 1)).pairwise
    rw [List.pairwise_iff_getElem] at hs ⊢
    intro i j hi hj hij
    simp only [List.length_range] at hi hj
    simpa only [List.getElem_range, prefix_as_span w (Nat.lt_succ_iff.mp hi),
      prefix_as_span w (Nat.lt_succ_iff.mp hj)] using
      (hm hij : virtualContent w i < virtualContent w j)
  · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact List.Pairwise.sortedLT (by simp [wordBoundaries])

private theorem diffs_wordBoundaries (w : List ℕ) :
    List.zipWith (fun x y => y - x) (wordBoundaries w) (wordBoundaries w).tail = w := by
  apply List.ext_getElem
  · simp only [wordBoundaries, List.length_zipWith, List.length_tail,
      List.length_map, List.length_range]
    omega
  · intro i hi hj
    simp only [wordBoundaries, List.getElem_zipWith, List.getElem_tail, List.getElem_map,
      List.getElem_range]
    rw [List.take_succ_eq_append_getElem hj, List.sum_append]
    simp

/-- The surviving virtual cuts, sorted in increasing order. -/
noncomputable def virtualCuts (A c : ℕ) (F : Finset ℕ) : List ℕ :=
  ((range (c * A + 1)).filter (FusionWindows.IsCut A c F)).sort

private theorem mem_virtualCuts {A c : ℕ} {F : Finset ℕ} {z : ℕ} :
    z ∈ virtualCuts A c F ↔ FusionWindows.IsCut A c F z := by
  rw [virtualCuts, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le h.1, h⟩⟩

/-- Repeat `w` once per outer cell and fuse precisely the horizontal junctions in `F`.
Each entry sums the virtual letters between two consecutive surviving cuts. -/
noncomputable def fusedSpanWord (w : List ℕ) (c : ℕ) (F : Finset ℕ) : List ℕ :=
  let cuts := virtualCuts w.length c F
  List.zipWith (FusionWindows.span (fun i => w.getD i 0) w.length) cuts cuts.tail

/-- The span word of the actual empty composite is the repeated inner atom word fused at
horizontal outer edges (`sec:lcm`). Both words are in increasing normalized content. -/
theorem spanWord_compose {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D)
    (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (hinner : atomFold X L = diagramProfile ω.E)
    (hparent : atomFold Y M = diagramProfile (ω.compose D)) :
    spanWord Y M = fusedSpanWord (spanWord X L) (span D) (horizontalEdges D) := by
  let w := spanWord X L
  let cuts := virtualCuts w.length (span D) (horizontalEdges D)
  have hmon := virtualContent_strictMono w (fun _ => spanWord_getD_pos X L)
    (by simp [w, spanWord])
  have hcuts : cuts.SortedLT := Finset.sortedLT_sort _
  have hs := (List.Pairwise.map (virtualContent w) (fun _ _ hab => hmon hab) hcuts.pairwise).sortedLT
  have hbound : wordBoundaries (spanWord Y M) = cuts.map (virtualContent w) := by
    apply (sorted_wordBoundaries _ (fun _ => spanWord_getD_pos Y M)).eq_of_mem_iff hs
    intro k
    rw [mem_wordBoundaries, ← (spanWord_profile (h.1.isConnectedSkew_compose hD.1)
      Y M hY hparent).2 k, contentCut_compose h hD X L hX hinner, List.mem_map]
    simp only [cuts, w, mem_virtualCuts]
  rw [← diffs_wordBoundaries (spanWord Y M), hbound, ← List.map_tail, List.zipWith_map]
  unfold fusedSpanWord
  change List.zipWith _ cuts cuts.tail = List.zipWith _ cuts cuts.tail
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zipWith, List.getElem_tail]
    have hlen : i + 1 < cuts.length := by
      simp only [List.length_zipWith, List.length_tail] at hi
      omega
    have hle : cuts[i]'(by omega) ≤ cuts[i + 1] :=
      ((List.pairwise_iff_getElem.mp hcuts.pairwise) i (i + 1) (by omega) hlen (by omega)).le
    change virtualContent w (cuts[i + 1]) - virtualContent w (cuts[i]) =
      FusionWindows.span (fun i => w.getD i 0) w.length (cuts[i]) (cuts[i + 1])
    unfold virtualContent
    rw [FusionWindows.span_add (y := cuts[i]) _ (Nat.zero_le _) hle, Nat.add_sub_cancel_left]

/-- Every legal empty composition by a ribbon has actual atom decompositions satisfying the
span-word identity; no decomposition hypothesis is needed for existence. -/
theorem exists_spanWord_compose {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D) :
    ∃ (X Y : ConnectedProfile) (L M : List ConnectedProfile),
      (∀ Z ∈ X :: L, PositiveBlock Z) ∧ (∀ Z ∈ Y :: M, PositiveBlock Z) ∧
      atomFold X L = diagramProfile ω.E ∧ atomFold Y M = diagramProfile (ω.compose D) ∧
      spanWord Y M = fusedSpanWord (spanWord X L) (span D) (horizontalEdges D) := by
  obtain ⟨X, L, hX, hinner⟩ := exists_atom_word (diagramProfile ω.E)
  obtain ⟨Y, M, hY, hparent⟩ := exists_atom_word (diagramProfile (ω.compose D))
  exact ⟨X, Y, L, M, hX, hY, hinner, hparent,
    spanWord_compose h hD X Y L M hX hY hinner hparent⟩

/-- The fused span word loses one atom per removed cut, including when the inner has one
atom and successive horizontal joins coalesce more than two copies. -/
theorem fusedSpanWord_length (w : List ℕ) (c : ℕ) (F : Finset ℕ)
    (hA : 0 < w.length) (hF : F ⊆ Ioo 0 c) :
    (fusedSpanWord w c F).length = c * w.length - F.card := by
  let N := c * w.length
  let keep := FusionWindows.IsCut w.length c F
  have htop : keep N := FusionWindows.isCut_top hA hF
  have hset : (range (N + 1)).filter keep = insert N ((Ico 0 N).filter keep) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨hz, hk⟩
      by_cases h : z = N
      · exact Or.inl h
      · exact Or.inr ⟨⟨Nat.zero_le _, by omega⟩, hk⟩
    · rintro (rfl | ⟨⟨-, hz⟩, hk⟩)
      · exact ⟨by omega, htop⟩
      · exact ⟨by omega, hk⟩
  have hn : N ∉ (Ico 0 N).filter keep := by simp
  have hlen : (virtualCuts w.length c F).length = FusionWindows.atomsIn w.length c F 0 N + 1 := by
    unfold virtualCuts FusionWindows.atomsIn
    rw [Finset.length_sort]
    change ((range (N + 1)).filter keep).card = _
    rw [hset, Finset.card_insert_of_notMem hn]
  unfold fusedSpanWord
  rw [List.length_zipWith, List.length_tail, hlen, FusionWindows.atomsIn_total hA hF]
  omega

/-- The atom count of an actual empty composite is the outer cell count times the inner atom
count, minus the horizontal edge count (`sec:lcm`). -/
theorem atom_count_compose {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalEmpty)
    (hD : GaugeExample.IsRibbon D)
    (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hY : ∀ Z ∈ Y :: M, PositiveBlock Z)
    (hinner : atomFold X L = diagramProfile ω.E)
    (hparent : atomFold Y M = diagramProfile (ω.compose D)) :
    M.length + 1 = D.card * (L.length + 1) - (horizontalEdges D).card := by
  have hword := congrArg List.length (spanWord_compose h hD X Y L M hX hY hinner hparent)
  rw [fusedSpanWord_length _ _ _ (by simp [spanWord]) (horizontalEdges_subset D),
    ← IsRibbon.card_eq_span hD] at hword
  simpa [spanWord] using hword

end SkewPeriodComparison.FusedAtomBridge
