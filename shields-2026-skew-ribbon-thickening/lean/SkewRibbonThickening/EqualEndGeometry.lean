/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryResponse
import SkewRibbonThickening.BoundaryWords

/-!
# The terminal components of the repeated board

Formalizes the cut geometry in `eq:span-gap` and the nonpalindromic
inner word in `thm:aligned-inverse` of `shields-2026-skew-ribbon-thickening.tex`.
-/

namespace SkewRibbonThickening.BoundaryResponse

open BoundaryBoard SkewCoframeRigidity.RowCap SkewRibbonCoarsenings
open scoped Matrix

variable {r : ℕ} {B : Period (r + 1)}

/-- The first connected component of the repeated board, with its remaining cuts. -/
structure InitialHead (B : Period (r + 1)) where
  s : ℕ
  q : ℕ
  e : Fin (s + 1) ⊕ Fin q ≃ Fin (r + 1)
  mono : StrictMono (e ∘ Sum.inl)
  restMono : StrictMono (e ∘ Sum.inr)
  first : e (.inl 0) = 0
  gap : ∀ i j, B.cut (e (.inl i)) + B.a < B.cut (e (.inr j))
  connected : ∀ i : Fin s, B.cut (e (.inl i.succ)) ≤ B.cut (e (.inl i.castSucc)) + B.a

namespace InitialHead

variable (J : InitialHead B)

/-- Construct the head by cutting at the first gap greater than the width. -/
theorem exists_head (hb : B.Valid) : Nonempty (InitialHead B) := by
  obtain ⟨s, q, e, hm, hr, h₀, hg, hc⟩ := exists_initial_component hb
  exact ⟨⟨s, q, e, hm, hr, h₀, hg, hc⟩⟩

abbrev index (i : Fin (J.s + 1)) : Fin (r + 1) := J.e (.inl i)

abbrev tip : Fin (r + 1) := J.index (Fin.last J.s)

abbrev span : ℕ := B.cut J.tip

/-- The connected component as normalized flags, not just its span. -/
def flags (hb : B.Valid) : Flags J.s := initialComponent hb J.index J.mono J.first J.connected

/-- The initial component is precisely the prefix through its last cut. -/
theorem mem_iff (hb : B.Valid) (i : Fin (r + 1)) : (∃ j, J.index j = i) ↔ i ≤ J.tip := by
  constructor
  · rintro ⟨j, rfl⟩
    exact J.mono.monotone (Fin.le_last j)
  · intro hi
    obtain ⟨j, rfl⟩ := J.e.surjective i
    cases j with
    | inl j => exact ⟨j, rfl⟩
    | inr j =>
      have hg := J.gap (Fin.last J.s) j
      change B.cut (J.index (Fin.last J.s)) + B.a < B.cut (J.e (.inr j)) at hg
      have hcut : B.cut (J.e (.inr j)) ≤ B.cut (J.index (Fin.last J.s)) := hb.mono.monotone hi
      omega

/-- Cuts after a nonterminal head have a genuine separating gap. -/
theorem gap_of_tip_lt {i : Fin (r + 1)} (hi : J.tip < i) :
    J.span + B.a < B.cut i := by
  obtain ⟨j, rfl⟩ := J.e.surjective i
  cases j with
  | inl j => exact (hi.not_ge (J.mono.monotone (Fin.le_last j))).elim
  | inr j => exact J.gap (Fin.last J.s) j

private theorem adjacent_of_succ_le (hb : B.Valid) (i : Fin r) (h : i.succ ≤ J.tip) :
    B.cut i.succ ≤ B.cut i.castSucc + B.a := by
  obtain ⟨u, hu⟩ := (J.mem_iff hb i.castSucc).mpr (Fin.castSucc_lt_succ.le.trans h)
  obtain ⟨v, hv⟩ := (J.mem_iff hb i.succ).mpr h
  have huv : u < v := J.mono.lt_iff_lt.mp (by
    change J.index u < J.index v
    rw [hu, hv]
    exact Fin.castSucc_lt_succ)
  let k : Fin J.s := ⟨u.val, by have := v.isLt; change u.val < v.val at huv; omega⟩
  have hk : k.castSucc = u := Fin.ext rfl
  have hks : k.succ ≤ v := by change u.val + 1 ≤ v.val; exact huv
  have hstep : J.index k.succ = i.succ := by
    apply le_antisymm ((J.mono.monotone hks).trans_eq hv)
    have hlt : i.castSucc < J.index k.succ := by
      rw [← hu, ← hk]
      exact J.mono Fin.castSucc_lt_succ
    exact hlt
  have hc := J.connected k
  change B.cut (J.index k.succ) ≤ B.cut (J.index k.castSucc) + B.a at hc
  rwa [hstep, hk, hu] at hc

/-- The full prefix is connected, and a proper prefix ends at an actual gap. -/
theorem tip_eq_last_iff (hb : B.Valid) : J.tip = Fin.last r ↔ ConnectedCuts B := by
  constructor
  · intro h i
    exact J.adjacent_of_succ_le hb i (h ▸ Fin.le_last _)
  · intro hc
    by_contra h
    have ht : J.tip < Fin.last r := lt_of_le_of_ne (Fin.le_last _) h
    let i : Fin r := ⟨J.tip.val, ht⟩
    have hi : i.castSucc = J.tip := Fin.ext rfl
    have hg := J.gap_of_tip_lt (i := i.succ) (hi ▸ Fin.castSucc_lt_succ)
    have hc' := hc i
    rw [hi] at hc'
    exact (not_lt_of_ge hc') hg

/-- The two end components are separated if the repeated cuts are not connected. -/
theorem facing_gap (R : InitialHead (reflectedPeriod B)) (hb : B.Valid)
    (he : B.cut (Fin.last r) + B.a = B.d) (hc : ¬ ConnectedCuts B) :
    J.span + B.a < B.cut R.tip.rev := by
  let hr := reflectedPeriod_valid hb he
  have hJ : J.tip < Fin.last r := lt_of_le_of_ne (Fin.le_last _)
    (fun h => hc ((J.tip_eq_last_iff hb).mp h))
  let i : Fin r := ⟨J.tip.val, hJ⟩
  have hi : i.castSucc = J.tip := Fin.ext rfl
  have hil : J.tip < i.succ := hi ▸ Fin.castSucc_lt_succ
  have hgap := J.gap_of_tip_lt hil
  have hle : R.tip ≤ i.rev.castSucc := by
    by_contra! h
    have hh := R.adjacent_of_succ_le hr i.rev (show i.rev.succ ≤ R.tip from h)
    change B.d - B.cut i.rev.succ.rev ≤ B.d - B.cut i.rev.castSucc.rev + B.a at hh
    simp only [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev, hi] at hh
    have hx := hb.cut_bounds i.succ
    have hy := hb.cut_bounds J.tip
    change B.cut J.tip + B.a < B.cut i.succ at hgap
    omega
  have h' := hb.mono.monotone (Fin.rev_le_rev.mpr hle)
  simp only [Fin.rev_castSucc, Fin.rev_rev] at h'
  exact hgap.trans_le h'

/-- The literal left cap is the base response of the full repeated board. -/
theorem left_cap (hb : B.Valid) :
    stream B completeFrac true false 0 = completeFrac B.a - (J.flags hb).ratio B.a :=
  P_zero_eq_initial_cap hb J.e J.mono J.restMono J.first J.gap J.connected

/-- The first head of the opposite read supplies the literal right cap. -/
theorem right_cap (R : InitialHead (reflectedPeriod B)) (hb : B.Valid)
    (he : B.cut (Fin.last r) + B.a = B.d) :
    stream B completeFrac false true 0 =
      completeFrac B.a - (R.flags (reflectedPeriod_valid hb he)).ratio B.a := by
  rw [Q_zero_eq_reflected_P hb he (fun _ h => completeFrac_of_neg h) completeFrac_zero]
  exact R.left_cap (reflectedPeriod_valid hb he)

/-- The first connected component provides the supported left inverse row. -/
theorem left_slope (hb : B.Valid) :
    (∀ i, J.tip < i → (C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹) i = 0) ∧
      (C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹) J.tip ≠ 0 :=
  initial_component_slope hb J.e J.mono J.restMono J.first J.gap J.connected

/-- Reading the opposite component gives the corresponding supported right column. -/
theorem right_slope (R : InitialHead (reflectedPeriod B)) (hb : B.Valid)
    (he : B.cut (Fin.last r) + B.a = B.d) :
    (∀ i, i < R.tip.rev → ((G B completeFrac 0)⁻¹ *ᵥ A B completeFrac (-1)) i = 0) ∧
      ((G B completeFrac 0)⁻¹ *ᵥ A B completeFrac (-1)) R.tip.rev ≠ 0 := by
  have hr := reflectedPeriod_valid hb he
  have hR := R.left_slope hr
  have hn : ∀ j < 0, completeFrac j = 0 := fun _ hj => completeFrac_of_neg hj
  have eq (i : Fin (r + 1)) :
      (C (reflectedPeriod B) completeFrac 0 ᵥ* (G (reflectedPeriod B) completeFrac 0)⁻¹) i.rev =
        ((G B completeFrac 0)⁻¹ *ᵥ A B completeFrac (-1)) i := by
    rw [C_zero hr hn completeFrac_zero, Matrix.single_one_vecMul,
      A_neg_one hb hn completeFrac_zero, ite_eq_left he, G_reflected hb completeFrac 0,
      Matrix.inv_submatrix_equiv, ← Matrix.transpose_nonsing_inv]
    simp only [Matrix.row_apply, Matrix.mulVec, dotProduct_single_one, Matrix.submatrix_apply,
      Fin.revPerm_apply, Matrix.transpose_apply, Fin.rev_zero, Fin.rev_rev]
  constructor
  · intro i hi
    rw [← eq]
    have hrev := Fin.rev_lt_rev.mpr hi
    exact hR.1 _ (by simpa only [Fin.rev_rev] using hrev)
  · rw [← eq, Fin.rev_rev]
    exact hR.2

end InitialHead

/-- A nonpalindromic inner word has a literal cut whose reflection is absent,
or vice versa. -/
theorem exists_cut_defect_of_asymmetric {ρ : RibbonWord} (hb : B.Valid)
    (hρ : PeriodRepresents B ρ) (hne : reverseWord ρ ≠ ρ) :
    ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0 := by
  classical
  by_contra! h
  have hsym (x : ℤ) : x ∈ interiorCutSet B ↔ (B.d : ℤ) - 2 * B.a - x ∈ interiorCutSet B := by
    have hx := h x
    unfold cutDefect at hx
    split at hx <;> split at hx <;> simp_all
  have hmirror (i : Fin (r + 1)) : ∃ j : Fin (r + 1), B.cut j = B.d - B.cut i := by
    have hi : (B.cut i : ℤ) - B.a ∈ interiorCutSet B :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ((hsym _).mp hi)
    have hbound := hb.cut_bounds i
    refine ⟨j, ?_⟩
    change (B.cut j : ℤ) - B.a = (B.d : ℤ) - 2 * B.a - ((B.cut i : ℤ) - B.a) at hj
    omega
  apply hne
  apply Subtype.ext
  change ρ.val.reverse = ρ.val
  apply partsCuts_injective (reverseWord ρ).property.1 ρ.property.1 (List.sum_reverse _)
  change partsCuts ρ.val.reverse = partsCuts ρ.val
  rw [partsCuts_reverse ρ.property.1, ← hρ.1]
  ext x
  simp only [revCuts, Finset.mem_image, hρ.2]
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact hmirror i
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hmirror i
    have hi := hb.cut_bounds i
    exact ⟨B.cut j, ⟨j, rfl⟩, by omega⟩

/-- Equality of the full connected flags with the opposite read would make
every native cut defect vanish. -/
theorem connected_flags_distinct (hb : B.Valid) (hc : ConnectedCuts B)
    (he : B.cut (Fin.last r) + B.a = B.d)
    (hd : ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0) :
    ¬ (connectedFlags hb hc).SameFlags
      (connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc)) := by
  classical
  rintro ⟨e, hx, _⟩
  have hm (i : Fin (r + 1)) : (B.cut i : ℤ) + B.cut i.rev = B.d := by
    have hi := hx i
    have hv : Fin.cast (congrArg Nat.succ e) i = i := Fin.ext rfl
    rw [hv] at hi
    change (B.cut i : ℤ) = ((B.d - B.cut i.rev : ℕ) : ℤ) at hi
    have h := hb.cut_bounds i.rev
    omega
  let N := (B.d : ℤ) - 2 * B.a
  have hs (u : ℤ) (h : u ∈ interiorCutSet B) : N - u ∈ interiorCutSet B := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, by dsimp [N]; have := hm i; omega⟩
  obtain ⟨u, hu⟩ := hd
  have hsym : u ∈ interiorCutSet B ↔ N - u ∈ interiorCutSet B :=
    ⟨hs u, fun h => by have hh := hs _ h; rwa [show N - (N - u) = u by omega] at hh⟩
  apply hu
  change (if u ∈ interiorCutSet B then (1 : ℤ) else 0) -
    (if N - u ∈ interiorCutSet B then 1 else 0) = 0
  by_cases h : u ∈ interiorCutSet B
  · simp [h, hsym.mp h]
  · have h' : N - u ∉ interiorCutSet B := fun he' => h (hsym.mpr he')
    simp [h, h']

end SkewRibbonThickening.BoundaryResponse
