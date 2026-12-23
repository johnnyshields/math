/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/CutTransfer.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Ribbon.ExtremeValue
import SkewRestorationClock.Ribbon.PairedEdge

/-!
# Cut transfer

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "Choose a longest crossing of span below `d` in either
mate read.  At its extreme the other read contributes zero or has the same interval ... The leading
terms of reciprocal monics in the same largest letter cannot cancel.  Taking `d > m` gives cut
transfer."

A matrix `Q` is an *extreme reading* when every nonzero upper entry `Q[a, b]` lies inside a nonzero
extreme entry `Q[a₀, b₀]`, `a₀ ≤ a < b ≤ b₀`, whose inverse has `∂_{h_ℓ}`-derivative one for the
letter `ℓ = b₀ - a₀` (`extreme_value`).

* `cut_of_sum`: if two extreme readings have a paired sum vanishing across a boundary, each of them
  vanishes across it: take a crossing entry of greatest reach; both readings then have the same
  extreme interval, and `∂_{h_ℓ}` of `1/x + 1/y = 0` would give `2 = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators

variable {m : ℕ}

/-- Every nonzero upper entry lies inside a nonzero extreme entry whose inverse has
`∂_{h_ℓ}`-derivative one, `ℓ = b₀ - a₀`. -/
def ExtReading (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  ∀ a b : Fin (m + 1), a < b → Q a b ≠ 0 →
    ∃ a₀ b₀ : Fin (m + 1), a₀ ≤ a ∧ b ≤ b₀ ∧ Q a₀ b₀ ≠ 0 ∧
      ∃ ℓ : ℕ+, (ℓ : ℤ) = ((b₀ : Fin (m + 1)) : ℕ) - ((a₀ : Fin (m + 1)) : ℕ) ∧
        extendDer (letterDer ℓ) (Q a₀ b₀)⁻¹ = 1

theorem two_ne_zero_lambdaField : (2 : LambdaField) ≠ 0 := by
  intro h
  have h2 : algebraMap Lambda LambdaField 2 = 0 := by rw [map_ofNat]; exact h
  have := (map_eq_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mp h2
  have h3 : (2 : Lambda) ≠ 0 := two_ne_zero
  exact h3 this

/-- **Cut transfer from the common sum.**  Two extreme readings whose paired sum vanishes at all
upper entries across the boundary `i` both vanish there. -/
theorem cut_of_sum {Q₁ Q₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h₁ : ExtReading Q₁) (h₂ : ExtReading Q₂) (i : ℕ)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → Q₁ a b + Q₂ a b = 0) :
    CutAt Q₁ i ∧ CutAt Q₂ i := by
  classical
  let Qs : Bool → Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField := fun s => if s then Q₁ else Q₂
  have hext : ∀ s, ExtReading (Qs s) := by
    intro s; cases s
    · exact h₂
    · exact h₁
  have hsum' : ∀ (s : Bool) (a b : Fin (m + 1)), (a : ℕ) < i → i ≤ (b : ℕ) →
      Qs s a b + Qs (!s) a b = 0 := by
    intro s a b ha hb
    cases s
    · simpa [Qs, add_comm] using hsum a b ha hb
    · simpa [Qs] using hsum a b ha hb
  by_contra hno
  let T : Finset (Bool × Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun x =>
    ((x.2.1 : Fin (m + 1)) : ℕ) < i ∧ i ≤ ((x.2.2 : Fin (m + 1)) : ℕ) ∧ Qs x.1 x.2.1 x.2.2 ≠ 0
  have hT : T.Nonempty := by
    by_contra hT
    apply hno
    rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hz : ∀ (s : Bool) (a b : Fin (m + 1)), (a : ℕ) < i → i ≤ (b : ℕ) → Qs s a b = 0 := by
      intro s a b ha hb
      by_contra hne
      have : (s, a, b) ∈ T := by simp [T, ha, hb, hne]
      rw [hT] at this; exact absurd this (Finset.notMem_empty _)
    exact ⟨fun a b ha hb => hz true a b ha hb, fun a b ha hb => hz false a b ha hb⟩
  obtain ⟨⟨s, a, b⟩, hmem, hmax⟩ := Finset.exists_max_image T
    (fun x => ((x.2.2 : Fin (m + 1)) : ℕ) - ((x.2.1 : Fin (m + 1)) : ℕ)) hT
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨ha, hb, hne⟩ := hmem
  have hab : a < b := Fin.lt_def.mpr (by omega)
  -- an extreme containing a crossing entry of greatest reach is that entry
  have key : ∀ t : Bool, Qs t a b ≠ 0 →
      ∃ ℓ : ℕ+, (ℓ : ℤ) = ((b : Fin (m + 1)) : ℕ) - ((a : Fin (m + 1)) : ℕ) ∧
        extendDer (letterDer ℓ) (Qs t a b)⁻¹ = 1 := by
    intro t ht
    obtain ⟨a₀, b₀, ha₀, hb₀, hne₀, ℓ, hℓ, hD⟩ := hext t a b hab ht
    have hmem₀ : (t, a₀, b₀) ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, hne₀⟩
    have := hmax _ hmem₀
    simp only at this
    have ea : a₀ = a := Fin.ext (by omega)
    have eb : b₀ = b := Fin.ext (by omega)
    subst ea eb
    exact ⟨ℓ, hℓ, hD⟩
  obtain ⟨ℓ, hℓ, hD⟩ := key s hne
  have hne' : Qs (!s) a b ≠ 0 := by
    intro h0
    have := hsum' s a b ha hb
    rw [h0, add_zero] at this
    exact hne this
  obtain ⟨ℓ', hℓ', hD'⟩ := key (!s) hne'
  have hℓℓ : ℓ = ℓ' := PNat.coe_injective (Nat.cast_injective (R := ℤ) (by rw [hℓ, hℓ']))
  subst hℓℓ
  have hy : Qs (!s) a b = -Qs s a b := by
    have := hsum' s a b ha hb
    linear_combination this
  rw [hy, inv_neg, map_neg, hD] at hD'
  have : (2 : LambdaField) = 0 := by linear_combination -hD'
  exact two_ne_zero_lambdaField this

/-- **The projection of a sorted board is an extreme reading.**  Let `L` be a padded inverse of
`M_H`, `H = jtSeries`, omitting column zero, with the increasing pairing `e` of columns and rows.
Then `P = M_{1/U} L M_V` is an extreme reading. -/
theorem extReading_of_sorted {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) :
    ExtReading (projOp m L jtSeries) := by
  classical
  intro a b hab hne
  obtain ⟨c, c', hbc, hca, hbc'⟩ := proj_upper_comp hL e (compIdx e) sorted_cut a b hab hne
  obtain ⟨n, φ, hint⟩ := component_enum he c
  have hrow : ∀ x y : C, ((x : Fin (m + 1)) : ℕ) ≤ (y : Fin (m + 1)) →
      ((e x : Fin (m + 1)) : ℕ) ≤ ((e y : Fin (m + 1)) : ℕ) := by
    intro x y hxy
    rcases Nat.lt_or_ge ((x : Fin (m + 1)) : ℕ) ((y : Fin (m + 1)) : ℕ) with h | h
    · exact (he x y h).le
    · have : x = y := Subtype.ext (Fin.ext (by omega))
      rw [this]
  have hpos_le : ∀ i j : Fin (n + 1), i ≤ j →
      (((φ i).1 : C) : Fin (m + 1)).val ≤ (((φ j).1 : C) : Fin (m + 1)).val := fun i j hij => by
    have := φ.monotone hij
    exact this
  obtain ⟨s, hs⟩ := φ.surjective ⟨c, rfl⟩
  obtain ⟨s', hs'⟩ := φ.surjective ⟨c', hbc.symm⟩
  have hmin : ((((φ 0).1 : C) : Fin (m + 1)) : ℕ) ≤ ((c : Fin (m + 1)) : ℕ) := by
    have := hpos_le 0 s (Fin.zero_le s)
    rw [hs] at this; exact this
  have hmax : ((e c' : Fin (m + 1)) : ℕ) ≤ ((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) := by
    have := hrow _ _ (hpos_le s' (Fin.last n) (Fin.le_last s'))
    rw [hs'] at this; exact this
  set a₀ : Fin (m + 1) := (φ 0).1.1 with ha₀
  set b₀ : Fin (m + 1) := (e (φ (Fin.last n)).1).1 with hb₀
  have hlt : (a₀ : ℕ) < (b₀ : ℕ) := by
    have := Fin.lt_def.mp hab
    have := hbc'
    omega
  refine ⟨a₀, b₀, Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega), ?_⟩
  have hℓpos : 0 < (b₀ : ℕ) - (a₀ : ℕ) := by omega
  set ℓ : ℕ+ := ⟨(b₀ : ℕ) - (a₀ : ℕ), hℓpos⟩ with hℓdef
  have hℓ : (ℓ : ℤ) = (((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) : ℤ) -
      ((((φ 0).1 : C) : Fin (m + 1)).val : ℤ) := by
    simp only [hℓdef, PNat.mk_coe]
    omega
  have hlt' : ∀ i j : Fin (n + 1), i < j →
      (((φ i).1 : C) : Fin (m + 1)).val < (((φ j).1 : C) : Fin (m + 1)).val := fun i j hij => by
    have := φ.strictMono hij
    exact this
  have hr : StrictMono fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ) := fun i j hij => by
    have := he _ _ (hlt' i j hij)
    simp only [Nat.cast_lt]
    exact this
  have hc : StrictMono fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ) := fun i j hij => by
    simp only [Nat.cast_lt]
    exact hlt' i j hij
  have hint' : ∀ t : Fin n, ((((φ t.succ).1 : C) : Fin (m + 1)).val : ℤ) ≤
      (((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ) : ℤ) := fun t => by exact_mod_cast hint t
  have hD : extendDer (letterDer ℓ) (L (φ 0).1 (e (φ (Fin.last n)).1))⁻¹ = 1 :=
    extreme_value hL e (compIdx e) sorted_cut _ n φ.toEquiv hr hc hint' ℓ hℓ
  have hP : projOp m L jtSeries a₀ b₀ = L (φ 0).1 (e (φ (Fin.last n)).1) := by
    refine proj_extreme_eq hL e (compIdx e) sorted_cut h0 constantCoeff_jtSeries (φ 0).1
      (φ (Fin.last n)).1 (((φ 0).2).trans ((φ (Fin.last n)).2).symm) ?_ ?_ ?_
    · intro x hx
      obtain ⟨t, ht⟩ := φ.surjective ⟨x, hx.trans (φ 0).2⟩
      have := hpos_le 0 t (Fin.zero_le t)
      rw [ht] at this; exact this
    · intro x hx
      obtain ⟨t, ht⟩ := φ.surjective ⟨x, hx.trans (φ 0).2⟩
      have := hrow _ _ (hpos_le t (Fin.last n) (Fin.le_last t))
      rw [ht] at this; exact this
    · have := hrow (φ 0).1 (φ (Fin.last n)).1 (hpos_le 0 _ (Fin.zero_le _))
      show ((a₀ : Fin (m + 1)) : ℕ) ≤ ((b₀ : Fin (m + 1)) : ℕ)
      omega
  rw [hP]
  refine ⟨?_, ℓ, ?_, ?_⟩
  · intro hz
    rw [hz, _root_.inv_zero, map_zero] at hD
    exact zero_ne_one hD
  · simp only [hℓdef, PNat.mk_coe]
    omega
  · simpa using hD

/-- **`CutTransfer` for sorted weak boards** (`lem:paired`: "A cut present in both source readings
transfers to both mate readings").  The source `F` and the mate `H` are proper boards of `M_H`,
`H = jtSeries`, with the same terminal Schur complement.  The plus board and the turned board of the
mate each carry an increasing pairing of columns with rows. -/
theorem cutTransfer_of_sorted {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    (i : ℕ) :
    CutTransfer jtSeries LF LH i := by
  intro cF₁ cF₂
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  refine cut_of_sum (extReading_of_sorted hH h0H eH heH)
    (extReading_of_sorted hH' h0H' eH' heH') i fun a b ha hb => ?_
  have := congrFun (congrFun hsum a) b
  simp only [Matrix.add_apply] at this
  rw [← this, cF₁ a b ha hb, cF₂ a b ha hb, zero_add]

end SkewRestorationClock.Ribbon
