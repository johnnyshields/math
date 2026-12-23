/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Ribbon.CutTransfer
import SkewRestorationClock.Ribbon.CompInv
import SkewRestorationClock.Ribbon.SortedSquare
import SkewRestorationClock.Ribbon.EdgeCommon

/-!
# Crossings of bounded reach in a paired sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "More generally, fix a boundary and `d > 0`.  Suppose the
paired sum of `P` or of `𝒦` vanishes at all upper entries across the boundary of reach less than
`d`, and components of span at least `d` in either mate reading contribute zero at those entries.
Then no component of span less than `d` crosses the boundary on the mate."

A matrix `Q` has *small crossings at the boundary `i` below `d`* (`SmallCarried`) when every nonzero
upper entry across `i` of reach below `d` lies inside an extreme entry (`IsExtremeEntry`: nonzero,
with the inverse of derivative one in the letter of its reach) of span below `d`.

* `crossing_zero_of_sum`: if two such matrices have a paired sum vanishing at the crossing entries
  of reach below `d`, both vanish there.  A crossing of greatest reach below `d` has the same
  extreme interval in both readings, and `∂_{h_ℓ}` of `1/x + 1/y = 0` gives `2 = 0`.
* `smallCarried_of_extReading`: for `d > m` this is the hypothesis of `cut_of_sum`.
* `smallCarried_of_sorted`: for the projection of a sorted board the hypothesis holds when
  components of span at least `d` (`CompLarge`) contribute zero at the crossing entries of reach
  below `d`.
* `smallCarried_of_sorted_gen`, `smallCarried_of_sorted_kOp`: the same for `A L B` with lower
  triangular unit-diagonal multipliers, in particular for the exterior multiplier `𝒦`;
* `crossing_below_of_sorted`, `crossing_below_of_sorted_K`: the sentence for the plus and turned
  readings of a mate whose paired sum of `P` (respectively `𝒦`) vanishes at the crossing entries
  of reach below `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {m : ℕ}

/-- A nonzero entry whose inverse has `∂_{h_ℓ}`-derivative one for the letter `ℓ` of its reach:
the extreme entry of a component. -/
def IsExtremeEntry (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a b : Fin (m + 1)) :
    Prop :=
  Q a b ≠ 0 ∧ ∃ ℓ : ℕ+, (ℓ : ℤ) = ((b : Fin (m + 1)) : ℕ) - ((a : Fin (m + 1)) : ℕ) ∧
    extendDer (letterDer ℓ) (Q a b)⁻¹ = 1

/-- Every nonzero upper entry across the boundary `i` of reach below `d` lies inside an extreme
entry of span below `d`. -/
def SmallCarried (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (i d : ℕ) : Prop :=
  ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d → Q a b ≠ 0 →
    ∃ a₀ b₀ : Fin (m + 1), a₀ ≤ a ∧ b ≤ b₀ ∧ (b₀ : ℕ) < (a₀ : ℕ) + d ∧ IsExtremeEntry Q a₀ b₀

/-- **Crossings of reach below `d` vanish when the paired sum does** (`lem:paired`).  Two matrices
whose nonzero crossing entries of reach below `d` lie in extreme entries of span below `d`, and
whose sum vanishes at the crossing entries of reach below `d`, both vanish there. -/
theorem crossing_zero_of_sum {Q₁ Q₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {i d : ℕ}
    (h₁ : SmallCarried Q₁ i d) (h₂ : SmallCarried Q₂ i d)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      Q₁ a b + Q₂ a b = 0) :
    ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      Q₁ a b = 0 ∧ Q₂ a b = 0 := by
  classical
  let Qs : Bool → Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField := fun s => if s then Q₁ else Q₂
  have hext : ∀ s, SmallCarried (Qs s) i d := by
    intro s; cases s
    · exact h₂
    · exact h₁
  have hsum' : ∀ (s : Bool) (a b : Fin (m + 1)), (a : ℕ) < i → i ≤ (b : ℕ) →
      (b : ℕ) < (a : ℕ) + d → Qs s a b + Qs (!s) a b = 0 := by
    intro s a b ha hb hd
    cases s
    · simpa [Qs, add_comm] using hsum a b ha hb hd
    · simpa [Qs] using hsum a b ha hb hd
  have hz : ∀ (s : Bool) (a b : Fin (m + 1)), (a : ℕ) < i → i ≤ (b : ℕ) →
      (b : ℕ) < (a : ℕ) + d → Qs s a b = 0 := by
    by_contra hno
    push Not at hno
    let T : Finset (Bool × Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun x =>
      ((x.2.1 : Fin (m + 1)) : ℕ) < i ∧ i ≤ ((x.2.2 : Fin (m + 1)) : ℕ) ∧
        ((x.2.2 : Fin (m + 1)) : ℕ) < ((x.2.1 : Fin (m + 1)) : ℕ) + d ∧ Qs x.1 x.2.1 x.2.2 ≠ 0
    have hT : T.Nonempty := by
      obtain ⟨s, a, b, ha, hb, hd, hne⟩ := hno
      exact ⟨(s, a, b), by simp [T, ha, hb, hd, hne]⟩
    obtain ⟨⟨s, a, b⟩, hmem, hmax⟩ := Finset.exists_max_image T
      (fun x => ((x.2.2 : Fin (m + 1)) : ℕ) - ((x.2.1 : Fin (m + 1)) : ℕ)) hT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨ha, hb, hd, hne⟩ := hmem
    have hab : a < b := Fin.lt_def.mpr (by omega)
    -- an extreme entry containing a crossing entry of greatest reach is that entry
    have key : ∀ t : Bool, Qs t a b ≠ 0 →
        ∃ ℓ : ℕ+, (ℓ : ℤ) = ((b : Fin (m + 1)) : ℕ) - ((a : Fin (m + 1)) : ℕ) ∧
          extendDer (letterDer ℓ) (Qs t a b)⁻¹ = 1 := by
      intro t ht
      obtain ⟨a₀, b₀, ha₀, hb₀, hd₀, hne₀, hext₀⟩ := hext t a b ha hb hd ht
      have hmem₀ : (t, a₀, b₀) ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, hd₀, hne₀⟩
      have := hmax _ hmem₀
      simp only at this
      have ea : a₀ = a := Fin.ext (by omega)
      have eb : b₀ = b := Fin.ext (by omega)
      subst ea eb
      exact hext₀
    obtain ⟨ℓ, hℓ, hD⟩ := key s hne
    have hne' : Qs (!s) a b ≠ 0 := by
      intro h0
      have := hsum' s a b ha hb hd
      rw [h0, add_zero] at this
      exact hne this
    obtain ⟨ℓ', hℓ', hD'⟩ := key (!s) hne'
    have hℓℓ : ℓ = ℓ' := PNat.coe_injective (Nat.cast_injective (R := ℤ) (by rw [hℓ, hℓ']))
    subst hℓℓ
    have hy : Qs (!s) a b = -Qs s a b := by
      have := hsum' s a b ha hb hd
      linear_combination this
    rw [hy, inv_neg, map_neg, hD] at hD'
    have : (2 : LambdaField) = 0 := by linear_combination -hD'
    exact two_ne_zero_lambdaField this
  intro a b ha hb hd
  exact ⟨hz true a b ha hb hd, hz false a b ha hb hd⟩

/-- **The case `d > m` is cut transfer.**  An extreme reading satisfies the hypothesis of
`crossing_zero_of_sum` at every boundary once `d` exceeds the span `m`. -/
theorem smallCarried_of_extReading {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h : ExtReading Q) (i : ℕ) {d : ℕ} (hd : m < d) : SmallCarried Q i d := by
  intro a b _ _ _ hne
  have hab : a < b := Fin.lt_def.mpr (by omega)
  obtain ⟨a₀, b₀, ha₀, hb₀, hne₀, hext⟩ := h a b hab hne
  exact ⟨a₀, b₀, ha₀, hb₀, by have := b₀.2; have := a₀.2; omega, hne₀, hext⟩

section Sorted

variable {C I : Finset (Fin (m + 1))} (e : C ≃ I)

/-- A component of the sorted pairing `e` has *span at least `d`* when some column `x` and some
row `e y` of it satisfy `x + d ≤ e y`. -/
def CompLarge (d : ℕ) (c : C) : Prop :=
  ∃ x y : C, compIdx e x = compIdx e c ∧ compIdx e y = compIdx e c ∧
    ((x : Fin (m + 1)) : ℕ) + d ≤ ((e y : Fin (m + 1)) : ℕ)

variable {e}

/-- A nonzero upper entry of `A L B` (`A`, `B` lower triangular) lies inside one component. -/
theorem upper_comp_gen {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hA : ∀ a x : Fin (m + 1), a < x → A a x = 0) (hB : ∀ y b : Fin (m + 1), y < b → B y b = 0)
    (a b' : Fin (m + 1)) (hab : a < b') (h : (A * L * B) a b' ≠ 0) :
    ∃ c c' : C, compIdx e c = compIdx e c' ∧ ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) ∧
      (b' : ℕ) ≤ ((e c' : Fin (m + 1)) : ℕ) := by
  obtain ⟨x, y, hxa, hby, hne⟩ := proj_entry_exists A L B hA hB a b' h
  have hxC : x ∈ C := by
    by_contra hx; exact hne (hL.row_eq_zero x hx y)
  have hyI : y ∈ I := by
    by_contra hy; exact hne (hL.col_eq_zero x y hy)
  refine ⟨⟨x, hxC⟩, e.symm ⟨y, hyI⟩, ?_, hxa, by simpa using hby⟩
  have hxy : ((⟨x, hxC⟩ : C) : Fin (m + 1)) < y := lt_of_le_of_lt hxa (lt_of_lt_of_le hab hby)
  refine L_upper_same_comp hL e (compIdx e) sorted_cut ⟨x, hxC⟩ (e.symm ⟨y, hyI⟩) ?_ ?_
  · simpa using hxy
  · simpa using hne

/-- **The extreme entry of a component of `A L B` is the entry of `L`**, for lower triangular
`A`, `B` with unit diagonal. -/
theorem extreme_eq_gen {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hA : ∀ a x : Fin (m + 1), a < x → A a x = 0) (hB : ∀ y b : Fin (m + 1), y < b → B y b = 0)
    (hAd : ∀ a, A a a = 1) (hBd : ∀ a, B a a = 1) (c₀ c₁ : C)
    (hk : compIdx e c₀ = compIdx e c₁)
    (hmin : ∀ c : C, compIdx e c = compIdx e c₀ → ((c₀ : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)))
    (hmax : ∀ c : C, compIdx e c = compIdx e c₀ →
      ((e c : Fin (m + 1)) : ℕ) ≤ ((e c₁ : Fin (m + 1)) : ℕ))
    (hab : ((c₀ : Fin (m + 1)) : ℕ) ≤ ((e c₁ : Fin (m + 1)) : ℕ)) :
    (A * L * B) c₀ (e c₁) = L c₀ (e c₁) := by
  rw [proj_entry_extreme A L B hA hB c₀ (e c₁) ?_, hAd, hBd, one_mul, mul_one]
  intro x y hx hy hne
  have hxC : x ∈ C := by
    by_contra hx'; exact hne (hL.row_eq_zero x hx' y)
  have hyI : y ∈ I := by
    by_contra hy'; exact hne (hL.col_eq_zero x y hy')
  set cx : C := ⟨x, hxC⟩
  set cy : C := e.symm ⟨y, hyI⟩ with hcy
  have hyv : ((e cy : Fin (m + 1)) : ℕ) = (y : ℕ) := by simp [hcy]
  have hxv : ((cx : Fin (m + 1)) : ℕ) = (x : ℕ) := rfl
  have hcut := fun (c c' : C) (h : compIdx e c < compIdx e c') => sorted_cut (e := e) c c' h
  by_cases hlt : (x : ℕ) < (y : ℕ)
  · have hsame : compIdx e cx = compIdx e cy := by
      refine L_upper_same_comp hL e (compIdx e) hcut cx cy (by omega) ?_
      simpa [hcy] using hne
    have hkx : compIdx e cx = compIdx e c₀ := by
      by_contra hne2
      rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · have := hcut cy c₀ (by omega)
        omega
      · have := hcut c₁ cx (by omega)
        omega
    have h1 := hmin cx hkx
    have h2 := hmax cy (by rw [← hsame]; exact hkx)
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- **Small crossings of `A L B`.**  Let `L` be a padded inverse of `M_H`, `H = jtSeries`, with the
increasing pairing `e`, and `A`, `B` lower triangular with unit diagonal.  If every component of
span at least `d` contributes zero at the crossing entries of reach below `d` of `Q = A L B`, then
every nonzero crossing entry of reach below `d` lies inside the extreme entry of a component of
span below `d`. -/
theorem smallCarried_of_sorted_gen {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hA : ∀ a x : Fin (m + 1), a < x → A a x = 0) (hB : ∀ y b : Fin (m + 1), y < b → B y b = 0)
    (hAd : ∀ a, A a a = 1) (hBd : ∀ a, B a a = 1) (i d : ℕ)
    (hlarge : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : C, compIdx e c = compIdx e c' → ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) →
        (b : ℕ) ≤ ((e c' : Fin (m + 1)) : ℕ) → CompLarge e d c → (A * L * B) a b = 0) :
    SmallCarried (A * L * B) i d := by
  classical
  intro a b hai hib hbd hne
  have hab : a < b := Fin.lt_def.mpr (by omega)
  obtain ⟨c, c', hbc, hca, hbc'⟩ := upper_comp_gen hL A B hA hB a b hab hne
  have hsmall : ¬ CompLarge e d c := fun hl => hne (hlarge a b hai hib hbd c c' hbc hca hbc' hl)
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
  have hspan : (b₀ : ℕ) < (a₀ : ℕ) + d := by
    by_contra hcon
    have h1 : (a₀ : ℕ) = (((φ 0).1 : C) : Fin (m + 1)).val := rfl
    have h2 : (b₀ : ℕ) = ((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) := rfl
    exact hsmall ⟨(φ 0).1, (φ (Fin.last n)).1, (φ 0).2, (φ (Fin.last n)).2, by omega⟩
  refine ⟨a₀, b₀, Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega), hspan, ?_⟩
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
  have hP : (A * L * B) a₀ b₀ = L (φ 0).1 (e (φ (Fin.last n)).1) := by
    refine extreme_eq_gen hL A B hA hB hAd hBd (φ 0).1 (φ (Fin.last n)).1
      (((φ 0).2).trans ((φ (Fin.last n)).2).symm) ?_ ?_ ?_
    · intro x hx
      obtain ⟨t, ht⟩ := φ.surjective ⟨x, hx.trans (φ 0).2⟩
      have := hpos_le 0 t (Fin.zero_le t)
      rw [ht] at this; exact this
    · intro x hx
      obtain ⟨t, ht⟩ := φ.surjective ⟨x, hx.trans (φ 0).2⟩
      have := hrow _ _ (hpos_le t (Fin.last n) (Fin.le_last t))
      rw [ht] at this; exact this
    · have := hrow (φ 0).1 (φ (Fin.last n)).1 (hpos_le 0 _ (Fin.zero_le _))
      change ((a₀ : Fin (m + 1)) : ℕ) ≤ ((b₀ : Fin (m + 1)) : ℕ)
      omega
  unfold IsExtremeEntry
  rw [hP]
  refine ⟨?_, ℓ, ?_, ?_⟩
  · intro hz
    rw [hz, _root_.inv_zero, map_zero] at hD
    exact zero_ne_one hD
  · simp only [hℓdef, PNat.mk_coe]
    omega
  · simpa using hD

/-- **Small crossings of the projection of a sorted board.** -/
theorem smallCarried_of_sorted {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (i d : ℕ)
    (hlarge : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : C, compIdx e c = compIdx e c' → ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) →
        (b : ℕ) ≤ ((e c' : Fin (m + 1)) : ℕ) → CompLarge e d c →
          projOp m L jtSeries a b = 0) :
    SmallCarried (projOp m L jtSeries) i d := by
  have hU : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU L _ (hL.row_eq_zero 0 h0)
  rw [projOp_eq] at hlarge ⊢
  refine smallCarried_of_sorted_gen hL he _ _ (fun a x => mulMat_lower _ a x)
    (fun y b => mulMat_lower _ y b) (fun a => ?_) (fun a => ?_) i d hlarge
  · rw [mulMat_diag]; simp [hU]
  · rw [mulMat_diag]; simp [valueV, hU, constantCoeff_jtSeries]

/-- **Small crossings of the exterior multiplier `𝒦 = M_{1/U} L M_{1/U'}`** for any `U'` with unit
constant term. -/
theorem smallCarried_of_sorted_kOp {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    {U' : LambdaField⟦X⟧} (hU' : constantCoeff U' = 1) (i d : ℕ)
    (hlarge : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : C, compIdx e c = compIdx e c' → ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) →
        (b : ℕ) ≤ ((e c' : Fin (m + 1)) : ℕ) → CompLarge e d c →
          kOp L (unitU m L jtSeries) U' a b = 0) :
    SmallCarried (kOp L (unitU m L jtSeries) U') i d := by
  have hU : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU L _ (hL.row_eq_zero 0 h0)
  have hU1 : constantCoeff (unitU m L jtSeries)⁻¹ = 1 := by simp [hU]
  have hU'1 : constantCoeff U'⁻¹ = 1 := by simp [hU']
  unfold kOp at hlarge ⊢
  exact smallCarried_of_sorted_gen hL he _ _ (fun a x => mulMat_lower _ a x)
    (fun y b => mulMat_lower _ y b) (fun a => by rw [mulMat_diag, hU1])
    (fun a => by rw [mulMat_diag, hU'1]) i d hlarge

end Sorted

/-- **`lem:paired`, general reach.**  Let `LH` be a padded inverse of `M_H`, `H = jtSeries`,
omitting column zero and row `m`, whose plus board has an increasing pairing `eH` of columns with
rows and whose turned board has an increasing pairing `eH'`.  Fix a boundary `i` and `d`.  Suppose
the paired sum of the two readings vanishes at the upper entries across `i` of reach below `d`, and
components of span at least `d` in either reading contribute zero at those entries.  Then both
readings vanish at the upper entries across `i` of reach below `d`: no component of span below `d`
crosses the boundary. -/
theorem crossing_below_of_sorted {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last m ∉ IH) (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    (i d : ℕ)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      projOp m LH jtSeries a b + projOp m (antiT LH) jtSeries a b = 0)
    (hlarge₁ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : CH, compIdx eH c = compIdx eH c' → ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) →
        (b : ℕ) ≤ ((eH c' : Fin (m + 1)) : ℕ) → CompLarge eH d c →
          projOp m LH jtSeries a b = 0)
    (hlarge₂ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : IH.map Fin.revPerm.toEmbedding, compIdx eH' c = compIdx eH' c' →
        ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) → (b : ℕ) ≤ ((eH' c' : Fin (m + 1)) : ℕ) →
          CompLarge eH' d c →
            projOp m (antiT LH) jtSeries a b = 0) :
    ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      projOp m LH jtSeries a b = 0 ∧ projOp m (antiT LH) jtSeries a b = 0 := by
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  exact crossing_zero_of_sum (smallCarried_of_sorted hH h0H heH i d hlarge₁)
    (smallCarried_of_sorted hH' h0H' heH' i d hlarge₂) hsum

/-- **`lem:paired`, general reach, for `𝒦`.**  As `crossing_below_of_sorted` with
`𝒦^+ = kOp L U U'` and `𝒦^- = kOp (antiT L) U' U`, `U = unitU L`, `U' = unitU (antiT L)`. -/
theorem crossing_below_of_sorted_K {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last m ∉ IH) (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    (i d : ℕ)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) a b +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) a b = 0)
    (hlarge₁ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : CH, compIdx eH c = compIdx eH c' → ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) →
        (b : ℕ) ≤ ((eH c' : Fin (m + 1)) : ℕ) → CompLarge eH d c →
          kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) a b = 0)
    (hlarge₂ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : IH.map Fin.revPerm.toEmbedding, compIdx eH' c = compIdx eH' c' →
        ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) → (b : ℕ) ≤ ((eH' c' : Fin (m + 1)) : ℕ) →
          CompLarge eH' d c →
            kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) a b = 0) :
    ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) a b = 0 ∧
      kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) a b = 0 := by
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU LH _ (hH.row_eq_zero 0 h0H)
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')
  exact crossing_zero_of_sum (smallCarried_of_sorted_kOp hH h0H heH hU' i d hlarge₁)
    (smallCarried_of_sorted_kOp hH' h0H' heH' hU i d hlarge₂) hsum

/-- The hypotheses of `crossing_zero_of_sum` hold for zero matrices. -/
example {m i d : ℕ} : SmallCarried (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) i d :=
  fun _ _ _ _ _ h => absurd rfl h

end SkewRestorationClock.Strip
