/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGridData

/-!
# Decreasing lists from their values

A strictly decreasing list is determined by its set of values, so the trailing block of the proper
lists of a parent is the reversal of an increasing context followed by a shifted increasing block
as soon as its values are those of the two.
-/

namespace SkewRestorationBash

namespace HeadCoeff

theorem strictAnti_eq_of_range {n : ℕ} {f g : Fin n → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (h : Set.range f = Set.range g) : f = g :=
  (StrictAnti.range_inj_of_wellFoundedGT hf hg).mp h

theorem append_strictMono {k b : ℕ} {rK : Fin k → ℤ} {rB : Fin b → ℤ} {N : ℤ}
    (hK : StrictMono rK) (hB : StrictMono rB) (hlt : ∀ i j, rK i < N + rB j) :
    StrictMono (Fin.append rK fun j => N + rB j) := by
  intro x y hxy
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      simp only [Fin.append_left]
      exact hK (by simp only [Fin.lt_def, Fin.val_castAdd] at hxy ⊢; exact hxy)
    | right y => simp only [Fin.append_left, Fin.append_right]; exact hlt _ _
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      exfalso
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
      have := y.isLt
      omega
    | right y =>
      simp only [Fin.append_right]
      have := hB (show x < y by
        simp only [Fin.lt_def, Fin.val_natAdd] at hxy; exact Fin.lt_def.mpr (by omega))
      omega

theorem rev_append_strictAnti {k b : ℕ} {rK : Fin k → ℤ} {rB : Fin b → ℤ} {N : ℤ}
    (hK : StrictMono rK) (hB : StrictMono rB) (hlt : ∀ i j, rK i < N + rB j) :
    StrictAnti fun i : Fin (k + b) => (Fin.append rK fun j => N + rB j) (Fin.rev i) :=
  (append_strictMono hK hB hlt).comp_strictAnti Fin.rev_strictAnti

theorem range_rev_append {k b : ℕ} (rK : Fin k → ℤ) (rB : Fin b → ℤ) (N : ℤ) :
    Set.range (fun i : Fin (k + b) => (Fin.append rK fun j => N + rB j) (Fin.rev i)) =
      Set.range rK ∪ Set.range fun j => N + rB j := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction' h : Fin.rev i using Fin.addCases with a a
    · exact Or.inl ⟨a, by show _ = Fin.append _ _ i.rev; rw [h, Fin.append_left]⟩
    · exact Or.inr ⟨a, by show _ = Fin.append _ _ i.rev; rw [h, Fin.append_right]⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨Fin.rev (Fin.castAdd b a), by simp [Fin.append_left]⟩
    · exact ⟨Fin.rev (Fin.natAdd k a), by simp [Fin.append_right]⟩

/-- A strictly decreasing list whose values are those of an increasing context followed by a
shifted increasing block is the reversal of their concatenation. -/
theorem eq_rev_append_of_range {k b : ℕ} {rK : Fin k → ℤ} {rB : Fin b → ℤ} {N : ℤ}
    (hK : StrictMono rK) (hB : StrictMono rB) (hlt : ∀ i j, rK i < N + rB j)
    {I : Fin (k + b) → ℤ} (hI : StrictAnti I)
    (hr : Set.range I = Set.range rK ∪ Set.range fun j => N + rB j) :
    I = fun i => (Fin.append rK fun j => N + rB j) (Fin.rev i) :=
  strictAnti_eq_of_range hI (rev_append_strictAnti hK hB hlt) (hr.trans (range_rev_append rK rB N).symm)

theorem exists_split {n k b : ℕ} (I : Fin n → ℤ) (hI : StrictAnti I) (t : ℤ)
    (rK : Fin k → ℤ) (rB : Fin b → ℤ) (hK : StrictMono rK) (hB : StrictMono rB)
    (hlt : ∀ i j, rK i < rB j)
    (hr : ∀ x : ℤ, (∃ i, I i = x ∧ x ≤ t) ↔ x ∈ Set.range rK ∪ Set.range rB) :
    ∃ p : ℕ, p + (k + b) = n ∧ ∀ i : Fin n, t < I i ↔ i.val < p := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i => I i ≤ t with hS
  have himg : S.image I = Finset.univ.image rK ∪ Finset.univ.image rB := by
    ext x
    simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    have := hr x
    simp only [Set.mem_union, Set.mem_range] at this
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact this.mp ⟨i, rfl, hi⟩
    · intro h
      obtain ⟨i, hi, hx⟩ := this.mpr h
      exact ⟨i, hi ▸ hx, hi⟩
  have hcardS : S.card = k + b := by
    have h1 : (S.image I).card = S.card := Finset.card_image_of_injective _ hI.injective
    have hd : Disjoint (Finset.univ.image rK) (Finset.univ.image rB) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx'
      have := hlt i j
      omega
    rw [← h1, himg, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ hK.injective,
      Finset.card_image_of_injective _ hB.injective]
    simp
  have hle : k + b ≤ n := by
    rw [← hcardS]; exact (Finset.card_le_univ S).trans (by simp)
  refine ⟨n - (k + b), by omega, fun i => ?_⟩
  constructor
  · intro hti
    by_contra hge
    push Not at hge
    have hsub : S ⊆ Finset.Ioi i := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_Ioi]
      by_contra hji
      push Not at hji
      have := hI.antitone hji
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at this
    omega
  · intro hlt'
    by_contra hge
    push Not at hge
    have hsub : Finset.Ici i ⊆ S := by
      intro j hj
      rw [Finset.mem_Ici] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hI.antitone hj) hge⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Ici] at this
    omega


open Matrix SkewGluing SkewRibbonPeriod.Response Hprod in
/-- **The grid end from value sets.**  If the values of a strictly decreasing list `I` (resp. `C`)
at most `t` are those of an increasing context followed by a block shifted by `N`, and the values
above `t` of `I` and `C` sit at the same indices, then the lists form a `GridEnd`. -/
theorem GridEnd.of_values {n k b : ℕ} (I C : Fin n → ℤ) (hI : StrictAnti I) (hC : StrictAnti C)
    (N t : ℤ) (rK cK : Fin k → ℤ) (rB cB : Fin (b + 1) → ℤ)
    (hrK : StrictMono rK) (hcK : StrictMono cK) (hrB : StrictMono rB) (hcB : StrictMono cB)
    (hrKN : ∀ i, rK i < N) (hcKN : ∀ i, cK i < N) (hrB0 : ∀ j, 0 ≤ rB j) (hcB0 : ∀ j, 0 ≤ cB j)
    (hcKpos : ∀ i, 0 ≤ cK i)
    (hrow : ∀ x : ℤ, (∃ i, I i = x ∧ x ≤ t) ↔
      x ∈ Set.range rK ∪ Set.range fun j => N + rB j)
    (hcol : ∀ x : ℤ, (∃ i, C i = x ∧ x ≤ t) ↔
      x ∈ Set.range cK ∪ Set.range fun j => N + cB j)
    (hcut : ∀ i, t < I i ↔ t < C i)
    (hCpos : ∀ j, 0 < C j) (hdet : (jtMatrix I C).det ≠ 0)
    (hκK : (jtMatrix (fun i : Fin k => rK (Fin.rev i)) fun i : Fin k => cK (Fin.rev i)).det ≠ 0) :
    ∃ p, ∃ h : p + (k + (b + 1)) = n,
      GridEnd (fun i : Fin (p + (k + (b + 1))) => I (Fin.cast h i))
        (fun i : Fin (p + (k + (b + 1))) => C (Fin.cast h i)) rK cK rB cB N := by
  obtain ⟨p, hp, hpI⟩ := exists_split I hI t rK (fun j => N + rB j) hrK
    (fun x y h => by simpa using hrB h) (fun i j => by have := hrKN i; have := hrB0 j; omega) hrow
  have hpC : ∀ i : Fin n, t < C i ↔ i.val < p := fun i => (hcut i).symm.trans (hpI i)
  subst hp
  refine ⟨p, rfl, ?_⟩
  simp only [Fin.cast_eq_self]
  have hltK : ∀ i j, rK i < N + rB j := fun i j => by have := hrKN i; have := hrB0 j; omega
  have hltC : ∀ i j, cK i < N + cB j := fun i j => by have := hcKN i; have := hcB0 j; omega
  have hJI : StrictAnti fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i) :=
    hI.comp_strictMono (fun x y h => by
      rw [Fin.lt_def] at h ⊢; simp only [Fin.val_natAdd]; omega)
  have hJC : StrictAnti fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i) :=
    hC.comp_strictMono (fun x y h => by
      rw [Fin.lt_def] at h ⊢; simp only [Fin.val_natAdd]; omega)
  have hrangeI : Set.range (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i)) =
      Set.range rK ∪ Set.range fun j => N + rB j := by
    ext x
    rw [← hrow x]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.natAdd p i, rfl, ?_⟩
      by_contra h
      have := (hpI _).mp (not_le.mp h)
      simp at this
    · rintro ⟨i, rfl, hx⟩
      have hi : ¬ i.val < p := fun h => by have := (hpI i).mpr h; omega
      have hlt : i.val - p < k + (b + 1) := by have := i.isLt; omega
      refine ⟨⟨i.val - p, hlt⟩, ?_⟩
      show I (Fin.natAdd p ⟨i.val - p, hlt⟩) = I i
      congr 1
      apply Fin.ext
      simp
      omega
  have hrangeC : Set.range (fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)) =
      Set.range cK ∪ Set.range fun j => N + cB j := by
    ext x
    rw [← hcol x]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨Fin.natAdd p i, rfl, ?_⟩
      by_contra h
      have := (hpC _).mp (not_le.mp h)
      simp at this
    · rintro ⟨i, rfl, hx⟩
      have hi : ¬ i.val < p := fun h => by have := (hpC i).mpr h; omega
      have hlt : i.val - p < k + (b + 1) := by have := i.isLt; omega
      refine ⟨⟨i.val - p, hlt⟩, ?_⟩
      show C (Fin.natAdd p ⟨i.val - p, hlt⟩) = C i
      congr 1
      apply Fin.ext
      simp
      omega
  have hsplit : (jtMatrix I C).det =
      (jtMatrix (fun i : Fin p => I (Fin.castAdd _ i)) fun i : Fin p => C (Fin.castAdd _ i)).det *
        (jtMatrix (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i))
          fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)).det := by
    have hz : ∀ (i : Fin (k + (b + 1))) (j : Fin p), I (Fin.natAdd p i) - (0 + C (Fin.castAdd _ j)) < 0 := by
      intro i j
      have h1 : ¬ t < I (Fin.natAdd p i) := fun h => by
        have := (hpI _).mp h; simp at this
      have h2 : t < C (Fin.castAdd _ j) := (hpC _).mpr (by simp)
      omega
    have := det_jt_splice (fun i : Fin p => I (Fin.castAdd _ i)) (fun i : Fin p => C (Fin.castAdd _ i))
      (fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i)) (fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)) 0 hz
    have e1 : (Fin.append (fun i => 0 + I (Fin.castAdd _ i)) fun i : Fin (k + (b + 1)) => I (Fin.natAdd p i)) = I := by
      funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
    have e2 : (Fin.append (fun j => 0 + C (Fin.castAdd _ j)) fun i : Fin (k + (b + 1)) => C (Fin.natAdd p i)) = C := by
      funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
    rw [e1, e2] at this
    exact this
  refine ⟨hC.injective, hCpos, hdet, ?_, ?_, ?_, ?_, hrKN, hcKpos, hcB0, hκK⟩
  · intro h0; rw [hsplit, h0, mul_zero] at hdet; exact hdet rfl
  · intro i j
    have h1 : ¬ t < I (Fin.natAdd p i) := fun h => by
      have := (hpI _).mp h; simp at this
    have h2 : t < C (Fin.castAdd _ j) := (hpC _).mpr (by simp)
    omega
  · exact eq_rev_append_of_range hrK hrB hltK hJI hrangeI
  · exact eq_rev_append_of_range hcK hcB hltC hJC hrangeC

end HeadCoeff

end SkewRestorationBash
