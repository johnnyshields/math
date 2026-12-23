/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.Admission
import SkewRibbonThickening.RibbonBridge

/-!
# Thickened words and ambient Schur classes

Formalizes the parameterization used in `thm:threshold`, `lem:admission`,
and `thm:aligned-inverse` of `shields-2026-skew-ribbon-thickening.tex`.
Whole equality recovers the word's weight and length before any boundary
comparison. Sorry-free.
-/

namespace SkewRibbonThickening

open SkewGluing SkewRibbonCoarsenings

/-- The positive nonempty row words, read in native order. -/
abbrev RibbonWord := {β : List ℕ // IsParts β ∧ β ≠ []}

/-- The original ribbon profile with no change in occupied row count. -/
def wordProfile (β : RibbonWord) : (n : ℕ) × Profile n := ribbonOfWord β.val β.property.1 β.property.2

@[simp] theorem rowWord_wordProfile (β : RibbonWord) : rowWord (wordProfile β).2 = β.val :=
  rowWord_ribbonOfWord ..

theorem wordProfile_g (β : RibbonWord) (i : Fin (wordProfile β).1) : (wordProfile β).2.g i = 0 := by
  rcases β with ⟨β, hβ, hne⟩
  cases β with
  | nil => exact False.elim (hne rfl)
  | cons => rfl

/-- Actual normalized skew diagram of a thickened ribbon. -/
def wordShape (w : ℕ) (β : RibbonWord) : Diagram := (thickening w (wordProfile β).2).cells

/-- Schur function of the same actual diagram. -/
noncomputable def wordSchur (w : ℕ) (β : RibbonWord) : Lambda :=
  (thickening w (wordProfile β).2).schur

@[simp] theorem cellSchur_wordShape (w : ℕ) (β : RibbonWord) :
    cellSchur (wordShape w β) = wordSchur w β := cellSchur_cells _

@[simp] theorem wordSchur_zero (β : RibbonWord) :
    wordSchur 0 β = rationalRibbon (ribbonParts β.val) := by
  unfold wordSchur
  rw [thickening_zero, ← ribbon_schur_eq _ (wordProfile_g β), rowWord_wordProfile]

private theorem wordProfile_eq_of_rowWord {n m : ℕ} (P : Profile n) (Q : Profile m)
    (hP : ∀ j, P.g j = 0) (hQ : ∀ j, Q.g j = 0) (he : rowWord P = rowWord Q) :
    (⟨n, P⟩ : (n : ℕ) × Profile n) = ⟨m, Q⟩ := by
  have hl := congrArg List.length he
  simp only [rowWord, List.length_ofFn, Nat.add_right_cancel_iff] at hl
  subst m
  have h := Profile.ext (List.ofFn_injective he) (funext fun j => (hP j).trans (hQ j).symm)
  exact congrArg (Sigma.mk n) h

/-- Every ribbon profile is the realization of its own word. -/
theorem wordProfile_rowWord {n : ℕ} (P : Profile n) (hP : ∀ j, P.g j = 0) :
    wordProfile ⟨rowWord P, rowWord_pos P, by simp [rowWord]⟩ = ⟨n, P⟩ := by
  exact wordProfile_eq_of_rowWord _ _ (wordProfile_g _) hP (rowWord_wordProfile _)

/-- Word admission at every width, in the ambient space of arbitrary skew diagrams. -/
theorem existsUnique_word_mate (w : ℕ) (α : RibbonWord) {D : Diagram} (hD : IsSkew D)
    (h : cellSchur D = wordSchur w α) :
    ∃! β : RibbonWord, wordSchur 0 β = wordSchur 0 α ∧ ∃ v, D = translate v (wordShape w β) := by
  let P := (wordProfile α).2
  obtain ⟨Q, ⟨he, v, hv⟩, _⟩ := existsUnique_thickening_mate P w hD h
  have hQ := gap_zero_of_ribbon_schur_eq (wordProfile_g α) he
  let β : RibbonWord := ⟨rowWord Q, rowWord_pos Q, by simp [rowWord]⟩
  have hb : wordProfile β = ⟨(wordProfile α).1, Q⟩ := wordProfile_rowWord Q hQ
  have ht : wordShape w β = (thickening w Q).cells := by unfold wordShape; rw [hb]
  refine ⟨β, ⟨?_, v, hv.trans (congrArg (SkewGluing.translate v) ht.symm)⟩, ?_⟩
  · unfold wordSchur
    rw [hb, thickening_zero, thickening_zero]
    exact he
  · intro γ hγ
    obtain ⟨u, hu⟩ := hγ.2
    have hγ' := cellProfile_of_eq_translate hu
    have hβ' := cellProfile_of_eq_translate (hv.trans (congrArg (SkewGluing.translate v) ht.symm))
    have key := congrArg (fun S : (n : ℕ) × Profile n => rowWord S.2) (hγ'.symm.trans hβ')
    apply Subtype.ext
    change rowWord (thickening w (wordProfile γ).2) = rowWord (thickening w (wordProfile β).2) at key
    have rowmap {n : ℕ} (R : Profile n) : rowWord (thickening w R) = (rowWord R).map (· + w) := by
      rw [rowWord, rowWord, List.map_ofFn]
      rfl
    rw [rowmap, rowmap, rowWord_wordProfile, rowWord_wordProfile] at key
    have hinj : Function.Injective (fun x : ℕ => x + w) := fun _ _ => Nat.add_right_cancel
    exact List.map_injective_iff.mpr hinj key

/-- Equality at a larger width descends for arbitrary nonempty positive words. -/
theorem wordSchur_eq_at_smaller {α β : RibbonWord} {v w : ℕ} (hvw : v ≤ w)
    (he : wordSchur w α = wordSchur w β) : wordSchur v α = wordSchur v β := by
  unfold wordSchur at he ⊢
  generalize hA : wordProfile α = A at he ⊢
  generalize hB : wordProfile β = B at he ⊢
  rcases A with ⟨n, P⟩
  rcases B with ⟨m, Q⟩
  have hnm : n = m := (Profile.rows_eq_of_schur_eq he).1
  subst m
  exact schur_eq_at_smaller_width hvw he

private theorem xi_zero_thickened_word (w : ℕ) (β : RibbonWord) :
    (thickening w (wordProfile β).2).xi 0 = (β.val.sum : ℤ) + w := by
  rw [(thickening_beta _ _).1, (ribbon_beta _ (wordProfile_g β)).1]
  simp only [Fin.val_zero, pSum_zero, Nat.sub_zero, rowWord_wordProfile]

/-- The largest physical complete generator records word weight plus width. -/
theorem wordWeight_eq_of_wordSchur_eq {α β : RibbonWord} {w : ℕ}
    (he : wordSchur w α = wordSchur w β) : α.val.sum = β.val.sum := by
  unfold wordSchur at he
  have hR := (Profile.rows_eq_of_schur_eq he).1
  generalize hA : wordProfile α = A at he hR ⊢
  generalize hB : wordProfile β = B at he hR ⊢
  rcases A with ⟨n', P⟩
  rcases B with ⟨m', Q⟩
  change n' = m' at hR
  subst m'
  have ht := Profile.topVar_eq_of_schur_eq he
  have hcast := congrArg (fun j : ℕ+ => ((j : ℕ) : ℤ)) ht
  rw [Profile.topVar_coe, Profile.topVar_coe] at hcast
  change (thickening w P).xi 0 = (thickening w Q).xi 0 at hcast
  let readTop (S : (k : ℕ) × Profile k) : ℤ := (thickening w S.2).xi 0
  have h₁ := congrArg readTop hA
  have h₂ := congrArg readTop hB
  change (thickening w (wordProfile α).2).xi 0 = (thickening w P).xi 0 at h₁
  change (thickening w (wordProfile β).2).xi 0 = (thickening w Q).xi 0 at h₂
  rw [xi_zero_thickened_word] at h₁ h₂
  exact_mod_cast (add_right_cancel (h₁.trans (hcast.trans h₂.symm)))

/-- Reverse a word without changing positivity or nonemptiness. -/
def reverseWord (α : RibbonWord) : RibbonWord :=
  ⟨α.val.reverse, fun a ha => α.property.1 a (List.mem_reverse.mp ha),
    fun h => α.property.2 (List.reverse_eq_nil_iff.mp h)⟩

@[simp] theorem reverseWord_reverseWord (α : RibbonWord) : reverseWord (reverseWord α) = α :=
  Subtype.ext (List.reverse_reverse _)

/-- Reversing the profile rows reverses the complete word. -/
theorem rowWord_rotate {n : ℕ} (P : Profile n) :
    rowWord P.rotate = (rowWord P).reverse := by
  apply List.ext_getElem
  · simp [rowWord]
  · intro i hi hj
    simp only [rowWord, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Profile.rotate]
    congr 1
    apply Fin.ext
    rw [Fin.val_rev]
    simp

theorem wordProfile_reverse (α : RibbonWord) :
    wordProfile (reverseWord α) = ⟨(wordProfile α).1, (wordProfile α).2.rotate⟩ := by
  apply wordProfile_eq_of_rowWord _ _ (wordProfile_g _)
  · intro j
    exact wordProfile_g α j.rev
  · rw [rowWord_wordProfile, rowWord_rotate, rowWord_wordProfile]
    rfl

/-- Rotating the thickening is modeled by reversing the original word. -/
@[simp] theorem wordSchur_reverse (w : ℕ) (α : RibbonWord) :
    wordSchur w (reverseWord α) = wordSchur w α := by
  unfold wordSchur
  rw [wordProfile_reverse]
  exact (thickening w (wordProfile α).2).schur_rotate

/-- The usual composition product on actual ribbon words. -/
def composeWord (α ρ : RibbonWord) : RibbonWord :=
  ⟨compose α.val ρ.val, isParts_compose ρ.property.1,
    compose_ne_nil α.property.2 ρ.property.2 α.property.1⟩

/-- The equality class represented by positive words, with translations removed. -/
def survivingWords (w : ℕ) (α : RibbonWord) : Set RibbonWord :=
  {β | wordSchur w β = wordSchur w α}

/-- The word class represents the ambient class without presupposing a connected mate. -/
theorem cellSchur_eq_iff_exists_survivingWord (w : ℕ) (α : RibbonWord) {D : Diagram}
    (hD : IsSkew D) : cellSchur D = wordSchur w α ↔
      ∃ β ∈ survivingWords w α, ∃ v, D = SkewGluing.translate v (wordShape w β) := by
  constructor
  · intro he
    obtain ⟨β, ⟨_, v, hv⟩, _⟩ := existsUnique_word_mate w α hD he
    refine ⟨β, ?_, v, hv⟩
    rw [hv, cellSchur_translate, cellSchur_wordShape] at he
    exact he
  · rintro ⟨β, hβ, v, rfl⟩
    rw [cellSchur_translate, cellSchur_wordShape]
    exact hβ

end SkewRibbonThickening
