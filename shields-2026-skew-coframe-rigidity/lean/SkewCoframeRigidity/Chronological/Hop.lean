/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Compound.Hop

/-!
# Hops restricted to a class of departure slots

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`): the particle model of the parity-word criterion with each hop
tagged by its departure slot.

A **slot class** is a predicate on slots.  A history along a list of slot classes hops, at each
step, one particle of the corresponding class one slot to the right into a vacancy.  The parity
letters `O`, `E` are the classes of even and odd slots; the colors of the paper are the classes
of slots with a fixed residue.  `histCountB` counts the histories, `dopB f` is the hop operator
of the class `f` on states, `slotHopB f` is the one-particle matrix of the class `f`, and
`phi_slotHopB` identifies the derivation induced by the latter with the former.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewParityWord Finset

/-- A class of departure slots. -/
abbrev SlotClass : Type := ℕ → Bool

/-- The number of histories along a list of slot classes from the state `S` to the state `T`:
each step hops a particle of the indicated class into a vacancy. -/
def histCountB : List SlotClass → Finset ℕ → Finset ℕ → ℕ
  | [], S, T => if S = T then 1 else 0
  | f :: w, S, T => ∑ s ∈ (movable S).filter (fun s ↦ f s = true), histCountB w (hop S s) T

/-- The class of slots whose parity letter is `c`. -/
def letterClass (c : Letter) : SlotClass := fun s ↦ decide (letterOf s = c)

/-- Histories along the letter classes are the parity-word histories. -/
theorem histCountB_letter (w : List Letter) (S T : Finset ℕ) :
    histCountB (w.map letterClass) S T = histCount w S T := by
  induction w generalizing S with
  | nil => simp [histCountB, histCount]
  | cons c w ih =>
    simp only [List.map_cons, histCountB, histCount, ih, letterClass, decide_eq_true_eq]

/-- Enlarging every class enlarges the number of histories. -/
theorem histCountB_mono {fs gs : List SlotClass}
    (h : List.Forall₂ (fun f g ↦ ∀ s, f s = true → g s = true) fs gs) (S T : Finset ℕ) :
    histCountB fs S T ≤ histCountB gs S T := by
  induction h generalizing S with
  | nil => exact le_rfl
  | @cons f g fs gs hfg _ ih =>
    simp only [histCountB]
    calc ∑ s ∈ (movable S).filter (fun s ↦ f s = true), histCountB fs (hop S s) T
        ≤ ∑ s ∈ (movable S).filter (fun s ↦ f s = true), histCountB gs (hop S s) T :=
          Finset.sum_le_sum fun s _ ↦ ih _
      _ ≤ ∑ s ∈ (movable S).filter (fun s ↦ g s = true), histCountB gs (hop S s) T :=
          Finset.sum_le_sum_of_subset (fun s hs ↦ by
            simp only [Finset.mem_filter] at hs ⊢
            exact ⟨hs.1, hfg s hs.2⟩)

section Frame

variable {N : ℕ}

/-- Once a state has a particle outside the frame, no history reaches a state inside it. -/
theorem histCountB_eq_zero_of_out (n : ℕ) (T : Finset ℕ) (hT : ∀ t ∈ T, t < n)
    (w : List SlotClass) (S : Finset ℕ) (hS : ∃ x ∈ S, n ≤ x) : histCountB w S T = 0 := by
  induction w generalizing S with
  | nil =>
    obtain ⟨x, hx, hn⟩ := hS
    have : S ≠ T := fun h ↦ by subst h; exact absurd (hT x hx) (by omega)
    simp [histCountB, this]
  | cons c w ih =>
    obtain ⟨x, hx, hn⟩ := hS
    simp only [histCountB]
    refine Finset.sum_eq_zero fun s hs ↦ ih _ ?_
    by_cases hxs : x = s
    · subst hxs
      exact ⟨x + 1, by simp [hop], by omega⟩
    · exact ⟨x, by simp [hop, hxs, hx], hn⟩

/-- Regrouping the hops of the first class by the state they reach: the states reached outside
the frame contribute nothing. -/
theorem histCountB_cons_regroup (n : ℕ) (T : Finset ℕ) (hT : ∀ t ∈ T, t < n)
    (w : List SlotClass) (S : Finset ℕ) (f : SlotClass)
    (hS : S ∈ (range n).powersetCard (N + 1)) :
    histCountB (f :: w) S T = ∑ S' ∈ (range n).powersetCard (N + 1),
      histCountB w S' T *
        (((movable S).filter fun s ↦ f s = true ∧ hop S s = S').card) := by
  classical
  simp only [histCountB]
  set F := (movable S).filter fun s ↦ f s = true with hF
  have h1 : ∑ s ∈ F, histCountB w (hop S s) T =
      ∑ b ∈ F.image (hop S), (F.filter (fun s ↦ hop S s = b)).card • histCountB w b T :=
    Finset.sum_comp (fun b ↦ histCountB w b T) (hop S)
  rw [h1]
  have h2 : ∀ b, ((movable S).filter fun s ↦ f s = true ∧ hop S s = b) =
      F.filter (fun s ↦ hop S s = b) := by
    intro b; ext s; simp [hF, and_assoc]
  simp only [h2, mul_comm (histCountB w _ T), ← smul_eq_mul]
  have hz : ∀ b ∈ F.image (hop S), b ∉ (range n).powersetCard (N + 1) →
      histCountB w b T = 0 := by
    intro b hb hb'
    apply histCountB_eq_zero_of_out n T hT
    obtain ⟨s, hsF, rfl⟩ := mem_image.1 hb
    have hsm := (mem_filter.1 hsF).1
    by_contra hcon
    push Not at hcon
    apply hb'
    rw [mem_powersetCard]
    refine ⟨fun x hx ↦ mem_range.2 (hcon x hx), ?_⟩
    rw [card_hop hsm]; exact (mem_powersetCard.1 hS).2
  symm
  rw [← Finset.sum_subset (s₁ := (F.image (hop S)) ∩ ((range n).powersetCard (N + 1)))
    (s₂ := (range n).powersetCard (N + 1)) Finset.inter_subset_right ?_,
    ← Finset.sum_subset (s₁ := (F.image (hop S)) ∩ ((range n).powersetCard (N + 1)))
      (s₂ := F.image (hop S)) Finset.inter_subset_left]
  · intro b hb hb'
    have : b ∉ (range n).powersetCard (N + 1) := fun h ↦ hb' (mem_inter.2 ⟨hb, h⟩)
    simp [hz b hb this]
  · intro b hb hb'
    have : b ∉ F.image (hop S) := fun h ↦ hb' (mem_inter.2 ⟨h, hb⟩)
    have : F.filter (fun s ↦ hop S s = b) = ∅ := by
      ext s; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hs hh; exact this (mem_image.2 ⟨s, hs, hh⟩)
    simp [this]

end Frame

section Operators

variable {N : ℕ} (R : Type*) [CommRing R]

/-- The hop operator of a slot class on states: the entry at `(S', S)` counts the particles of
`S` of the class `f` that hop into a vacancy and give `S'`. -/
def dopB (f : SlotClass) : Matrix (St N) (St N) R :=
  Matrix.of fun S' S ↦
    (((movable S.1).filter fun s ↦ f s = true ∧ hop S.1 s = S'.1).card : R)

/-- The chronological product of hop operators: the first class acts first. -/
def dprodB : List SlotClass → Matrix (St N) (St N) R
  | [] => 1
  | f :: w => dprodB w * dopB (N := N) R f

variable {R}

theorem dprodB_append (u v : List SlotClass) :
    dprodB (N := N) R (u ++ v) = dprodB R v * dprodB R u := by
  induction u generalizing v with
  | nil => simp [dprodB]
  | cons c u ih =>
    simp only [List.cons_append, dprodB]
    rw [ih, Matrix.mul_assoc]

theorem dprodB_replicate (f : SlotClass) (j : ℕ) :
    dprodB (N := N) R (List.replicate j f) = dopB R f ^ j := by
  induction j with
  | zero => simp [dprodB]
  | succ j ih => rw [List.replicate_succ, dprodB, ih, pow_succ]

/-- The product of hop operators counts histories. -/
theorem dprodB_apply (w : List SlotClass) (S T : St N) :
    dprodB R w T S = (histCountB w S.1 T.1 : R) := by
  induction w generalizing S with
  | nil =>
    simp only [dprodB, histCountB, Matrix.one_apply]
    by_cases h : T = S
    · subst h; simp
    · have : S.1 ≠ T.1 := fun e ↦ h (Subtype.ext e.symm)
      simp [h, this]
  | cons c w ih =>
    have hS : S.1 ∈ (range (nSlots N)).powersetCard (N + 1) := S.2
    have hT : ∀ t ∈ T.1, t < nSlots N := fun t ht ↦ T.lt ht
    rw [histCountB_cons_regroup (nSlots N) T.1 hT w S.1 c hS]
    simp only [dprodB, Matrix.mul_apply, ih, dopB, Matrix.of_apply]
    rw [Nat.cast_sum]
    push_cast
    exact Finset.sum_coe_sort (states N) (fun x ↦ (histCountB w x T.1 : R) *
      (((movable S.1).filter fun s ↦ c s = true ∧ hop S.1 s = x).card : R))

end Operators

section SlotMatrix

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The one-particle matrix of a slot class: slot `s ↦ s + 1` for the slots of the class. -/
def slotHopB (f : SlotClass) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  Matrix.of fun a b ↦ if a.1 = b.1 + 1 ∧ f b.1 = true then 1 else 0

/-- The entry of `phi (slotHopB f)`: the number of positions `j` at which the sorted slots of `S'`
exceed those of `S` by one at a slot of the class `f`, and agree elsewhere. -/
theorem phi_apply_slotHopB (f : SlotClass) (S' S : St N) :
    phi (slotHopB (N := N) (R := R) f) S' S =
      ((univ.filter fun j : Fin (N + 1) ↦
        (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ f (sortedSel S j) = true ∧
          ∀ i, i ≠ j → sortedSel S' i = sortedSel S i).card : R) := by
  classical
  have hband : ∀ a b : Fin (nSlots N), (epsOne (slotHopB (N := N) (R := R) f)) a b ≠ 0 →
      b.1 ≤ a.1 ∧ a.1 ≤ b.1 + 1 := by
    intro a b h
    by_cases hab : a = b
    · subst hab; omega
    · have h1 : slotHopB (N := N) (R := R) f a b ≠ 0 := by
        intro h0
        apply h
        apply TrivSqZeroExt.ext
        · rw [epsOne_fst]; simp [hab]
        · rw [epsOne_snd, h0]; simp
      simp only [slotHopB, Matrix.of_apply] at h1
      split_ifs at h1 with hh
      · omega
      · exact absurd rfl h1
  unfold phi
  simp only [Matrix.of_apply]
  unfold SkewParityWord.cmp
  simp only [Matrix.of_apply]
  rw [det_submatrix_band _ hband _ _ (sortedSel_strictMono S) (sortedSel_strictMono S')]
  rw [snd_prod_dual]
  simp only [epsOne_fst, epsOne_snd, slotHopB, Matrix.of_apply]
  have h1 : ∀ j : Fin (N + 1),
      (∏ i ∈ univ.erase j, (if sortedSel S' i = sortedSel S i then (1 : R) else 0)) *
      (if (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ f (sortedSel S j) = true
        then 1 else 0) =
      if ((sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ f (sortedSel S j) = true) ∧
        ∀ i, i ≠ j → sortedSel S' i = sortedSel S i then 1 else 0 := by
    intro j
    rw [Finset.prod_boole]
    by_cases h1 : (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ f (sortedSel S j) = true <;>
      by_cases h2 : ∀ i, i ≠ j → sortedSel S' i = sortedSel S i <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl (fun j _ ↦ h1 j), Finset.sum_boole]
  congr 2
  ext j
  simp [and_assoc]

/-- The number of hop positions equals the number of particles of the class hopping from `S`
to `S'`. -/
theorem card_sel_hopB (f : SlotClass) (S' S : St N) :
    (univ.filter fun j : Fin (N + 1) ↦
        (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ f (sortedSel S j) = true ∧
          ∀ i, i ≠ j → sortedSel S' i = sortedSel S i).card =
      ((movable S.1).filter fun s ↦ f s = true ∧ hop S.1 s = S'.1).card := by
  refine Finset.card_bij (fun j _ ↦ (sortedSel S j : ℕ)) ?_ ?_ ?_
  · intro j hj
    have hP := (Finset.mem_filter.1 hj).2
    obtain ⟨h1, h2⟩ := hop_of_sel (letterOf (sortedSel S j)) S' S j
      ⟨hP.1, (letterOf_eq_iff _ _).1 rfl, hP.2.2⟩
    exact Finset.mem_filter.2 ⟨h1, hP.2.1, h2⟩
  · intro a _ b _ h
    exact (sortedSel_strictMono S).injective (Fin.ext h)
  · intro s hs
    obtain ⟨hmov, hl, hh⟩ := Finset.mem_filter.1 hs
    obtain ⟨j, rfl⟩ := sel_exists S (Finset.mem_filter.1 hmov).1
    obtain ⟨h1, h2⟩ := sel_of_hop S' S j hmov hh
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hl, h2⟩, rfl⟩

/-- The derivation induced by the one-particle matrix of a slot class is the hop operator of
that class. -/
theorem phi_slotHopB (f : SlotClass) : phi (slotHopB (N := N) (R := R) f) = dopB (N := N) R f := by
  ext S' S
  rw [phi_apply_slotHopB, card_sel_hopB]
  rfl

end SlotMatrix

end SkewCoframeRigidity.Chronological
