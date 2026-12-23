/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Compound/Hop.lean (hop-history model for the chronological departure colors)
import Mathlib
import SkewParityWord.Compound
import SkewParityWord.Compound.Phi
import SkewParityWord.Compound.Slot

/-!
# Hop operators and the parity-word character

Formalizes `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the
determinant» (`sec:equivalence`): the derivations `D_e`, `D_f` move one particle, a repeated
basis vector gives zero and an adjacent hop to an empty slot has sign plus, so that applying
`D_e, D_f` to `v_G` in the order prescribed by a word `w` gives `C_B(w)` at `[B]`.

The matrices `dop c` are the hop operators on states (`c = O` an even-slot hop, `c = E` an
odd-slot hop, the hop of the last slot leaving the frame being absent), `dprod w` their
chronological product, and the content is that `phi` of the slot matrix of a letter is `dop`
(`phi_slotOf`) and that `dprod` computes `histCount` (`dprod_apply`).

Sorry-free.
-/

namespace SkewParityWord

open Finset

section Frame

variable {N : ℕ}

/-- Once a state has a particle outside the frame, no history reaches a state inside it. -/
theorem histCount_eq_zero_of_out (n : ℕ) (T : Finset ℕ) (hT : ∀ t ∈ T, t < n) (w : List Letter)
    (S : Finset ℕ) (hS : ∃ x ∈ S, n ≤ x) : histCount w S T = 0 := by
  induction w generalizing S with
  | nil =>
    obtain ⟨x, hx, hn⟩ := hS
    have : S ≠ T := fun h ↦ by subst h; exact absurd (hT x hx) (by omega)
    simp [histCount, this]
  | cons c w ih =>
    obtain ⟨x, hx, hn⟩ := hS
    simp only [histCount]
    refine Finset.sum_eq_zero fun s hs ↦ ih _ ?_
    by_cases hxs : x = s
    · subst hxs
      exact ⟨x + 1, by simp [hop], by omega⟩
    · exact ⟨x, by simp [hop, hxs, hx], hn⟩

/-- A hop of a movable particle preserves the particle count. -/
theorem card_hop {S : Finset ℕ} {s : ℕ} (hs : s ∈ movable S) : (hop S s).card = S.card := by
  obtain ⟨hsS, hs1⟩ := mem_filter.1 hs
  unfold hop
  rw [Finset.card_insert_of_notMem (by simpa using hs1), Finset.card_erase_of_mem hsS]
  have := Finset.card_pos.2 ⟨s, hsS⟩
  omega

/-- Regrouping the hops of the first letter by the state they reach: the states reached outside
the frame contribute nothing. -/
theorem histCount_cons_regroup (n : ℕ) (T : Finset ℕ) (hT : ∀ t ∈ T, t < n) (w : List Letter)
    (S : Finset ℕ) (c : Letter) (hS : S ∈ (range n).powersetCard (N + 1)) :
    histCount (c :: w) S T = ∑ S' ∈ (range n).powersetCard (N + 1),
      histCount w S' T * (((movable S).filter fun s ↦ letterOf s = c ∧ hop S s = S').card) := by
  classical
  simp only [histCount]
  set F := (movable S).filter fun s ↦ letterOf s = c with hF
  have h1 : ∑ s ∈ F, histCount w (hop S s) T =
      ∑ b ∈ F.image (hop S), (F.filter (fun s ↦ hop S s = b)).card • histCount w b T :=
    Finset.sum_comp (fun b ↦ histCount w b T) (hop S)
  rw [h1]
  have h2 : ∀ b, ((movable S).filter fun s ↦ letterOf s = c ∧ hop S s = b) =
      F.filter (fun s ↦ hop S s = b) := by
    intro b; ext s; simp [hF, and_assoc]
  simp only [h2, mul_comm (histCount w _ T), ← smul_eq_mul]
  have hz : ∀ b ∈ F.image (hop S), b ∉ (range n).powersetCard (N + 1) → histCount w b T = 0 := by
    intro b hb hb'
    apply histCount_eq_zero_of_out n T hT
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

section Hop

variable {N : ℕ} (R : Type*) [CommRing R]

/-- The hop operator of a letter on states: the entry at `(S', S)` counts the particles of `S`
of the parity of `c` that hop into a vacancy and give `S'`. -/
def dop (c : Letter) : Matrix (St N) (St N) R :=
  Matrix.of fun S' S ↦
    (((movable S.1).filter fun s ↦ letterOf s = c ∧ hop S.1 s = S'.1).card : R)

/-- The chronological product of hop operators: the first letter of the word acts first. -/
def dprod : List Letter → Matrix (St N) (St N) R
  | [] => 1
  | c :: w => dprod w * dop (N := N) R c

variable {R}

theorem dprod_append (u v : List Letter) :
    dprod (N := N) R (u ++ v) = dprod R v * dprod R u := by
  induction u generalizing v with
  | nil => simp [dprod]
  | cons c u ih =>
    simp only [List.cons_append, dprod]
    rw [ih, Matrix.mul_assoc]

theorem dprod_replicate (c : Letter) (j : ℕ) :
    dprod (N := N) R (List.replicate j c) = dop R c ^ j := by
  induction j with
  | zero => simp [dprod]
  | succ j ih => rw [List.replicate_succ, dprod, ih, pow_succ]

theorem dprod_apply (w : List Letter) (S T : St N) :
    dprod R w T S = (histCount w S.1 T.1 : R) := by
  induction w generalizing S with
  | nil =>
    simp only [dprod, histCount, Matrix.one_apply]
    by_cases h : T = S
    · subst h; simp
    · have : S.1 ≠ T.1 := fun e ↦ h (Subtype.ext e.symm)
      simp [h, this]
  | cons c w ih =>
    have hS : S.1 ∈ (range (nSlots N)).powersetCard (N + 1) := S.2
    have hT : ∀ t ∈ T.1, t < nSlots N := fun t ht ↦ T.lt ht
    rw [histCount_cons_regroup (nSlots N) T.1 hT w S.1 c hS]
    simp only [dprod, Matrix.mul_apply, ih, dop, Matrix.of_apply]
    rw [Nat.cast_sum]
    push_cast
    exact Finset.sum_coe_sort (states N) (fun x ↦ (histCount w x T.1 : R) *
      (((movable S.1).filter fun s ↦ letterOf s = c ∧ hop S.1 s = x).card : R))

end Hop

section phi

variable {N : ℕ} {R : Type*} [CommRing R]

/-- Parity of the departure slot of a letter. -/
def Letter.par : Letter → ℕ
  | Letter.O => 0
  | Letter.E => 1

/-- The entries of `slotOf` for a letter `c`. -/
theorem slotOf_apply (c : Letter) (a b : Fin (nSlots N)) :
    slotOf N R c a b = if a.1 = b.1 + 1 ∧ b.1 % 2 = c.par then 1 else 0 := by
  cases c <;> rfl

/-- A hop has letter `c` exactly when its departure slot has the parity of `c`. -/
theorem letterOf_eq_iff (s : ℕ) (c : Letter) : letterOf s = c ↔ s % 2 = c.par := by
  unfold letterOf
  cases c <;> by_cases h : s % 2 = 0 <;> simp [Letter.par, h]
  all_goals omega

/-- The constant part of `1 + ε X`. -/
theorem epsOne_fst (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (a b : Fin (nSlots N)) :
    (epsOne X a b).fst = if a = b then 1 else 0 := by
  simp [epsOne, Matrix.one_apply, apply_ite TrivSqZeroExt.fst]

/-- The `ε`-part of `1 + ε X`. -/
theorem epsOne_snd (X : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (a b : Fin (nSlots N)) :
    (epsOne X a b).snd = X a b := by
  simp [epsOne, Matrix.one_apply, apply_ite TrivSqZeroExt.snd]



/-- The constant part of a product of dual numbers. -/
theorem fst_prod_dual {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (x : ι → DualNumber A) : (∏ j ∈ s, x j).fst = ∏ j ∈ s, (x j).fst :=
  map_prod (TrivSqZeroExt.fstHom A A A) x s

/-- The `ε`-part of a product of dual numbers. -/
theorem snd_prod_dual {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → DualNumber A) :
    (∏ j ∈ s, x j).snd = ∑ j ∈ s, (∏ i ∈ s.erase j, (x i).fst) * (x j).snd := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, TrivSqZeroExt.snd_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, fst_prod_dual]
    have : ∀ j ∈ s, ∏ i ∈ (insert a s).erase j, (x i).fst =
        (x a).fst * ∏ i ∈ s.erase j, (x i).fst := by
      intro j hj
      have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert]
      exact fun h ↦ ha (Finset.mem_of_mem_erase h)
    have h2 : ∑ j ∈ s, (∏ i ∈ (insert a s).erase j, (x i).fst) * (x j).snd =
        ∑ j ∈ s, (x a).fst * ((∏ i ∈ s.erase j, (x i).fst) * (x j).snd) :=
      Finset.sum_congr rfl (fun j hj ↦ by rw [this j hj, mul_assoc])
    rw [h2, ← Finset.mul_sum]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring


/-- The minor of a band matrix on increasing selections is the product of the diagonal entries. -/
theorem det_submatrix_band {A : Type*} [CommRing A] {n k : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (hM : ∀ a b, M a b ≠ 0 → b.1 ≤ a.1 ∧ a.1 ≤ b.1 + 1) (f f' : Fin k → Fin n)
    (hf : StrictMono f) (hf' : StrictMono f') :
    (M.submatrix f' f).det = ∏ j, M (f' j) (f j) := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hne : ∏ j, (M.submatrix f' f) (σ j) j = 0 := by
      by_contra hprod
      apply hσ
      have hband : ∀ j, f j ≤ f' (σ j) ∧ (f' (σ j) : ℕ) ≤ f j + 1 := by
        intro j
        by_contra hc
        apply hprod
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        by_contra h0
        have := hM (f' (σ j)) (f j) h0
        apply hc
        exact ⟨Fin.le_def.2 this.1, this.2⟩
      have hmono : StrictMono σ := by
        intro j j' hjj'
        have h1 := hband j
        have h2 := hband j'
        have h3 : (f j : ℕ) < f j' := hf hjj'
        have h4 : f' (σ j) ≤ f' (σ j') := by
          rw [Fin.le_def]; have := h1.2; have := h2.1; rw [Fin.le_def] at this; omega
        have h5 : f' (σ j) ≠ f' (σ j') := fun h ↦ by
          have := σ.injective (hf'.injective h)
          exact absurd this hjj'.ne
        exact hf'.lt_iff_lt.1 (lt_of_le_of_ne h4 h5)
      ext x
      simp [hmono.apply_eq]
    rw [hne, mul_zero]
  · simp

/-- The entry of `phi (slotOf c)`: the number of positions `j` at which the sorted slots of `S'`
exceed those of `S` by one at a slot of the parity of `c`, and agree elsewhere. -/
theorem phi_apply_slotOf (c : Letter) (S' S : St N) :
    phi (slotOf N R c) S' S =
      ((univ.filter fun j : Fin (N + 1) ↦
        (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ (sortedSel S j : ℕ) % 2 = c.par ∧
          ∀ i, i ≠ j → sortedSel S' i = sortedSel S i).card : R) := by
  classical
  have hband : ∀ a b : Fin (nSlots N), (epsOne (slotOf N R c)) a b ≠ 0 →
      b.1 ≤ a.1 ∧ a.1 ≤ b.1 + 1 := by
    intro a b h
    by_cases hab : a = b
    · subst hab; omega
    · have h1 : slotOf N R c a b ≠ 0 := by
        intro h0
        apply h
        apply TrivSqZeroExt.ext
        · rw [epsOne_fst]; simp [hab]
        · rw [epsOne_snd, h0]; simp
      rw [slotOf_apply] at h1
      split_ifs at h1 with hh
      · omega
      · exact absurd rfl h1
  unfold phi
  simp only [Matrix.of_apply]
  unfold cmp
  simp only [Matrix.of_apply]
  rw [det_submatrix_band _ hband _ _ (sortedSel_strictMono S) (sortedSel_strictMono S')]
  rw [snd_prod_dual]
  simp only [epsOne_fst, epsOne_snd, slotOf_apply]
  have h1 : ∀ j : Fin (N + 1),
      (∏ i ∈ univ.erase j, (if sortedSel S' i = sortedSel S i then (1 : R) else 0)) *
      (if (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ (sortedSel S j : ℕ) % 2 = c.par
        then 1 else 0) =
      if ((sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ (sortedSel S j : ℕ) % 2 = c.par) ∧
        ∀ i, i ≠ j → sortedSel S' i = sortedSel S i then 1 else 0 := by
    intro j
    rw [Finset.prod_boole]
    by_cases h1 : (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ (sortedSel S j : ℕ) % 2 = c.par <;>
      by_cases h2 : ∀ i, i ≠ j → sortedSel S' i = sortedSel S i <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl (fun j _ ↦ h1 j), Finset.sum_boole]
  congr 2
  ext j
  simp [and_assoc]


/-- Every slot of a state is a sorted slot. -/
theorem sel_exists (S : St N) {x : ℕ} (hx : x ∈ S.1) : ∃ j, (sortedSel S j : ℕ) = x := by
  have : x ∈ Set.range (S.1.orderEmbOfFin S.card) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  exact this

/-- Membership in the state after a hop. -/
theorem mem_hop {S : Finset ℕ} {s x : ℕ} : x ∈ hop S s ↔ x = s + 1 ∨ (x ≠ s ∧ x ∈ S) := by
  simp [hop]

/-- A position `j` with `f' j = f j + 1` and `f' i = f i` otherwise is the hop of the particle
`f j`. -/
theorem hop_of_sel (c : Letter) (S' S : St N) (j : Fin (N + 1))
    (hP : (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ (sortedSel S j : ℕ) % 2 = c.par ∧
      ∀ i, i ≠ j → sortedSel S' i = sortedSel S i) :
    (sortedSel S j : ℕ) ∈ movable S.1 ∧ hop S.1 (sortedSel S j) = S'.1 := by
  obtain ⟨h1, h2, h3⟩ := hP
  have hmem := sortedSel_mem S j
  have hnot : (sortedSel S j : ℕ) + 1 ∉ S.1 := by
    intro h
    obtain ⟨j', hj'⟩ := sel_exists S h
    have hne : j' ≠ j := by
      rintro rfl; omega
    have := h3 j' hne
    have h4 : sortedSel S' j' = sortedSel S' j := by
      apply Fin.ext
      rw [this]; simp only [Fin.val_inj] at *; omega
    exact hne ((sortedSel_strictMono S').injective h4)
  refine ⟨Finset.mem_filter.2 ⟨hmem, hnot⟩, ?_⟩
  ext x
  rw [mem_hop]
  constructor
  · rintro (rfl | ⟨hx1, hx2⟩)
    · rw [← h1]; exact sortedSel_mem S' j
    · obtain ⟨i, rfl⟩ := sel_exists S hx2
      have hij : i ≠ j := by rintro rfl; exact hx1 rfl
      rw [← congrArg Fin.val (h3 i hij)]; exact sortedSel_mem S' i
  · intro hx
    obtain ⟨i, rfl⟩ := sel_exists S' hx
    by_cases hij : i = j
    · subst hij; left; exact h1
    · right
      refine ⟨?_, ?_⟩
      · rw [congrArg Fin.val (h3 i hij)]
        intro h
        exact hij ((sortedSel_strictMono S).injective (Fin.ext h))
      · rw [congrArg Fin.val (h3 i hij)]; exact sortedSel_mem S i

/-- Conversely, the hop of the particle `f j` increments only the `j`-th sorted slot. -/
theorem sel_of_hop (S' S : St N) (j : Fin (N + 1)) (hmov : (sortedSel S j : ℕ) ∈ movable S.1)
    (hhop : hop S.1 (sortedSel S j) = S'.1) :
    (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ ∀ i, i ≠ j → sortedSel S' i = sortedSel S i := by
  have hnot : (sortedSel S j : ℕ) + 1 ∉ S.1 := (Finset.mem_filter.1 hmov).2
  set g : Fin (N + 1) → ℕ := Function.update (fun i ↦ (sortedSel S i : ℕ)) j (sortedSel S j + 1)
    with hg
  have hgj : g j = sortedSel S j + 1 := by simp [hg]
  have hgi : ∀ i, i ≠ j → g i = sortedSel S i := fun i hi ↦ by simp [hg, hi]
  have hmono : StrictMono g := by
    intro a b hab
    have hlt : (sortedSel S a : ℕ) < sortedSel S b := (sortedSel_strictMono S) hab
    by_cases ha : a = j
    · subst ha
      have hbj : b ≠ a := hab.ne'
      rw [hgj, hgi b hbj]
      have : (sortedSel S a : ℕ) + 1 ≠ sortedSel S b := fun h ↦ hnot (h ▸ sortedSel_mem S b)
      omega
    · by_cases hb : b = j
      · subst hb
        rw [hgj, hgi a ha]; omega
      · rw [hgi a ha, hgi b hb]; exact hlt
  have hvals : ∀ i, g i ∈ S'.1 := by
    intro i
    rw [← hhop, mem_hop]
    by_cases hi : i = j
    · subst hi; left; exact hgj
    · right
      rw [hgi i hi]
      exact ⟨fun h ↦ hi ((sortedSel_strictMono S).injective (Fin.ext h)), sortedSel_mem S i⟩
  have huniq := Finset.orderEmbOfFin_unique S'.card hvals hmono
  have hval : ∀ i, (sortedSel S' i : ℕ) = g i := fun i ↦ (congrFun huniq i).symm
  refine ⟨by rw [hval, hgj], fun i hi ↦ ?_⟩
  apply Fin.ext
  rw [hval, hgi i hi]


/-- The number of hop positions equals the number of particles hopping from `S` to `S'`. -/
theorem card_sel_hop (c : Letter) (S' S : St N) :
    (univ.filter fun j : Fin (N + 1) ↦
        (sortedSel S' j : ℕ) = sortedSel S j + 1 ∧ (sortedSel S j : ℕ) % 2 = c.par ∧
          ∀ i, i ≠ j → sortedSel S' i = sortedSel S i).card =
      ((movable S.1).filter fun s ↦ letterOf s = c ∧ hop S.1 s = S'.1).card := by
  refine Finset.card_bij (fun j _ ↦ (sortedSel S j : ℕ)) ?_ ?_ ?_
  · intro j hj
    have hP := (Finset.mem_filter.1 hj).2
    obtain ⟨h1, h2⟩ := hop_of_sel c S' S j hP
    exact Finset.mem_filter.2 ⟨h1, (letterOf_eq_iff _ _).2 hP.2.1, h2⟩
  · intro a _ b _ h
    exact (sortedSel_strictMono S).injective (Fin.ext h)
  · intro s hs
    obtain ⟨hmov, hl, hh⟩ := Finset.mem_filter.1 hs
    obtain ⟨j, rfl⟩ := sel_exists S (Finset.mem_filter.1 hmov).1
    obtain ⟨h1, h2⟩ := sel_of_hop S' S j hmov hh
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, (letterOf_eq_iff _ _).1 hl, h2⟩, rfl⟩


/-- The derivation induced by the shear generator of a letter is the hop operator of that
letter: `D_e` and `D_f` move one particle one slot to the right. -/
theorem phi_slotOf (c : Letter) : phi (slotOf N R c) = dop (N := N) R c := by
  ext S' S
  rw [phi_apply_slotOf, card_sel_hop]
  rfl

end phi

end SkewParityWord

