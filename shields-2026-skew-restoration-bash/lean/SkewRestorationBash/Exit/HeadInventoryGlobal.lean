/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleInventoryFinal

/-!
# The global head inventory and the confined candidates per band

`hi:head-inventory`.  The original corner product fixes the multiset of the positive head wholes
of greatest span across the full exterior band sequences.  Here the global statement is obtained
from the current-grid statement at every grid, since admission of the preceding bands at the last
grid is admission at every earlier grid.  The count of confined candidates per band is a finite
cardinality: the labels \(\mathsf L_0\), \(\mathsf L_q\) for \(q\in C\cap[1,w]\), and
\(\mathsf H_q\) for \(q\in[0,w]\setminus I\) number \(w+2\) when the baseline height vanishes at
\(w\).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Admission of the preceding bands at a grid implies admission at every earlier grid. -/
theorem BandsAdmitted.mono {p : ℕ} {H : Diagram} {j j' : ℕ} (h : BandsAdmitted p H j)
    (hj : j' ≤ j) : BandsAdmitted p H j' :=
  ⟨h.1, fun m hm hm' => h.2 m hm (lt_of_lt_of_le hm' hj)⟩

theorem Admitted.mono {ω : MarkedInner} {j j' : ℕ} {F H : Diagram} (h : Admitted ω j F H)
    (hj : j' ≤ j) : Admitted ω j' F H :=
  ⟨h.1.mono hj, h.2.1.mono hj, h.2.2.1.mono hj, h.2.2.2.mono hj⟩

open Classical in
/-- The greatest current-head span over the grids `0, …, J`, across both ends. -/
noncomputable def globalHeadSpan (ω : MarkedInner) (H : Diagram) (J : ℕ) : ℕ :=
  (Finset.range (J + 1)).sup (bothEndsSpan ω H)

open Classical in
/-- The wholes, with multiplicity, of the heads of greatest span over the grids `0, …, J`, across
both ends. -/
noncomputable def globalHeadWholes (ω : MarkedInner) (H : Diagram) (J : ℕ) : Multiset Lambda :=
  ((Finset.range (J + 1)).filter fun j => bothEndsSpan ω H j = globalHeadSpan ω H J).val.bind
    (bothEndsWholes ω H)

/-- **The global head inventory** (`hi:head-inventory`, global statement).  For two connected
parents with the same original whole whose complete bands before the grid `J` are admitted, the
greatest head span over all grids up to `J`, across both ends, and the multiset of the whole
functions of the heads attaining it, with multiplicity, agree. -/
theorem globalHeadInventory (ω : MarkedInner) (J : ℕ) {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H) (hAdm : Admitted ω J F H) :
    globalHeadSpan ω F J = globalHeadSpan ω H J ∧
      globalHeadWholes ω F J = globalHeadWholes ω H J := by
  classical
  have hj : ∀ j ≤ J, bothEndsSpan ω F j = bothEndsSpan ω H j ∧
      bothEndsWholes ω F j = bothEndsWholes ω H j := fun j hjJ =>
    currentHeadInventory ω j F H hF hH hS (hAdm.mono hjJ)
  have hspan : globalHeadSpan ω F J = globalHeadSpan ω H J := by
    unfold globalHeadSpan
    exact Finset.sup_congr rfl fun j hjr => (hj j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr))).1
  refine ⟨hspan, ?_⟩
  unfold globalHeadWholes
  rw [hspan]
  have hfilt : (Finset.range (J + 1)).filter (fun j => bothEndsSpan ω F j = globalHeadSpan ω H J) =
      (Finset.range (J + 1)).filter (fun j => bothEndsSpan ω H j = globalHeadSpan ω H J) := by
    apply Finset.filter_congr
    intro j hjr
    rw [(hj j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr))).1]
  rw [hfilt]
  apply Multiset.bind_congr
  intro j hjm
  have := Finset.mem_val.mp hjm
  have hjr := (Finset.mem_filter.mp this).1
  exact (hj j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr))).2

open Classical in
/-- The confined candidate labels of a band: `L_0 = (I, C)`, `L_q = (I, (C ∖ {q}) ∪ {0})` for
`q ∈ C ∩ [1, w]`, and `H_q = (I ∪ {q}, C ∪ {0})` for `q ∈ [0, w] ∖ I`. -/
noncomputable def confinedLabels (w : ℕ) (I C : Finset ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  insert (I, C)
    (((C ∩ Finset.Icc 1 w).image fun q => (I, insert 0 (C.erase q))) ∪
      ((Finset.Icc 0 w \ I).image fun q => (insert q I, insert 0 C)))

/-- The confined candidates lie in the band spectrum. -/
theorem confinedLabels_subset_spectrum {p w : ℕ} (hw : w < p) {I C : Finset ℕ}
    {b : Finset ℕ × Finset ℕ} (hb : b ∈ confinedLabels w I C) : b ∈ bandSpectrum p I C := by
  classical
  unfold confinedLabels at hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact Or.inl (Or.inl rfl)
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    exact Or.inl (Or.inr ⟨q, (Finset.mem_inter.mp hq).1, rfl⟩)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    have h := Finset.mem_sdiff.mp hq
    exact Or.inr ⟨q, by have := (Finset.mem_Icc.mp h.1).2; omega, h.2, rfl⟩

/-- **The confined candidates per band** (`hi:head-inventory`): with baseline lists in `[1, ∞)`
and baseline height zero at `w`, there are exactly `w + 2` confined candidate labels. -/
theorem confinedLabels_card {w : ℕ} {I C : Finset ℕ} (hI : ∀ x ∈ I, 1 ≤ x)
    (hC : ∀ x ∈ C, 1 ≤ x) (hh : PeriodBand.height I C w = 0) :
    (confinedLabels w I C).card = w + 2 := by
  classical
  have h0I : 0 ∉ I := fun h => by have := hI 0 h; omega
  have h0C : 0 ∉ C := fun h => by have := hC 0 h; omega
  have hCw : C ∩ Finset.Icc 1 w = C.filter (· ≤ w) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hC x h1, h2⟩
  have hIw : I ∩ Finset.Icc 0 w = I.filter (· ≤ w) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.zero_le _, h2⟩
  have hcard : (C.filter (· ≤ w)).card = (I.filter (· ≤ w)).card := by
    unfold PeriodBand.height at hh; omega
  have hinjf : Set.InjOn (fun q => (I, insert 0 (C.erase q))) ↑(C ∩ Finset.Icc 1 w) := by
    intro q hq q' hq' he
    have hc : insert 0 (C.erase q) = insert 0 (C.erase q') := congrArg Prod.snd he
    have hq'C := (Finset.mem_inter.mp hq').1
    have hq'1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hq').2).1
    by_contra hne
    have hmem : q' ∈ insert 0 (C.erase q) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hq'C⟩)
    rw [hc] at hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · omega
    · exact (Finset.mem_erase.mp h).1 rfl
  have hinjg : Set.InjOn (fun q => (insert q I, insert 0 C)) ↑(Finset.Icc 0 w \ I) := by
    intro q hq q' hq' he
    have hr : insert q I = insert q' I := congrArg Prod.fst he
    have hqI := (Finset.mem_sdiff.mp hq).2
    have hq'I := (Finset.mem_sdiff.mp hq').2
    by_contra hne
    have : q ∈ insert q' I := hr ▸ Finset.mem_insert_self q I
    rcases Finset.mem_insert.mp this with h | h
    · exact hne h
    · exact hqI h
  have hdisj : Disjoint ((C ∩ Finset.Icc 1 w).image fun q => (I, insert 0 (C.erase q)))
      ((Finset.Icc 0 w \ I).image fun q => (insert q I, insert 0 C)) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨q', hq', he⟩ := Finset.mem_image.mp hb2
    have hr : insert q' I = I := congrArg Prod.fst he
    have : q' ∈ I := hr ▸ Finset.mem_insert_self q' I
    exact (Finset.mem_sdiff.mp hq').2 this
  have hnot : (I, C) ∉ ((C ∩ Finset.Icc 1 w).image fun q => (I, insert 0 (C.erase q))) ∪
      ((Finset.Icc 0 w \ I).image fun q => (insert q I, insert 0 C)) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp h
      have hc : insert 0 (C.erase q) = C := congrArg Prod.snd he
      have : 0 ∈ C := hc ▸ Finset.mem_insert_self 0 _
      exact h0C this
    · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp h
      have hr : insert q I = I := congrArg Prod.fst he
      have : q ∈ I := hr ▸ Finset.mem_insert_self q I
      exact (Finset.mem_sdiff.mp hq).2 this
  unfold confinedLabels
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinjf, Finset.card_image_of_injOn hinjg, hCw]
  have hs := Finset.card_sdiff_add_card_inter (Finset.Icc 0 w) I
  rw [Finset.inter_comm, hIw] at hs
  simp only [Nat.card_Icc, Nat.sub_zero] at hs
  omega

end SkewRestorationBash
