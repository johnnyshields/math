/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CutForestTransport
import SkewRestorationBash.Exit.SingleBandForest

/-!
# Sorted-list and set forms of a proper weak forest are the same data

A proper weak forest is a pair of finite sets of rows and columns with equally many elements,
every column positive, and nonnegative height at every seat (columns minus rows up to the seat).
Sorted in decreasing order the two sets give a `ProperForest`; conversely the images of the two
sorted lists of a `ProperForest` form such a pair of sets.  The height is `PeriodBand.height`.
-/

namespace SkewRestorationBash

/-- The height of a pair of integer position sets at a seat: columns minus rows up to the seat. -/
def forestHeight (R C : Finset ℤ) (x : ℤ) : ℤ :=
  ((C.filter (· ≤ x)).card : ℤ) - (R.filter (· ≤ x)).card

/-- `PeriodBand.height` of natural position sets is the height of their integer images. -/
theorem periodBand_height_eq (R C : Finset ℕ) (x : ℕ) :
    PeriodBand.height R C x =
      forestHeight (R.image (fun a : ℕ => (a : ℤ))) (C.image (fun a : ℕ => (a : ℤ))) x := by
  have hinj : Function.Injective (fun a : ℕ => (a : ℤ)) := Nat.cast_injective
  have h : ∀ S : Finset ℕ, ((S.image (fun a : ℕ => (a : ℤ))).filter (· ≤ (x : ℤ))).card =
      (S.filter (· ≤ x)).card := by
    intro S
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 1
    ext a
    simp
  unfold PeriodBand.height forestHeight
  rw [h R, h C]

/-- The rows and columns of a proper forest, as sets. -/
def ProperForest.rowSet {n : ℕ} (F : ProperForest n) : Finset ℤ := Finset.univ.image F.I
/-- The columns of a proper forest, as a set. -/
def ProperForest.colSet {n : ℕ} (F : ProperForest n) : Finset ℤ := Finset.univ.image F.C

/-- A proper forest gives equally many rows and columns, positive columns, and nonnegative
height at every seat. -/
theorem ProperForest.set_form {n : ℕ} (F : ProperForest n) :
    F.rowSet.card = n ∧ F.colSet.card = n ∧ (∀ c ∈ F.colSet, 0 < c) ∧
      ∀ x, 0 ≤ forestHeight F.rowSet F.colSet x := by
  classical
  have hcard (f : Fin n → ℤ) (hf : StrictAnti f) :
      (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf.injective]; simp
  have hfilt (f : Fin n → ℤ) (hf : StrictAnti f) (x : ℤ) :
      ((Finset.univ.image f).filter (· ≤ x)).card = (Finset.univ.filter fun i => f i ≤ x).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  refine ⟨hcard _ F.hI, hcard _ F.hC, ?_, fun x => ?_⟩
  · intro c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
    exact F.hpos j
  · unfold forestHeight ProperForest.rowSet ProperForest.colSet
    rw [hfilt _ F.hI, hfilt _ F.hC]
    have : (Finset.univ.filter fun i => F.I i ≤ x).card ≤
        (Finset.univ.filter fun i => F.C i ≤ x).card :=
      Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (F.hle i).trans hi
    omega

/-- Conversely, a pair of finite position sets with equally many elements, positive columns and
nonnegative height at every seat is the pair of sets of a proper forest. -/
theorem exists_properForest_of_sets {R C : Finset ℤ} {n : ℕ} (hR : R.card = n)
    (hC : C.card = n) (hpos : ∀ c ∈ C, 0 < c) (hh : ∀ x, 0 ≤ forestHeight R C x) :
    ∃ F : ProperForest n, F.rowSet = R ∧ F.colSet = C := by
  classical
  let eR := R.orderEmbOfFin hR
  let eC := C.orderEmbOfFin hC
  have key : ∀ k : Fin n, eC k ≤ eR k := by
    intro k
    by_contra hlt
    rw [not_le] at hlt
    have h1 : k.val + 1 ≤ (R.filter (· ≤ eR k)).card := by
      have hsub : (Finset.Iic k).image eR ⊆ R.filter (· ≤ eR k) := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem R hR j,
          eR.monotone (Finset.mem_Iic.mp hj)⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ eR.injective, Fin.card_Iic] at this
    have h2 : (C.filter (· ≤ eR k)).card ≤ k.val := by
      have hsub : C.filter (· ≤ eR k) ⊆ (Finset.Iio k).image eC := by
        intro y hy
        obtain ⟨hyC, hyx⟩ := Finset.mem_filter.mp hy
        have hrange : y ∈ Set.range eC := by
          rw [Finset.range_orderEmbOfFin]; exact hyC
        obtain ⟨j, rfl⟩ := hrange
        refine Finset.mem_image.mpr ⟨j, Finset.mem_Iio.mpr ?_, rfl⟩
        by_contra hjk
        rw [not_lt] at hjk
        exact absurd (lt_of_le_of_lt hyx hlt) (not_lt.mpr (eC.monotone hjk))
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ eC.injective, Fin.card_Iio] at this
    have := hh (eR k)
    unfold forestHeight at this
    omega
  let F : ProperForest n :=
    { I := fun i => eR (Fin.rev i)
      C := fun i => eC (Fin.rev i)
      hI := fun a b h => eR.strictMono (Fin.rev_lt_rev.mpr h)
      hC := fun a b h => eC.strictMono (Fin.rev_lt_rev.mpr h)
      hle := fun i => key _
      hpos := fun j => hpos _ (Finset.orderEmbOfFin_mem C hC _) }
  refine ⟨F, ?_, ?_⟩
  · ext y
    simp only [ProperForest.rowSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem R hR _
    · intro hy
      have hrange : y ∈ Set.range eR := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨j, rfl⟩ := hrange
      exact ⟨Fin.rev j, by simp [F]⟩
  · ext y
    simp only [ProperForest.colSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem C hC _
    · intro hy
      have hrange : y ∈ Set.range eC := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨j, rfl⟩ := hrange
      exact ⟨Fin.rev j, by simp [F]⟩

/-- A proper forest is determined by its two sets. -/
theorem ProperForest.eq_of_sets {n : ℕ} {F G : ProperForest n} (hr : F.rowSet = G.rowSet)
    (hc : F.colSet = G.colSet) : F.I = G.I ∧ F.C = G.C := by
  classical
  have key (f g : Fin n → ℤ) (hf : StrictAnti f) (hg : StrictAnti g)
      (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
    have hcard : (Finset.univ.image f).card = n := by
      rw [Finset.card_image_of_injective _ hf.injective]; simp
    have hf' : (f ∘ Fin.rev) = (Finset.univ.image f).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard
        (fun x => Finset.mem_image.mpr ⟨Fin.rev x, Finset.mem_univ _, rfl⟩)
        (fun a b hab => hf (Fin.rev_lt_rev.mpr hab))
    have hg' : (g ∘ Fin.rev) = (Finset.univ.image f).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard
        (fun x => by
          rw [h]; exact Finset.mem_image.mpr ⟨Fin.rev x, Finset.mem_univ _, rfl⟩)
        (fun a b hab => hg (Fin.rev_lt_rev.mpr hab))
    funext i
    have := congrFun (hf'.trans hg'.symm) (Fin.rev i)
    simpa using this
  exact ⟨key _ _ F.hI G.hI hr, key _ _ F.hC G.hC hc⟩

end SkewRestorationBash
