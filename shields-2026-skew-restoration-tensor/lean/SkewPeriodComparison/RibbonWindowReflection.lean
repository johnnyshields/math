-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/RibbonWindowReflection.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/RibbonWindowReflection.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/RibbonWindowReflection.lean (dependency closure of the cell admission)
import SkewPeriodComparison.RibbonWindowNecessity
import SkewPeriodComparison.ProbeEndpointWords

/-!
# Reflection of a two-window ribbon

Reflection exchanges the two boundary words and flags in `lem:oo-window-construction`.
-/

namespace SkewPeriodComparison

open Finset

/-- Reflection of cut positions in a window of length `N`. -/
def reflectCuts (N : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (N - ·)

private lemma reflectCuts_le (N : ℕ) (S : Finset ℕ) : ∀ x ∈ reflectCuts N S, x ≤ N := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_image.mp hx
  exact Nat.sub_le N y

private lemma reflectCuts_injOn {N : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ N) :
    Set.InjOn (N - ·) (S : Set ℕ) := by
  intro x hx y hy hxy
  have hx' := hS x (mem_coe.mp hx)
  have hy' := hS y (mem_coe.mp hy)
  change N - x = N - y at hxy
  omega

private lemma mem_reflectCuts_at {N x : ℕ} {S : Finset ℕ} (hx : x ≤ N)
    (hS : ∀ y ∈ S, y ≤ N) : N - x ∈ reflectCuts N S ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := mem_image.mp h
    have hy' := hS y hy
    have : y = x := by omega
    simpa [this] using hy
  · intro h
    exact mem_image.mpr ⟨x, h, rfl⟩

private lemma reflectCuts_involutive {N : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ N) :
    reflectCuts N (reflectCuts N S) = S := by
  unfold reflectCuts
  rw [image_image]
  ext x
  simp only [mem_image, Function.comp_apply]
  constructor
  · rintro ⟨y, hy, hey⟩
    have hy' := hS y hy
    have : y = x := by omega
    simpa [this] using hy
  · intro hx
    have := hS x hx
    exact ⟨x, hx, by omega⟩

private lemma reflectCuts_interior {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioo 0 N) :
    reflectCuts N S ⊆ Ioo 0 N := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨hy0, hyN⟩ := mem_Ioo.mp (hS hy)
  exact mem_Ioo.mpr ⟨by omega, by omega⟩

private lemma reflectCuts_ends (N : ℕ) (S : Finset ℕ) :
    reflectCuts N (insert 0 (insert N S)) = insert 0 (insert N (reflectCuts N S)) := by
  simp only [reflectCuts, image_insert, Nat.sub_zero, Nat.sub_self]
  exact insert_comm _ _ _

private def reflectPair (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - p.2, N - p.1)

private lemma consecPairs_reflect_mem {N : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ N)
    {p : ℕ × ℕ} (hp : p ∈ consecPairs S) : reflectPair N p ∈ consecPairs (reflectCuts N S) := by
  simp only [consecPairs, mem_filter, mem_product] at hp ⊢
  obtain ⟨⟨hx, hy⟩, hxy, hgap⟩ := hp
  have hx' := hS _ hx
  have hy' := hS _ hy
  refine ⟨⟨mem_image.mpr ⟨p.2, hy, rfl⟩, mem_image.mpr ⟨p.1, hx, rfl⟩⟩, ?_, ?_⟩
  · change N - p.2 < N - p.1
    omega
  · intro w hw hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    have hv' := hS v hv
    apply hgap v hv
    change N - p.2 < N - v ∧ N - v < N - p.1 at hb
    exact ⟨by omega, by omega⟩

private lemma bounds_consecPair {N : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ N)
    {p : ℕ × ℕ} (hp : p ∈ consecPairs S) : p.1 ≤ N ∧ p.2 ≤ N := by
  have h := mem_product.mp (mem_filter.mp hp).1
  exact ⟨hS _ h.1, hS _ h.2⟩

private lemma reflectPair_involutive {N : ℕ} {p : ℕ × ℕ} (h : p.1 ≤ N ∧ p.2 ≤ N) :
    reflectPair N (reflectPair N p) = p := by
  rcases p with ⟨x, y⟩
  simp only [reflectPair, Prod.mk.injEq] at *
  exact ⟨by omega, by omega⟩

private lemma chainProd_reflect {R : Type*} [CommRing R] {N : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ N) : chainProd (R := R) (reflectCuts N S) = chainProd S := by
  unfold chainProd
  symm
  refine prod_nbij' (reflectPair N) (reflectPair N) (fun _ hp => consecPairs_reflect_mem hS hp)
    ?_ (fun _ hp => reflectPair_involutive (bounds_consecPair hS hp))
    (fun _ hp => reflectPair_involutive (bounds_consecPair (reflectCuts_le N S) hp)) ?_
  · intro p hp
    simpa only [reflectCuts_involutive hS] using
      consecPairs_reflect_mem (reflectCuts_le N S) hp
  · intro p hp
    obtain ⟨hp1, hp2⟩ := bounds_consecPair hS hp
    have hd : ((p.2 : ℤ) - p.1) = ((N - p.1 : ℕ) : ℤ) - ((N - p.2 : ℕ) : ℤ) := by omega
    change hh (R := R) ((p.2 : ℤ) - p.1) =
      hh (((N - p.1 : ℕ) : ℤ) - ((N - p.2 : ℕ) : ℤ))
    rw [hd]

private lemma chainProd_reflect_ends {R : Type*} [CommRing R] {N : ℕ} {B : Finset ℕ}
    (hB : ∀ x ∈ B, x ≤ N) :
    chainProd (R := R) (insert 0 (insert N (reflectCuts N B))) =
      chainProd (insert 0 (insert N B)) := by
  rw [← reflectCuts_ends]
  apply chainProd_reflect
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact Nat.zero_le _
  rcases mem_insert.mp hx with rfl | hx
  · exact le_rfl
  · exact hB x hx

private lemma reflectCuts_powerset (N : ℕ) (S : Finset ℕ) :
    (reflectCuts N S).powerset = S.powerset.image (reflectCuts N) := powerset_image

/-- Reflecting all cuts preserves the top-normalized ribbon polynomial. -/
theorem ribbonPoly_reflectCuts {R : Type*} [CommRing R] {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ioo 0 N) : ribbonPoly (R := R) N (reflectCuts N S) = ribbonPoly N S := by
  have hle : ∀ x ∈ S, x ≤ N := fun _ hx => (mem_Ioo.mp (hS hx)).2.le
  have hinj : Set.InjOn (reflectCuts N) (S.powerset : Set (Finset ℕ)) :=
    image_injOn_powerset_of_injOn (reflectCuts_injOn hle)
  rw [ribbonPoly, ribbonPoly, reflectCuts_powerset, sum_image hinj]
  refine sum_congr rfl fun B hB => ?_
  have hBle := fun x hx => hle x (mem_powerset.mp hB hx)
  have hc : #(reflectCuts N B) = #B := card_image_of_injOn (reflectCuts_injOn hBle)
  rw [hc, chainProd_reflect_ends hBle]

private lemma least_outside (N : ℕ) (B A : Finset ℕ) :
    ∃ σ, (σ = N ∨ (σ ∈ B ∧ σ ∉ A)) ∧ ∀ x ∈ B, x ∉ A → σ ≤ x := by
  by_cases h : (B \ A).Nonempty
  · exact ⟨(B \ A).min' h, Or.inr (mem_sdiff.mp ((B \ A).min'_mem h)),
      fun x hx hxa => (B \ A).min'_le x (mem_sdiff.mpr ⟨hx, hxa⟩)⟩
  · exact ⟨N, Or.inl rfl, fun x hx hxa => (h ⟨x, mem_sdiff.mpr ⟨hx, hxa⟩⟩).elim⟩

private lemma greatest_outside (B C : Finset ℕ) :
    ∃ τ, (τ = 0 ∨ (τ ∈ B ∧ τ ∉ C)) ∧ ∀ x ∈ B, x ∉ C → x ≤ τ := by
  by_cases h : (B \ C).Nonempty
  · exact ⟨(B \ C).max' h, Or.inr (mem_sdiff.mp ((B \ C).max'_mem h)),
      fun x hx hxc => (B \ C).le_max' x (mem_sdiff.mpr ⟨hx, hxc⟩)⟩
  · exact ⟨0, Or.inl rfl, fun x hx hxc => (h ⟨x, mem_sdiff.mpr ⟨hx, hxc⟩⟩).elim⟩

private lemma retainedCoeff_reflect {R : Type*} [CommRing R] (Q θ : R) {N : ℕ} (hN : 0 < N)
    {A C B : Finset ℕ} (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) (hB : B ⊆ A ∪ C)
    (U V : Bool) :
    retainedCoeff Q θ N (reflectCuts N C) (reflectCuts N A) V U (reflectCuts N B) =
      retainedCoeff Q θ N A C U V B := by
  have hBI := hB.trans (union_subset hA hC)
  have hleA : ∀ x ∈ A, x ≤ N := fun _ hx => (mem_Ioo.mp (hA hx)).2.le
  have hleC : ∀ x ∈ C, x ≤ N := fun _ hx => (mem_Ioo.mp (hC hx)).2.le
  have hleB : ∀ x ∈ B, x ≤ N := fun _ hx => (mem_Ioo.mp (hBI hx)).2.le
  have hBr : reflectCuts N B ⊆ reflectCuts N C ∪ reflectCuts N A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rcases mem_union.mp (hB hy) with hyA | hyC
    · exact mem_union_right _ (mem_image.mpr ⟨y, hyA, rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨y, hyC, rfl⟩)
  obtain ⟨σ, hσ, hσmin⟩ := least_outside N B A
  obtain ⟨τ, hτ, hτmax⟩ := greatest_outside B C
  have hσN : σ ≤ N := by
    rcases hσ with rfl | h
    · exact le_rfl
    · exact hleB σ h.1
  have hτN : τ ≤ N := by
    rcases hτ with rfl | h
    · exact Nat.zero_le _
    · exact hleB τ h.1
  have hσr : N - τ = N ∨ (N - τ ∈ reflectCuts N B ∧ N - τ ∉ reflectCuts N C) := by
    rcases hτ with h | ⟨hB', hC'⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨(mem_reflectCuts_at hτN hleB).mpr hB',
        fun he => hC' ((mem_reflectCuts_at hτN hleC).mp he)⟩
  have hτr : N - σ = 0 ∨ (N - σ ∈ reflectCuts N B ∧ N - σ ∉ reflectCuts N A) := by
    rcases hσ with h | ⟨hB', hA'⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨(mem_reflectCuts_at hσN hleB).mpr hB',
        fun he => hA' ((mem_reflectCuts_at hσN hleA).mp he)⟩
  have hσrmin : ∀ x ∈ reflectCuts N B, x ∉ reflectCuts N C → N - τ ≤ x := by
    intro x hx hxc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have h := hτmax y hy (fun hc => hxc (mem_image.mpr ⟨y, hc, rfl⟩))
    omega
  have hτrmax : ∀ x ∈ reflectCuts N B, x ∉ reflectCuts N A → x ≤ N - σ := by
    intro x hx hxa
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have h := hσmin y hy (fun ha => hxa (mem_image.mpr ⟨y, ha, rfl⟩))
    omega
  rw [retainedCoeff_eq Q θ hN (reflectCuts_interior hC) (reflectCuts_interior hA) hBr V U
    hσr hσrmin hτr hτrmax, retainedCoeff_eq Q θ hN hA hC hB U V hσ hσmin hτ hτmax]
  simp only [show (N - σ < N - τ) ↔ τ < σ by omega,
    show (N - τ) - (N - σ) = σ - τ by omega,
    show (N - τ = N) ↔ τ = 0 by omega, show (N - σ = 0) ↔ σ = N by omega]
  split_ifs <;> ring

/-- `eq:oo-window-sum` is unchanged by reflecting the cuts and interchanging the two flags. -/
theorem windowSum_reflectCuts {R : Type*} [CommRing R] (Q θ : R) {N : ℕ} (hN : 0 < N)
    {A C : Finset ℕ} (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) (U V : Bool) :
    windowSum Q θ N (reflectCuts N C) (reflectCuts N A) V U = windowSum Q θ N A C U V := by
  have hI := union_subset hA hC
  have hle : ∀ x ∈ A ∪ C, x ≤ N := fun _ hx => (mem_Ioo.mp (hI hx)).2.le
  have hinj : Set.InjOn (reflectCuts N) ((A ∪ C).powerset : Set (Finset ℕ)) :=
    image_injOn_powerset_of_injOn (reflectCuts_injOn hle)
  have hU : reflectCuts N C ∪ reflectCuts N A = reflectCuts N (A ∪ C) := by
    simp [reflectCuts, image_union, union_comm]
  rw [windowSum_eq_sum_retained Q θ hN (reflectCuts_interior hC) (reflectCuts_interior hA),
    windowSum_eq_sum_retained Q θ hN hA hC, hU, reflectCuts_powerset,
    sum_image hinj]
  refine sum_congr rfl fun B hB => ?_
  have hB' := mem_powerset.mp hB
  have hBle := fun x hx => hle x (hB' hx)
  have hc : #(reflectCuts N B) = #B := card_image_of_injOn (reflectCuts_injOn hBle)
  rw [hc, retainedCoeff_reflect Q θ hN hA hC hB' U V, chainProd_reflect_ends hBle]

private lemma reflectCuts_erase {N x : ℕ} {S : Finset ℕ}
    (hS : ∀ y ∈ S, y ≤ N) (hx : x ≤ N) :
    reflectCuts N (S.erase x) = (reflectCuts N S).erase (N - x) := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyx, hyS⟩ := mem_erase.mp hy
    have hyN := hS y hyS
    exact mem_erase.mpr ⟨by omega, mem_image.mpr ⟨y, hyS, rfl⟩⟩
  · intro hz
    obtain ⟨hzx, hzS⟩ := mem_erase.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hzS
    exact mem_image.mpr ⟨y, mem_erase.mpr ⟨fun he => hzx (congrArg (N - ·) he), hy⟩, rfl⟩

private lemma last_eq_reflect_of_first_eq {a m : ℕ} {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 (a + m)) (hC : C ⊆ Ioo 0 (a + m))
    (hFirst : A ∩ Ioo 0 m = C ∩ Ioo 0 m) :
    reflectCuts (a + m) C ∩ Ioo a (a + m) = reflectCuts (a + m) A ∩ Ioo a (a + m) := by
  ext x
  by_cases hx : x ∈ Ioo a (a + m)
  · obtain ⟨hax, hxN⟩ := mem_Ioo.mp hx
    have hxi : a + m - x ∈ Ioo 0 m := mem_Ioo.mpr ⟨by omega, by omega⟩
    have hix : a + m - (a + m - x) = x := by omega
    have hAc := mem_reflectCuts_at (x := a + m - x) (S := A) (Nat.sub_le _ _)
      (fun _ hy => (mem_Ioo.mp (hA hy)).2.le)
    have hCc := mem_reflectCuts_at (x := a + m - x) (S := C) (Nat.sub_le _ _)
      (fun _ hy => (mem_Ioo.mp (hC hy)).2.le)
    rw [hix] at hAc hCc
    have hi : a + m - x ∈ A ∩ Ioo 0 m ↔ a + m - x ∈ C ∩ Ioo 0 m := by rw [hFirst]
    simpa only [mem_inter, hx, and_true, hAc, hCc] using
      (show a + m - x ∈ C ↔ a + m - x ∈ A from by simpa [hxi] using hi.symm)
  · simp [hx]

/-- The corrected last-end polynomial, with its optional cut at `m` recorded by `e`. -/
theorem windowSum_last_end {R : Type*} [CommRing R] (Q θ : R) {a m : ℕ}
    (ha : 0 < a) (hm : 0 < m) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 (a + m)) (hCA : C = A.erase m) (U : Bool) {e : Bool}
    (he : m ∈ A ↔ e = true) :
    windowSum Q θ (a + m) A C U false -
        (m * Q + (1 - (e.toNat : R)) * θ) • ribbonPoly (a + m) C =
      (a * Q + ((e.toNat : R) - U.toNat) * θ) • ribbonPoly (a + m) A := by
  have hC : C ⊆ Ioo 0 (a + m) := hCA ▸ (erase_subset _ _).trans hA
  have hN : 0 < a + m := by omega
  have hAl : ∀ x ∈ A, x ≤ a + m := fun _ hx => (mem_Ioo.mp (hA hx)).2.le
  have hre := mem_reflectCuts_at (x := m) (by omega : m ≤ a + m) hAl
  rw [Nat.add_sub_cancel] at hre
  have hrel : reflectCuts (a + m) C = (reflectCuts (a + m) A).erase a := by
    rw [hCA, reflectCuts_erase hAl (by omega), Nat.add_sub_cancel]
  have h := windowSum_one_end Q θ ha hm (reflectCuts_interior hA) hrel U (hre.trans he)
  simpa only [windowSum_reflectCuts Q θ hN hA hC, ribbonPoly_reflectCuts hA,
    ribbonPoly_reflectCuts hC] using h

/-- `lem:oo-window-construction`, recognition at a unique last minimal end. The first
boundary words agree literally, but the starting seam of `A` is optional. -/
theorem windowSum_last_end_recognition {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q)
    {a m : ℕ} (hm : 0 < m) (hma : m < a) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 (a + m)) (hC : C ⊆ Ioo 0 (a + m)) (hmC : m ∉ C)
    (hFirst : A ∩ Ioo 0 m = C ∩ Ioo 0 m) {U e : Bool} (he : m ∈ A ↔ e = true)
    (h : WindowTopIntegral ((a : ℝ) * Q + ((e.toNat : ℝ) - U.toNat) * θ)
      (windowSum Q θ (a + m) A C U false -
        ((m : ℝ) * Q + (1 - (e.toNat : ℝ)) * θ) • ribbonPoly (a + m) C)) :
    C = A.erase m ∧
      windowSum Q θ (a + m) A C U false -
          ((m : ℝ) * Q + (1 - (e.toNat : ℝ)) * θ) • ribbonPoly (a + m) C =
        ((a : ℝ) * Q + ((e.toNat : ℝ) - U.toNat) * θ) • ribbonPoly (a + m) A := by
  have hN : 0 < a + m := by omega
  have hAl : ∀ x ∈ A, x ≤ a + m := fun _ hx => (mem_Ioo.mp (hA hx)).2.le
  have hCl : ∀ x ∈ C, x ≤ a + m := fun _ hx => (mem_Ioo.mp (hC hx)).2.le
  have hmN : m ≤ a + m := by omega
  have hre := mem_reflectCuts_at hmN hAl
  have hrm := mem_reflectCuts_at hmN hCl
  rw [Nat.add_sub_cancel] at hre hrm
  have hCr : a ∉ reflectCuts (a + m) C := fun hx => hmC (hrm.mp hx)
  have hi : WindowTopIntegral ((a : ℝ) * Q + ((e.toNat : ℝ) - U.toNat) * θ)
      (windowSum Q θ (a + m) (reflectCuts (a + m) C) (reflectCuts (a + m) A) false U -
        ((m : ℝ) * Q + (1 - (e.toNat : ℝ)) * θ) • ribbonPoly (a + m) (reflectCuts (a + m) C)) := by
    simpa only [windowSum_reflectCuts Q θ hN hA hC, ribbonPoly_reflectCuts hC] using h
  have hrel := windowSum_one_end_cut_eq_of_topIntegral hθ hθQ hm hma
    (reflectCuts_interior hC) (reflectCuts_interior hA) hCr
    (last_eq_reflect_of_first_eq hA hC hFirst) (hre.trans he) hi
  have hCA := congrArg (reflectCuts (a + m)) hrel
  rw [reflectCuts_involutive hCl, reflectCuts_erase (reflectCuts_le _ _) (by omega),
    reflectCuts_involutive hAl, show a + m - a = m by omega] at hCA
  exact ⟨hCA, windowSum_last_end Q θ (by omega) hm hA hCA U he⟩

private lemma map_hh {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℤ) :
    MvPolynomial.map f (hh k) = hh k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [hh, hk]
  · simp
  · simp [hh, hk.ne', hk.not_gt]

private lemma map_ribbonPoly {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (N : ℕ) (A : Finset ℕ) :
    MvPolynomial.map f (ribbonPoly N A) = ribbonPoly N A := by
  simp [ribbonPoly, chainProd, map_sum, map_prod, map_hh]

/-- The full top-integrality criterion for a unique last minimal end. -/
theorem windowSum_last_end_topIntegral_iff {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q)
    {a m : ℕ} (hm : 0 < m) (hma : m < a) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 (a + m)) (hC : C ⊆ Ioo 0 (a + m)) (hmC : m ∉ C)
    (hFirst : A ∩ Ioo 0 m = C ∩ Ioo 0 m) {U e : Bool} (he : m ∈ A ↔ e = true) :
    WindowTopIntegral ((a : ℝ) * Q + ((e.toNat : ℝ) - U.toNat) * θ)
      (windowSum Q θ (a + m) A C U false -
        ((m : ℝ) * Q + (1 - (e.toNat : ℝ)) * θ) • ribbonPoly (a + m) C) ↔ C = A.erase m := by
  refine ⟨fun h => (windowSum_last_end_recognition hθ hθQ hm hma hA hC hmC hFirst he h).1, ?_⟩
  intro hCA
  refine ⟨ribbonPoly (a + m) A, ?_⟩
  rw [windowSum_last_end Q θ (by omega) hm hA hCA U he, map_ribbonPoly,
    MvPolynomial.smul_eq_C_mul]

section Realization

open SkewRibbonCoarsenings (IsParts cutsParts cutsParts_spec partsCuts ribbonLam ribbonMu
  ribbonMu_le_ribbonLam ribbon_overlap ribbon_rowLen_sub rowLen_ydOfFun_of_le pSum pSum_zero
  pSum_length hgen)

private lemma card_ribbon_cells {β : List ℕ} (hβ : IsParts β) :
    #(Shields.skewCells (ribbonLam β) (ribbonMu β)) = β.sum := by
  let row (u : ℕ) : Finset (ℕ × ℕ) :=
    {u} ×ˢ Ico ((ribbonMu β).rowLen u) ((ribbonLam β).rowLen u)
  have hrows : Shields.skewCells (ribbonLam β) (ribbonMu β) =
      (range β.length).biUnion row := by
    ext ⟨u, v⟩
    simp only [Shields.skewCells, mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      mem_biUnion, mem_range, row, mem_product, mem_singleton, mem_Ico]
    constructor
    · rintro ⟨hv, hμ⟩
      have hu : u < β.length := by
        by_contra h
        have he : (ribbonLam β).rowLen u = 0 := by
          unfold ribbonLam
          exact rowLen_ydOfFun_of_le (by omega)
        omega
      exact ⟨u, hu, rfl, by omega, hv⟩
    · rintro ⟨i, hi, hui, hlo, hhi⟩
      subst i
      exact ⟨hhi, by omega⟩
  have hdis : ((range β.length : Finset ℕ) : Set ℕ).PairwiseDisjoint row := by
    intro i _ j _ hij
    change Disjoint (row i) (row j)
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hi hj
    simp only [row, mem_product, mem_singleton] at hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hp : Monotone (pSum β) := by
    intro i j hij
    have he := congrArg List.sum (List.take_append_drop i (β.take j))
    simp only [List.sum_append, List.take_take, Nat.min_eq_left hij] at he
    change (β.take i).sum ≤ (β.take j).sum
    omega
  rw [hrows, card_biUnion hdis]
  calc
    _ = ∑ u ∈ range β.length, (pSum β (u + 1) - pSum β u) := by
      refine sum_congr rfl fun u hu => ?_
      simp only [row, card_product, card_singleton, one_mul, Nat.card_Ico]
      exact ribbon_rowLen_sub hβ (mem_range.mp hu)
    _ = β.sum := by rw [sum_range_tsub hp, pSum_length, pSum_zero, Nat.sub_zero]

/-- Each normalized cut polynomial is the signed Jacobi--Trudi polynomial of an actual
size-`N` ribbon. Its rows have the specified cuts and consecutive rows share one column. -/
theorem ribbonPoly_realized {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ⊆ Ioo 0 N) :
    ∃ β : List ℕ, IsParts β ∧ β.sum = N ∧ partsCuts β = S ∧
      ribbonMu β ≤ ribbonLam β ∧ #(Shields.skewCells (ribbonLam β) (ribbonMu β)) = N ∧
      (∀ u, u + 1 < β.length →
        (ribbonLam β).rowLen (u + 1) = (ribbonMu β).rowLen u + 1) ∧
      ribbonPoly (R := ℝ) N S = (-1) ^ #S *
        MvPolynomial.rename (fun j : ℕ+ => (j : ℕ))
          (MvPolynomial.map (Int.castRingHom ℝ)
            (Shields.jacobiTrudiDet hgen (ribbonLam β) (ribbonMu β) β.length)) := by
  let β := cutsParts N S
  obtain ⟨hβ, hsize, hcuts⟩ := cutsParts_spec hS
  refine ⟨β, hβ, hsize, hcuts, ribbonMu_le_ribbonLam hβ,
    (card_ribbon_cells hβ).trans hsize, fun _ hu => ribbon_overlap hβ hu, ?_⟩
  let f : ℚ →+* ℝ := algebraMap ℚ ℝ
  have he := congrArg (MvPolynomial.map f) (ribbonPoly_eq_rename_probeMonicRibbon hN hS)
  simp only [map_ribbonPoly, probeMonicRibbon, map_mul, map_pow, map_neg, map_one,
    MvPolynomial.map_rename, MvPolynomial.map_map] at he
  rw [show f.comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from Subsingleton.elim _ _] at he
  simpa only [SkewRibbonCoarsenings.ribbon, SkewRibbonCoarsenings.ribbonParts, β] using he

end Realization

end SkewPeriodComparison
