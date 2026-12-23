/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PrefixSquare
import SkewRestorationBash.Exit.CutForestTransport

/-!
# The cuts of a weighted prefix power

A weak cap is a proper forest, and its physical coframe is the initial coframe `srcR` of its lists.
The positive-multiplicity cut transport therefore gives every actual cap in a weighted prefix
power its square cut before `m` (the first step of `a26prefix:native-power`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewRibbonPeriod.Response
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe (letterOf)

/-- A weak cap is a proper forest. -/
def weakCapForest {r : ℕ} (B : WeakCap r) : ProperForest r where
  I := B.X
  C := B.Y
  hI := B.X_anti
  hC := B.Y_anti
  hle := B.Y_le
  hpos := B.Y_pos

theorem letterOf_physical_eq (m : ℤ) :
    letterOf physicalCoframeLetters m = iota (hh m) := by
  unfold letterOf hh physicalCoframeLetters iota
  split_ifs with h
  · exact (map_zero _).symm
  · rfl

/-- The physical coframe of a weak cap is the initial coframe of its lists. -/
theorem weakCapPhysicalCoframe_eq_srcR {r : ℕ} (B : WeakCap r) :
    weakCapPhysicalCoframe B = srcR B.X B.Y := by
  unfold weakCapPhysicalCoframe srcR srcU srcB srcMat
  simp only [letterOf_physical_eq]
  have e : (fun i j => iota (hh (B.X i - B.Y j))) = (jtMatrix B.X B.Y).map iota := rfl
  simp only [e]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply, map_neg]
  ring

/-- **The cuts of `a26prefix:native-power`.**  Weak caps `B_i` with positive weights `λ_i`, and a
reference cap supported below `m`, whose coframes obey the weighted prefix power
`∏ g_i^{λ_i} = g_0^Λ` modulo `z^m`: every `B_i` has its square cut before `m`, that is, its rows
`≤ m − 1` are its columns `≤ m − 1`. -/
theorem weak_cap_power_cuts {ι : Type*} [Fintype ι] {r : ι → ℕ} (B : ∀ i, WeakCap (r i))
    {r₀ : ℕ} (B₀ : WeakCap r₀) (lam : ι → ℕ) (hlam : ∀ i, 0 < lam i) (m : ℕ) (hbd : ∀ j, B₀.X j < (m : ℤ))
    (hobs : ∀ k < m,
      (∏ i, (weakCapPhysicalCoframe (B i)) ^ lam i).coeff k =
        (weakCapPhysicalCoframe B₀ ^ (∑ i, lam i)).coeff k) :
    ∀ i j, (B i).X j ≤ (m : ℤ) - 1 ↔ (B i).Y j ≤ (m : ℤ) - 1 := by
  classical
  let κ := Σ i, Fin (lam i)
  let F : ∀ k : κ, ProperForest (r k.1) := fun k => weakCapForest (B k.1)
  let G : Fin (∑ i, lam i) → ProperForest r₀ := fun _ => weakCapForest B₀
  let N : ℤ := 1 + ∑ i, ∑ j, |(B i).X j|
  have hN : ∀ (k : κ) (j : Fin (r k.1)), (F k).I j < N := by
    intro k j
    have h1 : |(B k.1).X j| ≤ ∑ j', |(B k.1).X j'| :=
      Finset.single_le_sum (f := fun j' => |(B k.1).X j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j', |(B k.1).X j'| ≤ ∑ i, ∑ j', |(B i).X j'| :=
      Finset.single_le_sum (f := fun i => ∑ j', |(B i).X j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k.1)
    have h3 := le_abs_self ((B k.1).X j)
    show (B k.1).X j < N
    omega
  have hcut := forest_family_cuts (n := fun k : κ => r k.1) F G (c := (m : ℤ) - 1) (N := N) hN
    (fun l i => by
      have h1 := hbd i
      have h2 := B₀.Y_le i
      show B₀.X i ≤ (m : ℤ) - 1 ↔ B₀.Y i ≤ (m : ℤ) - 1
      constructor <;> intro _ <;> omega)
    (fun t ht => by
      have hk : t < m := by omega
      have h := hobs t hk
      have e1 : (∏ k : κ, srcR (F k).I (F k).C) =
          ∏ i, (weakCapPhysicalCoframe (B i)) ^ lam i := by
        rw [Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hy : ∀ y : Fin (lam i), srcR (F ⟨i, y⟩).I (F ⟨i, y⟩).C =
            weakCapPhysicalCoframe (B i) := fun y => (weakCapPhysicalCoframe_eq_srcR (B i)).symm
        rw [Finset.prod_congr rfl fun y _ => hy y, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have e2 : (∏ l : Fin (∑ i, lam i), srcR (G l).I (G l).C) =
          weakCapPhysicalCoframe B₀ ^ (∑ i, lam i) := by
        have hy : ∀ l : Fin (∑ i, lam i), srcR (G l).I (G l).C = weakCapPhysicalCoframe B₀ :=
          fun l => (weakCapPhysicalCoframe_eq_srcR B₀).symm
        rw [Finset.prod_congr rfl fun l _ => hy l, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [e1, e2]
      exact h)
  intro i j
  exact hcut ⟨i, ⟨0, hlam i⟩⟩ j

end SkewRestorationBash
