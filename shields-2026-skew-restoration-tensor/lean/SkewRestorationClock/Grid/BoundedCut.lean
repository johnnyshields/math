/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BoundedCut.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Ribbon.CutTransfer

/-!
# The bounded crossing assertion of `lem:paired`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`lem:paired`): "More generally, fix a boundary and `d > 0`.  Suppose the paired sum
of `P` or of `𝒦` vanishes at all upper entries across the boundary of reach less than `d`, and
components of span at least `d` in either mate reading contribute zero at those entries.  Then no
component of span less than `d` crosses the boundary on the mate."

`ExtReadingBelow d i Q` says that every nonzero entry of `Q` across the boundary `i` of reach less
than `d` lies in a nonzero extreme entry of reach less than `d` whose inverse has `∂_{h_ℓ}`-derivative
one (the components of span at least `d` contribute zero).  `cut_of_sum_bounded`: if the paired
sum of two such readings vanishes at the crossing entries of reach less than `d`, each reading
vanishes there.  With `d > m` this is `cut_of_sum`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

variable {m : ℕ}

/-- Every nonzero entry across the boundary `i` of reach less than `d` lies in a nonzero extreme
entry of reach less than `d`, whose inverse has `∂_{h_ℓ}`-derivative one. -/
def ExtReadingBelow (d i : ℕ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < d → Q a b ≠ 0 →
    ∃ a₀ b₀ : Fin (m + 1), a₀ ≤ a ∧ b ≤ b₀ ∧ (b₀ : ℕ) - (a₀ : ℕ) < d ∧ Q a₀ b₀ ≠ 0 ∧
      ∃ ℓ : ℕ+, (ℓ : ℤ) = ((b₀ : Fin (m + 1)) : ℕ) - ((a₀ : Fin (m + 1)) : ℕ) ∧
        extendDer (letterDer ℓ) (Q a₀ b₀)⁻¹ = 1

/-- **The bounded crossing assertion.**  Two readings with `ExtReadingBelow d i` whose paired sum
vanishes at the entries across the boundary `i` of reach less than `d` both vanish there. -/
theorem cut_of_sum_bounded {Q₁ Q₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {d : ℕ} (i : ℕ)
    (h₁ : ExtReadingBelow d i Q₁) (h₂ : ExtReadingBelow d i Q₂)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < d →
      Q₁ a b + Q₂ a b = 0) :
    (∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < d → Q₁ a b = 0) ∧
      ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - (a : ℕ) < d → Q₂ a b = 0 := by
  classical
  let Qs : Bool → Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField := fun s => if s then Q₁ else Q₂
  have hext : ∀ s, ExtReadingBelow d i (Qs s) := by
    intro s; cases s
    · exact h₂
    · exact h₁
  have hsum' : ∀ (s : Bool) (a b : Fin (m + 1)), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - a < d →
      Qs s a b + Qs (!s) a b = 0 := by
    intro s a b ha hb hd
    cases s
    · simpa [Qs, add_comm] using hsum a b ha hb hd
    · simpa [Qs] using hsum a b ha hb hd
  have hz : ∀ (s : Bool) (a b : Fin (m + 1)), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) - a < d →
      Qs s a b = 0 := by
    by_contra hno
    push Not at hno
    let T : Finset (Bool × Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun x =>
      ((x.2.1 : Fin (m + 1)) : ℕ) < i ∧ i ≤ ((x.2.2 : Fin (m + 1)) : ℕ) ∧
        ((x.2.2 : Fin (m + 1)) : ℕ) - ((x.2.1 : Fin (m + 1)) : ℕ) < d ∧ Qs x.1 x.2.1 x.2.2 ≠ 0
    obtain ⟨s₀, a₀, b₀, ha₀, hb₀, hd₀, hne₀⟩ := hno
    have hT : T.Nonempty := ⟨(s₀, a₀, b₀), by simp [T, ha₀, hb₀, hd₀, hne₀]⟩
    obtain ⟨⟨s, a, b⟩, hmem, hmax⟩ := Finset.exists_max_image T
      (fun x => ((x.2.2 : Fin (m + 1)) : ℕ) - ((x.2.1 : Fin (m + 1)) : ℕ)) hT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨ha, hb, hdd, hne⟩ := hmem
    have key : ∀ t : Bool, Qs t a b ≠ 0 →
        ∃ ℓ : ℕ+, (ℓ : ℤ) = ((b : Fin (m + 1)) : ℕ) - ((a : Fin (m + 1)) : ℕ) ∧
          extendDer (letterDer ℓ) (Qs t a b)⁻¹ = 1 := by
      intro t ht
      obtain ⟨a₁, b₁, ha₁, hb₁, hd₁, hne₁, ℓ, hℓ, hD⟩ := hext t a b ha hb hdd ht
      have hmem₁ : (t, a₁, b₁) ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by have := Fin.le_def.mp ha₁; omega, by have := Fin.le_def.mp hb₁; omega, hd₁, hne₁⟩
      have := hmax _ hmem₁
      simp only at this
      have ea : a₁ = a := Fin.ext (by have := Fin.le_def.mp ha₁; have := Fin.le_def.mp hb₁; omega)
      have eb : b₁ = b := Fin.ext (by have := Fin.le_def.mp ha₁; have := Fin.le_def.mp hb₁; omega)
      subst ea eb
      exact ⟨ℓ, hℓ, hD⟩
    obtain ⟨ℓ, hℓ, hD⟩ := key s hne
    have hne' : Qs (!s) a b ≠ 0 := by
      intro h0
      have := hsum' s a b ha hb hdd
      rw [h0, add_zero] at this
      exact hne this
    obtain ⟨ℓ', hℓ', hD'⟩ := key (!s) hne'
    have hℓℓ : ℓ = ℓ' := PNat.coe_injective (Nat.cast_injective (R := ℤ) (by rw [hℓ, hℓ']))
    subst hℓℓ
    have hy : Qs (!s) a b = -Qs s a b := by
      have := hsum' s a b ha hb hdd
      linear_combination this
    rw [hy, inv_neg, map_neg, hD] at hD'
    have : (2 : LambdaField) = 0 := by linear_combination -hD'
    exact two_ne_zero_lambdaField this
  exact ⟨fun a b ha hb hd => hz true a b ha hb hd, fun a b ha hb hd => hz false a b ha hb hd⟩

end SkewRestorationClock.Grid
