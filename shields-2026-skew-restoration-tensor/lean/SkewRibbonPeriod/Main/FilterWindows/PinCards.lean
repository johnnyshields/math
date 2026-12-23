-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/PinCards.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/PinCards.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/PinCards.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.CoreBridge
import SkewRibbonPeriod.Response.Producers.WindowCards
import SkewRibbonPeriod.Response.Producers.Connectedness
import SkewRibbonPeriod.Main.WholeObserverZeros

/-!
# The pinned counts of the return windows

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames) and section "The complete scalar
and its second channel" (`sec:response`, `eq:base-residuals`: the return blocks are square).

The singleton diagonals of `𝒫(g, r)` at `r + j g` and `(j + 1) g - 1` pin the boundary height to
one, so the numbers of source rows and columns up to such a position agree
(`prefix_card_eq`).  For a horizon `k g`, `1 ≤ k < L`, the four counts of `cap_high_nu` follow
(`horizon_cards`): rows against columns up to `N - k g` and up to `a - 1`, `a = N - k g - r`, and
the complementary counts from `k g` and from `k g + r + 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewRibbonPeriod

section Cards

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

/-- **Equal numbers of rows and columns up to a pinned position.** -/
theorem prefix_card_eq {k : ℤ} (hk0 : 0 ≤ k) (hkN : k < span S)
    (hH : SkewGluing.height S (minContent S + k) = 1) :
    Fintype.card {i // srcRows S i ≤ k} = Fintype.card {j // srcCols S j ≤ k} := by
  have e : (1 : ℤ) - 1 + (k.toNat : ℤ) = k := by omega
  have key := card_window_eq_of_singleton hS (lo := 1) le_rfl (m := k.toNat) (by omega)
    (by have := height_zero hS; simpa using this) (by rw [e]; exact hH) 0 0
  rw [e] at key
  have hc : (window (flagC S) 1 k 0).card =
      (Finset.univ.filter (fun j => srcCols S j ≤ k)).card := by
    rw [card_window_eq, flagC_eq_image hS, Finset.filter_image, Finset.card_image_of_injective _
      (srcCols_injective hS)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := srcCols_pos hS j
    omega
  have hi : (window (flagI S) 1 k 0).card =
      (Finset.univ.filter (fun i => srcRows S i ≤ k)).card := by
    rw [card_window_eq, flagI_eq_image hS, Finset.filter_image, Finset.card_image_of_injective _
      (srcRows_injective hS)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : srcRows S i ∈ flagI S := by
      rw [flagI_eq_image hS]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have := (mem_flagI.mp this).1
    omega
  rw [hc, hi] at key
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact key.symm

omit hS in
/-- The complementary counts. -/
theorem suffix_card_eq {k : ℤ}
    (h : Fintype.card {i // srcRows S i ≤ k} = Fintype.card {j // srcCols S j ≤ k}) :
    Fintype.card {i // k < srcRows S i} = Fintype.card {j // k < srcCols S j} := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (cellProfile S).1 => srcRows S i ≤ k)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin (cellProfile S).1 => srcCols S j ≤ k)
  rw [Fintype.card_subtype, Fintype.card_subtype] at h ⊢
  simp only [not_le] at h1 h2
  omega

end Cards

section Pins

variable {S : Diagram} {g r L : ℕ}

theorem height_of_singleton {X : Diagram} {k : ℤ} (hk : IsSingletonAt X k) :
    SkewGluing.height X (minContent X + k) = 1 := by
  unfold IsSingletonAt at hk
  unfold SkewGluing.height; omega

/-- **The pinned heights of `𝒫(g, r)`.** -/
theorem pin_heights (hP : HasPHeights S g r) (hL : span S / g = L) {j : ℕ} (hj : j < L) :
    SkewGluing.height S (minContent S + ((r + j * g : ℕ) : ℤ)) = 1 ∧
      SkewGluing.height S (minContent S + (((j + 1) * g - 1 : ℕ) : ℤ)) = 1 := by
  have := hP.2.2.2.2 j (by omega)
  exact ⟨height_of_singleton this.1, height_of_singleton this.2⟩

end Pins

section Horizon

variable {S : Diagram} (hS : IsConnectedSkew S) {g r L k : ℕ}

include hS

/-- **The four counts of `cap_high_nu` at the horizon `k g`.**  For `S` with `𝒫(g, r)` heights,
`span S = L g + r`, `0 < r < g` and `1 ≤ k < L`, the source rows and columns are equinumerous up
to `N - k g` and up to `a - 1`, `a = N - k g - r`, and from `k g` and from `k g + r + 1`. -/
theorem horizon_cards (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r)
    (hrg : r < g) (hk1 : 1 ≤ k) (hkL : k < L) :
    Fintype.card {i // srcRows S i ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ)} =
        Fintype.card {j // srcCols S j ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ)} ∧
      Fintype.card {i // srcRows S i ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ) - r - 1} =
        Fintype.card {j // srcCols S j ≤ (span S : ℤ) - ((k * g : ℕ) : ℤ) - r - 1} ∧
      Fintype.card {i // ((k * g : ℕ) : ℤ) ≤ srcRows S i} =
        Fintype.card {j // ((k * g : ℕ) : ℤ) ≤ srcCols S j} ∧
      Fintype.card {i // ((k * g : ℕ) : ℤ) + r + 1 ≤ srcRows S i} =
        Fintype.card {j // ((k * g : ℕ) : ℤ) + r + 1 ≤ srcCols S j} := by
  have hg : 0 < g := by omega
  have hdiv : span S / g = L := by
    rw [hspan, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hrg, zero_add]
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspan
  have hkg : ((k * g : ℕ) : ℤ) = (k : ℤ) * g := by push_cast; ring
  have hLk : (k : ℤ) + 1 ≤ L := by exact_mod_cast hkL
  have hgk : (g : ℤ) ≤ (k : ℤ) * g := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hLg : ((k : ℤ) + 1) * g ≤ (L : ℤ) * g := by nlinarith
  obtain ⟨j, hj⟩ : ∃ j, L = k + 1 + j := ⟨L - k - 1, by omega⟩
  have hjz : (L : ℤ) = k + 1 + j := by exact_mod_cast hj
  -- the pins
  have p1 := pin_heights hP hdiv (j := L - k) (by omega)
  have p2 := pin_heights hP hdiv (j := L - k - 1) (by omega)
  have p3 := pin_heights hP hdiv (j := k - 1) (by omega)
  have p4 := pin_heights hP hdiv (j := k) hkL
  have e1 : ((r + (L - k) * g : ℕ) : ℤ) = (span S : ℤ) - ((k * g : ℕ) : ℤ) := by
    have : (L - k) * g = L * g - k * g := Nat.sub_mul L k g
    push_cast [Nat.cast_sub (le_of_lt hkL)]
    rw [hNz]; ring
  have e2 : ((((L - k - 1) + 1) * g - 1 : ℕ) : ℤ) = (span S : ℤ) - ((k * g : ℕ) : ℤ) - r - 1 := by
    have h1 : (L - k - 1 + 1) = L - k := by omega
    rw [h1]
    have : 1 ≤ (L - k) * g := Nat.mul_pos (by omega) hg
    push_cast [Nat.cast_sub this, Nat.cast_sub (le_of_lt hkL)]
    rw [hNz]; ring
  have e3 : ((((k - 1) + 1) * g - 1 : ℕ) : ℤ) = ((k * g : ℕ) : ℤ) - 1 := by
    have h1 : (k - 1 + 1) = k := by omega
    rw [h1]
    have : 1 ≤ k * g := Nat.mul_pos (by omega) hg
    push_cast [Nat.cast_sub this]; ring
  have e4 : ((r + k * g : ℕ) : ℤ) = ((k * g : ℕ) : ℤ) + r := by push_cast; ring
  rw [e1] at p1
  rw [e2] at p2
  rw [e3] at p3
  rw [e4] at p4
  have c1 := prefix_card_eq hS (k := (span S : ℤ) - ((k * g : ℕ) : ℤ)) (by omega) (by omega) p1.1
  have c2 := prefix_card_eq hS (k := (span S : ℤ) - ((k * g : ℕ) : ℤ) - r - 1) (by omega)
    (by omega) p2.2
  have c3 := prefix_card_eq hS (k := ((k * g : ℕ) : ℤ) - 1) (by omega) (by omega) p3.2
  have c4 := prefix_card_eq hS (k := ((k * g : ℕ) : ℤ) + r) (by omega) (by omega) p4.1
  refine ⟨c1, c2, ?_, ?_⟩
  · have := suffix_card_eq c3
    have eq1 : ∀ x : ℤ, ((k * g : ℕ) : ℤ) - 1 < x ↔ ((k * g : ℕ) : ℤ) ≤ x := fun x => by omega
    simpa only [eq1] using this
  · have := suffix_card_eq c4
    have eq1 : ∀ x : ℤ, ((k * g : ℕ) : ℤ) + r < x ↔ ((k * g : ℕ) : ℤ) + r + 1 ≤ x :=
      fun x => by omega
    simpa only [eq1] using this

end Horizon

end SkewRibbonPeriod.Response
