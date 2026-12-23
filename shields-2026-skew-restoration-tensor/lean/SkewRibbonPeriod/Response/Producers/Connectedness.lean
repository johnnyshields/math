-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/Connectedness.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/Connectedness.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/Connectedness.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.WindowCards

/-!
# Connectedness of the caps

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames: the caps are connected) and
`eq:cap-height-positive`'s input.

For the cap lists of a connected diagram `S`, the cap heights of the template are the actual
diagonal heights: `upperHeight u = H(N - c + u)` and `lowerHeight u = H(u)`, where `H(k)` is the
height of the diagonal at content `minContent S + k`.  A diagonal of a connected diagram has height
at least one, so both cap heights are at least one on `[0, c)`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

theorem height_pos_of_mem {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} (h1 : 0 ≤ k)
    (h2 : k < span S) : 1 ≤ height S (minContent S + k) := by
  have hc : ∀ {j : ℤ}, j ∈ contents S ↔ minContent S ≤ j ∧ j ≤ maxContent S :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hS).mem_contents_iff (k := j)
  have hsp := span_eq_of_isConnectedSkew hS
  have := diagLo_le_diagHi (D := S) (k := minContent S + k) (hc.mpr ⟨by omega, by omega⟩)
  unfold height; omega

theorem height_zero {S : Diagram} (hS : IsConnectedSkew S) : height S (minContent S + 0) = 1 := by
  have h' := isConnectedSkew_iff_diagonal.mp hS
  have hc0 := minContent_mem h'.1
  have sing : diagLo S (minContent S) = diagHi S (minContent S) :=
    h'.2.2.2.2 _ hc0 (Or.inl (fun hm => by have := minContent_le hm; omega))
  unfold height; rw [Int.add_zero]; omega

theorem height_top {S : Diagram} (hS : IsConnectedSkew S) :
    height S (minContent S + ((span S : ℤ) - 1)) = 1 := by
  have h' := isConnectedSkew_iff_diagonal.mp hS
  have hsp := span_eq_of_isConnectedSkew hS
  have sing : diagLo S (maxContent S) = diagHi S (maxContent S) :=
    h'.2.2.2.2 _ (maxContent_mem h'.1) (Or.inr (fun hm => by have := le_maxContent hm; omega))
  have e : minContent S + ((span S : ℤ) - 1) = maxContent S := by omega
  unfold height; rw [e]; omega

variable {S : Diagram}

theorem filter_le_Iplus {c u : ℤ} (hu : u < c) :
    (Iplus S c).filter (fun y => y ≤ u) =
      window (flagI S) ((span S : ℤ) - c) ((span S : ℤ) - c + u) ((span S : ℤ) - c) := by
  ext y
  simp only [Finset.mem_filter, Iplus, mem_window]
  constructor
  · rintro ⟨⟨a, b, c'⟩, d⟩; exact ⟨a, b, by omega⟩
  · rintro ⟨a, b, c'⟩; exact ⟨⟨a, b, by omega⟩, by omega⟩

theorem filter_le_Cplus {c u : ℤ} (hu : u < c) :
    (Cplus S c).filter (fun y => y ≤ u) =
      window (flagC S) ((span S : ℤ) - c) ((span S : ℤ) - c + u) ((span S : ℤ) - c) := by
  ext y
  simp only [Finset.mem_filter, Cplus, mem_window]
  constructor
  · rintro ⟨⟨a, b, c'⟩, d⟩; exact ⟨a, b, by omega⟩
  · rintro ⟨a, b, c'⟩; exact ⟨⟨a, b, by omega⟩, by omega⟩

theorem filter_le_Cminus {c u : ℤ} (hu : u ≤ c) :
    (Cminus S c).filter (fun y => y ≤ u) = window (flagC S) 1 u 0 := by
  ext y
  simp only [Finset.mem_filter, Cminus, mem_window]
  constructor
  · rintro ⟨⟨a, b, c'⟩, d⟩; exact ⟨a, b, by omega⟩
  · rintro ⟨a, b, c'⟩; exact ⟨⟨a, b, by omega⟩, by omega⟩

theorem filter_le_Iminus {c u : ℤ} (hu : u ≤ c) :
    (Iminus S c).filter (fun y => y ≤ u) = window (flagI S) 1 u 0 := by
  ext y
  simp only [Finset.mem_filter, Iminus, mem_window]
  constructor
  · rintro ⟨⟨a, b, c'⟩, d⟩; exact ⟨a, b, by omega⟩
  · rintro ⟨a, b, c'⟩; exact ⟨⟨a, b, by omega⟩, by omega⟩

/-- The upper cap height of a template whose cap lists are those of `S` is the actual diagonal
height `H(N - c + u)`. -/
theorem upperHeight_eq_height (hS : IsConnectedSkew S) {T : CapTemplate} {c : ℤ}
    (hrows : T.capRows = Ucap S c) (hcols : T.capCols = Cplus S c) (hc1 : 1 ≤ c)
    (hcN : c < span S)
    (hsing : height S (minContent S + ((span S : ℤ) - c - 1)) = 1) {u : ℤ} (hu0 : 0 ≤ u)
    (huc : u < c) :
    T.upperHeight u = height S (minContent S + ((span S : ℤ) - c + u)) := by
  unfold CapTemplate.upperHeight
  rw [hrows, hcols]
  have hcI : c ∉ Iplus S c := fun hm => by
    have := (Iplus_range (by omega) hm).2; omega
  have cardU : (Ucap S c).card = (Iplus S c).card + 1 := by
    unfold Ucap; exact Finset.card_insert_of_notMem hcI
  have filtU : (Ucap S c).filter (fun y => y ≤ u) = (Iplus S c).filter (fun y => y ≤ u) := by
    unfold Ucap
    rw [Finset.filter_insert, if_neg (by omega)]
  have e1 := CapTemplate.card_le_eq (Ucap S c) u
  have e2 := CapTemplate.card_le_eq (Cplus S c) u
  rw [filtU, filter_le_Iplus huc] at e1
  rw [filter_le_Cplus huc] at e2
  rw [cardU] at e1
  have key1 := card_window_eq_of_singleton hS (lo := (span S : ℤ) - c) (by omega) (m := c.toNat)
    (by omega) hsing (by
      have : (span S : ℤ) - c - 1 + (c.toNat : ℤ) = (span S : ℤ) - 1 := by omega
      rw [this]; exact height_top hS) ((span S : ℤ) - c) ((span S : ℤ) - c)
  have e3 : (span S : ℤ) - c - 1 + (c.toNat : ℤ) = (span S : ℤ) - 1 := by omega
  rw [e3] at key1
  have key2 := card_window_diff hS (lo := (span S : ℤ) - c) (by omega) (u + 1).toNat (by omega)
    ((span S : ℤ) - c) ((span S : ℤ) - c)
  have e4 : (span S : ℤ) - c - 1 + (((u + 1).toNat : ℕ) : ℤ) = (span S : ℤ) - c + u := by omega
  rw [e4] at key2
  have hIp : Iplus S c = window (flagI S) ((span S : ℤ) - c) ((span S : ℤ) - 1) ((span S : ℤ) - c) := rfl
  have hCp : Cplus S c = window (flagC S) ((span S : ℤ) - c) ((span S : ℤ) - 1) ((span S : ℤ) - c) := rfl
  rw [← hIp, ← hCp] at key1
  have e5 : (span S : ℤ) - c - 1 = (span S : ℤ) - c - 1 := rfl
  rw [hsing] at *
  omega

/-- The lower cap height of a template whose cap lists are those of `S` is the actual diagonal
height `H(u)`. -/
theorem lowerHeight_eq_height (hS : IsConnectedSkew S) {T : CapTemplate} {c : ℤ}
    (hrows : T.lowCapRows = Iminus S c) (hcols : T.lowCapCols = Vcap S c) (hcN : c < span S)
    {u : ℤ} (hu0 : 0 ≤ u) (huc : u < c) :
    T.lowerHeight u = height S (minContent S + u) := by
  unfold CapTemplate.lowerHeight
  rw [hrows, hcols]
  have h0Cm : (0 : ℤ) ∉ Cminus S c := fun hm => by
    have := (Cminus_range hm).1; omega
  have filtV : (Vcap S c).filter (fun y => y ≤ u) = insert 0 ((Cminus S c).filter (fun y => y ≤ u)) := by
    unfold Vcap
    rw [Finset.filter_insert, if_pos hu0]
  have cardV : ((Vcap S c).filter (fun y => y ≤ u)).card =
      ((Cminus S c).filter (fun y => y ≤ u)).card + 1 := by
    rw [filtV]
    exact Finset.card_insert_of_notMem (fun hm => h0Cm (Finset.mem_filter.mp hm).1)
  rw [cardV, filter_le_Cminus huc.le, filter_le_Iminus huc.le]
  have key := card_window_diff hS (lo := 1) le_rfl u.toNat (by omega) 0 0
  have e : (1 : ℤ) - 1 + (u.toNat : ℤ) = u := by omega
  rw [e] at key
  have h0 := height_zero hS
  have e2 : (1 : ℤ) - 1 = 0 := rfl
  rw [e2] at key
  push_cast
  omega

end SkewRibbonPeriod.Response
