-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/CapDecomp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/CapDecomp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/CapDecomp.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.Connectedness

/-!
# The cap lists split into a disjoint core and their common part

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames, `eq:vacancy-template`'s cap
analogue) and the Boolean table of section "Endpoint poles and outward boundary defects"
(`sec:poles`).

For a connected diagram `S`, the upper cap pair `(U_cap, C₊)` is `(insert c (I_c ∪ Z_c), C_c ∪ Z_c)`
with `Z_c = I₊ ∩ C₊` the common part and `(I_c, C_c)` the disjoint core of the cap, equal in
number, with every member below `c`; the lower cap pair `(V_cap, I₋)` splits likewise over
`(C_l ∪ Z_l)` and `(I_l ∪ Z_l)`.  `sigma_row_status` and `sigma_col_status` give the status of the
active index in the template of each frame kind.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

section Upper

variable (S : Diagram) (c : ℤ)

/-- The common part `Z_c = I₊ ∩ C₊` of the upper cap. -/
def capZc : Finset ℤ := Iplus S c ∩ Cplus S c

/-- The core rows `I_c = I₊ ∖ C₊` of the upper cap. -/
def capIc : Finset ℤ := Iplus S c \ Cplus S c

/-- The core columns `C_c = C₊ ∖ I₊` of the upper cap. -/
def capCc : Finset ℤ := Cplus S c \ Iplus S c

variable {S c}

theorem Ucap_eq_insert (hcN : c ≤ span S) :
    Ucap S c = insert c (capIc S c ∪ capZc S c) := by
  unfold Ucap capIc capZc
  rw [Finset.sdiff_union_inter]

theorem Cplus_eq_union : Cplus S c = capCc S c ∪ capZc S c := by
  unfold capCc capZc
  rw [Finset.inter_comm, Finset.sdiff_union_inter]

theorem capZc_range (hcN : c ≤ span S) {x : ℤ} (hx : x ∈ capIc S c ∪ capZc S c) :
    0 ≤ x ∧ x < c := by
  unfold capIc capZc at hx
  rw [Finset.sdiff_union_inter] at hx
  exact Iplus_range hcN hx

theorem capZc_range' (hcN : c ≤ span S) {x : ℤ} (hx : x ∈ capCc S c ∪ capZc S c) :
    0 ≤ x ∧ x < c := by
  rw [← Cplus_eq_union] at hx
  exact Cplus_range hcN hx

theorem c_notMem_cap (hcN : c ≤ span S) : c ∉ capIc S c ∪ capZc S c := fun hx =>
  absurd (capZc_range hcN hx).2 (lt_irrefl _)

theorem capIc_disjoint_Zc : Disjoint (capIc S c) (capZc S c) := by
  unfold capIc capZc
  exact Finset.disjoint_sdiff_inter _ _

theorem capCc_disjoint_Zc : Disjoint (capCc S c) (capZc S c) := by
  unfold capCc capZc
  rw [Finset.inter_comm]
  exact Finset.disjoint_sdiff_inter _ _

theorem capIc_disjoint_Cc : Disjoint (capIc S c) (capCc S c) := by
  unfold capIc capCc
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1

/-- The core of the upper cap has as many rows as columns, since `H(N - c - 1) = H(N - 1) = 1`. -/
theorem capIc_card_eq (hS : IsConnectedSkew S) (hc1 : 1 ≤ c) (hcN : c < span S)
    (hsing : height S (minContent S + ((span S : ℤ) - c - 1)) = 1) :
    (capIc S c).card = (capCc S c).card := by
  have key := card_window_eq_of_singleton hS (lo := (span S : ℤ) - c) (by omega) (m := c.toNat)
    (by omega) hsing (by
      have : (span S : ℤ) - c - 1 + (c.toNat : ℤ) = (span S : ℤ) - 1 := by omega
      rw [this]; exact height_top hS) ((span S : ℤ) - c) ((span S : ℤ) - c)
  have e3 : (span S : ℤ) - c - 1 + (c.toNat : ℤ) = (span S : ℤ) - 1 := by omega
  rw [e3] at key
  have hIp : Iplus S c = window (flagI S) ((span S : ℤ) - c) ((span S : ℤ) - 1) ((span S : ℤ) - c) := rfl
  have hCp : Cplus S c = window (flagC S) ((span S : ℤ) - c) ((span S : ℤ) - 1) ((span S : ℤ) - c) := rfl
  rw [← hIp, ← hCp] at key
  have h1 := Finset.card_sdiff_add_card_inter (Iplus S c) (Cplus S c)
  have h2 := Finset.card_sdiff_add_card_inter (Cplus S c) (Iplus S c)
  rw [Finset.inter_comm] at h2
  unfold capIc capCc
  omega

end Upper

section Lower

variable (S : Diagram) (c : ℤ)

/-- The common part `Z_l = I₋ ∩ C₋` of the lower cap. -/
def capZl : Finset ℤ := Iminus S c ∩ Cminus S c

/-- The core rows `I_l = I₋ ∖ C₋` of the lower cap. -/
def capIl : Finset ℤ := Iminus S c \ Cminus S c

/-- The core columns `C_l = C₋ ∖ I₋` of the lower cap. -/
def capCl : Finset ℤ := Cminus S c \ Iminus S c

variable {S c}

theorem Iminus_eq_union : Iminus S c = capIl S c ∪ capZl S c := by
  unfold capIl capZl
  rw [Finset.sdiff_union_inter]

theorem Vcap_eq_insert : Vcap S c = insert 0 (capCl S c ∪ capZl S c) := by
  unfold Vcap capCl capZl
  rw [Finset.inter_comm, Finset.sdiff_union_inter]

theorem capZl_range {x : ℤ} (hx : x ∈ capIl S c ∪ capZl S c) : 1 ≤ x ∧ x ≤ c := by
  rw [← Iminus_eq_union] at hx
  exact Iminus_range hx

theorem capZl_range' {x : ℤ} (hx : x ∈ capCl S c ∪ capZl S c) : 1 ≤ x ∧ x ≤ c := by
  unfold capCl capZl at hx
  rw [Finset.inter_comm, Finset.sdiff_union_inter] at hx
  exact Cminus_range hx

theorem zero_notMem_capl : (0 : ℤ) ∉ capCl S c ∪ capZl S c := fun hx =>
  absurd (capZl_range' hx).1 (by omega)

theorem capIl_disjoint_Zl : Disjoint (capIl S c) (capZl S c) := by
  unfold capIl capZl
  exact Finset.disjoint_sdiff_inter _ _

theorem capCl_disjoint_Zl : Disjoint (capCl S c) (capZl S c) := by
  unfold capCl capZl
  rw [Finset.inter_comm]
  exact Finset.disjoint_sdiff_inter _ _

theorem capIl_disjoint_Cl : Disjoint (capIl S c) (capCl S c) := by
  unfold capIl capCl
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1

/-- The core of the lower cap has as many rows as columns, since `H(0) = H(c) = 1`. -/
theorem capIl_card_eq (hS : IsConnectedSkew S) (hc1 : 1 ≤ c) (hcN : c < span S)
    (hsing : height S (minContent S + c) = 1) :
    (capIl S c).card = (capCl S c).card := by
  have key := card_window_eq_of_singleton hS (lo := 1) le_rfl (m := c.toNat) (by omega)
    (by have := height_zero hS; simpa using this) (by
      have : (1 : ℤ) - 1 + (c.toNat : ℤ) = c := by omega
      rw [this]; exact hsing) 0 0
  have e : (1 : ℤ) - 1 + (c.toNat : ℤ) = c := by omega
  rw [e] at key
  have hI : Iminus S c = window (flagI S) 1 c 0 := rfl
  have hC : Cminus S c = window (flagC S) 1 c 0 := rfl
  rw [← hI, ← hC] at key
  have h1 := Finset.card_sdiff_add_card_inter (Iminus S c) (Cminus S c)
  have h2 := Finset.card_sdiff_add_card_inter (Cminus S c) (Iminus S c)
  rw [Finset.inter_comm] at h2
  unfold capIl capCl
  omega

end Lower

namespace CapTemplate

variable {T : CapTemplate}

/-- In the ordinary row frame the active index is a cap row absent from the reference rows. -/
theorem sigma_row_status (hA : T.Active) (hk : T.kind = .ordinaryRow) :
    T.σ ∈ T.capRows ∧ T.σ ∉ T.refRows ∧ T.capCols = T.refCols := by
  obtain ⟨h1, -⟩ := hA.sigma_row hk
  refine ⟨?_, h1, ?_⟩
  · unfold capRows; rw [hk]; exact Finset.mem_insert_self _ _
  · unfold capCols; rw [hk]

/-- In the ordinary column and mixed frames the active index is a reference column absent from the
cap columns. -/
theorem sigma_col_status (hA : T.Active) (hk : T.kind ≠ .ordinaryRow) :
    T.σ ∈ T.refCols ∧ T.σ ∉ T.capCols ∧ T.capRows = T.refRows := by
  have h1 := hA.sigma_col hk
  refine ⟨h1, ?_, ?_⟩
  · unfold capCols
    cases hkk : T.kind
    · exact absurd hkk hk
    · simp only [hkk, Finset.notMem_erase, not_true_eq_false, false_or]; simp
    · simp only [hkk]; simp
  · unfold capRows
    cases hkk : T.kind
    · exact absurd hkk hk
    · rfl
    · rfl

end CapTemplate

end SkewRibbonPeriod.Response
