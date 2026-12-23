-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBlockPos.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBlockPos.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBlockPos.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionEndRecords
import SkewRibbonRecognition.Completion.SourceReductionPotPos
import SkewRibbonRecognition.Completion.SourceReductionWeightRow

/-!
# Interior blocks of the native list

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The actual source blocks
and endpoint records"): the sorted position `c` of the native list `I_M` lies in the blocks
`0, …, m - 1` exactly when its label has potential below `m` (`pot_emb_lt_iff`), so the positions of
the marked block `2X` are exactly `a_X + a` with `a_X = |blocks 0..2X-1|` and `a < |B₊|`, and that
position carries the label `B₊_a + r X` (`native_emb_block`, `native_emb_block_col`), the interior
version of `native_emb_first` and `native_emb_last`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section generic

variable {r v : ℤ} {Sp Sm : Finset ℤ}

theorem chainUnion_split (R : ℕ → Finset ℤ) {m n : ℕ} (hmn : m ≤ n) :
    chainUnion R n = chainUnion R m ∪ (Finset.Ico m n).biUnion R := by
  ext x
  simp only [chainUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨a, ha, hx⟩
    by_cases h : a < m
    · exact Or.inl ⟨a, h, hx⟩
    · exact Or.inr ⟨a, ⟨by omega, ha⟩, hx⟩
  · rintro (⟨a, ha, hx⟩ | ⟨a, ⟨h1, h2⟩, hx⟩)
    · exact ⟨a, by omega, hx⟩
    · exact ⟨a, h2, hx⟩

/-- The potential of a sorted label of the native list is the index of its block. -/
theorem pot_emb_nat (hr : 0 < r) (hv : v < r) (hv0 : 0 ≤ v)
    (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1)
    {n k : ℕ} (hI : (chainUnion (nativeBlock r Sp Sm) n).card = k) (c : Fin k) :
    ∃ a : ℕ, a < n ∧
      pot r v ((chainUnion (nativeBlock r Sp Sm) n).orderEmbOfFin hI c) = a := by
  have hmem := (chainUnion (nativeBlock r Sp Sm) n).orderEmbOfFin_mem hI c
  obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.1 hmem
  exact ⟨a, Finset.mem_range.1 ha, pot_nativeBlock hr hv hv0 hp hm a _ hx⟩

/-- **A sorted position is below the first `m` blocks exactly when its potential is below `m`.** -/
theorem pot_emb_lt_iff (hr : 0 < r) (hv : v < r) (hv0 : 0 ≤ v)
    (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1)
    (hs : ∀ a b, a < b → ∀ x ∈ nativeBlock r Sp Sm a, ∀ y ∈ nativeBlock r Sp Sm b, x < y)
    {m n : ℕ} (hmn : m ≤ n) {k : ℕ} (hI : (chainUnion (nativeBlock r Sp Sm) n).card = k)
    (c : Fin k) :
    (c : ℕ) < (chainUnion (nativeBlock r Sp Sm) m).card ↔
      pot r v ((chainUnion (nativeBlock r Sp Sm) n).orderEmbOfFin hI c) < m := by
  have hIe := chainUnion_split (nativeBlock r Sp Sm) hmn
  have hsep : ∀ x ∈ chainUnion (nativeBlock r Sp Sm) m,
      ∀ y ∈ (Finset.Ico m n).biUnion (nativeBlock r Sp Sm), x < y := by
    intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
    exact hs a b (by have := Finset.mem_range.1 ha; have := (Finset.mem_Ico.1 hb).1; omega) x hxa y hyb
  have hdisj : Disjoint (chainUnion (nativeBlock r Sp Sm) m)
      ((Finset.Ico m n).biUnion (nativeBlock r Sp Sm)) :=
    Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hsep x hx x hx')
  have hk : k = (chainUnion (nativeBlock r Sp Sm) m).card +
      ((Finset.Ico m n).biUnion (nativeBlock r Sp Sm)).card := by
    rw [← hI, hIe, Finset.card_union_of_disjoint hdisj]
  constructor
  · intro hc
    have := orderEmb_union_left _ hIe hsep hI hk c ⟨c, hc⟩ rfl
    rw [this]
    have hmem := (chainUnion (nativeBlock r Sp Sm) m).orderEmbOfFin_mem rfl ⟨c, hc⟩
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.1 hmem
    rw [pot_nativeBlock hr hv hv0 hp hm a _ hx]
    exact_mod_cast Finset.mem_range.1 ha
  · intro hc
    by_contra hnot
    push Not at hnot
    have hlt : (c : ℕ) - (chainUnion (nativeBlock r Sp Sm) m).card <
        ((Finset.Ico m n).biUnion (nativeBlock r Sp Sm)).card := by omega
    have := orderEmb_union_right _ hIe hsep hI hk c ⟨(c : ℕ) - _, hlt⟩ (by simp; omega)
    rw [this] at hc
    have hmem := ((Finset.Ico m n).biUnion (nativeBlock r Sp Sm)).orderEmbOfFin_mem rfl
      ⟨(c : ℕ) - _, hlt⟩
    obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.1 hmem
    rw [pot_nativeBlock hr hv hv0 hp hm b _ hx] at hc
    have := (Finset.mem_Ico.1 hb).1
    omega

end generic

section native

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
include d

theorem r_pos : 0 < r := by linarith [d.hv, d.hv0]

theorem pot_row_lt_iff {m n : ℕ} (hmn : m ≤ n) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) n).card = k) (c : Fin k) :
    (c : ℕ) < (chainUnion (nativeBlock r Bp Bm) m).card ↔
      pot r v ((chainUnion (nativeBlock r Bp Bm) n).orderEmbOfFin hI c) < m :=
  pot_emb_lt_iff (r_pos d) d.hv d.hv0 d.hp d.hm (fun a b hab => d.rr hab) hmn hI c

theorem pot_col_lt_iff {m n : ℕ} (hmn : m ≤ n) {k : ℕ}
    (hC : (chainUnion (nativeBlock r Cp Cm) n).card = k) (c : Fin k) :
    (c : ℕ) < (chainUnion (nativeBlock r Cp Cm) m).card ↔
      pot r v ((chainUnion (nativeBlock r Cp Cm) n).orderEmbOfFin hC c) < m :=
  pot_emb_lt_iff (r_pos d) d.hv d.hv0 d.hp' d.hm' (fun a b hab => d.cc hab) hmn hC c

/-- **Interior blocks carry translates of `B₊`.**  The position `a_X + a` of the native row list
carries the label `B₊_a + r X`. -/
theorem native_emb_block {X M : ℕ} (hXM : X ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k) (i : Fin k) (a : Fin Bp.card)
    (hi : (i : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a) :
    (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI i =
      Bp.orderEmbOfFin rfl a + r * X := by
  have hmn : 2 * X + 1 ≤ 2 * M + 1 := by omega
  have hIe := chainUnion_split (nativeBlock r Bp Bm) hmn
  have hsep : ∀ x ∈ chainUnion (nativeBlock r Bp Bm) (2 * X + 1),
      ∀ y ∈ (Finset.Ico (2 * X + 1) (2 * M + 1)).biUnion (nativeBlock r Bp Bm), x < y := by
    intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
    exact d.rr (by have := Finset.mem_range.1 ha; have := (Finset.mem_Ico.1 hb).1; omega) x hxa y hyb
  have hdisj := Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hsep x hx x hx')
  have hk : k = (chainUnion (nativeBlock r Bp Bm) (2 * X + 1)).card +
      ((Finset.Ico (2 * X + 1) (2 * M + 1)).biUnion (nativeBlock r Bp Bm)).card := by
    rw [← hI, hIe, Finset.card_union_of_disjoint hdisj]
  have hc := card_chain_succ d X
  have hlt : (i : ℕ) < (chainUnion (nativeBlock r Bp Bm) (2 * X + 1)).card := by
    have := a.2; omega
  rw [orderEmb_union_left _ hIe hsep hI hk i ⟨i, hlt⟩ rfl]
  exact native_emb_last d X rfl ⟨i, hlt⟩ a hi

/-- The column version of `native_emb_block`: the position `a_X + a` of the native column list
carries the label `C₊_a + r X`. -/
theorem native_emb_block_col {X M : ℕ} (hXM : X ≤ M) {k : ℕ}
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) (i : Fin k) (a : Fin Cp.card)
    (hi : (i : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a) :
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC i =
      Cp.orderEmbOfFin rfl a + r * X := by
  have hmn : 2 * X + 1 ≤ 2 * M + 1 := by omega
  have hIe := chainUnion_split (nativeBlock r Cp Cm) hmn
  have hsep : ∀ x ∈ chainUnion (nativeBlock r Cp Cm) (2 * X + 1),
      ∀ y ∈ (Finset.Ico (2 * X + 1) (2 * M + 1)).biUnion (nativeBlock r Cp Cm), x < y := by
    intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
    exact d.cc (by have := Finset.mem_range.1 ha; have := (Finset.mem_Ico.1 hb).1; omega) x hxa y hyb
  have hdisj := Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hsep x hx x hx')
  have hk : k = (chainUnion (nativeBlock r Cp Cm) (2 * X + 1)).card +
      ((Finset.Ico (2 * X + 1) (2 * M + 1)).biUnion (nativeBlock r Cp Cm)).card := by
    rw [← hC, hIe, Finset.card_union_of_disjoint hdisj]
  have hcc : (chainUnion (nativeBlock r Cp Cm) (2 * X + 1)).card =
      (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + Cp.card := by
    rw [← chain_card_eq d (2 * X + 1), card_chain_succ d X, d.hcp]
  have hlt : (i : ℕ) < (chainUnion (nativeBlock r Cp Cm) (2 * X + 1)).card := by
    have := a.2; omega
  rw [orderEmb_union_left _ hIe hsep hC hk i ⟨i, hlt⟩ rfl]
  exact native_emb_last_col d X rfl ⟨i, hlt⟩ a hi

end native

end SkewRibbonRecognition
