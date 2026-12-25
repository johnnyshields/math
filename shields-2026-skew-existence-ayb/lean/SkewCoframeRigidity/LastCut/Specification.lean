/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/LastCut/Specification.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.LastCut.Cut

/-!
# The first difference, the last cut and the first column after it

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The first differing coframe coefficient»
(`sec:fixed-caps`, `sc:last-common-cut`).

The notions of `LastCut.Heights` are well posed: for distinct normalized diagrams the first
differing flag position exists and is unique; for a first differing position `k₀` the last
position before it with common height one exists (the initial position qualifies) and is unique;
and `cutColumn` is the least proper column of either diagram above the cut.

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap

section Existence

variable {n m : ℕ}

private lemma col_nonneg {D : BetaDiagram (n + 1)} (hN : D.Normalized) (i : Fin (n + 1)) :
    0 ≤ D.col i := by
  have := D.col_strictAnti.antitone (Fin.le_last i)
  rw [normalized_last hN] at this
  exact this

private lemma row_pos {D : BetaDiagram (n + 1)} (hN : D.Normalized) (i : Fin (n + 1)) :
    0 < D.row i := lt_of_le_of_lt (col_nonneg hN i) (D.row_nonempty i)

/-- A normalized diagram has no flags at negative labels, and no row at zero. -/
lemma not_hasRow_of_nonpos {D : BetaDiagram (n + 1)} (hN : D.Normalized) {k : ℤ} (hk : k ≤ 0) :
    ¬ HasRow D k := by
  rintro ⟨i, hi⟩
  have := row_pos hN i
  omega

lemma not_hasCol_of_neg {D : BetaDiagram (n + 1)} (hN : D.Normalized) {k : ℤ} (hk : k < 0) :
    ¬ HasCol D k := by
  rintro ⟨i, hi⟩
  have := col_nonneg hN i
  omega

lemma properRow_lt_top (D : BetaDiagram (n + 1)) {l : ℕ} (hl : l < n) :
    properRow D l < D.row 0 := by
  rw [properRow, dite_eq_left hl]
  exact D.row_strictAnti (Fin.succ_pos _)

lemma properRow_pos (D : BetaDiagram (n + 1)) (hD : D.Connected) (hN : D.Normalized) {l : ℕ}
    (hl : l < n) : 0 < properRow D l := by
  have h1 := (properArr D hD hN).y_pos l hl
  have h2 := (properArr D hD hN).feas l hl
  change 0 < properCol D l at h1
  change properCol D l ≤ properRow D l at h2
  omega

/-- Distinct normalized diagrams have a first differing flag position.  Not used by
`last_common_cut`, which takes `k₀` as a hypothesis; it shows the notion is well posed. -/
theorem exists_isFirstDiff {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)}
    (hNA : A.Normalized) (hNB : B.Normalized) (h : Distinct A B) : ∃ k₀, IsFirstDiff A B k₀ := by
  classical
  obtain ⟨k, hk⟩ := h
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    rcases hk with hk | hk
    · exact hk ⟨fun h => (not_hasRow_of_nonpos hNA hneg.le h).elim,
        fun h => (not_hasRow_of_nonpos hNB hneg.le h).elim⟩
    · exact hk ⟨fun h => (not_hasCol_of_neg hNA hneg h).elim,
        fun h => (not_hasCol_of_neg hNB hneg h).elim⟩
  have hex : ∃ k : ℕ, FlagsDiffer A B k := ⟨k.toNat, by rwa [Int.toNat_of_nonneg hk0]⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

/-- The first differing flag position is unique.  Not used by `last_common_cut`; it shows the notion
is well posed. -/
theorem isFirstDiff_unique {A : BetaDiagram m} {B : BetaDiagram n} {k k' : ℕ}
    (h : IsFirstDiff A B k) (h' : IsFirstDiff A B k') : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 k hlt)
  · exact heq
  · exact absurd h'.1 (h.2 k' hgt)

/-- The boundary height at the initial position is one. -/
theorem height_zero {D : BetaDiagram (n + 1)} (hD : D.Connected) (hN : D.Normalized) :
    height D 0 = 1 := by
  have h0 := row_pos hN 0
  rw [height_eq D hN le_rfl h0]
  have hc : cntCol D 0 = 0 := by
    unfold cntCol
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hl
    have := (properArr D hD hN).y_pos l (Finset.mem_range.mp hl)
    change 0 < properCol D l at this
    omega
  have hr : cntRow D 0 = 0 := by
    unfold cntRow
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hl
    have := properRow_pos D hD hN (Finset.mem_range.mp hl)
    omega
  rw [hc, hr]
  simp


/-- For a first differing position `k₀`, the last position before it at which the common height is
one exists: the initial position has height one.  Not used by `last_common_cut`; it shows the
notion is well posed. -/
theorem exists_isLastCut {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)}
    (hA : A.Connected) (hB : B.Connected) (hNA : A.Normalized) (hNB : B.Normalized) {k₀ : ℕ}
    (hk₀ : IsFirstDiff A B k₀) : ∃ c, IsLastCut A B k₀ c := by
  classical
  have hk0 : 0 < k₀ := by
    by_contra h0
    have h : k₀ = 0 := by omega
    subst h
    rcases hk₀.1 with h | h
    · exact h ⟨fun hr => (not_hasRow_of_nonpos hNA (k := ((0 : ℕ) : ℤ)) (by simp) hr).elim,
        fun hr => (not_hasRow_of_nonpos hNB (k := ((0 : ℕ) : ℤ)) (by simp) hr).elim⟩
    · exact h ⟨fun _ => ⟨Fin.last m, by rw [normalized_last hNB, Nat.cast_zero]⟩,
        fun _ => ⟨Fin.last n, by rw [normalized_last hNA, Nat.cast_zero]⟩⟩
  have h0 : CommonHeightOne A B 0 := ⟨by simpa using height_zero hA hNA, by
    simpa using height_zero hB hNB⟩
  have hspec := Nat.findGreatest_spec (P := CommonHeightOne A B) (Nat.zero_le (k₀ - 1)) h0
  have hle := Nat.findGreatest_le (P := CommonHeightOne A B) (k₀ - 1)
  refine ⟨Nat.findGreatest (CommonHeightOne A B) (k₀ - 1), by omega, hspec, ?_⟩
  intro k hck hkk
  exact Nat.findGreatest_is_greatest (P := CommonHeightOne A B) hck (by omega)

/-- The last position before `k₀` with common height one is unique.  Not used by
`last_common_cut`; it shows the notion is well posed. -/
theorem isLastCut_unique {A : BetaDiagram m} {B : BetaDiagram n} {k₀ c c' : ℕ}
    (h : IsLastCut A B k₀ c) (h' : IsLastCut A B k₀ c') : c = c' := by
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd h'.2.1 (h.2.2 c' hlt h'.1)
  · exact heq
  · exact absurd h.2.1 (h'.2.2 c hgt h.1)

end Existence

section FirstColumn

variable {n m : ℕ}

/-- The first proper column after `c` is at most each proper column exceeding `c`. -/
lemma firstColAfter_le (D : BetaDiagram (n + 1)) (c : ℕ) {l : ℕ} (hl : l < n)
    (h : (c : ℤ) < properCol D l) : firstColAfter D c ≤ (((properCol D l).toNat : ℕ) : ℕ∞) := by
  unfold firstColAfter
  have := Finset.inf_le (f := fun j : Fin n =>
    if (c : ℤ) < D.col j.castSucc then (((D.col j.castSucc).toNat : ℕ) : ℕ∞) else ⊤)
    (Finset.mem_univ (Fin.rev ⟨l, hl⟩))
  beta_reduce at this
  have e : D.col (Fin.rev ⟨l, hl⟩).castSucc = properCol D l := (properCol_fin D ⟨l, hl⟩).symm
  rwa [e, ite_eq_left h] at this

/-- A finite first proper column after `c` is attained by a proper column exceeding `c`. -/
lemma exists_firstColAfter (D : BetaDiagram (n + 1)) (c : ℕ) (h : firstColAfter D c ≠ ⊤) :
    ∃ l, l < n ∧ (c : ℤ) < properCol D l ∧
      firstColAfter D c = (((properCol D l).toNat : ℕ) : ℕ∞) := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h
    unfold firstColAfter
    rw [hemp]
    rfl
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset (Fin n)) hne
    (fun j : Fin n => if (c : ℤ) < D.col j.castSucc then
      (((D.col j.castSucc).toNat : ℕ) : ℕ∞) else ⊤)
  have hlt : (c : ℤ) < D.col j.castSucc := by
    by_contra hnot
    apply h
    unfold firstColAfter
    rw [hj, ite_eq_right hnot]
  refine ⟨(Fin.rev j).val, (Fin.rev j).isLt, ?_, ?_⟩
  · rw [properCol_fin D (Fin.rev j), Fin.rev_rev]; exact hlt
  · unfold firstColAfter
    rw [hj, ite_eq_left hlt, properCol_fin D (Fin.rev j), Fin.rev_rev]

/-- `cutColumn` is the least proper column of `A` or `B` that exceeds `c`.  Not used by
`last_common_cut`; it characterizes `b` for consumers of `last_common_cut` such as
`sc:coequal-cut-window`. -/
theorem cutColumn_spec {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {c b : ℕ}
    (h : cutColumn A B c = (b : ℕ∞)) :
    (∀ l, l < n → (c : ℤ) < properCol A l → (b : ℤ) ≤ properCol A l) ∧
    (∀ l, l < m → (c : ℤ) < properCol B l → (b : ℤ) ≤ properCol B l) ∧
    ((∃ l, l < n ∧ (c : ℤ) < properCol A l ∧ properCol A l = b) ∨
      (∃ l, l < m ∧ (c : ℤ) < properCol B l ∧ properCol B l = b)) := by
  have hA : (b : ℕ∞) ≤ firstColAfter A c := h ▸ min_le_left _ _
  have hB : (b : ℕ∞) ≤ firstColAfter B c := h ▸ min_le_right _ _
  refine ⟨fun l hl hcl => ?_, fun l hl hcl => ?_, ?_⟩
  · have := hA.trans (firstColAfter_le A c hl hcl)
    have h2 : b ≤ (properCol A l).toNat := by exact_mod_cast this
    omega
  · have := hB.trans (firstColAfter_le B c hl hcl)
    have h2 : b ≤ (properCol B l).toNat := by exact_mod_cast this
    omega
  · rcases min_choice (firstColAfter A c) (firstColAfter B c) with hmin | hmin
    · left
      have hfa : firstColAfter A c = (b : ℕ∞) := by rw [← h]; exact hmin.symm
      obtain ⟨l, hl, hcl, he⟩ := exists_firstColAfter A c (by rw [hfa]; exact ENat.natCast_ne_top b)
      refine ⟨l, hl, hcl, ?_⟩
      rw [hfa] at he
      have : b = (properCol A l).toNat := by exact_mod_cast he
      omega
    · right
      have hfb : firstColAfter B c = (b : ℕ∞) := by rw [← h]; exact hmin.symm
      obtain ⟨l, hl, hcl, he⟩ := exists_firstColAfter B c (by rw [hfb]; exact ENat.natCast_ne_top b)
      refine ⟨l, hl, hcl, ?_⟩
      rw [hfb] at he
      have : b = (properCol B l).toNat := by exact_mod_cast he
      omega

end FirstColumn


end SkewCoframeRigidity.LastCut
