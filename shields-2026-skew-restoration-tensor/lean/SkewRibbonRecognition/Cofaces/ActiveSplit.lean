-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ActiveSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ActiveSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ActiveSplit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ActiveBands
import SkewRibbonRecognition.Cofaces.OrdinaryFold

/-!
# The high piece of an ordinary finer is square

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:active-dichotomy`): on an actual ordinary case-(a) finer `J` of
period `r` and span `N = r + v`, the full proper corner has the square high piece
`r + JT(X_W \ s, Y_W \ 0)`, so the threshold `r` splits it and every coface head is at least `r`
exactly when its input is.

The proper rows of `J` at least `θ` are the rows in `[θ, N)` and the proper columns at least `θ`
are the columns in `[θ, N)` (`card_properRows_ge`, `card_properCols_ge`), counted by the boundary
words as `∑_{[θ, N)} B` and `∑_{[θ, N)} A`.  Their difference is `H(N - 1) - H(θ - 1)`, which is
zero exactly when the height word is one at `θ - 1`, since it is one at `N - 1`
(`card_high_eq_of_height`).  On the ordinary finer the singleton height `H(r - 1) = 1` of the
mark gives the equality at `θ = r` (`ordinary_high_square`), hence the split
(`ordinary_threshold_split`) and the two head assertions (`ordinary_G_head_band`,
`ordinary_P_head_band`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The proper rows of a connected `D` at least `θ ≥ 1`, counted by the row word. -/
theorem card_properRows_ge {D : Diagram} (hD : IsConnectedSkew D) {θ : ℕ} (hθ : 1 ≤ θ) :
    ((Finset.univ.filter fun i => (θ : ℤ) ≤ properRows (cellProfile D).2 i).card : ℤ) =
      ∑ k ∈ Finset.Ico θ (span D), wordB D k := by
  set P := (cellProfile D).2
  have hN : (span D : ℤ) = P.xi 0 := span_eq_xi_zero hD
  have hcard : (Finset.univ.filter fun i => (θ : ℤ) ≤ properRows P i).card =
      ((Finset.Ico θ (span D)).filter fun k : ℕ => (k : ℤ) ∈ betaX D).card := by
    refine Finset.card_bij (fun i _ => (properRows P i).toNat) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : properRows P i < P.xi 0 := P.xi_strictAnti (Fin.succ_pos _)
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact Endpoints.mem_betaX_iff.mpr ⟨i.succ, rfl⟩
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact (properRows_strictAnti P).injective (by omega)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      obtain ⟨⟨h1, h2⟩, h3⟩ := hk
      obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp h3
      refine Fin.cases (motive := fun i => P.xi i = k → _) (fun h0 => by omega)
        (fun i hi => ⟨i, ?_, ?_⟩) i hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (θ : ℤ) ≤ P.xi i.succ; omega
      · change (P.xi i.succ).toNat = k; omega
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  have hm := mem_betaX_iff_wordB hD (k := k) (by omega) (by omega)
  rcases Lines.wordB_bit hD (k := k) (by omega) (by omega) with h | h
  · rw [h, ite_eq_right (by rw [hm, h]; simp)]; simp
  · rw [h, ite_eq_left (by rw [hm, h])]; simp

/-- The proper columns of a connected `D` at least `θ ≥ 1`, counted by the column word. -/
theorem card_properCols_ge {D : Diagram} (hD : IsConnectedSkew D) {θ : ℕ} (hθ : 1 ≤ θ) :
    ((Finset.univ.filter fun j => (θ : ℤ) ≤ properCols (cellProfile D).2 j).card : ℤ) =
      ∑ k ∈ Finset.Ico θ (span D), wordA D k := by
  set P := (cellProfile D).2
  have hN : (span D : ℤ) = P.xi 0 := span_eq_xi_zero hD
  have hcard : (Finset.univ.filter fun j => (θ : ℤ) ≤ properCols P j).card =
      ((Finset.Ico θ (span D)).filter fun k : ℕ => (k : ℤ) ∈ betaY D).card := by
    refine Finset.card_bij (fun j _ => (properCols P j).toNat) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlt : properCols P j < P.xi 0 := by
        have := P.xi_sub_zeta j.castSucc
        have := P.r_pos j.castSucc
        have := P.xi_strictAnti.antitone (Fin.zero_le j.castSucc)
        change P.zeta j.castSucc < P.xi 0; omega
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact Endpoints.mem_betaY_iff.mpr ⟨j.castSucc, rfl⟩
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact (properCols_strictAnti P).injective (by omega)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      obtain ⟨⟨h1, h2⟩, h3⟩ := hk
      obtain ⟨j, hj⟩ := Endpoints.mem_betaY_iff.mp h3
      refine Fin.lastCases (motive := fun j => P.zeta j = k → _)
        (fun h0 => by rw [P.zeta_last] at h0; omega) (fun j hj => ⟨j, ?_, ?_⟩) j hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (θ : ℤ) ≤ P.zeta j.castSucc; omega
      · change (P.zeta j.castSucc).toNat = k; omega
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  have hm := mem_betaY_iff_wordA hD (k := k) (by omega) (by omega)
  rcases Lines.wordA_bit hD (k := k) (by omega) (by omega) with h | h
  · rw [h, ite_eq_right (by rw [hm, h]; simp)]; simp
  · rw [h, ite_eq_left (by rw [hm, h])]; simp

/-- The height word telescopes: `H(N - 1) - H(θ - 1) = ∑_{[θ, N)} (A - B)`. -/
theorem heightWord_sub (A B : ℕ → ℤ) {θ N : ℕ} (hθ : 1 ≤ θ) (hθN : θ ≤ N) :
    heightWord A B (N - 1) - heightWord A B (θ - 1) = ∑ k ∈ Finset.Ico θ N, (A k - B k) := by
  unfold heightWord
  rw [← Finset.sum_range_add_sum_Ico _ (show θ - 1 ≤ N - 1 by omega)]
  have e := Finset.sum_Ico_add' (fun k => A k - B k) (θ - 1) (N - 1) 1
  rw [show θ - 1 + 1 = θ by omega, show N - 1 + 1 = N by omega] at e
  rw [e]
  ring

/-- **Equal high counts from the height word.**  For a connected `D` with `H(θ - 1) = 1`, as many
proper rows as proper columns are at least `θ`. -/
theorem card_high_eq_of_height {D : Diagram} (hD : IsConnectedSkew D) {θ : ℕ} (hθ : 1 ≤ θ)
    (hθN : θ ≤ span D)
    (hH : heightWord (fun k : ℕ => wordA D k) (fun k : ℕ => wordB D k) (θ - 1) = 1) :
    (Finset.univ.filter fun i => (θ : ℤ) ≤ properRows (cellProfile D).2 i).card =
      (Finset.univ.filter fun j => (θ : ℤ) ≤ properCols (cellProfile D).2 j).card := by
  have hlast : heightWord (fun k : ℕ => wordA D k) (fun k : ℕ => wordB D k) (span D - 1) = 1 :=
    (isBitData_of_isConnectedSkew hD).2.2.2
  have h := heightWord_sub (fun k : ℕ => wordA D k) (fun k : ℕ => wordB D k) hθ hθN
  rw [hlast, hH, sub_self, Finset.sum_sub_distrib] at h
  have := card_properRows_ge hD hθ
  have := card_properCols_ge hD hθ
  omega

variable {μ : MarkedInner} {s t : ℤ}

/-- **The high piece of an ordinary finer is square.** -/
theorem ordinary_high_square (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) :
    (Finset.univ.filter fun i => (μ.period.toNat : ℤ) ≤ properRows (cellProfile μ.E).2 i).card =
      (Finset.univ.filter fun j =>
        (μ.period.toNat : ℤ) ≤ properCols (cellProfile μ.E).2 j).card := by
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have OW := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords h hca hph
  have hJ := h.isConnectedSkew_E
  have hrz : (μ.period.toNat : ℤ) = μ.period :=
    Int.toNat_of_nonneg (by have := hμ.period_pos; omega)
  have hspanJ : (span μ.E : ℤ) = μ.period.toNat + μ.width := by
    rw [h.span_eq, hrz]; rfl
  have := OW.v_pos
  have := OW.v_lt
  exact card_high_eq_of_height hJ (by omega) (by omega) OW.sing_r

/-- **`ph:active-dichotomy`, the threshold split of an ordinary finer at `r`.** -/
theorem ordinary_threshold_split (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) :
    ∃ c ≤ (cellProfile μ.E).1,
      (∀ i, i.val < c ↔ (μ.period.toNat : ℤ) ≤ properRows (cellProfile μ.E).2 i) ∧
        ∀ j, j.val < c ↔ (μ.period.toNat : ℤ) ≤ properCols (cellProfile μ.E).2 j :=
  threshold_split_of_card (properRows_strictAnti _) (properCols_strictAnti _) _
    (ordinary_high_square hμ hW hca hph)

/-- **`ph:active-dichotomy`, the head of `G_k` on an ordinary finer.**  The coface `G_k` of the
actual finer is a signed quotient of a connected child over its retained blocks, and the child's
head is at least `r` exactly when the column `k` is. -/
theorem ordinary_G_head_band (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) (jk : Fin (cellProfile μ.E).1) :
    ∃ (b m : ℕ) (S : Profile m), (cellProfile μ.E).1 = b + (m + 1) ∧ IsConnectedSkew S.cells ∧
      S.cells.card < (cellProfile μ.E).2.cells.card ∧
      (∀ C ∈ edgeComponents (lowerCells (cellProfile μ.E).2 b), span C < span S.cells) ∧
      IsSkew (lowerCells (cellProfile μ.E).2 b) ∧
      cofaceG (cellProfile μ.E).2 jk = (-1) ^ ((cellProfile μ.E).1 - jk.val) *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda)
            (cellSchur (lowerCells (cellProfile μ.E).2 b)) ∧
      ((μ.period.toNat : ℤ) ≤ (span S.cells : ℤ) ↔
        (μ.period.toNat : ℤ) ≤ properCols (cellProfile μ.E).2 jk) := by
  obtain ⟨c, -, hrow, hcol⟩ := ordinary_threshold_split hμ hW hca hph
  exact coface_G_band _ jk hrow hcol

/-- **`ph:active-dichotomy`, the head of `P_a` on an ordinary finer.** -/
theorem ordinary_P_head_band (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a)
    (hph : μ.IsPhases s t) (a : ℤ) (ha0 : 0 < a) (hne : ∀ i, (cellProfile μ.E).2.xi i ≠ a)
    (haN : a < (cellProfile μ.E).2.xi 0) :
    ∃ (b m : ℕ) (S : Profile m), (cellProfile μ.E).1 = b + m ∧ IsConnectedSkew S.cells ∧
      S.cells.card < (cellProfile μ.E).2.cells.card ∧
      (∀ C ∈ edgeComponents (lowerCells (cellProfile μ.E).2 b), span C < span S.cells) ∧
      IsSkew (lowerCells (cellProfile μ.E).2 b) ∧
      cofaceP (cellProfile μ.E).2 a =
        (-1) ^ (Finset.univ.filter fun i => properRows (cellProfile μ.E).2 i < a).card *
          algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
            algebraMap Lambda (FractionRing Lambda)
              (cellSchur (lowerCells (cellProfile μ.E).2 b)) ∧
      ((μ.period.toNat : ℤ) ≤ (span S.cells : ℤ) ↔ (μ.period.toNat : ℤ) ≤ a) := by
  obtain ⟨c, hc, hrow, hcol⟩ := ordinary_threshold_split hμ hW hca hph
  exact coface_P_band _ a ha0 hne haN hc hrow hcol

end SkewRibbonRecognition
