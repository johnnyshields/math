-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ActiveBands.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ActiveBands.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ActiveBands.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.PrivateProducts

/-!
# The band of a coface head

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:active-dichotomy`), the head assertion: "for either kind of
actual coface, its head is at least `r` if and only if its input is at least `r`", and the
private-target arithmetic closing that proof.

A threshold `θ` splits the proper corner of a profile when the proper rows and the proper columns
of value at least `θ` are the same initial run of `c` indices; such a split is a closed block
boundary (`isCut_of_threshold`).  The head of a coface is the span of its connected numerator: for
`G_k` the first row of the block containing `k`, for `P_a` the larger of `a` and the first row of
the retained blocks.  Neither block structure can straddle the split, so the head is at least `θ`
exactly when the input is (`coface_G_band`, `coface_P_band`).  Because the lists decrease, a split
is exactly an equality of counts (`threshold_split_of_card`).  For the ordinary case-(a) finer the
split at `θ = r` separates the high piece `r + JT(X_W \ s, Y_W \ 0)` from the rest.

`private_targets`: when the two shifted inputs of an active pair lie in `(v, r)` and the pair
weight is `i + j = N + δ - ε` with `N = r + v`, both targets `i - δ = N - (j + ε)` and
`j - δ = N - (i + ε)` lie in `(v, r)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

variable {n : ℕ}

/-- A threshold split is a closed block boundary. -/
theorem isCut_of_threshold {ξ ζ : Fin n → ℤ} {θ : ℤ} {c : ℕ}
    (hrow : ∀ i : Fin n, i.val < c ↔ θ ≤ ξ i) (hcol : ∀ j : Fin n, j.val < c → θ ≤ ζ j) :
    IsCut ξ ζ c := fun i j hj hi => by
  have h1 : ¬ θ ≤ ξ i := fun h => by have := (hrow i).mpr h; omega
  have := hcol j hj
  omega

/-- **A threshold split from equal counts.**  For decreasing lists, if as many rows as columns
are at least `θ`, both are the same initial run. -/
theorem threshold_split_of_card {ξ ζ : Fin n → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (θ : ℤ)
    (hcard : (Finset.univ.filter fun i => θ ≤ ξ i).card =
      (Finset.univ.filter fun j => θ ≤ ζ j).card) :
    ∃ c ≤ n, (∀ i : Fin n, i.val < c ↔ θ ≤ ξ i) ∧ ∀ j : Fin n, j.val < c ↔ θ ≤ ζ j := by
  have run : ∀ f : Fin n → ℤ, StrictAnti f → ∀ i : Fin n,
      i.val < (Finset.univ.filter fun i => θ ≤ f i).card ↔ θ ≤ f i := by
    intro f hf i
    have hdown : ∀ i' : Fin n, i' ≤ i → θ ≤ f i → θ ≤ f i' := fun i' h h' =>
      h'.trans (hf.antitone h)
    constructor
    · intro hi
      by_contra hθ
      have hsub : (Finset.univ.filter fun i' => θ ≤ f i') ⊆
          Finset.univ.filter fun i' : Fin n => i'.val < i.val := by
        intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        by_contra hlt
        exact hθ (hi'.trans (hf.antitone (Fin.le_def.mpr (not_lt.mp hlt))))
      have := Finset.card_le_card hsub
      rw [Fin.card_filter_val_lt] at this
      omega
    · intro hθ
      have hsub : (Finset.univ.filter fun i' : Fin n => i'.val < i.val + 1) ⊆
          Finset.univ.filter fun i' => θ ≤ f i' := by
        intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        exact hdown i' (Fin.le_def.mpr (by omega)) hθ
      have := Finset.card_le_card hsub
      rw [Fin.card_filter_val_lt] at this
      have := i.isLt
      omega
  refine ⟨_, ?_, run ξ hξ, fun j => by rw [hcard]; exact run ζ hζ j⟩
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **`ph:active-dichotomy`, the head of `G_k`.**  At a threshold split, the coface `G_k` is a
signed quotient of a connected `S` over its retained blocks, and the head of `S` is at least `θ`
exactly when the input column is. -/
theorem coface_G_band (P : Profile n) (jk : Fin n) {θ : ℤ} {c : ℕ}
    (hrow : ∀ i : Fin n, i.val < c ↔ θ ≤ properRows P i)
    (hcol : ∀ j : Fin n, j.val < c ↔ θ ≤ properCols P j) :
    ∃ (b m : ℕ) (S : Profile m), n = b + (m + 1) ∧ IsConnectedSkew S.cells ∧
      S.cells.card < P.cells.card ∧
      (∀ C ∈ edgeComponents (lowerCells P b), span C < span S.cells) ∧
      IsSkew (lowerCells P b) ∧
      cofaceG P jk = (-1) ^ (n - jk.val) * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S.cells) / algebraMap Lambda (FractionRing Lambda)
          (cellSchur (lowerCells P b)) ∧
      (θ ≤ (span S.cells : ℤ) ↔ θ ≤ properCols P jk) := by
  obtain ⟨b, hbjk, -, hin, m, S, hn, hS, hxi, hcard, hsp, hsk, hG⟩ := coface_G_block P jk
  refine ⟨b, m, S, hn, hS, hcard, hsp, hsk, hG, ?_⟩
  have hbn : b < n := by omega
  have hcut := isCut_of_threshold hrow fun j hj => (hcol j).mp hj
  rw [Profile.span_cells S, hxi hbn]
  constructor
  · intro h
    have hb : b < c := (hrow _).mpr h
    refine (hcol jk).mp ?_
    by_contra hjc
    push Not at hjc
    have hc0 : 0 < c := by omega
    have hcn : c < n := by have := jk.isLt; omega
    have h1 := hin ⟨c - 1, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
    have h2 := hcut ⟨c, hcn⟩ ⟨c - 1, by omega⟩ (by simp; omega) (by simp)
    have e : (⟨(⟨c - 1, by omega⟩ : Fin n).val + 1, by simp; omega⟩ : Fin n) = ⟨c, hcn⟩ :=
      Fin.ext (by simp; omega)
    rw [e] at h1
    omega
  · intro h
    have hj : jk.val < c := (hcol jk).mpr h
    exact (hrow _).mp (by simp; omega)

/-- **`ph:active-dichotomy`, the head of `P_a`.**  At a threshold split with `c ≤ n`, the
coefficient `P_a` is a signed quotient of a connected `S` over its retained blocks, and the head
of `S` is at least `θ` exactly when `a` is. -/
theorem coface_P_band (P : Profile n) (a : ℤ) (ha0 : 0 < a) (hne : ∀ i, P.xi i ≠ a)
    (haN : a < P.xi 0) {θ : ℤ} {c : ℕ} (hcn : c ≤ n)
    (hrow : ∀ i : Fin n, i.val < c ↔ θ ≤ properRows P i)
    (hcol : ∀ j : Fin n, j.val < c ↔ θ ≤ properCols P j) :
    ∃ (b m : ℕ) (S : Profile m), n = b + m ∧ IsConnectedSkew S.cells ∧
      S.cells.card < P.cells.card ∧
      (∀ C ∈ edgeComponents (lowerCells P b), span C < span S.cells) ∧
      IsSkew (lowerCells P b) ∧
      cofaceP P a = (-1) ^ (Finset.univ.filter fun i : Fin n => properRows P i < a).card *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur (lowerCells P b)) ∧
      (θ ≤ (span S.cells : ℤ) ↔ θ ≤ a) := by
  obtain ⟨b, t, hbt, htn, -, -, hrowt, E1, E2, m, S, hn, hS, hxi1, hxi2, hcard, hsp, hsk, hG⟩ :=
    coface_P_block P a ha0 hne haN
  refine ⟨b, m, S, hn, hS, hcard, hsp, hsk, hG, ?_⟩
  have hcut := isCut_of_threshold hrow fun j hj => (hcol j).mp hj
  rw [Profile.span_cells S]
  constructor
  · intro h
    by_contra hθa
    push Not at hθa
    -- every row of index below `c` exceeds `a`
    have hct : c ≤ t := by
      rcases Nat.eq_zero_or_pos c with hc0 | hc0
      · omega
      · have h1 := (hrow ⟨c - 1, by omega⟩).mp (by simp; omega)
        have h2 := (hrowt ⟨c - 1, by omega⟩).mpr (by omega)
        simp at h2; omega
    -- the retained blocks start at or after the split
    have hcb : c ≤ b := by
      by_contra hbc
      push Not at hbc
      have hc0 : 0 < c := by omega
      rcases lt_or_eq_of_le hct with hct' | hct'
      · have h1 := E2 ⟨c - 1, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
        have h2 := hcut ⟨c, by omega⟩ ⟨c - 1, by omega⟩ (by simp; omega) (by simp)
        have e : (⟨(⟨c - 1, by omega⟩ : Fin n).val + 1, by simp; omega⟩ : Fin n) =
            ⟨c, by omega⟩ := Fin.ext (by simp; omega)
        rw [e] at h1
        omega
      · have h1 := E1 ⟨c - 1, by omega⟩ (by simp; omega) (by simp; omega)
        have h2 := (hcol ⟨c - 1, by omega⟩).mp (by simp; omega)
        omega
    rcases lt_or_eq_of_le hbt with hbt' | hbt'
    · rw [hxi1 hbt' (by omega)] at h
      have := (hrow ⟨b, by omega⟩).mpr h
      simp at this; omega
    · rw [hxi2 hbt'.symm] at h; omega
  · intro h
    rcases lt_or_eq_of_le hbt with hbt' | hbt'
    · rw [hxi1 hbt' (by omega)]
      have := (hrowt ⟨b, by omega⟩).mp (by simp; omega)
      omega
    · rw [hxi2 hbt'.symm]; exact h

/-- **The private targets of an active pair.**  If `v < i + ε, j + ε < r` and
`i + j = N + δ - ε` with `N = r + v`, then `i - δ = N - (j + ε)` and `j - δ = N - (i + ε)`, both in
`(v, r)`. -/
theorem private_targets {r v i j ε δ : ℤ}
    (hiε : v < i + ε ∧ i + ε < r) (hjε : v < j + ε ∧ j + ε < r)
    (hw : i + j = (r + v) + δ - ε) :
    i - δ = (r + v) - (j + ε) ∧ j - δ = (r + v) - (i + ε) ∧
      (v < i - δ ∧ i - δ < r) ∧ (v < j - δ ∧ j - δ < r) := by
  refine ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end SkewRibbonRecognition
