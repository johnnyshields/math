/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Endpoints.MixedUpperCore

/-!
# Strict-between signs of mixed upper contacts

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-upper-sign`.

The profile-level sign argument of `ph:mixed-upper-sign` takes the actual keyed cofactor equality
and compiler recurrences. Neither parity nor occurrence of both tested ports is assumed.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe Comparison Finset Matrix

private theorem count_above_add_win (S : Finset ℕ) (a d : ℕ) (ha : a ∈ S) (hb : a + d ∈ S) :
    ((S.filter (a < ·)).card : ℤ) = ((S.filter (a + d < ·)).card : ℤ) + win S a d := by
  have hcut (u : ℕ) (hu : u ∈ S) : S.filter (u ≤ ·) = insert u (S.filter (u < ·)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, hux⟩
      rcases hux.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hx, h⟩
    · rintro (rfl | ⟨hx, hux⟩)
      · exact ⟨hu, le_rfl⟩
      · exact ⟨hx, hux.le⟩
  have hc (u : ℕ) (hu : u ∈ S) : (S.filter (u ≤ ·)).card = (S.filter (u < ·)).card + 1 := by
    rw [hcut u hu, card_insert_of_notMem (by simp)]
  have hs := card_filter_add_card_filter_not (s := S.filter (a ≤ ·)) (fun x => a + d ≤ x)
  have h1 : (S.filter (a ≤ ·)).filter (a + d ≤ ·) = S.filter (a + d ≤ ·) := by
    ext x
    simp only [mem_filter]
    constructor
    · exact fun ⟨⟨hm, _⟩, hx⟩ => ⟨hm, hx⟩
    · exact fun ⟨hm, hx⟩ => ⟨⟨hm, by omega⟩, hx⟩
  have h2 : (S.filter (a ≤ ·)).filter (fun x => ¬ a + d ≤ x) = S ∩ Ico a (a + d) := by
    ext x
    simp only [mem_filter, mem_inter, mem_Ico, not_le, and_assoc]
  rw [h1, h2, hc a ha, hc (a+d) hb] at hs
  rw [win_eq_card]
  omega

/-- Equal keyed cofactors at two genuine slots separated by the same shift have even window
parity, including when either slot is an extreme. -/
theorem even_window_of_shifted_keyAdj_eq {n : ℕ} (P : Profile n) {β t δ : ℕ}
    (hβ : β ∈ rowsN P) (hs : β + δ ∈ rowsN P) (ht : t ∈ colsN P) (hy : t + δ ∈ colsN P)
    (heq : keyAdj (betaDiagramOf P) β t = keyAdj (betaDiagramOf P) (β + δ : ℕ) (t + δ : ℕ)) :
    Even (win (rowsN P) β δ + win (colsN P) t δ) := by
  obtain ⟨r, hr⟩ := (mem_rowsN P).1 hβ
  obtain ⟨r', hr'⟩ := (mem_rowsN P).1 hs
  obtain ⟨c, hc⟩ := (mem_colsN P).1 ht
  obtain ⟨c', hc'⟩ := (mem_colsN P).1 hy
  have e : adjugate (fm (betaDiagramOf P)) c r = adjugate (fm (betaDiagramOf P)) c' r' := by
    rw [← keyAdj_apply, ← keyAdj_apply]
    change keyAdj (betaDiagramOf P) (P.xi r) (P.zeta c) =
      keyAdj (betaDiagramOf P) (P.xi r') (P.zeta c')
    rwa [hr, hr', hc, hc']
  obtain ⟨k, hk⟩ := even_of_adjugate_eq (betaDiagramOf P) (betaDiagramOf_connected P) e
  have hrow (i : Fin (n + 1)) : ((i : ℕ) : ℤ) =
      (((rowsN P).filter ((P.xi i).toNat < ·)).card : ℤ) := by
    exact_mod_cast index_eq_card P.xi_strictAnti (fun j => (P.xi_pos j).le) i
  have hcol (i : Fin (n + 1)) : ((i : ℕ) : ℤ) =
      (((colsN P).filter ((P.zeta i).toNat < ·)).card : ℤ) := by
    exact_mod_cast index_eq_card P.zeta_strictAnti P.zeta_nonneg i
  have hx := count_above_add_win (rowsN P) β δ hβ hs
  have hz := count_above_add_win (colsN P) t δ ht hy
  have er := hrow r
  have er' := hrow r'
  have ec := hcol c
  have ec' := hcol c'
  simp only [hr, hr', hc, hc', Int.toNat_natCast] at er er' ec ec'
  have hki : ((r : ℕ) : ℤ) + (c : ℕ) + (r' : ℕ) + (c' : ℕ) = (k : ℤ) + k := by
    exact_mod_cast hk
  exact ⟨(k : ℤ) - (r' : ℕ) - (c' : ℕ), by linarith⟩

/-- Type (d): the row recurrence supplies the left cofactor; equality forces the opposite
column to be present. This proves the strict-between assertion from the compiler and row value. -/
theorem mixed_upper_strict_d {n : ℕ} (P : Profile n) {a b β t δ w : ℕ}
    (hab : a < b) (hβ : β ≤ w) (ht : t ≤ w)
    (hX : ∀ x ≤ w, x + δ ∈ rowsN P ↔ x ∈ rowsN P)
    (hY : ∀ x ≤ w, ind (colsN P) (x + δ) = ind (colsN P) x - contacts a b x)
    (hCR : win (colsN P) 0 δ = win (rowsN P) 0 δ + 1)
    (hs : β + δ ∈ rowsN P) (hcol : t ∈ colsN P)
    (heq : keyAdj (betaDiagramOf P) β t = keyAdj (betaDiagramOf P) (β + δ : ℕ) (t + δ : ℕ)) :
    a < t ∧ t < b := by
  have hrow := (hX β hβ).1 hs
  have hne := (keyAdj_ne_zero_iff P).2 ⟨hrow, hcol⟩
  rw [heq] at hne
  have hy := ((keyAdj_ne_zero_iff P).1 hne).2
  exact mixed_sign_d (rowsN P) (colsN P) δ w a b β t hab ht hβ hX hY hCR
    (by rwa [add_comm]) (even_window_of_shifted_keyAdj_eq P hrow hs hcol hy heq)

/-- Type (c): the column recurrence supplies the right cofactor; equality forces the opposite
row to be present. This proves the strict-between assertion from the compiler and row value. -/
theorem mixed_upper_strict_c {n : ℕ} (P : Profile n) {a b β t δ w : ℕ}
    (hab : a < b) (hβ : β ≤ w) (ht : t ≤ w)
    (hX : ∀ x ≤ w, ind (rowsN P) (x + δ) = ind (rowsN P) x + contacts a b x)
    (hY : ∀ x ≤ w, x + δ ∈ colsN P ↔ x ∈ colsN P)
    (hCR : win (colsN P) 0 δ = win (rowsN P) 0 δ + 1)
    (hs : β + δ ∈ rowsN P) (hcol : t ∈ colsN P)
    (heq : keyAdj (betaDiagramOf P) β t = keyAdj (betaDiagramOf P) (β + δ : ℕ) (t + δ : ℕ)) :
    a < β ∧ β < b := by
  have hy := (hY t ht).2 hcol
  have hne := (keyAdj_ne_zero_iff P).2 ⟨hs, hy⟩
  rw [← heq] at hne
  have hrow := ((keyAdj_ne_zero_iff P).1 hne).1
  exact mixed_sign_c (rowsN P) (colsN P) δ w a b β t hab ht hβ hX hY hCR hrow
    (even_window_of_shifted_keyAdj_eq P hrow hs hcol hy heq)

end SkewRibbonRecognition.Endpoints
