/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ProbeWordsPrefix
import SkewRestorationBash.ProbeNoColumn

/-!
# Proper flags of a row probe and block indices

The proper beta positions of a profile lie strictly inside its span; the proper flags of a profile
of a translated native row probe are the closed words of the probe; a coordinate below the span of
the `m`-block probe has block index at most `m`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The proper beta positions of a profile lie strictly inside its span. -/
theorem profile_beta_range' {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
    (0 < P.xi i.succ ∧ P.xi i.succ < (span P.cells : ℤ)) ∧
      (0 < P.zeta i.castSucc ∧ P.zeta i.castSucc < (span P.cells : ℤ)) := by
  have ht : (span P.cells : ℤ) = P.xi 0 := by
    change (CornerGluing.span P.cells : ℤ) = _
    rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  have hx := P.xi_strictAnti (Fin.succ_pos i)
  rw [← ht] at hx
  have hy := P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rw [P.zeta_last] at hy
  exact ⟨⟨P.xi_pos _, hx⟩, ⟨hy, (P.zeta_le_xi_succ i).trans_lt hx⟩⟩

/-- Span and proper flag words of a profile of a translated native row probe. -/
theorem native_probe_profile_words {ω : MarkedInner} (hω : ω.IsLegal) {m n : ℕ} (hm : 0 < m)
    (P : CornerGluing.Profile n)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m)) :
    let K := (m : ℤ) * ω.period + ω.widthZ
    (span P.cells : ℤ) = K ∧
    ∀ k : ℤ, 0 < k → k < K →
      (k ∈ Set.range (fun i : Fin n => P.xi i.succ) ↔ Xw (nativeRowProbe ω m) k = 1) ∧
      (k ∈ Set.range (fun i : Fin n => P.zeta i.castSucc) ↔ Yw (nativeRowProbe ω m) k = 1) := by
  let D := rowCells 0 (m : ℤ)
  let F := nativeRowProbe ω m
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose hD
  have hs : span D = m := by dsimp [D]; rw [span_rowCells, sub_zero, Int.toNat_natCast]
  have hFs : (span F : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    change (span (ω.compose D) : ℤ) = _
    exact (MarkedInner.span_compose hD hω).trans (by rw [hs]; rfl)
  obtain ⟨u, hu⟩ := hP
  change P.cells = translate u F at hu
  have hS : (span P.cells : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    rw [hu, span_translate, hFs]
  refine ⟨hS, fun k hk hK => ?_⟩
  have hh := original_profile_proper_flag_words P hk (by rwa [hS])
  have ht : k < (span F : ℤ) := by rwa [hFs]
  have hT : k < (span (translate u F) : ℤ) := by rwa [span_translate]
  have hw : Xw (translate u F) k = Xw F k ∧ Yw (translate u F) k = Yw F k := by
    rw [Xw_of_mem (by omega) hT, Xw_of_mem (by omega) ht,
      Yw_of_mem (by omega) hT, Yw_of_mem (by omega) ht,
      wordB_translate hF u (by omega) ht, wordA_translate hF u (by omega) ht]
    exact ⟨rfl, rfl⟩
  simpa only [hu, hw.1, hw.2] using hh

/-- A coordinate in `(0, m p + w)` with residue `x` has block index at most `m`. -/
theorem block_index_le {k p m w x : ℤ} (hp : 0 < p) (hw : w < p) (hk0 : 0 < k)
    (hk : k < m * p + w) (hx : k % p = x) : 0 ≤ k / p ∧ k / p ≤ m ∧ k = (k / p) * p + x := by
  have h1 := Int.mul_ediv_add_emod k p
  have h2 : 0 ≤ k / p := Int.ediv_nonneg hk0.le hp.le
  have h3 : 0 ≤ k % p := Int.emod_nonneg _ hp.ne'
  refine ⟨h2, ?_, by rw [← hx]; linarith⟩
  by_contra hcon
  have h4 : m + 1 ≤ k / p := by omega
  have h5 := mul_le_mul_of_nonneg_right h4 hp.le
  nlinarith

end SkewRestorationBash
