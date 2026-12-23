-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedClearing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedClearing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedClearing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MarkChildEquality
import SkewRibbonRecognition.Cofaces.PrivateProducts

/-!
# The mixed coface comparison, cleared

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, mixed normalization; `ph:CF0`): "the same prime
argument gives the whole child equality and `N_W Π_G(k) = D_W Π_Q(a)`".

The mixed normalization gives `η g_t = ξ N_W / D_W` with `ξ` a sign and `N_W`, `D_W` full
determinants of the mark, of ceiling at most `v`; so the active equation `η Q_a = c G_k / g_t`
of `ph:CF0` reads `Q_a · ξ s_{N_W} / s_{D_W} = c G_k`.  Here `G_k` is the coface of `J` at a
proper column `k > v` and `Q_a` the numerator coface of the rotated profile at an available
`a > v`.  Both are signed quotients of an actual connected child over its complete proper
denominator (`ph:coface-data`), and each child's head is at least its input (`coface_G_head`,
`coface_P_head`), so the mark factors have smaller span than either child and
`child_equality_marked` applies: the two children have equal functions,
`s_{Π_G} s_{N_W} = s_{Π_Q} s_{D_W}` with multiplicity, and `c` is `ξ` times the two sorting signs
(`mixed_cf0_clearing`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

variable {n n' : ℕ}

/-- **The head of `G_k` is at least its input.** -/
theorem coface_G_head (P : Profile n) (jk : Fin n) :
    ∃ (c m : ℕ) (S : Profile m), IsConnectedSkew S.cells ∧ S.cells.card < P.cells.card ∧
      (∀ C ∈ edgeComponents (lowerCells P c), span C < span S.cells) ∧
      IsSkew (lowerCells P c) ∧
      cofaceG P jk = (-1) ^ (n - jk.val) * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S.cells) / algebraMap Lambda (FractionRing Lambda)
          (cellSchur (lowerCells P c)) ∧
      properCols P jk ≤ (span S.cells : ℤ) := by
  obtain ⟨c, hcjk, -, -, m, S, hn, hS, hxi, hcard, hsp, hsk, hG⟩ := coface_G_block P jk
  refine ⟨c, m, S, hS, hcard, hsp, hsk, hG, ?_⟩
  have hc : c < n := by have := jk.isLt; omega
  rw [Profile.span_cells, hxi hc]
  have h1 : properRows P jk ≤ properRows P ⟨c, hc⟩ :=
    (properRows_strictAnti P).antitone (Fin.mk_le_mk.mpr hcjk)
  have h2 := properCols_le_rows P jk
  omega

/-- **The head of `P_a` is at least its input.** -/
theorem coface_P_head (P : Profile n) (a : ℤ) (ha0 : 0 < a) (hne : ∀ i, P.xi i ≠ a)
    (haN : a < P.xi 0) :
    ∃ (c m : ℕ) (S : Profile m), IsConnectedSkew S.cells ∧ S.cells.card < P.cells.card ∧
      (∀ C ∈ edgeComponents (lowerCells P c), span C < span S.cells) ∧
      IsSkew (lowerCells P c) ∧
      cofaceP P a = (-1) ^ (Finset.univ.filter fun i : Fin n => properRows P i < a).card *
        algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur (lowerCells P c)) ∧
      a ≤ (span S.cells : ℤ) := by
  obtain ⟨c, t, hct, htn, -, -, hrow, -, -, m, S, hn, hS, hxi1, hxi2, hcard, hsp, hsk, hP⟩ :=
    coface_P_block P a ha0 hne haN
  refine ⟨c, m, S, hS, hcard, hsp, hsk, hP, ?_⟩
  rw [Profile.span_cells]
  rcases lt_or_eq_of_le hct with h | h
  · rw [hxi1 h (by omega)]
    exact ((hrow ⟨c, by omega⟩).mp h).le
  · rw [hxi2 h.symm]

/-- **`ph:CF0`, cleared.**  If `Q_a · ξ s_{N_W} / s_{D_W} = c G_k` with `ξ, c ∈ ℚ`, `ξ ≠ 0`,
`Q_a` the numerator coface of `R` at an available `a > v`, `G_k` the coface of `P` at a proper
column `k > v`, and every component of the mark factors `N_W`, `D_W` of span at most `v`, then
there are actual connected children `S` (of `G_k`) and `T` (of `Q_a`), of smaller area, with
`s_T = s_S`, `s_{Π_G} s_{N_W} = s_{Π_Q} s_{D_W}`, and `c (-1)^e (-1)^f = ξ` for the two sorting
exponents. -/
theorem mixed_cf0_clearing (P : Profile n) (jk : Fin n) (R : Profile n') (a : ℤ) (ha0 : 0 < a)
    (hne : ∀ i, R.xi i ≠ a) (haN : a < R.xi 0) {NW DW : Diagram} (hNW : IsSkew NW)
    (hDW : IsSkew DW) {v : ℤ} (hNWs : ∀ C ∈ edgeComponents NW, (span C : ℤ) ≤ v)
    (hDWs : ∀ C ∈ edgeComponents DW, (span C : ℤ) ≤ v) (hk : v < properCols P jk) (ha : v < a)
    {ξ c : ℚ} (hξ : ξ ≠ 0)
    (h : cofaceP R a * ((ξ : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur DW)) =
      (c : FractionRing Lambda) * cofaceG P jk) :
    ∃ (cG cQ mS mT : ℕ) (S : Profile mS) (T : Profile mT),
      IsConnectedSkew S.cells ∧ IsConnectedSkew T.cells ∧
      S.cells.card < P.cells.card ∧ T.cells.card < R.cells.card ∧
      cellSchur T.cells = cellSchur S.cells ∧
      cellSchur (lowerCells P cG) * cellSchur NW = cellSchur (lowerCells R cQ) * cellSchur DW ∧
      c * (-1) ^ (n - jk.val) * (-1) ^ (Finset.univ.filter fun i : Fin n' =>
        properRows R i < a).card = ξ := by
  obtain ⟨cG, mS, S, hS, hSa, hBs, hB, hG, hSk⟩ := coface_G_head P jk
  obtain ⟨cQ, mT, T, hT, hTa, hAs, hA, hQ, hTk⟩ := coface_P_head R a ha0 hne haN
  set e := n - jk.val
  set f := (Finset.univ.filter fun i : Fin n' => properRows R i < a).card
  set φ := algebraMap Lambda (FractionRing Lambda)
  have hinj : Function.Injective φ := IsFractionRing.injective Lambda (FractionRing Lambda)
  have hne0 : ∀ {D : Diagram}, IsSkew D → φ (cellSchur D) ≠ 0 := fun hD =>
    (map_ne_zero_iff _ hinj).mpr (Plan.MarkFacts.cellSchur_ne_zero hD)
  have hφq : ∀ q : ℚ, (q : FractionRing Lambda) = φ (MvPolynomial.C q) := fun q => by
    rw [show (q : FractionRing Lambda) = algebraMap ℚ (FractionRing Lambda) q from
      (eq_ratCast _ q).symm, IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
    rfl
  set c' : ℚ := c * (-1) ^ e * (-1) ^ f / ξ with hc'
  -- the cleared identity in `Λ`
  have hcross : cellSchur T.cells * (cellSchur (lowerCells P cG) * cellSchur NW) =
      MvPolynomial.C c' * cellSchur S.cells * (cellSchur (lowerCells R cQ) * cellSchur DW) := by
    apply hinj
    simp only [map_mul, ← hφq]
    rw [hQ, hG] at h
    have hA0 := hne0 hA
    have hB0 := hne0 hB
    have hD0 := hne0 hDW
    have hξ' : (ξ : FractionRing Lambda) ≠ 0 := by exact_mod_cast hξ
    have hf : ((-1 : FractionRing Lambda) ^ f) * (-1) ^ f = 1 := by rw [← mul_pow]; simp
    rw [hc']
    push_cast
    field_simp at h ⊢
    linear_combination (-1) ^ f * h -
      (φ (cellSchur T.cells) * φ (cellSchur (lowerCells P cG)) * φ (cellSchur NW) * ξ) * hf
  obtain ⟨h1, h2, h3⟩ := child_equality_marked hT hS hA hB hNW hDW hAs
    (fun C hC => by have := hDWs C hC; omega) hBs (fun C hC => by have := hNWs C hC; omega) hcross
  refine ⟨cG, cQ, mS, mT, S, T, hS, hT, hSa, hTa, h1, h2, ?_⟩
  rw [hc', div_eq_one_iff_eq hξ] at h3
  exact h3

end SkewRibbonRecognition
