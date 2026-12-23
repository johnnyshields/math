-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedLink.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedLink.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedLink.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedZ
import SkewRibbonRecognition.Cofaces.ToepMixedLam
import SkewRibbonRecognition.Cofaces.MixedZRecords

/-!
# The wave value of the amplified point is a right coframe coordinate of the two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data` and `ph:mixed-native`: for
a proper column of `Z` at the position `r + g_k` (below `2r`), the right null vector `g` of the
amplified point satisfies `g(r + g_k) = G_{jk} · γ`, where `G_{jk}` is the coframe coordinate of
`Z` at that column and `γ` is `1` when the last column of `Z` is the replaced one, and `g(0)` when
it is the baseline column `0`.

* `Z_cofaceG_wave`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem Z_cofaceG_wave {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩)
    (g : ℤ → FractionRing Lambda) (hg0 : ∀ y, y ∉ mixCols ω s t → g y = 0)
    (hrow : ∀ x ∈ mixRows ω, hΛ (x - t) + ∑ y ∈ mixCols ω s t, g y * hΛ (x - y) = 0)
    (hgz : t ≠ 0 → g 0 ≠ 0) (y : ℤ) (hy1 : (ω.width : ℤ) < y) (hy2 : y < 2 * ω.period)
    (jk : Fin n) (hjk : properCols P jk = y) :
    ∃ γ : FractionRing Lambda, γ ≠ 0 ∧ ((γ = 1 ∧ t = 0) ∨ (t ≠ 0 ∧ γ = g 0)) ∧
      cofaceG P jk * γ = g y := by
  classical
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, hαlt, hg2, H⟩ := Z_right_coframe_g hl hc hph hP g hg0 hrow
  obtain ⟨e, hz, H2⟩ := H jk
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set k := e.symm jk.castSucc with hk
  have hek : e k = jk.castSucc := by simp [hk]
  have hzk := hz k
  rw [hek] at hzk
  have hprop : properCols P jk = P.zeta jk.castSucc := rfl
  have hkα : k ≠ α := by
    intro h
    rw [h, Function.update_self] at hzk
    rw [hprop, hzk] at hjk
    omega
  rw [Function.update_of_ne hkα] at hzk
  have hcBk : cB k = y := by rw [← hjk, hprop, hzk]
  have hfilt : ((mixCols ω s t).filter (2 * ω.period ≤ ·)).card = (ordBp ω).card :=
    card_filter_two_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
  have hidx : (ordBp ω).card ≤ k.val := by
    by_contra hlt
    push_neg at hlt
    have := (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) k).mpr (by rw [hfilt]; exact hlt)
    rw [← hcB, hcBk] at this
    omega
  obtain ⟨hA, hB⟩ := H2 hidx
  by_cases hlast : e.symm (Fin.last n) = α
  · have htz : t = 0 := by
      have hzα := hz α
      have hed : e α = Fin.last n := by rw [← hlast]; simp
      rw [hed, Profile.zeta_last, Function.update_self] at hzα
      exact hzα.symm
    refine ⟨1, one_ne_zero, Or.inl ⟨rfl, htz⟩, ?_⟩
    rw [hA hlast, hcBk, mul_one]
  · set d := e.symm (Fin.last n) with hd
    have hed : e d = Fin.last n := by simp [hd]
    have hzd := hz d
    rw [hed, Profile.zeta_last, Function.update_of_ne hlast] at hzd
    have hcBd : cB d = 0 := hzd.symm
    have ht0' : t ≠ 0 := by
      intro h0
      have hmem : cB d ∈ mixCols ω s t := by rw [hcB]; exact decEnum_mem _ _ d
      rw [hcBd, ← h0] at hmem
      exact t_notMem_mixCols hl hc hph hmem
    have hg0d : g (cB d) ≠ 0 := by rw [hcBd]; exact hgz ht0'
    refine ⟨g (cB d), hg0d, Or.inr ⟨ht0', by rw [hcBd]⟩, ?_⟩
    rw [hB hlast, hcBk, div_mul_cancel₀ _ hg0d]

/-- **The coframe coordinate of `Z` at the replaced column `t` is `1 / g(0)`.** -/
theorem Z_cofaceG_t {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩)
    (g : ℤ → FractionRing Lambda) (hg0 : ∀ y, y ∉ mixCols ω s t → g y = 0)
    (hrow : ∀ x ∈ mixRows ω, hΛ (x - t) + ∑ y ∈ mixCols ω s t, g y * hΛ (x - y) = 0)
    (ht : t ≠ 0) (jt : Fin n) (hjt : properCols P jt = t) :
    cofaceG P jt * g 0 = 1 := by
  classical
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, H⟩ := coframes_twoCopy_d_invΛ hl hc hph hP
  subst hcB
  obtain ⟨hX2, hY2, cB2, α2, hcB2, hxi2, hα2, hinj2, hB, hupd, -⟩ :=
    coframes_twoCopy_dΛ hl hc hph hP
  subst hcB2
  have hαα : α2 = α := hinj2 (by rw [hα2, hα])
  subst hαα
  have hf := hf_of_dets _ _ α2 hB (by rwa [← jtLab_update])
  have hsol : (fun j => g (decEnum (mixCols ω s t) hY2 j)) =
      -((jtLab (letterOf Endpoints.fracLetters) P.xi (decEnum (mixCols ω s t) hY2))⁻¹ *ᵥ
        fun i => letterOf Endpoints.fracLetters (P.xi i - t)) := by
    refine eq_neg_inv_of_row_equations _ hB _ _ ?_
    funext i
    have hxr : P.xi i ∈ mixRows ω := by
      rw [← betaX_twoCopy_d_eq hl hc hph]
      exact (mem_betaX_profile hP _).mpr ⟨i, rfl⟩
    have h1 := hrow _ hxr
    have hcol : ∑ y ∈ mixCols ω s t, g y * hΛ (P.xi i - y) =
        ∑ j, g (decEnum (mixCols ω s t) hY2 j) * hΛ (P.xi i - decEnum (mixCols ω s t) hY2 j) :=
      (sum_decEnum (mixCols ω s t) hY2 (fun y => g y * hΛ (P.xi i - y))).symm
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, jtLab, Matrix.of_apply,
      letterOf_fracΛ]
    rw [hcol] at h1
    rw [add_comm]
    refine Eq.trans ?_ h1
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsol' : ∀ c, g (decEnum (mixCols ω s t) hY2 c) = -(((jtLab (letterOf Endpoints.fracLetters)
      P.xi (decEnum (mixCols ω s t) hY2))⁻¹ *ᵥ fun i => letterOf Endpoints.fracLetters
        (P.xi i - t)) c) := fun c => by simpa using congrFun hsol c
  obtain ⟨hall, -⟩ := H hf
  obtain ⟨e, he, hQ, hco⟩ := hall jt
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have ha0 : 0 < (ordBp ω).card := by
    rw [card_ordBp_eq_mixCp hl hc hph]; omega
  have hfilt : ((mixCols ω s t).filter (2 * ω.period ≤ ·)).card = (ordBp ω).card :=
    card_filter_two_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
  have hαlt : α2.val < (ordBp ω).card := by
    obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
    have := (decEnum_lt_card_iff (mixCols ω s t) hY2 (2 * ω.period) α2).mp (by
      rw [hα2]; omega)
    rwa [hfilt] at this
  have hdet := baselineΛ_ne_zero hl hc hph hX2 hY2
  have hB0 : ∀ c : Fin (n + 1), (ordBp ω).card ≤ c.val →
      (jtLab (letterOf Endpoints.fracLetters) P.xi (decEnum (mixCols ω s t) hY2))⁻¹ c 0 = 0 := by
    intro c hcc
    have := mixBaseline_inv_zero_two hl hc hph hΛ hΛ_neg hX2 hY2 hdet c 0 hcc (by simpa using ha0)
    rw [hxi2, letterOf_fracΛ]
    exact this
  set B := jtLab (letterOf Endpoints.fracLetters) P.xi (decEnum (mixCols ω s t) hY2) with hBdef
  set bt : Fin (n + 1) → (FractionRing Lambda) :=
    fun i => letterOf Endpoints.fracLetters (P.xi i - t) with hbt
  set k := e.symm jt.castSucc with hk
  set d := e.symm (Fin.last n) with hd
  have hek : e k = jt.castSucc := by simp [hk]
  have hzk := he k
  rw [hek] at hzk
  have hprop : properCols P jt = P.zeta jt.castSucc := rfl
  have hkα : k = α2 := by
    by_contra hne
    rw [Function.update_of_ne hne] at hzk
    have hmem : (decEnum (mixCols ω s t) hY2) k ∈ mixCols ω s t := decEnum_mem _ _ k
    rw [← hzk, ← hprop, hjt] at hmem
    exact t_notMem_mixCols hl hc hph hmem
  have hdα : d ≠ α2 := by
    intro h
    have hzd := he d
    have hed : e d = Fin.last n := by simp [hd]
    rw [hed, Profile.zeta_last, h, Function.update_self] at hzd
    exact ht hzd.symm
  have hed : e d = Fin.last n := by simp [hd]
  have hzd := he d
  rw [hed, Profile.zeta_last, Function.update_of_ne hdα] at hzd
  have hcBd : (decEnum (mixCols ω s t) hY2) d = 0 := hzd.symm
  have hda : (ordBp ω).card ≤ d.val := by
    by_contra hlt
    push_neg at hlt
    have hk' : (ordBp ω).card < n + 1 := by
      have h1 := mixRows_card hl hc hph
      rw [hX2] at h1
      have h2 := card_ordBp_eq_mixCp hl hc hph
      omega
    set k' : Fin (n + 1) := ⟨(ordBp ω).card, hk'⟩ with hk'def
    have hk'α : k' ≠ α2 := fun h => by have := congrArg Fin.val h; simp [hk'def] at this; omega
    have hk2 : (decEnum (mixCols ω s t) hY2) k' < 2 * ω.period := by
      by_contra hge
      push_neg at hge
      have := (decEnum_lt_card_iff (mixCols ω s t) hY2 (2 * ω.period) k').mp hge
      rw [hfilt] at this
      simp [hk'def] at this
    have hd2 : 2 * ω.period ≤ (decEnum (mixCols ω s t) hY2) d :=
      (decEnum_lt_card_iff (mixCols ω s t) hY2 (2 * ω.period) d).mpr (by rw [hfilt]; exact hlt)
    have hz1 := he k'
    have hz2 := he d
    rw [Function.update_of_ne hk'α] at hz1
    rw [Function.update_of_ne hdα] at hz2
    have hlast : e d = Fin.last n := hed
    have := P.zeta_strictAnti.antitone (Fin.le_last (e k'))
    rw [hz1, ← hlast, hz2] at this
    omega
  have hQ' : zQ B bt α2 d 0 ≠ 0 := hQ
  have hQd : zQ B bt α2 d 0 = -((B⁻¹ *ᵥ bt) d * B⁻¹ α2 0) :=
    Q_col_lower B bt α2 d 0 hdα (hB0 d hda)
  rw [hQd] at hQ'
  have hX0 : B⁻¹ α2 0 ≠ 0 := fun h0 => hQ' (by rw [h0, mul_zero, neg_zero])
  have hd0 : (B⁻¹ *ᵥ bt) d ≠ 0 := fun h0 => hQ' (by rw [h0, zero_mul, neg_zero])
  have hco' : coframeVecOf Endpoints.fracLetters (betaDiagramOf P) jt =
      zQ B bt α2 k 0 / zQ B bt α2 d 0 := hco
  have hG : cofaceG P jt = coframeVecOf Endpoints.fracLetters (betaDiagramOf P) jt :=
    (coframeVec_frac_eq _ _).symm
  rw [hG, hco', hkα, Q_col_alpha, hQd]
  have hg0' : g 0 = -((B⁻¹ *ᵥ bt) d) := by
    have := hsol' d
    rw [hcBd] at this
    exact this
  rw [hg0']
  field_simp

end Z

end SkewRibbonRecognition
