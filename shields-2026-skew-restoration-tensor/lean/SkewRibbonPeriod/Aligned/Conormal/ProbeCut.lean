-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/ProbeCut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/ProbeCut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/ProbeCut.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.LowCut
import SkewRibbonPeriod.Aligned.Conormal.WholeCap
import SkewRibbonPeriod.Geometry.CompositeCoding

/-!
# The native window coframes of the row probe are low

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): the native
window coframes `g_{U,±}` "have degree less than `q`", and their product modulo `z^q` uses only raw
labels below `q`.

The row probe `Row_K ∘_η U` has singleton diagonals at the private residues `q - 1` of its first
block and `u` of its last block (`compose_singleton`), that is, label heights `H(q - 1) = 1` and
`H(N - q) = 1`, `N = K q + u`.  A label height one at a cut `c` says that the rows `I_i ≤ c` are
exactly the columns `C_i ≤ c` (`cut_of_height_one`), and the lower and upper cuts then make every
coefficient of `R L` up to `z^{q-1}` fixed by `∂_{h_m}` for every `m ≥ q`
(`row_probe_cap_low`).

Through `whole_cap_fine`, the same holds for every connected `F` with `s_F = s_{C ∘_η U}`,
`span C ≥ 2` (`whole_parent_cap_low`): this is `eq:whole-cap-product` with its right side read as
low.  The paper's next paragraph, the residue argument, is the converse for a single profile:
low coefficients up to `z^c` force label height one at `c` and at `ξ_0 - 1 - c`.  It is stated as
`CapLowCuts`, and `whole_parent_cuts` derives `H_F(q - 1) = 1` and `H_F(N_F - q) = 1` from it.
`CapLowCuts` is proved in `Conormal/CapCut.lean` (`cap_low_cuts`).

The lower-coframe half of that converse is proved here: if every coefficient of `R` alone up to
`z^c` is low, the lower cut holds (`profile_lower_cut`, from `srcU_low_cut`).

The low-degree claim for the row probe uses the legality of `η`: it fails for non-legal overlap
marks, whose row probe need not have singleton diagonals at the private residues.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Matrix

/-- Counting a predicate over `Fin (n + 1)` by its last element. -/
theorem card_filter_castSucc_last {n : ℕ} (p : Fin (n + 1) → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℤ) =
      ((Finset.univ.filter fun i : Fin n => p i.castSucc).card : ℤ) +
        (if p (Fin.last n) then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  push_cast
  congr 1

/-- Counting a predicate over `Fin (n + 1)` by its first element. -/
theorem card_filter_zero_succ {n : ℕ} (p : Fin (n + 1) → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℤ) =
      (if p 0 then 1 else 0) + ((Finset.univ.filter fun i : Fin n => p i.succ).card : ℤ) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  push_cast
  congr 1

theorem card_image_filter_le {m : ℕ} {f : Fin m → ℤ} (hf : StrictAnti f) (c : ℤ) :
    ((Finset.univ.image f).filter (· ≤ c)).card = (Finset.univ.filter fun i => f i ≤ c).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]

/-- **A label height one is a square cut.**  For a profile and `0 ≤ c < ξ_0`, label height one at
`c` says that the rows `ξ_{i+1} ≤ c` are exactly the columns `ζ_i ≤ c`. -/
theorem cut_of_height_one {n : ℕ} (P : Profile n) {c : ℤ} (h0 : 0 ≤ c) (hc : c < P.xi 0)
    (hH : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c = 1) :
    ∀ i : Fin n, P.xi i.succ ≤ c ↔ P.zeta i.castSucc ≤ c := by
  classical
  unfold height at hH
  rw [card_image_filter_le P.zeta_strictAnti, card_image_filter_le P.xi_strictAnti,
    card_filter_castSucc_last, card_filter_zero_succ, P.zeta_last,
    ite_eq_left_iff.mpr (fun h => absurd h0 h), ite_eq_right_iff.mpr (fun h => by omega)] at hH
  set A := Finset.univ.filter fun i : Fin n => P.xi i.succ ≤ c
  set B := Finset.univ.filter fun i : Fin n => P.zeta i.castSucc ≤ c
  have hAB : A ⊆ B := fun i hi => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (P.zeta_le_xi_succ i).trans hi
  have hcard : B.card ≤ A.card := by omega
  have heq : A = B := Finset.eq_of_subset_of_card_le hAB hcard
  intro i
  have := congrArg (i ∈ ·) heq
  simpa [A, B] using this

/-- The row `Row_K` has a singleton diagonal at every content. -/
theorem isSingletonAt_rowCells {K : ℕ} {j : ℕ} (hj : j < K) :
    IsSingletonAt (rowCells 0 (K : ℤ)) (j : ℤ) := by
  have hK : (0 : ℤ) < K := by omega
  unfold IsSingletonAt
  rw [minContent_rowCells hK, zero_add, diagLo_rowCells (by omega) (by omega)]
  symm
  apply diagHi_eq_of (l := 0)
  · rw [zero_add]; exact mem_rowCells.mpr ⟨rfl, by omega, by omega⟩
  · intro i hi
    have := (mem_rowCells.mp hi).1
    omega

/-- **The two singleton cuts of the row probe.**  For a legal mark of period `q ≥ 2` and width
`u`, the row probe `Row_K ∘_η U` has label height one at `q - 1` and at `(K - 1) q + u`. -/
theorem row_probe_heights {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {K : ℕ}
    (hK : 0 < K) :
    let G := η.compose (rowCells 0 (K : ℤ))
    let P := (cellProfile G).2
    height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (η.period - 1) = 1 ∧
      height (Finset.univ.image P.xi) (Finset.univ.image P.zeta)
        ((K - 1 : ℕ) * η.period + η.widthZ) = 1 := by
  intro G P
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hRow : IsConnectedSkew (rowCells 0 (K : ℤ)) := isConnectedSkew_rowCells hKz
  have hspR : span (rowCells 0 (K : ℤ)) = K := SkewMarkedFactor.span_rowCells'
  have hG : IsConnectedSkew G := hη.isConnectedSkew_compose hRow
  have hN : (span G : ℤ) = K * η.period + η.width := by
    have := MarkedInner.span_compose hRow hη
    rw [hspR] at this; exact this
  have hd : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg (by omega)
  have hwq := hη.2.2.1.2
  have hw0 : (0 : ℤ) ≤ η.width := by positivity
  obtain ⟨-, h2⟩ := compose_singleton hη hRow hq (j := 0) (by rw [hspR]; exact hK)
  obtain ⟨h1, -⟩ := compose_singleton hη hRow hq (j := K - 1) (by rw [hspR]; omega)
  have s2 := h2.2 (isSingletonAt_rowCells hK)
  have s1 := h1.2 (isSingletonAt_rowCells (by omega))
  rw [isSingletonAt_iff_height] at s1 s2
  constructor
  · have hk : η.period.toNat * 0 + (η.period.toNat - 1) < span G := by
      have hKq : (η.period : ℤ) ≤ K * η.period := by nlinarith
      have : ((η.period.toNat * 0 + (η.period.toNat - 1) : ℕ) : ℤ) < span G := by
        have : 1 ≤ η.period.toNat := by omega
        push_cast [Nat.cast_sub this]; rw [hd]; omega
      exact_mod_cast this
    have e := height_eq_labels hG hk
    rw [s2] at e
    have ee : (((η.period.toNat * 0 + (η.period.toNat - 1) : ℕ)) : ℤ) = η.period - 1 := by
      have : 1 ≤ η.period.toNat := by omega
      push_cast [Nat.cast_sub this]; rw [hd]; ring
    rw [ee] at e
    exact e.symm
  · have hk : η.period.toNat * (K - 1) + η.width < span G := by
      have e1 : ((η.period.toNat * (K - 1) + η.width : ℕ) : ℤ) =
          ((K : ℤ) - 1) * η.period + η.width := by push_cast [Nat.cast_sub hK]; rw [hd]; ring
      have : ((η.period.toNat * (K - 1) + η.width : ℕ) : ℤ) < span G := by
        rw [e1, hN]; nlinarith
      exact_mod_cast this
    have e := height_eq_labels hG hk
    rw [s1] at e
    have ee : (((η.period.toNat * (K - 1) + η.width : ℕ)) : ℤ) =
        ((K - 1 : ℕ) : ℤ) * η.period + η.widthZ := by
      push_cast; rw [hd]; unfold MarkedInner.widthZ; ring
    rw [ee] at e
    exact e.symm

/-- **Two square cuts make the low cap product low.**  If a profile has label height one at `c`
and at `ξ_0 - 1 - c`, every coefficient of `R L` up to `z^c` is fixed by `∂_{h_m}`, `m > c`. -/
theorem profile_cap_low {n : ℕ} (P : Profile n) {c : ℤ} (h0 : 0 ≤ c) (hc : c < P.xi 0 - 1 - c)
    (hlo : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c = 1)
    (hup : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (P.xi 0 - 1 - c) = 1)
    {m : ℕ+} (hm : c < (m : ℕ)) {t : ℕ} (ht : (t : ℤ) ≤ c) :
    gradK m ((srcR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) *
        srcL (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)).coeff t) = 0 := by
  have hC : ∀ j, 0 ≤ (P.zeta ∘ Fin.castSucc) j := fun j => by
    have := P.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc j))
    rw [P.zeta_last] at this
    exact this
  have hI : ∀ i, (P.xi ∘ Fin.succ) i ≤ P.xi 0 := fun i =>
    (P.xi_strictAnti (Fin.succ_pos i)).le
  have c1 := cut_of_height_one P h0 (by omega) hlo
  have c2 := cut_of_height_one P (c := P.xi 0 - 1 - c) (by omega) (by omega) hup
  refine gradK_cap_product_low _ _ _ (kappa_ne_zero_profile P) hC hI (c := c) c1
    (fun i => ?_) hm ht
  have := c2 i
  simp only [Function.comp_apply]
  constructor
  · intro h; by_contra h'; exact (by omega : ¬ P.xi i.succ ≤ P.xi 0 - 1 - c) (this.2 (by omega))
  · intro h; by_contra h'
    exact (by omega : ¬ P.zeta i.castSucc ≤ P.xi 0 - 1 - c) (this.1 (by omega))

/-- **The native window coframes are low.**  For a legal mark of period `q ≥ 2` and width `u`,
and `K ≥ 2`, every coefficient `[z^t] R L`, `t < q`, of the row probe `Row_K ∘_η U` is fixed by
`∂_{h_m}` for every `m ≥ q`. -/
theorem row_probe_cap_low {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {K : ℕ}
    (hK : 2 ≤ K) {m : ℕ+} (hm : η.period ≤ (m : ℕ)) {t : ℕ} (ht : (t : ℤ) < η.period) :
    gradK m ((srcR ((cellProfile (η.compose (rowCells 0 (K : ℤ)))).2.xi ∘ Fin.succ)
        ((cellProfile (η.compose (rowCells 0 (K : ℤ)))).2.zeta ∘ Fin.castSucc) *
      srcL ((cellProfile (η.compose (rowCells 0 (K : ℤ)))).2.xi ∘ Fin.succ)
        ((cellProfile (η.compose (rowCells 0 (K : ℤ)))).2.zeta ∘ Fin.castSucc)
        ((cellProfile (η.compose (rowCells 0 (K : ℤ)))).2.xi 0)).coeff t) = 0 := by
  obtain ⟨h1, h2⟩ := row_probe_heights hη hq (K := K) (by omega)
  have hKz : (0 : ℤ) < K := by exact_mod_cast (by omega : 0 < K)
  have hRow : IsConnectedSkew (rowCells 0 (K : ℤ)) := isConnectedSkew_rowCells hKz
  have hG := hη.isConnectedSkew_compose hRow
  have hN0 := span_eq_xi_zero hG
  have hsp := MarkedInner.span_compose hRow hη
  rw [SkewMarkedFactor.span_rowCells'] at hsp
  generalize (cellProfile (η.compose (rowCells 0 (K : ℤ)))).2 = P at h1 h2 hN0 ⊢
  have hN : P.xi 0 = K * η.period + η.width := by rw [← hN0, hsp]
  have hwq := hη.2.2.1.2
  have hK1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ K)]; ring
  have hKq : 2 * η.period ≤ (K : ℤ) * η.period := by
    have : (2 : ℤ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hw0 : (0 : ℤ) ≤ (η.width : ℤ) := Int.natCast_nonneg _
  refine profile_cap_low P (c := η.period - 1) (by omega) (by omega) h1 ?_ (by omega) (by omega)
  have e : P.xi 0 - 1 - (η.period - 1) = ((K - 1 : ℕ) : ℤ) * η.period + η.widthZ := by
    rw [hN, hK1]; unfold MarkedInner.widthZ; ring
  rw [e]
  exact h2

/-- **`eq:whole-cap-product`, low form.**  Let `η` be a legal mark of period `q ≥ 2` and width `u`,
`C` connected of span `K ≥ 2`, and `F` any connected diagram with `s_F = s_{C ∘_η U}`.  Every
coefficient `[z^t] R_F L_F`, `t < q`, of the endpoint coframe product of `F` is fixed by `∂_{h_m}`
for every `m ≥ q`: it agrees with the native window coefficient of the row probe `Row_K ∘_η U`
(`whole_cap_fine`), which is low (`row_probe_cap_low`). -/
theorem whole_parent_cap_low {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ span C) {F : Diagram}
    (hF : IsConnectedSkew F) (hFs : cellSchur F = cellSchur (η.compose C)) {m : ℕ+}
    (hm : η.period ≤ (m : ℕ)) {t : ℕ} (ht : (t : ℤ) < η.period) :
    gradK m ((srcR ((cellProfile F).2.xi ∘ Fin.succ) ((cellProfile F).2.zeta ∘ Fin.castSucc) *
      srcL ((cellProfile F).2.xi ∘ Fin.succ) ((cellProfile F).2.zeta ∘ Fin.castSucc)
        ((cellProfile F).2.xi 0)).coeff t) = 0 := by
  set K : ℕ+ := ⟨span C, by omega⟩ with hKdef
  have hK : (K : ℕ) = span C := rfl
  have hq0 := hη.period_pos
  have hd : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hq0.le
  have hwq := hη.2.2.1.2
  have hw0 : (0 : ℤ) ≤ (η.width : ℤ) := Int.natCast_nonneg _
  have hKz : (0 : ℤ) < (K : ℕ) := by exact_mod_cast K.pos
  have hRow : IsConnectedSkew (rowCells 0 ((K : ℕ) : ℤ)) := isConnectedSkew_rowCells hKz
  have hRK : (K : ℕ) = span (rowCells 0 ((K : ℕ) : ℤ)) := by
    rw [SkewMarkedFactor.span_rowCells']
  have hGc := hη.isConnectedSkew_compose hC
  have hGr := hη.isConnectedSkew_compose hRow
  have hspF : span F = span (η.compose C) := span_eq_of_cellSchur_eq hF hGc hFs
  have hNC : (span (η.compose C) : ℤ) = (K : ℕ) * η.period + η.width := by
    rw [MarkedInner.span_compose hC hη, hK]
  have htopf : (((pv (periodPNat η hη) η.width K : ℕ+) : ℕ) : ℤ) = (cellProfile F).2.xi 0 := by
    rw [← span_eq_xi_zero hF, hspF, hNC, pv_coe, periodPNat_coe]
    push_cast; rw [hd]
  have htopr : (((pv (periodPNat η hη) η.width K : ℕ+) : ℕ) : ℤ) =
      (cellProfile (η.compose (rowCells 0 ((K : ℕ) : ℤ)))).2.xi 0 := by
    rw [← span_eq_xi_zero hGr, MarkedInner.span_compose hRow hη, pv_coe, periodPNat_coe, ← hRK]
    push_cast; rw [hd]
  have hSf : compositionMap η (cellSchur C) = fullNormalizer η C * (cellProfile F).2.schur := by
    rw [compositionMap_cellSchur hη hC, ← hFs, cellSchur_of_isConnectedSkew hF]
  have hSr : compositionMap η (cellSchur (rowCells 0 ((K : ℕ) : ℤ))) =
      fullNormalizer η (rowCells 0 ((K : ℕ) : ℤ)) *
        (cellProfile (η.compose (rowCells 0 ((K : ℕ) : ℤ)))).2.schur := by
    rw [compositionMap_cellSchur hη hRow, cellSchur_of_isConnectedSkew hGr]
  -- the label `s = N - t` on the last open band
  have hqn : (η.period.toNat : ℤ) = η.period := hd
  have hsN : 0 < (K : ℕ) * η.period.toNat + η.width - t := by
    have : (t : ℤ) < (K : ℕ) * η.period.toNat + η.width := by
      have : (η.period : ℤ) ≤ (K : ℕ) * η.period := by nlinarith
      rw [hqn] at *; nlinarith
    omega
  set s : ℕ+ := ⟨(K : ℕ) * η.period.toNat + η.width - t, hsN⟩ with hsdef
  have hsv : ((s : ℕ) : ℤ) = (K : ℕ) * η.period + η.width - t := by
    have : t ≤ (K : ℕ) * η.period.toNat + η.width := by omega
    simp only [hsdef, PNat.mk_coe]; push_cast [Nat.cast_sub this]; rw [hqn]
  have hK2 : (2 : ℤ) ≤ (K : ℕ) := by exact_mod_cast (show 2 ≤ (K : ℕ) from hC2)
  have hqs : η.period.toNat ≤ (s : ℕ) := by
    have : (η.period.toNat : ℤ) ≤ (s : ℕ) := by rw [hsv, hqn]; nlinarith
    exact_mod_cast this
  have hs1 : ((K : ℕ) - 1) * η.period.toNat + η.width < (s : ℕ) := by
    have h1 : ((((K : ℕ) - 1) * η.period.toNat + η.width : ℕ) : ℤ) < (s : ℕ) := by
      rw [hsv]; push_cast [Nat.cast_sub (by omega : 1 ≤ (K : ℕ))]; rw [hqn]; nlinarith
    exact_mod_cast h1
  have hs2 : (s : ℕ) ≤ (K : ℕ) * η.period.toNat + η.width := by
    have : ((s : ℕ) : ℤ) ≤ (((K : ℕ) * η.period.toNat + η.width : ℕ) : ℤ) := by
      rw [hsv]; push_cast; rw [hqn]; omega
    exact_mod_cast this
  have ef := whole_cap_fine hη hC K hK (fullNormalizer_ne_zero hη C)
    (fullNormalizer_mem_supported hη C) (cellProfile F).2 hSf htopf hqs hs1 hs2
  have er := whole_cap_fine hη hRow K hRK (fullNormalizer_ne_zero hη _)
    (fullNormalizer_mem_supported hη _) _ hSr htopr hqs hs1 hs2
  have hc0 : iota (pderiv (pv (periodPNat η hη) η.width K) (compositionMap η (X K))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).2 (pivot_coeff_ne_zero hη K)
  have heq := mul_right_cancel₀ hc0 (ef.trans er.symm)
  have htf : ((cellProfile F).2.xi 0 - (s : ℕ)).toNat = t := by
    rw [← htopf, hsv, pv_coe, periodPNat_coe]; push_cast; rw [hqn]; omega
  have htr : ((cellProfile (η.compose (rowCells 0 ((K : ℕ) : ℤ)))).2.xi 0 - (s : ℕ)).toNat = t := by
    rw [← htopr, hsv, pv_coe, periodPNat_coe]; push_cast; rw [hqn]; omega
  rw [htf, htr] at heq
  rw [heq]
  exact row_probe_cap_low hη hq (K := (K : ℕ)) hC2 hm ht

/-- **Physical boundedness from a low cap product** (statement).  If every coefficient
`[z^t] R L`, `t ≤ c`, of a profile's endpoint coframe product is fixed by `∂_{h_m}` for every
`m > c`, and `2 c + 1 < ξ_0`, then the profile has label height one at `c` and at `ξ_0 - 1 - c`.
This is the converse of `profile_cap_low`, and the residue paragraph of `lem:conormal-caps`. -/
def CapLowCuts : Prop :=
  ∀ (n : ℕ) (P : Profile n) (c : ℤ), 0 ≤ c → c < P.xi 0 - 1 - c →
    (∀ m : ℕ+, c < (m : ℕ) → ∀ t : ℕ, (t : ℤ) ≤ c →
      gradK m ((srcR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) *
        srcL (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)).coeff t) = 0) →
    height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) c = 1 ∧
      height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (P.xi 0 - 1 - c) = 1

/-- **`H_F(q - 1) = 1` and `H_F(N_F - q) = 1`**, from `CapLowCuts`.  Every connected `F` with
`s_F = s_{C ∘_η U}`, `span C ≥ 2`, has singleton cuts at `q - 1` and `N_F - q`. -/
theorem whole_parent_cuts (hcut : CapLowCuts) {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ span C) {F : Diagram}
    (hF : IsConnectedSkew F) (hFs : cellSchur F = cellSchur (η.compose C)) :
    height (Finset.univ.image (cellProfile F).2.xi) (Finset.univ.image (cellProfile F).2.zeta)
        (η.period - 1) = 1 ∧
      height (Finset.univ.image (cellProfile F).2.xi) (Finset.univ.image (cellProfile F).2.zeta)
        ((cellProfile F).2.xi 0 - η.period) = 1 := by
  have hGc := hη.isConnectedSkew_compose hC
  have hspF : span F = span (η.compose C) := span_eq_of_cellSchur_eq hF hGc hFs
  have hN : (cellProfile F).2.xi 0 = span C * η.period + η.width := by
    rw [← span_eq_xi_zero hF, hspF, MarkedInner.span_compose hC hη]
  have hw0 : (0 : ℤ) ≤ (η.width : ℤ) := Int.natCast_nonneg _
  have hC2' : (2 : ℤ) ≤ span C := by exact_mod_cast hC2
  have h := hcut _ (cellProfile F).2 (η.period - 1) (by omega) (by rw [hN]; nlinarith)
    (fun m hm t ht => whole_parent_cap_low hη hq hC hC2 hF hFs (by omega) (by omega))
  refine ⟨h.1, ?_⟩
  have e : (cellProfile F).2.xi 0 - 1 - (η.period - 1) = (cellProfile F).2.xi 0 - η.period := by
    ring
  rw [← e]; exact h.2

/-- **A feasible sub-board is nonsingular.**  Rows `α` and columns `β` of `A = JT(I, C)` whose
lists `I ∘ α`, `C ∘ β` are strictly decreasing with `C (β k) ≤ I (α k)`: a vector supported on the
columns `β` that is annihilated by the rows `α` is zero. -/
theorem subboard_kernel_zero {n m : ℕ} (I C : Fin n → ℤ) (α β : Fin m → Fin n)
    (hβ : Function.Injective β) (hξ : StrictAnti (I ∘ α)) (hζ : StrictAnti (C ∘ β))
    (hle : ∀ k, C (β k) ≤ I (α k)) (z : Fin n → LamK) (hz : ∀ j, j ∉ Set.range β → z j = 0)
    (h : ∀ k, ∑ j, srcMat I C (α k) j * z j = 0) : z = 0 := by
  set M : Matrix (Fin m) (Fin m) LamK := (jtMatrix (I ∘ α) (C ∘ β)).map iota with hM
  have hdet : M.det ≠ 0 := by
    rw [hM]
    change (iota.mapMatrix (jtMatrix (I ∘ α) (C ∘ β))).det ≠ 0
    rw [← RingHom.map_det]
    refine (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).2 ?_
    exact (leadC_betaDet hξ hζ hle).coeff_ne_zero one_ne_zero
  have hy : M *ᵥ (z ∘ β) = 0 := by
    funext k
    rw [Pi.zero_apply, ← h k]
    simp only [mulVec, dotProduct, hM, Matrix.map_apply, Function.comp_apply]
    refine Fintype.sum_of_injective β hβ _ _ (fun j hj => by rw [hz j hj, mul_zero]) fun l => ?_
    simp [srcMat, jtMatrix]
  have hy0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hy
  funext j
  by_cases hj : j ∈ Set.range β
  · obtain ⟨l, rfl⟩ := hj
    exact congrFun hy0 l
  · exact hz j hj

/-- **The lower cut from a low lower coframe.**  For strictly decreasing lists `I`, `C` with
`0 < C_i ≤ I_i` and `A = JT(I, C)` nonsingular, if every solution coordinate `u_j` with
`C_j ≤ c` is fixed by `∂_{h_m}` for every `m > c`, then the rows `I_i ≤ c` are exactly the
columns `C_i ≤ c`.  If `C_{i₀} ≤ c < I_{i₀}`, let `s ≤ i₀` be the first row after the last cut
`C_{k} > I_{k+1}`, `k < i₀`.  The rows from `s` see only the columns from `s`, so `∂_{h_{I_s}} u`
restricted there solves `B x = e_s`; a vanishing `x_{i₀}` would leave `x` in the kernel of the
feasible sub-board with row `s` and column `i₀` deleted (`subboard_kernel_zero`). -/
theorem srcU_low_cut {n : ℕ} (I C : Fin n → ℤ) (hI : StrictAnti I) (hCa : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) (hκ : (jtMatrix I C).det ≠ 0) {c : ℤ}
    (h0 : 0 ≤ c) (hlow : ∀ m : ℕ+, c < (m : ℕ) → ∀ j, C j ≤ c → gradK m (srcU I C j) = 0) :
    ∀ i, I i ≤ c ↔ C i ≤ c := by
  classical
  intro i0
  refine ⟨fun h => (hle i0).trans h, fun hCi => ?_⟩
  by_contra hIi
  push Not at hIi
  -- the first row after the last cut below `i₀`
  have hex : ∃ s : ℕ, s ≤ i0 ∧ ∀ k : ℕ, s ≤ k → (hk : k + 1 < n) → k < i0 →
      C ⟨k, by omega⟩ ≤ I ⟨k + 1, hk⟩ := ⟨i0, le_rfl, fun k h1 _ h2 => by omega⟩
  set s := Nat.find hex with hsdef
  obtain ⟨hsi, hsno⟩ := Nat.find_spec hex
  have hsn : s < n := lt_of_le_of_lt hsi i0.2
  set S : Fin n := ⟨s, hsn⟩ with hS
  have hcut : ∀ j : Fin n, (j : ℕ) < s → ∀ i : Fin n, s ≤ (i : ℕ) → I i < C j := by
    intro j hj i hi
    have hs0 : 0 < s := by omega
    have hmin := Nat.find_min hex (show s - 1 < s by omega)
    simp only [not_and, not_forall, not_le] at hmin
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hmin (by omega)
    have hks : k = s - 1 := by
      by_contra hne
      have := hsno k (by omega) hk2 hk3
      exact absurd this (not_le.2 hk4)
    subst hks
    have e1 : I i ≤ I ⟨s - 1 + 1, hk2⟩ := hI.antitone (show (⟨s - 1 + 1, hk2⟩ : Fin n) ≤ i from by
      change s - 1 + 1 ≤ (i : ℕ); omega)
    have e2 : C ⟨s - 1, by omega⟩ ≤ C j := hCa.antitone (show j ≤ (⟨s - 1, by omega⟩ : Fin n) from by
      change (j : ℕ) ≤ s - 1; omega)
    omega
  have hIs : c < I S := by
    have : I i0 ≤ I S := hI.antitone (show S ≤ i0 from hsi)
    omega
  set m : ℕ+ := ⟨(I S).toNat, by omega⟩ with hm
  have hmv : ((m : ℕ) : ℤ) = I S := by simp only [hm, PNat.mk_coe]; omega
  have hmc : c < ((m : ℕ) : ℤ) := by rw [hmv]; exact hIs
  set D := gradK m with hD
  have hA : (srcMat I C).det ≠ 0 := (srcMat_unit I C hκ).ne_zero
  have hAu : srcMat I C *ᵥ srcU I C = srcB I := by
    unfold srcU
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  set z : Fin n → LamK := fun j => if s ≤ (j : ℕ) then D (srcU I C j) else 0 with hz
  -- the differentiated rows from `s`
  have hrow : ∀ i : Fin n, s ≤ (i : ℕ) → ∑ j, srcMat I C i j * z j = D (srcB I i) := by
    intro i hi
    have hd := congrArg D (congrFun hAu i)
    simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul] at hd
    rw [← hd]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hDA : D (srcMat I C i j) = 0 := by
      simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply, hD]
      have : I i ≤ I S := hI.antitone (show S ≤ i from hi)
      have := hpos j
      exact gradK_iota_hh_lt (by rw [hmv]; omega)
    rw [hDA, mul_zero, add_zero]
    simp only [hz]
    split_ifs with hj
    · ring
    · simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
      rw [hh_of_neg (by have := hcut j (by omega) i hi; omega), map_zero, zero_mul, zero_mul]
  have hDb : ∀ i : Fin n, D (srcB I i) = if i = S then 1 else 0 := by
    intro i
    simp only [srcB, hD]
    rw [gradK_iota_hh]
    by_cases h : i = S
    · rw [if_pos (by rw [h, hmv]), if_pos h]
    · rw [if_neg h, if_neg]
      intro e
      exact h (hI.injective (by rw [← hmv]; exact e))
  -- `z` vanishes at the low column `i₀`
  have hzi0 : z i0 = 0 := by
    show (if s ≤ (i0 : ℕ) then D (srcU I C i0) else 0) = 0
    rw [if_pos hsi]
    exact hlow m (by exact_mod_cast hmc) i0 hCi
  -- the sub-board without row `s` and column `i₀`
  set r := n - s - 1 with hr
  let α : Fin r → Fin n := fun k => ⟨s + 1 + k, by omega⟩
  set β : Fin r → Fin n := fun k =>
    if s + (k : ℕ) < i0 then ⟨s + k, by omega⟩ else ⟨s + k + 1, by omega⟩ with hβdef
  have hβ : Function.Injective β := by
    intro a b hab
    simp only [hβdef] at hab
    apply Fin.ext
    split_ifs at hab with h1 h2 h2 <;> simp only [Fin.mk.injEq] at hab <;> omega
  have hβv : ∀ k : Fin r, (β k : ℕ) = if s + (k : ℕ) < i0 then s + k else s + k + 1 := by
    intro k; simp only [hβdef]; split_ifs <;> rfl
  have hξ : StrictAnti (I ∘ α) := fun a b hab => hI (show α a < α b from by
    change s + 1 + (a : ℕ) < s + 1 + b; exact Nat.add_lt_add_left hab _)
  have hζ : StrictAnti (C ∘ β) := fun a b hab => hCa (show β a < β b from by
    change (β a : ℕ) < β b; rw [hβv, hβv]; have : (a : ℕ) < b := hab; split_ifs <;> omega)
  have hle' : ∀ k, C (β k) ≤ I (α k) := by
    intro k
    by_cases h : s + (k : ℕ) < i0
    · have e : β k = ⟨s + k, by omega⟩ := by simp only [hβdef, if_pos h]
      have ea : α k = ⟨s + k + 1, by omega⟩ := Fin.ext (by simp only [α]; omega)
      rw [e, ea]
      exact hsno (s + k) (by omega) (by omega) h
    · have e : β k = α k := by
        simp only [hβdef, α, if_neg h]; apply Fin.ext; simp only; omega
      rw [e]; exact hle _
  have hzr : ∀ j, j ∉ Set.range β → z j = 0 := by
    intro j hj
    by_cases hjs : s ≤ (j : ℕ)
    · by_cases hji : j = i0
      · rw [hji]; exact hzi0
      · exfalso; apply hj
        by_cases hlt : (j : ℕ) < i0
        · refine ⟨⟨(j : ℕ) - s, by omega⟩, ?_⟩
          apply Fin.ext; rw [hβv]; simp only; split_ifs <;> omega
        · have : (i0 : ℕ) < j := by
            rcases lt_or_eq_of_le (not_lt.1 hlt) with h | h
            · exact h
            · exact absurd (Fin.ext h.symm) hji
          refine ⟨⟨(j : ℕ) - s - 1, by omega⟩, ?_⟩
          apply Fin.ext; rw [hβv]; simp only; split_ifs <;> omega
    · simp only [hz, if_neg hjs]
  have hker : ∀ k, ∑ j, srcMat I C (α k) j * z j = 0 := by
    intro k
    rw [hrow (α k) (by change s ≤ s + 1 + (k : ℕ); omega), hDb, if_neg]
    intro e
    have := congrArg Fin.val e
    simp only [α, hS] at this
    omega
  have hz0 := subboard_kernel_zero I C α β hβ hξ hζ hle' z hzr hker
  have hs1 := hrow S le_rfl
  rw [hDb, if_pos rfl, hz0] at hs1
  simp at hs1

/-- The coefficient of `z^{C_j}` in the lower coframe is `-u_j`, for positive distinct `C`. -/
theorem srcR_coeff_col {n : ℕ} (I C : Fin n → ℤ) (hC : Function.Injective C)
    (hpos : ∀ j, 0 < C j) (j : Fin n) : (srcR I C).coeff (C j).toNat = -srcU I C j := by
  unfold srcR
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
      if_neg (by have := hpos j; omega), zero_sub]
  · intro k _ hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
    intro e
    exact hk (hC (by have := hpos j; have := hpos k; omega))
  · simp

/-- **The lower cut of a profile from a low lower coframe.**  If every coefficient of the lower
endpoint coframe `R` up to `z^c` is fixed by `∂_{h_m}` for every `m > c`, the profile has label
height one at `c`.  This is the lower-coframe half of `CapLowCuts`. -/
theorem profile_lower_cut {n : ℕ} (P : Profile n) {c : ℤ} (h0 : 0 ≤ c)
    (hlow : ∀ m : ℕ+, c < (m : ℕ) → ∀ t : ℕ, (t : ℤ) ≤ c →
      gradK m ((srcR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).coeff t) = 0) :
    ∀ i : Fin n, P.xi i.succ ≤ c ↔ P.zeta i.castSucc ≤ c := by
  have hpos : ∀ j : Fin n, 0 < (P.zeta ∘ Fin.castSucc) j := fun j => by
    have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [P.zeta_last] at this
    exact this
  have hCa : StrictAnti (P.zeta ∘ Fin.castSucc) := fun a b h =>
    P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
  have hIa : StrictAnti (P.xi ∘ Fin.succ) := fun a b h => P.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)
  refine srcU_low_cut _ _ hIa hCa (fun i => P.zeta_le_xi_succ i) hpos (kappa_ne_zero_profile P) h0
    (fun m hm j hj => ?_)
  have e := srcR_coeff_col (P.xi ∘ Fin.succ) _ hCa.injective hpos j
  have := hlow m hm ((P.zeta ∘ Fin.castSucc) j).toNat (by have := hpos j; omega)
  rw [e, map_neg, neg_eq_zero] at this
  exact this

end SkewRibbonPeriod
