/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleGapWindowRecords
import SkewRestorationBash.Exit.MultipleAssembly
import SkewRestorationBash.SameChildOriginalProfile

/-!
# `GapPositions` after a child, from its records

The reduction of the sweep step for the gap after a child ending at grid `a + t` to one analytic
statement, the equality of the flag position sets of the window of the link, the top cap or the
bottom cap with those of the native reference window (`hflags`).  Everything else is produced from
the records of the chain, the charts of the children, the cuts of the packed mate and the native
auxiliary of the mark (any attachment case and width: only the phases of the mark enter).

The two records are occurrences of the selected maximal-span noncell prime `f`, not of the child
whose end the gap follows: that child can be a cell or any other prime, and its gap lies between
two consecutive occurrences of `f` (link), above the highest (top cap) or below the lowest (bottom
cap).  The selected coordinate is `f`'s: `X = η.compose Z*` for a component `Z*` of the outer's
interior with at least two cells, so `c.top = span Z*·p + w ≥ 2p + w`, which gives `p ≤ c.top` and
`span (η.compose A) < c.top` for `A` a single cell.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix

/-- TODO-COPIED from `native_auxiliary_original_receipt` (`SameChildOriginalProfile`), with the
phases of the mark taken as a hypothesis in place of the width-one phases `(w, 0)`.  Nothing in the
statement or the proof uses the attachment case or the width. -/
theorem native_auxiliary_receipt_any {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t) {D X : Diagram} (hD : IsConnectedSkew D)
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hhigh : ω.period ≤ (c.top : ℤ)) (hchild : span (ω.compose D) < (c.top : ℕ))
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse D) = CornerGluing.translate u P.cells) :
    NativeForwardWordReceipt ω P.cells (span (thickenedCoarse D)) s t ∧
      c.residueMap (MvPolynomial.pderiv P.topVar P.schur) ≠ 0 := by
  let A := thickenedCoarse D
  let F := ω.compose A
  have hA := thickened_coarse_isConnectedSkew hD
  have hF : CornerGluing.IsConnectedSkew F := hω.isConnectedSkew_compose hA
  have hP' : F = SkewGluing.translate u P.cells := hP
  have hchart : ∃ v, P.cells = SkewGluing.translate v (ω.compose A) := by
    refine ⟨-u, ?_⟩
    change P.cells = SkewGluing.translate (-u) F
    rw [hP', SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  have hwords := native_forward_words_of_chart hω hp hph hA hchart
  have hSchur : CornerGluing.cellSchur F hF.1 = P.schur :=
    CornerGluing.cellSchur_eq_profile hF P u hP
  have htop : (P.topVar : ℕ) = CornerGluing.span F := by
    calc
      _ = CornerGluing.span P.cells := P.span_cells_eq_topVar.symm
      _ = CornerGluing.span (CornerGluing.translate u P.cells) :=
        (CornerGluing.span_translate u).symm
      _ = _ := (congrArg CornerGluing.span hP).symm
  refine ⟨hwords, ?_⟩
  rw [← hSchur, CornerGluing.pderiv_cellSchur_corner hF P.topVar htop,
    map_mul, map_pow, map_neg, map_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (native_auxiliary_cofactor_regular hω hD c hhigh hchild)

section Reference

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **The reference window of the narrow native auxiliary at its first gap.** -/
theorem reference_gap_window {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    {s₀ t₀ : ℤ} (hph : ω.HasPhases s₀ t₀) {A : Diagram} (hA : IsConnectedSkew A)
    (hhigh : ω.period ≤ (c.top : ℤ)) (hchild : span (ω.compose A) < (c.top : ℕ))
    {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : ω.compose (thickenedCoarse A) = CornerGluing.translate u P.cells) {d : ℕ}
    (hdp : ω.width + 1 + (d + 1) = ω.period.toNat) :
    NativeForwardWordReceipt ω P.cells (span (thickenedCoarse A)) s₀ t₀ ∧
      0 < span (thickenedCoarse A) ∧
      ∃ (J' : Type) (_ : Fintype J') (_ : DecidableEq J') (R S : J' ↪ Fin (d + 1))
        (U : ResidueChildWindow c ((P.topVar : ℕ) + 1) (d + 1) (Fin n) J' R S),
        U.start = ω.width + 1 ∧ U.rows = (Fin.succEmb n).trans (residueProbeRows P) ∧
          U.cols = Fin.castSuccEmb.trans (residueProbeCols P) := by
  obtain ⟨hrec, hreg⟩ := native_auxiliary_receipt_any hω hp hph hA c hhigh hchild P u hP
  have hAc := thickened_coarse_isConnectedSkew hA
  have hm : 0 < span (thickenedCoarse A) := by exact_mod_cast SkewGluing.span_pos hAc
  refine ⟨hrec, hm, ?_⟩
  obtain ⟨c1, c2⟩ := source_first_window_cuts hω hp hAc
  have hpt : ω.width + 1 + (d + 1) = ω.period.toNat := hdp
  have hpz : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hP' : ω.compose (thickenedCoarse A) = SkewGluing.translate u P.cells := hP
  have htop : (P.topVar : ℕ) = span (ω.compose (thickenedCoarse A)) := by
    have h1 : span (ω.compose (thickenedCoarse A)) = span P.cells := by
      rw [hP']; exact SkewGluing.span_translate _
    rw [h1]
    exact P.span_cells_eq_topVar.symm
  have hsp : ((span (ω.compose (thickenedCoarse A)) : ℕ) : ℤ) =
      (span (thickenedCoarse A) : ℤ) * ω.period + ω.widthZ :=
    MarkedInner.span_compose_Z hω hAc
  have hfit : ω.width + 1 + (d + 1) ≤ (P.topVar : ℕ) + 1 := by
    rw [htop]
    have : ω.period.toNat ≤ span (ω.compose (thickenedCoarse A)) := by
      have h2 : (ω.period.toNat : ℤ) ≤ ((span (ω.compose (thickenedCoarse A)) : ℕ) : ℤ) := by
        rw [hsp, hpz]
        have h3 : (1 : ℤ) ≤ (span (thickenedCoarse A) : ℤ) := by exact_mod_cast hm
        have h4 : 0 ≤ ω.widthZ := hω.2.2.1.1
        nlinarith [hω.period_pos]
      exact_mod_cast h2
    have e : ω.period.toNat = ω.width + 1 + (d + 1) := hpt.symm
    omega
  exact exists_gap_window c P u hP (ω.width + 1) (d + 1) hfit c1
    (by rw [hpt]; exact c2) hreg

end Reference

section LinkPositions

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)
  {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
  {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
  (hwhole : cellSchur H = cellSchur (η.compose D))
  (hspan : span H = span D * η.period.toNat + η.width)
  (hpacked : span D = (edgeComponents (interior D)).card + 1 +
    ∑ C ∈ edgeComponents (interior D), span C)

include hη hq hD hD2 hH hwhole hspan hpacked in
set_option maxHeartbeats 1600000 in
/-- **`GapPositions` for the gap after a child, through the link of two records.**  The only
analytic input is `hflags`: the window of the link and the reference window of the native auxiliary
have the same flag position sets. -/
theorem gapPositions_of_link_records {Ya Yb : Diagram} {xa xb : ℕ × ℕ} {a t t₀ aa d : ℕ}
    (hha : η.period.toNat ≤ span Ya) (hhb : η.period.toNat ≤ span Yb)
    (hra : ActualCellRecord H xa Ya) (hrb : ActualCellRecord H xb Yb)
    (hord : xa.1 + xa.2 ≤ xb.1)
    (ha : (minContent Yb - minContent H).toNat = a * η.period.toNat)
    (hsb : span Yb = t₀ * η.period.toNat + η.width) (ht₀ : t₀ ≤ t)
    (haa : (minContent Ya - minContent H).toNat = aa * η.period.toNat) (hgrid : a + t + 1 ≤ aa)
    (hend : ∃ Z ∈ edgeComponents (interior H), η.period.toNat ≤ span Z ∧ ∃ a' t' : ℕ,
      (minContent Z - minContent H).toNat = a' * η.period.toNat ∧
      span Z = t' * η.period.toNat + η.width ∧ a + t = a' + t')
    (hj : a + t + 1 < span D)
    (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    {s₀ t₀ : ℤ} (hph : η.HasPhases s₀ t₀)
    {A : Diagram} (hA : IsConnectedSkew A) (hhigh : η.period ≤ (c.top : ℤ))
    (hchild : span (η.compose A) < (c.top : ℕ))
    {nx : ℕ} (Paux : CornerGluing.Profile nx) (uaux : ℤ × ℤ)
    (hPaux : η.compose (thickenedCoarse A) = CornerGluing.translate uaux Paux.cells) :
    ∃ sa ea sb eb : Fin (cellProfile H).1, xa = (sa.val + 1, ea.val - sa.val + 1) ∧
      xb = (sb.val + 1, eb.val - sb.val + 1) ∧
      ∃ h : LinkHyps (cellProfile H).2 sa.val ea.val sb.val (eb.val - sa.val - 1),
        ∀ (Q : SkewGluing.Profile (eb.val - sa.val - 1))
          (hQx : Q.xi = (linkBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (linkBoard (cellProfile H).2 h).col),
          c.residueMap (MvPolynomial.pderiv (toCornerProfile Q).topVar
            (toCornerProfile Q).schur) ≠ 0 →
          (∀ (J J' : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype J')
            (_ : DecidableEq J') (R S : J ↪ Fin (d + 1)) (R' S' : J' ↪ Fin (d + 1))
            (W : ResidueChildWindow c (((toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
              (Fin (eb.val - sa.val - 1)) J R S)
            (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' R' S'),
            W.start = t * η.period.toNat + (η.width + 1) →
            W.rows = (Fin.succEmb (eb.val - sa.val - 1)).trans
              (residueProbeRows (toCornerProfile Q)) →
            W.cols = Fin.castSuccEmb.trans (residueProbeCols (toCornerProfile Q)) →
            U.start = η.width + 1 →
            U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux) →
            U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux) →
            Set.range R = Set.range R' ∧ Set.range S = Set.range S') →
          GapPositions η D H (a + t) := by
  obtain ⟨sa, ea, sb, eb, hxa, hxb, h, hLc, hFc, hdR, hdC, hζL, hcuts⟩ :=
    link_gap_cuts_of_records hη hq hD hD2 hH hwhole hspan hpacked hha hhb hra hrb hord ha hsb ht₀ haa hgrid hend hj
  refine ⟨sa, ea, sb, eb, hxa, hxb, h, fun Q hQx hQz hreg hflags => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hcuts Q hQx hQz
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have e : t * η.period.toNat + (η.width + 1) + (d + 1) = (t + 1) * η.period.toNat := by
    rw [Nat.add_mul, one_mul]; omega
  have hfit : t * η.period.toNat + (η.width + 1) + (d + 1) ≤
      ((toCornerProfile Q).topVar : ℕ) + 1 := by
    rw [e]
    have : (((t + 1) * η.period.toNat : ℕ) : ℤ) ≤ (((toCornerProfile Q).topVar : ℕ) : ℤ) := c3
    omega
  obtain ⟨J, _, _, R, S, W, hWs, hWr, hWc⟩ := exists_gap_window c (toCornerProfile Q) 0
    (CornerGluing.translate_zero.symm) _ (d + 1) hfit c1 (by rw [e]; exact c2) hreg
  obtain ⟨hrec, hm, J', _, _, R', S', U, hUs, hUr, hUc⟩ := reference_gap_window c hη hq hph hA
    hhigh hchild Paux uaux hPaux hdp
  have hfl := hflags J J' inferInstance inferInstance inferInstance inferInstance R S R' S' W U hWs hWr hWc hUs hUr hUc
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hQt : ((toCornerProfile Q).topVar : ℕ) = Q.topVar := rfl
  refine gapPositions_of_link hη hq hph hD hH hspan h Q hQx hQz Paux W U hWr hWc hUr hUc hfl hrec
    hm (by omega) hdp (by rw [hUs]; ring) ?_ (by rw [hWs]; omega) ?_ hLc hFc
    (fun i => hdR (a + t) d hdp i) (fun i => hdC (a + t) d hdp i) ?_
  · rw [hWs, hζL]; push_cast; ring
  · intro i
    have h3 : (((t + 1) * η.period.toNat : ℕ) : ℤ) ≤ ((Q.topVar : ℕ) : ℤ) := c3
    have h4 : (Q.topVar : ℤ) = Q.xi 0 := Q.topVar_coe
    rw [hWs]
    have := i.isLt
    have h5 : t * η.period.toNat + (η.width + 1) + i.val < (t + 1) * η.period.toNat := by
      rw [Nat.add_mul, one_mul]; omega
    have h6 : ((t * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) <
        (((t + 1) * η.period.toNat : ℕ) : ℤ) := by exact_mod_cast h5
    rw [← h4]
    linarith
  · intro i
    have h7 := hrec.1
    rw [hUs]
    have hi := i.isLt
    refine ⟨by omega, ?_⟩
    have h8 : (span Paux.cells : ℤ) = (span (thickenedCoarse A) : ℤ) * η.period + η.widthZ := h7
    have h9 : (1 : ℤ) ≤ (span (thickenedCoarse A) : ℤ) := by exact_mod_cast hm
    have h10 : 0 ≤ η.widthZ := hη.2.2.1.1
    have h11 : ((η.width + 1 + i.val : ℕ) : ℤ) < (span Paux.cells : ℤ) := by
      rw [h8]
      have : ((η.width + 1 + i.val : ℕ) : ℤ) < (η.period.toNat : ℤ) := by
        exact_mod_cast (by omega : η.width + 1 + i.val < η.period.toNat)
      rw [hpz] at this
      nlinarith [hη.period_pos]
    exact_mod_cast h11

include hη hq hD hD2 hH hwhole hspan hpacked in
/-- **`GapPositions` for the gap after a child, through the top cap.** -/
theorem gapPositions_of_cap_record {Y : Diagram} {x : ℕ × ℕ} {a t t₀ d : ℕ}
    (hh : η.period.toNat ≤ span Y) (hr : ActualCellRecord H x Y)
    (ha : (minContent Y - minContent H).toNat = a * η.period.toNat)
    (hs : span Y = t₀ * η.period.toNat + η.width) (ht₀ : t₀ ≤ t)
    (hend : ∃ Z ∈ edgeComponents (interior H), η.period.toNat ≤ span Z ∧ ∃ a' t' : ℕ,
      (minContent Z - minContent H).toNat = a' * η.period.toNat ∧
      span Z = t' * η.period.toNat + η.width ∧ a + t = a' + t')
    (hj : a + t + 1 < span D)
    (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    {s₀ t₀ : ℤ} (hph : η.HasPhases s₀ t₀)
    {A : Diagram} (hA : IsConnectedSkew A) (hhigh : η.period ≤ (c.top : ℤ))
    (hchild : span (η.compose A) < (c.top : ℕ))
    {nx : ℕ} (Paux : CornerGluing.Profile nx) (uaux : ℤ × ℤ)
    (hPaux : η.compose (thickenedCoarse A) = CornerGluing.translate uaux Paux.cells) :
    ∃ s e : Fin (cellProfile H).1, x = (s.val + 1, e.val - s.val + 1) ∧
      ∃ h : CapHyps (cellProfile H).2 s.val e.val,
        ∀ (Q : SkewGluing.Profile e.val)
          (hQx : Q.xi = (capBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (capBoard (cellProfile H).2 h).col),
          c.residueMap (MvPolynomial.pderiv (toCornerProfile Q).topVar
            (toCornerProfile Q).schur) ≠ 0 →
          (∀ (J J' : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype J')
            (_ : DecidableEq J') (R S : J ↪ Fin (d + 1)) (R' S' : J' ↪ Fin (d + 1))
            (W : ResidueChildWindow c (((toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
              (Fin e.val) J R S)
            (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' R' S'),
            W.start = t * η.period.toNat + (η.width + 1) →
            W.rows = (Fin.succEmb e.val).trans (residueProbeRows (toCornerProfile Q)) →
            W.cols = Fin.castSuccEmb.trans (residueProbeCols (toCornerProfile Q)) →
            U.start = η.width + 1 →
            U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux) →
            U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux) →
            Set.range R = Set.range R' ∧ Set.range S = Set.range S') →
          GapPositions η D H (a + t) := by
  obtain ⟨s, e, hx, h, hLc, hdR, hζl, hcuts⟩ := cap_gap_cuts_of_record hη hq hD hD2 hH hwhole
    hspan hpacked hh hr ha hs ht₀ hend hj
  refine ⟨s, e, hx, h, fun Q hQx hQz hreg hflags => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hcuts Q hQx hQz
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have e' : t * η.period.toNat + (η.width + 1) + (d + 1) = (t + 1) * η.period.toNat := by
    rw [Nat.add_mul, one_mul]; omega
  have hfit : t * η.period.toNat + (η.width + 1) + (d + 1) ≤
      ((toCornerProfile Q).topVar : ℕ) + 1 := by
    rw [e']
    have : (((t + 1) * η.period.toNat : ℕ) : ℤ) ≤ (((toCornerProfile Q).topVar : ℕ) : ℤ) := c3
    omega
  obtain ⟨J, _, _, R, S, W, hWs, hWr, hWc⟩ := exists_gap_window c (toCornerProfile Q) 0
    (CornerGluing.translate_zero.symm) _ (d + 1) hfit c1 (by rw [e']; exact c2) hreg
  obtain ⟨hrec, hm, J', _, _, R', S', U, hUs, hUr, hUc⟩ := reference_gap_window c hη hq hph hA
    hhigh hchild Paux uaux hPaux hdp
  have hfl := hflags J J' inferInstance inferInstance inferInstance inferInstance R S R' S' W U
    hWs hWr hWc hUs hUr hUc
  refine gapPositions_of_cap hη hq hph hD hH hspan h Q hQx hQz Paux W U hWr hWc hUr hUc hfl hrec
    hm (by omega) hdp (by rw [hUs]; ring) ?_ (by rw [hWs]; omega) hLc
    (fun i => hdR (a + t) d hdp i) ?_
  · rw [hWs, hζl]; push_cast; ring
  · intro i
    have h7 := hrec.1
    rw [hUs]
    have hi := i.isLt
    refine ⟨by omega, ?_⟩
    have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have h8 : (span Paux.cells : ℤ) = (span (thickenedCoarse A) : ℤ) * η.period + η.widthZ := h7
    have h9 : (1 : ℤ) ≤ (span (thickenedCoarse A) : ℤ) := by exact_mod_cast hm
    have h10 : 0 ≤ η.widthZ := hη.2.2.1.1
    have h11 : ((η.width + 1 + i.val : ℕ) : ℤ) < (span Paux.cells : ℤ) := by
      rw [h8]
      have : ((η.width + 1 + i.val : ℕ) : ℤ) < (η.period.toNat : ℤ) := by
        exact_mod_cast (by omega : η.width + 1 + i.val < η.period.toNat)
      rw [hpz] at this
      nlinarith [hη.period_pos]
    exact_mod_cast h11

include hη hq hD hD2 hH hwhole hspan hpacked in
/-- **`GapPositions` for the gap below the bottom cap's child.** -/
theorem gapPositions_of_bot_record {Y : Diagram} {x : ℕ × ℕ} {j aY d : ℕ}
    (hh : η.period.toNat ≤ span Y) (hr : ActualCellRecord H x Y)
    (ha : (minContent Y - minContent H).toNat = aY * η.period.toNat) (hgrid : j + 1 ≤ aY)
    (hend : ∃ Z ∈ edgeComponents (interior H), η.period.toNat ≤ span Z ∧ ∃ a t : ℕ,
      (minContent Z - minContent H).toNat = a * η.period.toNat ∧
      span Z = t * η.period.toNat + η.width ∧ j = a + t)
    (hj : j + 1 < span D) (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    {s₀ t₀ : ℤ} (hph : η.HasPhases s₀ t₀)
    {A : Diagram} (hA : IsConnectedSkew A) (hhigh : η.period ≤ (c.top : ℤ))
    (hchild : span (η.compose A) < (c.top : ℕ))
    {nx : ℕ} (Paux : CornerGluing.Profile nx) (uaux : ℤ × ℤ)
    (hPaux : η.compose (thickenedCoarse A) = CornerGluing.translate uaux Paux.cells) :
    ∃ s e : Fin (cellProfile H).1, x = (s.val + 1, e.val - s.val + 1) ∧
      ∀ {n' : ℕ} (hm : s.val + n' + 1 = (cellProfile H).1),
      ∃ h : BotCapHyps (cellProfile H).2 s.val e.val n',
        ∀ (Q : SkewGluing.Profile n')
          (hQx : Q.xi = (botBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (botBoard (cellProfile H).2 h).col),
          c.residueMap (MvPolynomial.pderiv (toCornerProfile Q).topVar
            (toCornerProfile Q).schur) ≠ 0 →
          (∀ (J J' : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype J')
            (_ : DecidableEq J') (R S : J ↪ Fin (d + 1)) (R' S' : J' ↪ Fin (d + 1))
            (W : ResidueChildWindow c (((toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
              (Fin n') J R S)
            (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' R' S'),
            W.start = j * η.period.toNat + (η.width + 1) →
            W.rows = (Fin.succEmb n').trans (residueProbeRows (toCornerProfile Q)) →
            W.cols = Fin.castSuccEmb.trans (residueProbeCols (toCornerProfile Q)) →
            U.start = η.width + 1 →
            U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux) →
            U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux) →
            Set.range R = Set.range R' ∧ Set.range S = Set.range S') →
          GapPositions η D H j := by
  obtain ⟨s, e, hx, hall⟩ := bot_gap_cuts_of_record hη hq hD hD2 hH hwhole hspan hpacked hh hr ha hgrid
    hend hj
  refine ⟨s, e, hx, fun {n'} hm => ?_⟩
  obtain ⟨h, hFc, hdC, hcuts⟩ := hall hm
  refine ⟨h, fun Q hQx hQz hreg hflags => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hcuts Q hQx hQz
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have e' : j * η.period.toNat + (η.width + 1) + (d + 1) = (j + 1) * η.period.toNat := by
    rw [Nat.add_mul, one_mul]; omega
  have hfit : j * η.period.toNat + (η.width + 1) + (d + 1) ≤
      ((toCornerProfile Q).topVar : ℕ) + 1 := by
    rw [e']
    have : (((j + 1) * η.period.toNat : ℕ) : ℤ) ≤ (((toCornerProfile Q).topVar : ℕ) : ℤ) := c3
    omega
  obtain ⟨J, _, _, R, S, W, hWs, hWr, hWc⟩ := exists_gap_window c (toCornerProfile Q) 0
    (CornerGluing.translate_zero.symm) _ (d + 1) hfit c1 (by rw [e']; exact c2) hreg
  obtain ⟨hrec, hm', J', _, _, R', S', U, hUs, hUr, hUc⟩ := reference_gap_window c hη hq hph hA
    hhigh hchild Paux uaux hPaux hdp
  have hfl := hflags J J' inferInstance inferInstance inferInstance inferInstance R S R' S' W U
    hWs hWr hWc hUs hUr hUc
  refine gapPositions_of_bot hη hq hph hD hH hspan h Q hQx hQz Paux W U hWr hWc hUr hUc hfl hrec
    hm' (by omega) hdp (by rw [hUs]; ring) hWs ?_ hFc (fun i => hdC j d hdp i) ?_
  · intro i
    have h3 : (((j + 1) * η.period.toNat : ℕ) : ℤ) ≤ ((Q.topVar : ℕ) : ℤ) := c3
    have h4 : (Q.topVar : ℤ) = Q.xi 0 := Q.topVar_coe
    rw [hWs]
    have := i.isLt
    have h5 : j * η.period.toNat + (η.width + 1) + i.val < (j + 1) * η.period.toNat := by
      rw [Nat.add_mul, one_mul]; omega
    have h6 : ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) <
        (((j + 1) * η.period.toNat : ℕ) : ℤ) := by exact_mod_cast h5
    rw [← h4]
    linarith
  · intro i
    have h7 := hrec.1
    rw [hUs]
    have hi := i.isLt
    refine ⟨by omega, ?_⟩
    have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have h8 : (span Paux.cells : ℤ) = (span (thickenedCoarse A) : ℤ) * η.period + η.widthZ := h7
    have h9 : (1 : ℤ) ≤ (span (thickenedCoarse A) : ℤ) := by exact_mod_cast hm'
    have h10 : 0 ≤ η.widthZ := hη.2.2.1.1
    have h11 : ((η.width + 1 + i.val : ℕ) : ℤ) < (span Paux.cells : ℤ) := by
      rw [h8]
      have : ((η.width + 1 + i.val : ℕ) : ℤ) < (η.period.toNat : ℤ) := by
        exact_mod_cast (by omega : η.width + 1 + i.val < η.period.toNat)
      rw [hpz] at this
      nlinarith [hη.period_pos]
    exact_mod_cast h11

end LinkPositions

end SkewRestorationBash
