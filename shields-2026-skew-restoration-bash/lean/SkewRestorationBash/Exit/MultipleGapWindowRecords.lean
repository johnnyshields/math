/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleGapWindow
import SkewRestorationBash.Exit.MultipleLinkGapCuts

/-!
# The residue window of the gap after a child, for the link, the cap and the bottom cap

The window of a gap is built from its two cuts (`exists_gap_window`).  For a link, a top cap or a
bottom cap of actual records, the cuts, the window's position inside the board and the labels are
those of `MultipleLinkGapCuts`; the only extra input is the regularity of the signed top cofactor
of the board at the selected coordinate.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix

section Windows

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)
  {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
  {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
  (hwhole : cellSchur H = cellSchur (η.compose D))
  (hspan : span H = span D * η.period.toNat + η.width)
  (hpacked : span D = (edgeComponents (interior D)).card + 1 +
    ∑ C ∈ edgeComponents (interior D), span C)

include hη hq hD hD2 hH hwhole hspan hpacked in
/-- **The window of the gap after a child, in the link.** -/
theorem link_gap_window_of_records {Ya Yb : Diagram} {xa xb : ℕ × ℕ} {a t t₀ aa d : ℕ}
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
    (hdp : η.width + 1 + (d + 1) = η.period.toNat) :
    ∃ sa ea sb eb : Fin (cellProfile H).1, xa = (sa.val + 1, ea.val - sa.val + 1) ∧
      xb = (sb.val + 1, eb.val - sb.val + 1) ∧
      ∃ h : LinkHyps (cellProfile H).2 sa.val ea.val sb.val (eb.val - sa.val - 1),
        ∀ (Q : SkewGluing.Profile (eb.val - sa.val - 1))
          (hQx : Q.xi = (linkBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (linkBoard (cellProfile H).2 h).col),
          c.residueMap (MvPolynomial.pderiv (toCornerProfile Q).topVar
            (toCornerProfile Q).schur) ≠ 0 →
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (R S : J ↪ Fin (d + 1))
            (W : ResidueChildWindow c (((toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
              (Fin (eb.val - sa.val - 1)) J R S),
            W.start = t * η.period.toNat + (η.width + 1) ∧
              W.rows = (Fin.succEmb (eb.val - sa.val - 1)).trans
                (residueProbeRows (toCornerProfile Q)) ∧
              W.cols = Fin.castSuccEmb.trans (residueProbeCols (toCornerProfile Q)) := by
  obtain ⟨sa, ea, sb, eb, hxa, hxb, h, -, -, -, -, -, hcuts⟩ := link_gap_cuts_of_records hη hq hD hD2 hH hwhole
    hspan hpacked hha hhb hra hrb hord ha hsb ht₀ haa hgrid hend hj
  refine ⟨sa, ea, sb, eb, hxa, hxb, h, fun Q hQx hQz hreg => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hcuts Q hQx hQz
  have e : t * η.period.toNat + (η.width + 1) + (d + 1) = (t + 1) * η.period.toNat := by
    rw [Nat.add_mul, one_mul]; omega
  have hfit : t * η.period.toNat + (η.width + 1) + (d + 1) ≤ ((toCornerProfile Q).topVar : ℕ) + 1 := by
    rw [e]
    have : (((t + 1) * η.period.toNat : ℕ) : ℤ) ≤ (((toCornerProfile Q).topVar : ℕ) : ℤ) := c3
    omega
  exact exists_gap_window c (toCornerProfile Q) 0 (CornerGluing.translate_zero.symm) _ (d + 1) hfit
    c1 (by rw [e]; exact c2) hreg

include hη hq hD hD2 hH hwhole hspan hpacked in
/-- **The window of the gap after a child, in the top cap.** -/
theorem cap_gap_window_of_record {Y : Diagram} {x : ℕ × ℕ} {a t t₀ d : ℕ}
    (hh : η.period.toNat ≤ span Y) (hr : ActualCellRecord H x Y)
    (ha : (minContent Y - minContent H).toNat = a * η.period.toNat)
    (hs : span Y = t₀ * η.period.toNat + η.width) (ht₀ : t₀ ≤ t)
    (hend : ∃ Z ∈ edgeComponents (interior H), η.period.toNat ≤ span Z ∧ ∃ a' t' : ℕ,
      (minContent Z - minContent H).toNat = a' * η.period.toNat ∧
      span Z = t' * η.period.toNat + η.width ∧ a + t = a' + t')
    (hj : a + t + 1 < span D)
    (hdp : η.width + 1 + (d + 1) = η.period.toNat) :
    ∃ s e : Fin (cellProfile H).1, x = (s.val + 1, e.val - s.val + 1) ∧
      ∃ h : CapHyps (cellProfile H).2 s.val e.val,
        ∀ (Q : SkewGluing.Profile e.val)
          (hQx : Q.xi = (capBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (capBoard (cellProfile H).2 h).col),
          c.residueMap (MvPolynomial.pderiv (toCornerProfile Q).topVar
            (toCornerProfile Q).schur) ≠ 0 →
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (R S : J ↪ Fin (d + 1))
            (W : ResidueChildWindow c (((toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
              (Fin e.val) J R S),
            W.start = t * η.period.toNat + (η.width + 1) ∧
              W.rows = (Fin.succEmb e.val).trans (residueProbeRows (toCornerProfile Q)) ∧
              W.cols = Fin.castSuccEmb.trans (residueProbeCols (toCornerProfile Q)) := by
  obtain ⟨s, e, hx, h, -, -, -, hcuts⟩ := cap_gap_cuts_of_record hη hq hD hD2 hH hwhole hspan hpacked hh hr
    ha hs ht₀ hend hj
  refine ⟨s, e, hx, h, fun Q hQx hQz hreg => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hcuts Q hQx hQz
  have e' : t * η.period.toNat + (η.width + 1) + (d + 1) = (t + 1) * η.period.toNat := by
    rw [Nat.add_mul, one_mul]; omega
  have hfit : t * η.period.toNat + (η.width + 1) + (d + 1) ≤ ((toCornerProfile Q).topVar : ℕ) + 1 := by
    rw [e']
    have : (((t + 1) * η.period.toNat : ℕ) : ℤ) ≤ (((toCornerProfile Q).topVar : ℕ) : ℤ) := c3
    omega
  exact exists_gap_window c (toCornerProfile Q) 0 (CornerGluing.translate_zero.symm) _ (d + 1) hfit
    c1 (by rw [e']; exact c2) hreg

include hη hq hD hD2 hH hwhole hspan hpacked in
/-- **The window of the gap below the bottom cap's child.** -/
theorem bot_gap_window_of_record {Y : Diagram} {x : ℕ × ℕ} {j aY d : ℕ}
    (hh : η.period.toNat ≤ span Y) (hr : ActualCellRecord H x Y)
    (ha : (minContent Y - minContent H).toNat = aY * η.period.toNat) (hgrid : j + 1 ≤ aY)
    (hend : ∃ Z ∈ edgeComponents (interior H), η.period.toNat ≤ span Z ∧ ∃ a t : ℕ,
      (minContent Z - minContent H).toNat = a * η.period.toNat ∧
      span Z = t * η.period.toNat + η.width ∧ j = a + t)
    (hj : j + 1 < span D) (hdp : η.width + 1 + (d + 1) = η.period.toNat) :
    ∃ s e : Fin (cellProfile H).1, x = (s.val + 1, e.val - s.val + 1) ∧
      ∀ {n' : ℕ} (hm : s.val + n' + 1 = (cellProfile H).1),
      ∃ h : BotCapHyps (cellProfile H).2 s.val e.val n',
        ∀ (Q : SkewGluing.Profile n')
          (hQx : Q.xi = (botBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (botBoard (cellProfile H).2 h).col),
          c.residueMap (MvPolynomial.pderiv (toCornerProfile Q).topVar
            (toCornerProfile Q).schur) ≠ 0 →
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (R S : J ↪ Fin (d + 1))
            (W : ResidueChildWindow c (((toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
              (Fin n') J R S),
            W.start = j * η.period.toNat + (η.width + 1) ∧
              W.rows = (Fin.succEmb n').trans (residueProbeRows (toCornerProfile Q)) ∧
              W.cols = Fin.castSuccEmb.trans (residueProbeCols (toCornerProfile Q)) := by
  obtain ⟨s, e, hx, hall⟩ := bot_gap_cuts_of_record hη hq hD hD2 hH hwhole hspan hpacked hh hr ha hgrid
    hend hj
  refine ⟨s, e, hx, fun {n'} hm => ?_⟩
  obtain ⟨h, -, -, hcuts⟩ := hall hm
  refine ⟨h, fun Q hQx hQz hreg => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hcuts Q hQx hQz
  have e' : j * η.period.toNat + (η.width + 1) + (d + 1) = (j + 1) * η.period.toNat := by
    rw [Nat.add_mul, one_mul]; omega
  have hfit : j * η.period.toNat + (η.width + 1) + (d + 1) ≤ ((toCornerProfile Q).topVar : ℕ) + 1 := by
    rw [e']
    have : (((j + 1) * η.period.toNat : ℕ) : ℤ) ≤ (((toCornerProfile Q).topVar : ℕ) : ℤ) := c3
    omega
  exact exists_gap_window c (toCornerProfile Q) 0 (CornerGluing.translate_zero.symm) _ (d + 1) hfit
    c1 (by rw [e']; exact c2) hreg

end Windows

end SkewRestorationBash
