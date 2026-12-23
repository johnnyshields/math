/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkCut
import SkewRestorationBash.Exit.MultipleLinkData
import SkewRestorationBash.Exit.MultipleCapChild
import SkewRestorationBash.Exit.MultipleBotChild
import SkewRestorationBash.Exit.MultipleBracketTops
import SkewRestorationBash.Exit.MultiplePackedGapBoard

/-!
# The cuts of the window after a high child, in the link's coordinates

The mate has the two square cuts bounding the window after a child that ends at grid `j`
(`packed_mate_gap_cuts`): at `j p + w + 1` and at `(j + 1) p`.  The link of two consecutive
occurrences of the selected noncell prime `f` starts at the least column `ζ_L = a p` of the lower
one, so these are the cuts at `t p + w + 1` and `(t + 1) p` of the link, where `j = a + t`.  The
child ending at `j` can be of any prime lying between the two occurrences.  The cuts restrict to the
link's diagram because both positions lie between the occurrences: the lower one's top row is at
most `j p + w` and the upper one's least column is a multiple of `p` at grid at least `j + 1`.  The
top cap and the bottom cap are the same statement above the highest and below the lowest
occurrence.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

section Cuts

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- A physical square cut of a profile is a cut of its flag lists. -/
theorem physical_cut_flags {L : ℕ}
    (h : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P)) L)
    (i : Fin m) : (P.xi i.succ < (L : ℤ) ↔ P.zeta i.castSucc < (L : ℤ)) := by
  have hlast : P.zeta (Fin.last m) = 0 := P.zeta_last
  have hr : (rowPos (profileBetaDiagram P) i : ℤ) = P.xi i.succ := by
    rw [rowPos_cast]; change P.xi i.succ - P.zeta (Fin.last m) = _; rw [hlast, sub_zero]
  have hc : (colPos (profileBetaDiagram P) i : ℤ) = P.zeta i.castSucc := by
    rw [colPos_cast]; change P.zeta i.castSucc - P.zeta (Fin.last m) = _; rw [hlast, sub_zero]
  have := h i
  rw [← Nat.cast_lt (α := ℤ), ← Nat.cast_lt (α := ℤ), hr, hc] at this
  exact this

/-- **A cut of the parent between the two occurrences is a cut of the link.**  The position
`a + ζ_L` is the parent's cut position. -/
theorem link_cut_of_parent (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n') (a L : ℕ)
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    (hL : (L : ℤ) = (a : ℤ) + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hcut : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P)) L)
    (hA : (L : ℤ) ≤ P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hB : P.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ < (L : ℤ)) :
    HasPhysicalSquareCutBefore Q.cells a := by
  refine link_cut_diagram P h Q a hQx hQz (by rw [← hL]; exact hA) (by rw [← hL]; exact hB) ?_
  intro j hj hvj hju
  rw [← hL]
  exact physical_cut_flags P hcut ⟨j, by omega⟩

/-- **The two cuts of a window between two occurrences, in the link.**  The lower occurrence has
least column `a p` and top row `(a + t₀) p + w`; the window is at grid `a + t` with `t₀ ≤ t`, and
the earlier occurrence's least column is at least `(a + t + 1) p`. -/
theorem link_gap_cuts (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    {p w a t t₀ : ℕ} (hw : w < p) (ht₀ : t₀ ≤ t)
    (hζL : P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ = ((a * p : ℕ) : ℤ))
    (hξ : P.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ = (((a + t₀) * p + w : ℕ) : ℤ))
    (hv1 : (((a + t + 1) * p : ℕ) : ℤ) ≤
      P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hc1 : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
      ((a + t) * p + (w + 1)))
    (hc2 : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
      ((a + t + 1) * p)) :
    HasPhysicalSquareCutBefore Q.cells (t * p + (w + 1)) ∧
      HasPhysicalSquareCutBefore Q.cells ((t + 1) * p) ∧
      (((t + 1) * p : ℕ) : ℤ) ≤ ((Q.topVar : ℕ) : ℤ) := by
  have hp : (0 : ℤ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hwz : (w : ℤ) < p := by exact_mod_cast hw
  have hm : (((a + t₀) * p : ℕ) : ℤ) ≤ (((a + t) * p : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right p (by omega : a + t₀ ≤ a + t)
  have hxi : P.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ <
      (((a + t) * p + (w + 1) : ℕ) : ℤ) := by
    rw [hξ]; push_cast at hm ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · refine link_cut_of_parent P h Q _ ((a + t) * p + (w + 1)) hQx hQz ?_ hc1 ?_ hxi
    · rw [hζL]; push_cast; ring
    · push_cast at hv1 ⊢; nlinarith
  · refine link_cut_of_parent P h Q _ ((a + t + 1) * p) hQx hQz ?_ hc2 hv1 ?_
    · rw [hζL]; push_cast; ring
    · rw [hξ]; push_cast at hm ⊢; nlinarith
  · have hFv := h.hFv
    have hS : P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩ ≤
        P.xi ⟨F + 1, by have := h.hL; omega⟩ := by
      have h1 : P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩ ≤
          P.zeta ⟨F, by have := h.hL; omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr hFv)
      exact h1.trans (P.zeta_le_xi_succ ⟨F, by have := h.hL; omega⟩)
    have htop := link_top P h Q hQx (S := P.xi ⟨F + 1, by have := h.hL; omega⟩ -
      P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩) rfl
    rw [htop, hζL]
    push_cast at hv1 ⊢
    linarith

end Cuts

section CapCuts

variable {m : ℕ} (P : SkewGluing.Profile m) {f l : ℕ}

/-- **The two cuts of the window above the top cap's child, in the cap.**  The block `f..l` has
least column `a p` and top row `(a + t) p + w`; both parent cuts lie above that top row. -/
theorem cap_gap_cuts (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col)
    {p w a t t₀ : ℕ} (hw : w < p) (ht₀ : t₀ ≤ t)
    (hζl : P.zeta ⟨l, by have := h.hl; omega⟩ = ((a * p : ℕ) : ℤ))
    (hξ : P.xi ⟨f + 1, by have := h.hl; have := h.hfl; omega⟩ = (((a + t₀) * p + w : ℕ) : ℤ))
    (hc1 : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
      ((a + t) * p + (w + 1)))
    (hc2 : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
      ((a + t + 1) * p))
    (hN : (((a + t + 1) * p : ℕ) : ℤ) ≤ P.xi 0) :
    HasPhysicalSquareCutBefore Q.cells (t * p + (w + 1)) ∧
      HasPhysicalSquareCutBefore Q.cells ((t + 1) * p) ∧
      (((t + 1) * p : ℕ) : ℤ) ≤ ((Q.topVar : ℕ) : ℤ) := by
  have hl := h.hl
  have hfl := h.hfl
  have hp : (0 : ℤ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hwz : (w : ℤ) < p := by exact_mod_cast hw
  -- every flag from `f` on lies below the top row `ξ_{f+1}`
  have hbelow : ∀ k : ℕ, f ≤ k → (hk : k < l) →
      P.xi ⟨capRowIndex f (k + 1), by unfold capRowIndex; split_ifs <;> omega⟩ ≤
        P.xi ⟨f + 1, by omega⟩ ∧ P.zeta ⟨k, by omega⟩ ≤ P.xi ⟨f + 1, by omega⟩ := by
    intro k hk hkl
    have hr : f + 1 ≤ capRowIndex f (k + 1) := by unfold capRowIndex; split_ifs <;> omega
    refine ⟨P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr hr), ?_⟩
    have h1 : P.zeta ⟨k, by omega⟩ ≤ P.zeta ⟨f, by omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr hk)
    exact h1.trans (P.zeta_le_xi_succ ⟨f, by omega⟩)
  have key : ∀ L : ℕ, (a + t) * p + w + 1 ≤ L →
      HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P)) L →
      ∀ a' : ℕ, (L : ℤ) = (a' : ℤ) + P.zeta ⟨l, by omega⟩ →
      HasPhysicalSquareCutBefore Q.cells a' := by
    intro L hL hcut a' ha'
    refine cap_cut_diagram P h Q a' hQx hQz ?_
    intro k hk
    rw [← ha']
    by_cases hkf : k < f
    · have := physical_cut_flags P hcut ⟨k, by omega⟩
      have e : capRowIndex f (k + 1) = k + 1 := by unfold capRowIndex; split_ifs <;> omega
      have e2 : (⟨capRowIndex f (k + 1), by unfold capRowIndex; split_ifs <;> omega⟩ :
          Fin (m + 1)) = ⟨k + 1, by omega⟩ := Fin.ext e
      rw [e2]
      exact this
    · obtain ⟨b1, b2⟩ := hbelow k (by omega) hk
      have hLz : P.xi ⟨f + 1, by omega⟩ < (L : ℤ) := by
        have hm := Nat.mul_le_mul_right p (show a + t₀ ≤ a + t by omega)
        rw [hξ]; exact_mod_cast (by omega : (a + t₀) * p + w < L)
      constructor <;> intro _ <;> linarith
  refine ⟨key ((a + t) * p + (w + 1)) (by omega) hc1 _ ?_,
    key ((a + t + 1) * p) ?_ hc2 _ ?_, ?_⟩
  · rw [hζl]; push_cast; ring
  · nlinarith
  · rw [hζl]; push_cast; ring
  · rw [top_cap_top P h Q hQx, hζl]
    push_cast at hN ⊢
    nlinarith

end CapCuts

section BotCuts

variable {m : ℕ} (P : SkewGluing.Profile m) {f l n' : ℕ}

/-- **The two cuts of the window below the bottom cap's child.**  The window lies between the
end of a lower child and the start `ζ_l = (j + 1) p` of the cap's block; the bottom cap is in the
parent's own coordinates since its last column is `ζ_m = 0`. -/
theorem bot_gap_cuts (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col)
    {p w j : ℕ} (hw : w < p)
    (hζl : (((j + 1) * p : ℕ) : ℤ) ≤ P.zeta ⟨l, by have := h.hl; omega⟩)
    (hc1 : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
      (j * p + (w + 1)))
    (hc2 : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
      ((j + 1) * p)) :
    HasPhysicalSquareCutBefore Q.cells (j * p + (w + 1)) ∧
      HasPhysicalSquareCutBefore Q.cells ((j + 1) * p) ∧
      (((j + 1) * p : ℕ) : ℤ) ≤ ((Q.topVar : ℕ) : ℤ) := by
  have hm := h.hm
  have hl := h.hl
  have hfl := h.hfl
  have hlast : P.zeta ⟨m, by omega⟩ = 0 := P.zeta_last
  have key : ∀ L : ℕ, (L : ℤ) ≤ P.zeta ⟨l, by omega⟩ →
      HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P)) L →
      HasPhysicalSquareCutBefore Q.cells L := by
    intro L hL hcut
    refine bot_cut_diagram P h Q L hQx hQz ?_
    intro k hk
    rw [hlast, add_zero]
    by_cases hfk : f + k < l
    · have e : botColIndex f l k = f + k := by unfold botColIndex; simp [hfk]
      have e2 : (⟨botColIndex f l k, by unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
          ⟨f + k, by omega⟩ := Fin.ext e
      rw [e2]
      have h1 : P.zeta ⟨l, by omega⟩ ≤ P.zeta ⟨f + k, by omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have h2 := h.hcut (f + k) (by omega) (by omega) (by omega)
      have h3 : P.xi ⟨f + k + 2, by omega⟩ = P.xi ⟨f + 1 + (k + 1), by omega⟩ :=
        congrArg P.xi (Fin.ext (by simp only; omega))
      constructor <;> intro hh <;> omega
    · have e : botColIndex f l k = f + k + 1 := by unfold botColIndex; simp [hfk]
      have e2 : (⟨botColIndex f l k, by unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
          ⟨f + k + 1, by omega⟩ := Fin.ext e
      rw [e2]
      have := physical_cut_flags P hcut ⟨f + k + 1, by omega⟩
      have e3 : P.xi (Fin.succ (⟨f + k + 1, by omega⟩ : Fin m)) =
          P.xi ⟨f + 1 + (k + 1), by omega⟩ :=
        congrArg P.xi (Fin.ext (by
          show f + k + 1 + 1 = f + 1 + (k + 1)
          omega))
      rw [e3] at this
      exact this
  have hwz : (w : ℤ) < p := by exact_mod_cast hw
  refine ⟨key _ (by push_cast at hζl ⊢; nlinarith) hc1, key _ hζl hc2, ?_⟩
  have hS : P.zeta ⟨l, by omega⟩ ≤ P.xi ⟨f + 1, by omega⟩ := by
    have h1 : P.zeta ⟨l, by omega⟩ ≤ P.zeta ⟨f, by omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr hfl)
    exact h1.trans (P.zeta_le_xi_succ ⟨f, by omega⟩)
  have htop := bot_cap_top P h Q hQx (S := P.xi ⟨f + 1, by omega⟩ - P.zeta ⟨l, by omega⟩) rfl
  rw [htop]
  linarith

end BotCuts

section Records

open SkewRibbonPeriod

/-- The ends of an actual record: the least column is the offset of the component, and the largest
row is the least column plus the span. -/
theorem actual_record_ends {H Y : Diagram} {x : ℕ × ℕ} (hrec : ActualCellRecord H x Y) :
    ∃ s e : Fin (cellProfile H).1,
      IsBlock ((cellProfile H).2.xi ∘ Fin.succ) ((cellProfile H).2.zeta ∘ Fin.castSucc) s e ∧
      x = (s.val + 1, e.val - s.val + 1) ∧
      zN (cellProfile H).2 e.val = minContent Y - minContent H ∧
      xN (cellProfile H).2 (s.val + 1) = zN (cellProfile H).2 e.val + (span Y : ℤ) := by
  obtain ⟨-, s, e, G, v, hb, hx, hYv, hmin, hgX, -⟩ := hrec
  have hspan : (span Y : ℤ) = G.xi 0 := by
    rw [hYv, span_translate]
    exact G.span_cells
  have hx0 := hgX 0
  simp only [Fin.val_zero, add_zero] at hx0
  exact ⟨s, e, hb, hx, hmin.symm, by rw [hspan, hx0]; ring⟩

/-- **`hgen`.**  The first flag of a record has a nonempty interior row: `ζ_s < ξ_{s+1}`. -/
theorem actual_record_gen {H Y : Diagram} {x : ℕ × ℕ} (hrec : ActualCellRecord H x Y)
    {s : Fin (cellProfile H).1} {e : Fin (cellProfile H).1}
    (hx : x = (s.val + 1, e.val - s.val + 1)) (hse : s.val ≤ e.val) :
    (cellProfile H).2.zeta ⟨s.val, by omega⟩ < (cellProfile H).2.xi ⟨s.val + 1, by omega⟩ := by
  obtain ⟨-, s0, e0, G, v, hb0, hx0, -, -, hgX, hgZ⟩ := hrec
  have hle := hb0.le
  have h1 : s0 = s := by
    apply Fin.ext
    have := hx0.symm.trans hx
    simp only [Prod.mk.injEq] at this
    omega
  subst h1
  have h2 := SkewRibbonRecognition.Endpoints.zeta_lt_xi_zero G 0
  have hX := hgX 0
  have hZ := hgZ 0
  simp only [Fin.val_zero, add_zero] at hX hZ
  rw [xN_eq_xi _ (by omega)] at hX
  rw [zN_eq_zeta _ (by omega)] at hZ
  linarith

end Records

section PackedLink

open SkewRibbonPeriod

variable {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
  {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
  (hwhole : cellSchur H = cellSchur (η.compose D))
  (hspan : span H = span D * η.period.toNat + η.width)
  (hpacked : span D = (edgeComponents (interior D)).card + 1 +
    ∑ C ∈ edgeComponents (interior D), span C)

include hη hq hD hD2 hH hwhole hspan hpacked in
/-- **The window cuts of the link after a child.**  `Yb` is the child, ending at grid `a + t` with
`a + t + 1 < span D`, and `Ya` is the next record of the chain above it.  The link of the two has
the square cuts of the window after the child at `t p + w + 1` and `(t + 1) p`. -/
theorem link_gap_cuts_of_records {Ya Yb : Diagram} {xa xb : ℕ × ℕ} {a t t₀ aa : ℕ}
    (hha : η.period.toNat ≤ span Ya) (hhb : η.period.toNat ≤ span Yb)
    (hra : ActualCellRecord H xa Ya) (hrb : ActualCellRecord H xb Yb)
    (hord : xa.1 + xa.2 ≤ xb.1)
    (ha : (minContent Yb - minContent H).toNat = a * η.period.toNat)
    (hsb : span Yb = t₀ * η.period.toNat + η.width) (ht₀ : t₀ ≤ t)
    (haa : (minContent Ya - minContent H).toNat = aa * η.period.toNat) (hgrid : a + t + 1 ≤ aa)
    (hend : ∃ Z ∈ edgeComponents (interior H), η.period.toNat ≤ span Z ∧ ∃ a' t' : ℕ,
      (minContent Z - minContent H).toNat = a' * η.period.toNat ∧
      span Z = t' * η.period.toNat + η.width ∧ a + t = a' + t')
    (hj : a + t + 1 < span D) :
    ∃ sa ea sb eb : Fin (cellProfile H).1, xa = (sa.val + 1, ea.val - sa.val + 1) ∧
      xb = (sb.val + 1, eb.val - sb.val + 1) ∧
      ∃ h : LinkHyps (cellProfile H).2 sa.val ea.val sb.val (eb.val - sa.val - 1),
        (∀ hlt : sa.val + (eb.val - sa.val - 1) + 3 ≤ (cellProfile H).1,
          (cellProfile H).2.xi ⟨sa.val + (eb.val - sa.val - 1) + 3, by omega⟩ <
            (cellProfile H).2.zeta ⟨sa.val + (eb.val - sa.val - 1) + 1, by omega⟩) ∧
        (∀ hF : 0 < sa.val, (cellProfile H).2.xi ⟨sa.val + 1, by omega⟩ <
          (cellProfile H).2.zeta ⟨sa.val - 1, by omega⟩) ∧
        (∀ (j' d' : ℕ), η.width + 1 + (d' + 1) = η.period.toNat → ∀ i : Fin (d' + 1),
          ((j' * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
            (cellProfile H).2.xi ⟨sb.val + 1, by omega⟩) ∧
        (∀ (j' d' : ℕ), η.width + 1 + (d' + 1) = η.period.toNat → ∀ i : Fin (d' + 1),
          ((j' * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
            (cellProfile H).2.zeta ⟨ea.val, by omega⟩) ∧
        (cellProfile H).2.zeta ⟨sa.val + (eb.val - sa.val - 1) + 1, by omega⟩ =
          ((a * η.period.toNat : ℕ) : ℤ) ∧
        ∀ (Q : SkewGluing.Profile (eb.val - sa.val - 1))
          (hQx : Q.xi = (linkBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (linkBoard (cellProfile H).2 h).col),
          HasPhysicalSquareCutBefore Q.cells (t * η.period.toNat + (η.width + 1)) ∧
            HasPhysicalSquareCutBefore Q.cells ((t + 1) * η.period.toNat) ∧
            (((t + 1) * η.period.toNat : ℕ) : ℤ) ≤ ((Q.topVar : ℕ) : ℤ) := by
  obtain ⟨sa, ea, hba, hxa, hca, hra'⟩ := actual_record_phases hη hq hD hD2 hH hwhole hha hra
  obtain ⟨sb, eb, hbb, hxb, hcb, hrb'⟩ := actual_record_phases hη hq hD hD2 hH hwhole hhb hrb
  obtain ⟨sb', eb', hbb', hxb', hzb, hxib⟩ := actual_record_ends hrb
  have hbl := hbb.le
  have hbl' := hbb'.le
  have hs : sb' = sb := by
    apply Fin.ext
    have := hxb.symm.trans hxb'
    simp only [Prod.mk.injEq] at this
    omega
  have he : eb' = eb := by
    apply Fin.ext
    have := hxb.symm.trans hxb'
    simp only [Prod.mk.injEq] at this
    omega
  subst hs he
  refine ⟨sa, ea, sb', eb', hxa, hxb, ?_⟩
  have hgen := actual_record_gen hra hxa hba.le
  have hlt : ea.val < sb'.val := by
    rw [hxa, hxb] at hord
    simp only at hord
    have := hba.le
    omega
  have hh := linkHyps_of_records _ hba hbb hlt hgen
  have hLc : ∀ hlt' : sa.val + (eb'.val - sa.val - 1) + 3 ≤ (cellProfile H).1,
      (cellProfile H).2.xi ⟨sa.val + (eb'.val - sa.val - 1) + 3, by omega⟩ <
        (cellProfile H).2.zeta ⟨sa.val + (eb'.val - sa.val - 1) + 1, by omega⟩ := by
    intro hlt'
    have h1 := hba.le
    have h2 := hbb.le
    have := hbb.bot (i := ⟨eb'.val + 1, by omega⟩) (j := eb') (by omega) (by show eb'.val + 1 ≤ eb'.val + 1; exact le_rfl)
    have h3 : sa.val < eb'.val := by omega
    have e1 : sa.val + (eb'.val - sa.val - 1) + 3 = eb'.val + 1 + 1 := by omega
    have e2 : sa.val + (eb'.val - sa.val - 1) + 1 = eb'.val := by omega
    simp only [Function.comp] at this
    convert this using 2 <;> first | exact Fin.ext e1 | exact Fin.ext e2 | skip
  have hFc : ∀ hF : 0 < sa.val, (cellProfile H).2.xi ⟨sa.val + 1, by omega⟩ <
      (cellProfile H).2.zeta ⟨sa.val - 1, by omega⟩ := by
    intro hF
    exact hba.top (i := sa) (j := ⟨sa.val - 1, by omega⟩) (by show sa.val - 1 < sa.val; omega) le_rfl
  have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hw : η.width < η.period.toNat := by
    have h1 := Int.toNat_of_nonneg hη.period_pos.le
    have h2 : (η.widthZ : ℤ) < η.period := hη.2.2.1.2
    have h3 : η.widthZ = (η.width : ℤ) := rfl
    omega
  have hzn : 0 ≤ zN (cellProfile H).2 eb'.val := by
    rw [zN_eq_zeta _ (by omega)]
    exact (cellProfile H).2.zeta_nonneg _
  have hzval : zN (cellProfile H).2 eb'.val = ((a * η.period.toNat : ℕ) : ℤ) := by
    rw [hzb, ← ha]
    rw [hzb] at hzn
    exact (Int.toNat_of_nonneg hzn).symm
  have hxival : xN (cellProfile H).2 (sb'.val + 1) =
      (((a + t₀) * η.period.toNat + η.width : ℕ) : ℤ) := by
    rw [hxib, hzval, hsb]
    push_cast; ring
  obtain ⟨sa', ea', hba', hxa', hza, hxia⟩ := actual_record_ends hra
  have hea : ea' = ea := by
    apply Fin.ext
    have := hxa.symm.trans hxa'
    simp only [Prod.mk.injEq] at this
    have := hba.le
    have := hba'.le
    omega
  subst hea
  have hzan : 0 ≤ zN (cellProfile H).2 ea'.val := by
    rw [zN_eq_zeta _ (by omega)]
    exact (cellProfile H).2.zeta_nonneg _
  have hzaval : zN (cellProfile H).2 ea'.val = ((aa * η.period.toNat : ℕ) : ℤ) := by
    rw [hza, ← haa]
    rw [hza] at hzan
    exact (Int.toNat_of_nonneg hzan).symm
  have hv1 : (((a + t + 1) * η.period.toNat : ℕ) : ℤ) ≤
      (cellProfile H).2.zeta ⟨ea'.val, by omega⟩ := by
    rw [← zN_eq_zeta _ (by omega), hzaval]
    exact_mod_cast Nat.mul_le_mul_right _ hgrid
  have hζL : (cellProfile H).2.zeta ⟨sa.val + (eb'.val - sa.val - 1) + 1, by omega⟩ =
      ((a * η.period.toNat : ℕ) : ℤ) := by
    have e : (⟨sa.val + (eb'.val - sa.val - 1) + 1, by omega⟩ : Fin ((cellProfile H).1 + 1)) =
        ⟨eb'.val, by omega⟩ := by
      apply Fin.ext
      have h1 := hba.le
      have h2 := hbb'.le
      change sa.val + (eb'.val - sa.val - 1) + 1 = eb'.val
      omega
    rw [e, ← zN_eq_zeta _ (by omega)]; exact hzval
  refine ⟨hh, hLc, hFc, ?_, ?_, hζL, fun Q hQx hQz => ?_⟩
  · intro j' d' hdp i
    apply gap_position_ne_row hdp _ i
    have := hrb'
    rwa [xN_eq_xi _ (by omega)] at this
  · intro j' d' hdp i
    apply gap_position_ne_col hdp _ i
    have := hca
    rwa [zN_eq_zeta _ (by omega)] at this
  have hcuts := packed_mate_gap_cuts hη hq hD hD2 hH hwhole hspan hpacked (j := a + t) (by omega)
    hend
  exact link_gap_cuts _ hh Q hQx hQz hw ht₀ hζL
    (by rw [← xN_eq_xi _ (by omega)]; exact hxival) hv1 hcuts.1 hcuts.2

include hη hq hD hD2 hH hwhole hspan hpacked in
/-- **The window cuts of the top cap after its child.** -/
theorem cap_gap_cuts_of_record {Y : Diagram} {x : ℕ × ℕ} {a t t₀ : ℕ}
    (hh : η.period.toNat ≤ span Y) (hr : ActualCellRecord H x Y)
    (ha : (minContent Y - minContent H).toNat = a * η.period.toNat)
    (hs : span Y = t₀ * η.period.toNat + η.width) (ht₀ : t₀ ≤ t)
    (hend : ∃ Z ∈ edgeComponents (interior H), η.period.toNat ≤ span Z ∧ ∃ a' t' : ℕ,
      (minContent Z - minContent H).toNat = a' * η.period.toNat ∧
      span Z = t' * η.period.toNat + η.width ∧ a + t = a' + t')
    (hj : a + t + 1 < span D) :
    ∃ s e : Fin (cellProfile H).1, x = (s.val + 1, e.val - s.val + 1) ∧
      ∃ h : CapHyps (cellProfile H).2 s.val e.val,
        (∀ hlt : e.val + 2 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨e.val + 2, by omega⟩ <
          (cellProfile H).2.zeta ⟨e.val, by omega⟩) ∧
        (∀ (j' d' : ℕ), η.width + 1 + (d' + 1) = η.period.toNat → ∀ i : Fin (d' + 1),
          ((j' * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
            (cellProfile H).2.xi ⟨s.val + 1, by omega⟩) ∧
        (cellProfile H).2.zeta ⟨e.val, by omega⟩ = ((a * η.period.toNat : ℕ) : ℤ) ∧
        ∀ (Q : SkewGluing.Profile e.val)
          (hQx : Q.xi = (capBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (capBoard (cellProfile H).2 h).col),
          HasPhysicalSquareCutBefore Q.cells (t * η.period.toNat + (η.width + 1)) ∧
            HasPhysicalSquareCutBefore Q.cells ((t + 1) * η.period.toNat) ∧
            (((t + 1) * η.period.toNat : ℕ) : ℤ) ≤ ((Q.topVar : ℕ) : ℤ) := by
  obtain ⟨s, e, hb, hx, hc, hr'⟩ := actual_record_phases hη hq hD hD2 hH hwhole hh hr
  obtain ⟨s', e', hb', hx', hzb, hxib⟩ := actual_record_ends hr
  have hs' : s' = s := by
    apply Fin.ext
    have := hx.symm.trans hx'
    simp only [Prod.mk.injEq] at this
    have := hb.le
    have := hb'.le
    omega
  have he' : e' = e := by
    apply Fin.ext
    have := hx.symm.trans hx'
    simp only [Prod.mk.injEq] at this
    have := hb.le
    have := hb'.le
    omega
  subst hs' he'
  have hw : η.width < η.period.toNat := by
    have h1 := Int.toNat_of_nonneg hη.period_pos.le
    have h2 : (η.widthZ : ℤ) < η.period := hη.2.2.1.2
    have h3 : η.widthZ = (η.width : ℤ) := rfl
    omega
  have hzn : 0 ≤ zN (cellProfile H).2 e'.val := by
    rw [zN_eq_zeta _ (by omega)]
    exact (cellProfile H).2.zeta_nonneg _
  have hzval : zN (cellProfile H).2 e'.val = ((a * η.period.toNat : ℕ) : ℤ) := by
    rw [hzb, ← ha]
    rw [hzb] at hzn
    exact (Int.toNat_of_nonneg hzn).symm
  have hxival : xN (cellProfile H).2 (s'.val + 1) =
      (((a + t₀) * η.period.toNat + η.width : ℕ) : ℤ) := by
    rw [hxib, hzval, hs]
    push_cast; ring
  refine ⟨s', e', hx, capHyps_of_record _ hb, ?_, ?_, ?_, fun Q hQx hQz => ?_⟩
  · intro hlt
    have h1 := hb.le
    have := hb.bot (i := ⟨e'.val + 1, by omega⟩) (j := e') (by omega)
      (by show e'.val + 1 ≤ e'.val + 1; exact le_rfl)
    exact this
  · intro j' d' hdp i
    apply gap_position_ne_row hdp _ i
    have := hr'
    rwa [xN_eq_xi _ (by omega)] at this
  · rw [← zN_eq_zeta _ (by omega)]; exact hzval
  have hcuts := packed_mate_gap_cuts hη hq hD hD2 hH hwhole hspan hpacked (j := a + t) (by omega)
    hend
  have hN : (((a + t + 1) * η.period.toNat : ℕ) : ℤ) ≤ (cellProfile H).2.xi 0 := by
    have h1 : (span H : ℤ) = (cellProfile H).2.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hH
    rw [← h1, hspan]
    have : (a + t + 1) * η.period.toNat ≤ span D * η.period.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast (by omega : (a + t + 1) * η.period.toNat ≤ span D * η.period.toNat + η.width)
  exact cap_gap_cuts _ _ Q hQx hQz hw ht₀ (by rw [← zN_eq_zeta _ (by omega)]; exact hzval)
    (by rw [← xN_eq_xi _ (by omega)]; exact hxival) hcuts.1 hcuts.2 hN

include hη hq hD hD2 hH hwhole hspan hpacked in
/-- **The window cuts of the bottom cap below its child.**  The window is the one after a child
`Z` ending at grid `j`; the cap's block `Y` starts at grid `j + 1`. -/
theorem bot_gap_cuts_of_record {Y : Diagram} {x : ℕ × ℕ} {j aY : ℕ}
    (hh : η.period.toNat ≤ span Y) (hr : ActualCellRecord H x Y)
    (ha : (minContent Y - minContent H).toNat = aY * η.period.toNat) (hgrid : j + 1 ≤ aY)
    (hend : ∃ Z ∈ edgeComponents (interior H), η.period.toNat ≤ span Z ∧ ∃ a t : ℕ,
      (minContent Z - minContent H).toNat = a * η.period.toNat ∧
      span Z = t * η.period.toNat + η.width ∧ j = a + t)
    (hj : j + 1 < span D) :
    ∃ s e : Fin (cellProfile H).1, x = (s.val + 1, e.val - s.val + 1) ∧
      ∀ {n' : ℕ} (hm : s.val + n' + 1 = (cellProfile H).1),
      ∃ h : BotCapHyps (cellProfile H).2 s.val e.val n',
        (∀ hF : 0 < s.val, (cellProfile H).2.xi ⟨s.val + 1, by omega⟩ <
          (cellProfile H).2.zeta ⟨s.val - 1, by omega⟩) ∧
        (∀ (j' d' : ℕ), η.width + 1 + (d' + 1) = η.period.toNat → ∀ i : Fin (d' + 1),
          ((j' * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
            (cellProfile H).2.zeta ⟨e.val, by omega⟩) ∧
        ∀ (Q : SkewGluing.Profile n')
          (hQx : Q.xi = (botBoard (cellProfile H).2 h).row)
          (hQz : Q.zeta = (botBoard (cellProfile H).2 h).col),
          HasPhysicalSquareCutBefore Q.cells (j * η.period.toNat + (η.width + 1)) ∧
            HasPhysicalSquareCutBefore Q.cells ((j + 1) * η.period.toNat) ∧
            (((j + 1) * η.period.toNat : ℕ) : ℤ) ≤ ((Q.topVar : ℕ) : ℤ) := by
  obtain ⟨s, e, hb, hx, hc, hr'⟩ := actual_record_phases hη hq hD hD2 hH hwhole hh hr
  obtain ⟨s', e', hb', hx', hzb, hxib⟩ := actual_record_ends hr
  have hs' : s' = s := by
    apply Fin.ext
    have := hx.symm.trans hx'
    simp only [Prod.mk.injEq] at this
    have := hb.le
    have := hb'.le
    omega
  have he' : e' = e := by
    apply Fin.ext
    have := hx.symm.trans hx'
    simp only [Prod.mk.injEq] at this
    have := hb.le
    have := hb'.le
    omega
  subst hs' he'
  have hgen := actual_record_gen hr hx hb.le
  refine ⟨s', e', hx, fun {n'} hm => ⟨botCapHyps_of_record _ hm hb hgen, ?_, ?_, fun Q hQx hQz => ?_⟩⟩
  · intro hF
    exact hb.top (i := s') (j := ⟨s'.val - 1, by omega⟩) (by show s'.val - 1 < s'.val; omega) le_rfl
  · intro j' d' hdp i
    apply gap_position_ne_col hdp _ i
    have := hc
    rwa [zN_eq_zeta _ (by omega)] at this
  have hw : η.width < η.period.toNat := by
    have h1 := Int.toNat_of_nonneg hη.period_pos.le
    have h2 : (η.widthZ : ℤ) < η.period := hη.2.2.1.2
    have h3 : η.widthZ = (η.width : ℤ) := rfl
    omega
  have hzn : 0 ≤ zN (cellProfile H).2 e'.val := by
    rw [zN_eq_zeta _ (by omega)]
    exact (cellProfile H).2.zeta_nonneg _
  have hzval : zN (cellProfile H).2 e'.val = ((aY * η.period.toNat : ℕ) : ℤ) := by
    rw [hzb, ← ha]
    rw [hzb] at hzn
    exact (Int.toNat_of_nonneg hzn).symm
  have hcuts := packed_mate_gap_cuts hη hq hD hD2 hH hwhole hspan hpacked hj hend
  exact bot_gap_cuts _ _ Q hQx hQz hw (by
    rw [← zN_eq_zeta _ (by omega), hzval]
    exact_mod_cast Nat.mul_le_mul_right _ hgrid) hcuts.1 hcuts.2

end PackedLink

end SkewRestorationBash
