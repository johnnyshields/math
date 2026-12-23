/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCapPositions
import SkewRestorationBash.Exit.MultipleWindowPositions

/-!
# `GapPositions` from a numerator, for the three kinds

`hstep` of `multiple_packed_exit_of_sweep` asks for `GapPositions ω D H j`.  For a numerator `Z`
(the link between two occurrences, the top cap, or the bottom cap) with an actual window `W` and a
reference window `U` of a profile `Paux` whose cells carry the native word receipt of the mark,
`GapPositions` follows from: the two windows have equal label sets (the band recognition of the
chain), the window positions of `Z` are the mate's at the window grid (`link_gap_flags`,
`cap_gap_flags`, `bot_gap_flags`), and the reference sits at period `k` of its diagram.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction

section Assembly

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} {c : SelectedCoordinate X hX}
  {n1 nx d : ℕ} {J J' : Type*} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}

/-- **`GapPositions` from a numerator window agreeing with a native reference window.** -/
theorem gapPositions_of_numerator {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s₀ t₀ : ℤ} (hph : η.HasPhases s₀ t₀) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    (Qc : CornerGluing.Profile n1) (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n1) J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n1).trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    (hflags : Set.range r = Set.range r' ∧ Set.range s = Set.range s')
    {m k j : ℕ} (hrec : NativeForwardWordReceipt η Paux.cells m s₀ t₀) (hk : k < m)
    (hj : j < span D) (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hZR : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin n1 => Qc.xi x.succ) ↔
      ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ)))
    (hZC : ∀ i : Fin (d + 1), (((W.start + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin n1 => Qc.zeta x.castSucc) ↔
      ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ∈
        Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc)))
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells) :
    GapPositions η D H j := by
  have hG : IsConnectedSkew Paux.cells := CornerGluing.Profile.isConnectedSkew_cells Paux
  have key := gap_reference_words (cellProfile H).2 Qc Paux W U hWr hWc hUr hUc hflags hdp hUs
    hZR hZC hpU
  exact gapPositions_of_reference_words hη hq hph hD hH hspanH hG hrec hk hj
    (fun r₀ h1 h2 => (key r₀ h1 h2).1) (fun r₀ h1 h2 => (key r₀ h1 h2).2)

end Assembly

section Kinds

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} {c : SelectedCoordinate X hX}
  {d : ℕ} {J J' : Type*} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)} {nx : ℕ}

/-- The link's window flags are the mate's, shifted by `ζ_L`. -/
theorem link_gap_flags {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ} (h : LinkHyps P F v u n')
    (Q : SkewGluing.Profile n') (hQx : Q.xi = (linkBoard P h).row)
    (hQz : Q.zeta = (linkBoard P h).col) {W₀ j p w : ℕ}
    (hWs : (W₀ : ℤ) + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ = ((j * p + (w + 1) : ℕ) : ℤ))
    (hpos : 0 < W₀) (htop : ∀ i : Fin (d + 1), ((W₀ + i.val : ℕ) : ℤ) < Q.xi 0)
    (hLcut : ∀ hlt : F + n' + 3 ≤ m, P.xi ⟨F + n' + 3, by omega⟩ <
      P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hFcut : ∀ hF : 0 < F, P.xi ⟨F + 1, by have := h.hL; omega⟩ <
      P.zeta ⟨F - 1, by have := h.hL; omega⟩)
    (hdelR : ∀ i : Fin (d + 1), ((j * p + (w + 1) + i.val : ℕ) : ℤ) ≠ P.xi ⟨u + 1, by
      have := h.hL; have := h.huL; omega⟩)
    (hdelC : ∀ i : Fin (d + 1), ((j * p + (w + 1) + i.val : ℕ) : ℤ) ≠ P.zeta ⟨v, by
      have := h.hL; have := h.hvu; have := h.huL; omega⟩) (i : Fin (d + 1)) :
    ((((W₀ + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin n' => Q.xi x.succ)) ↔
      ((j * p + (w + 1) + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.xi x.succ)) ∧
    ((((W₀ + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin n' => Q.zeta x.castSucc)) ↔
      ((j * p + (w + 1) + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.zeta x.castSucc)) := by
  have e : ((j * p + (w + 1) + i.val : ℕ) : ℤ) = ((W₀ + i.val : ℕ) : ℤ) +
      P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ := by
    have := hWs; push_cast at this ⊢; linarith
  have hx0 : (0 : ℤ) < ((W₀ + i.val : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < W₀ + i.val)
  constructor
  · have := link_row_mem_iff P h Q hQx hx0 (htop i) hLcut
    rw [← e] at this
    rw [this]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', hdelR i⟩⟩
  · have := link_col_mem_iff P h Q hQx hQz hx0 (htop i) hFcut
    rw [← e] at this
    rw [this]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', hdelC i⟩⟩

/-- **`GapPositions` from a link.** -/
theorem gapPositions_of_link {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s₀ t₀ : ℤ} (hph : η.HasPhases s₀ t₀) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    {F v u n' : ℕ} (h : LinkHyps (cellProfile H).2 F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (linkBoard (cellProfile H).2 h).col)
    (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
      (Fin n') J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n').trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    (hflags : Set.range r = Set.range r' ∧ Set.range s = Set.range s')
    {m k j : ℕ} (hrec : NativeForwardWordReceipt η Paux.cells m s₀ t₀) (hk : k < m)
    (hj : j < span D) (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hWs : (W.start : ℤ) + (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ =
      ((j * η.period.toNat + (η.width + 1) : ℕ) : ℤ))
    (hpos : 0 < W.start) (htop : ∀ i : Fin (d + 1), ((W.start + i.val : ℕ) : ℤ) < Q.xi 0)
    (hLcut : ∀ hlt : F + n' + 3 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨F + n' + 3, by omega⟩ <
      (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hFcut : ∀ hF : 0 < F, (cellProfile H).2.xi ⟨F + 1, by have := h.hL; omega⟩ <
      (cellProfile H).2.zeta ⟨F - 1, by have := h.hL; omega⟩)
    (hdelR : ∀ i : Fin (d + 1), ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
      (cellProfile H).2.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩)
    (hdelC : ∀ i : Fin (d + 1), ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
      (cellProfile H).2.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells) :
    GapPositions η D H j :=
  gapPositions_of_numerator hη hq hph hD hH hspanH (SkewRibbonPeriod.toCornerProfile Q) Paux W U
    hWr hWc hUr hUc hflags hrec hk hj hdp hUs
    (fun i => (link_gap_flags (cellProfile H).2 h Q hQx hQz hWs hpos htop hLcut hFcut hdelR hdelC i).1)
    (fun i => (link_gap_flags (cellProfile H).2 h Q hQx hQz hWs hpos htop hLcut hFcut hdelR hdelC i).2)
    hpU

/-- **`GapPositions` from the top cap.** -/
theorem gapPositions_of_cap {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s₀ t₀ : ℤ} (hph : η.HasPhases s₀ t₀) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    {f l : ℕ} (h : CapHyps (cellProfile H).2 f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (capBoard (cellProfile H).2 h).col)
    (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
      (Fin l) J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb l).trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    (hflags : Set.range r = Set.range r' ∧ Set.range s = Set.range s')
    {m k j : ℕ} (hrec : NativeForwardWordReceipt η Paux.cells m s₀ t₀) (hk : k < m)
    (hj : j < span D) (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hWs : (W.start : ℤ) + (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩ =
      ((j * η.period.toNat + (η.width + 1) : ℕ) : ℤ))
    (hpos : 0 < W.start)
    (hLcut : ∀ hlt : l + 2 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨l + 2, by omega⟩ <
      (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩)
    (hdelR : ∀ i : Fin (d + 1), ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
      (cellProfile H).2.xi ⟨f + 1, by have := h.hl; have := h.hfl; omega⟩)
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells) :
    GapPositions η D H j :=
  gapPositions_of_numerator hη hq hph hD hH hspanH (SkewRibbonPeriod.toCornerProfile Q) Paux W U
    hWr hWc hUr hUc hflags hrec hk hj hdp hUs
    (fun i => (cap_gap_flags (cellProfile H).2 h Q hQx hQz hWs hpos hLcut hdelR i).1)
    (fun i => (cap_gap_flags (cellProfile H).2 h Q hQx hQz hWs hpos hLcut hdelR i).2)
    hpU

/-- **`GapPositions` from the bottom cap.** -/
theorem gapPositions_of_bot {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s₀ t₀ : ℤ} (hph : η.HasPhases s₀ t₀) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    {f l n' : ℕ} (h : BotCapHyps (cellProfile H).2 f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (botBoard (cellProfile H).2 h).col)
    (Paux : CornerGluing.Profile nx)
    (W : ResidueChildWindow c (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
      (Fin n') J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n').trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    (hflags : Set.range r = Set.range r' ∧ Set.range s = Set.range s')
    {m k j : ℕ} (hrec : NativeForwardWordReceipt η Paux.cells m s₀ t₀) (hk : k < m)
    (hj : j < span D) (hdp : η.width + 1 + (d + 1) = η.period.toNat)
    (hUs : U.start = k * η.period.toNat + (η.width + 1))
    (hWs : W.start = j * η.period.toNat + (η.width + 1))
    (htop : ∀ i : Fin (d + 1), ((W.start + i.val : ℕ) : ℤ) < Q.xi 0)
    (hFcut : ∀ hF : 0 < f, (cellProfile H).2.xi ⟨f + 1, by have := h.hm; omega⟩ <
      (cellProfile H).2.zeta ⟨f - 1, by have := h.hm; omega⟩)
    (hdelC : ∀ i : Fin (d + 1), ((j * η.period.toNat + (η.width + 1) + i.val : ℕ) : ℤ) ≠
      (cellProfile H).2.zeta ⟨l, by have := h.hl; omega⟩)
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells) :
    GapPositions η D H j :=
  gapPositions_of_numerator hη hq hph hD hH hspanH (SkewRibbonPeriod.toCornerProfile Q) Paux W U
    hWr hWc hUr hUc hflags hrec hk hj hdp hUs
    (fun i => (bot_gap_flags (cellProfile H).2 h Q hQx hQz hWs htop hFcut hdelC i).1)
    (fun i => (bot_gap_flags (cellProfile H).2 h Q hQx hQz hWs htop hFcut hdelC i).2)
    hpU

end Kinds


end SkewRestorationBash
