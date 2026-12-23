/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkFlags
import SkewRestorationBash.Exit.MultipleNativeRef
import SkewRestorationBash.Exit.MultipleWindowFlags
import SkewRestorationBash.Exit.MultipleWindowLabels

/-!
# From the labels of a window to positions of the profile

A `ResidueChildWindow` of a profile `Q` with rows and columns the proper flags of `Q` labels its
in-window flags by `Fin (d + 1)`: the label `x` is a retained row exactly when the absolute position
`start + x` is a proper row `ξ_{k+1}` of `Q`, and a retained column exactly when it is a proper column
`ζ_k`.  So equal label sets of an actual window and a reference window
(`window_flags_eq_of_upper_bands`) are equal position sets of the two profiles at `start + x`; for a
link or a cap the actual positions are the mate's positions after the shift by its last column.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

section Positions

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} {c : SelectedCoordinate X hX}
  {n d : ℕ} {J : Type*} [Fintype J] [DecidableEq J] {r s : J ↪ Fin (d + 1)}

/-- Labels of a window's retained rows are the positions `start + x` among the proper rows of the
profile. -/
theorem window_row_positions (Qc : CornerGluing.Profile n)
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n) J r s)
    (hWr : W.rows = (Fin.succEmb n).trans (residueProbeRows Qc)) (x : Fin (d + 1)) :
    x ∈ Set.range r ↔
      ((W.start + x.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin n => Qc.xi k.succ) := by
  have hval (i : Fin n) : (((W.rows i).val : ℕ) : ℤ) = Qc.xi i.succ := by
    rw [hWr]; exact probe_rows_val Qc i.succ
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨W.index j, ?_⟩
    have := congrArg Fin.val (W.row_at j)
    have h2 : W.start + (r j).val = (W.rows (W.index j)).val := this
    show Qc.xi (W.index j).succ = _
    rw [← hval (W.index j), ← h2]
    try (push_cast; ring)
  · rintro ⟨k, hk⟩
    change Qc.xi k.succ = _ at hk
    have hv : (W.rows k).val = W.start + x.val := by
      have := hval k
      rw [hk] at this
      exact_mod_cast this
    have hin : W.start ≤ (W.rows k).val ∧ (W.rows k).val < W.start + (d + 1) := by
      rw [hv]; have := x.isLt; omega
    obtain ⟨j, rfl⟩ := (W.index_range k).mp hin
    refine ⟨j, ?_⟩
    have := congrArg Fin.val (W.row_at j)
    have h2 : W.start + (r j).val = (W.rows (W.index j)).val := this
    apply Fin.ext
    omega

/-- Labels of a window's retained columns are the positions `start + x` among the proper columns of
the profile. -/
theorem window_col_positions (Qc : CornerGluing.Profile n)
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n) J r s)
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc)) (x : Fin (d + 1)) :
    x ∈ Set.range s ↔
      ((W.start + x.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin n => Qc.zeta k.castSucc) := by
  have hval (i : Fin n) : (((W.cols i).val : ℕ) : ℤ) = Qc.zeta i.castSucc := by
    rw [hWc]; exact probe_cols_val Qc i.castSucc
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨W.index j, ?_⟩
    have := congrArg Fin.val (W.col_at j)
    have h2 : W.start + (s j).val = (W.cols (W.index j)).val := this
    show Qc.zeta (W.index j).castSucc = _
    rw [← hval (W.index j), ← h2]
    try (push_cast; ring)
  · rintro ⟨k, hk⟩
    change Qc.zeta k.castSucc = _ at hk
    have hv : (W.cols k).val = W.start + x.val := by
      have := hval k
      rw [hk] at this
      exact_mod_cast this
    have hc1 : (W.rows k).val < W.start ↔ (W.cols k).val < W.start := W.first_cut k
    have hc2 : (W.rows k).val < W.start + (d + 1) ↔ (W.cols k).val < W.start + (d + 1) :=
      W.last_cut k
    have hin : W.start ≤ (W.rows k).val ∧ (W.rows k).val < W.start + (d + 1) := by
      have hxl := x.isLt
      constructor
      · by_contra hlt
        have h3 := hc1.mp (by omega)
        omega
      · exact hc2.mpr (by omega)
    obtain ⟨j, rfl⟩ := (W.index_range k).mp hin
    refine ⟨j, ?_⟩
    have := congrArg Fin.val (W.col_at j)
    have h2 : W.start + (s j).val = (W.cols (W.index j)).val := this
    apply Fin.ext
    omega

/-- **The link window and the reference window flag the same positions.**  The window `W` of the
link profile `Q` (shifted by its last column `ζ_L` to the mate's coordinates) and the window `U` of
the reference profile `Paux` have equal label sets; so the mate's rows and columns at
`j p + r'` are the reference's at `k p + r'`, as word bits of the reference diagram. -/
theorem link_gap_reference_words {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}
    (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    {nx : ℕ} (Paux : CornerGluing.Profile nx) {J J' : Type*} [Fintype J] [DecidableEq J]
    [Fintype J'] [DecidableEq J'] {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (W : ResidueChildWindow c (((SkewRibbonPeriod.toCornerProfile Q).topVar : ℕ) + 1) (d + 1)
      (Fin n') J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J' r' s')
    (hWr : W.rows = (Fin.succEmb n').trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    (hflags : Set.range r = Set.range r' ∧ Set.range s = Set.range s')
    {j k p w : ℕ} (hdp : w + 1 + (d + 1) = p)
    (hWs : ((W.start : ℕ) : ℤ) + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ = ((j * p + (w + 1) : ℕ) : ℤ))
    (hUs : U.start = k * p + (w + 1))
    (hpos : ∀ i : Fin (d + 1), 0 < W.start + i.val)
    (htop : ∀ i : Fin (d + 1), ((W.start + i.val : ℕ) : ℤ) < Q.xi 0)
    (hLcut : ∀ hlt : F + n' + 3 ≤ m, P.xi ⟨F + n' + 3, by omega⟩ <
      P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hFcut : ∀ hF : 0 < F, P.xi ⟨F + 1, by have := h.hL; omega⟩ <
      P.zeta ⟨F - 1, by have := h.hL; omega⟩)
    (hdelR : ∀ i : Fin (d + 1), ((j * p + (w + 1) + i.val : ℕ) : ℤ) ≠ P.xi ⟨u + 1, by
      have := h.hL; have := h.huL; omega⟩)
    (hdelC : ∀ i : Fin (d + 1), ((j * p + (w + 1) + i.val : ℕ) : ℤ) ≠ P.zeta ⟨v, by
      have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hpU : ∀ i : Fin (d + 1), 0 < U.start + i.val ∧ U.start + i.val < span Paux.cells) :
    ∀ r₀ : ℕ, w < r₀ → r₀ < p →
      ((((j * p + r₀ : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.xi x.succ)) ↔
          Xw Paux.cells ((k * p + r₀ : ℕ) : ℤ) = 1) ∧
        ((((j * p + r₀ : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.zeta x.castSucc)) ↔
          Yw Paux.cells ((k * p + r₀ : ℕ) : ℤ) = 1) := by
  intro r₀ hr0 hr1
  let i : Fin (d + 1) := ⟨r₀ - (w + 1), by omega⟩
  have hi : w + 1 + i.val = r₀ := by change w + 1 + (r₀ - (w + 1)) = r₀; omega
  have e1 : ((j * p + r₀ : ℕ) : ℤ) = ((W.start + i.val : ℕ) : ℤ) +
      P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ := by
    have hi' : (r₀ : ℤ) = (w : ℤ) + 1 + i.val := by exact_mod_cast hi.symm
    have := hWs
    push_cast at this ⊢
    linarith
  have e2 : k * p + r₀ = U.start + i.val := by rw [hUs]; omega
  have hdR := hdelR i
  have hdC := hdelC i
  have e3 : j * p + (w + 1) + i.val = j * p + r₀ := by omega
  rw [e3] at hdR hdC
  constructor
  · -- rows
    have a1 := window_row_positions (SkewRibbonPeriod.toCornerProfile Q) W hWr i
    have a2 := window_row_positions Paux U hUr i
    have a3 : ((W.start + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin n' => Q.xi x.succ) ↔
        ((j * p + r₀ : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.xi x.succ) := by
      have := link_row_mem_iff P h Q hQx (x := ((W.start + i.val : ℕ) : ℤ))
        (by exact_mod_cast hpos i) (htop i) hLcut
      rw [← e1] at this
      rw [this]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', hdR⟩⟩
    have a4 := (original_profile_proper_flag_words Paux (k := ((U.start + i.val : ℕ) : ℤ))
      (by exact_mod_cast (hpU i).1) (by exact_mod_cast (hpU i).2)).1
    rw [e2]
    rw [← a4, ← a2, ← hflags.1, a1]
    exact a3.symm
  · have a1 := window_col_positions (SkewRibbonPeriod.toCornerProfile Q) W hWc i
    have a2 := window_col_positions Paux U hUc i
    have a3 : ((W.start + i.val : ℕ) : ℤ) ∈ Set.range (fun x : Fin n' => Q.zeta x.castSucc) ↔
        ((j * p + r₀ : ℕ) : ℤ) ∈ Set.range (fun x : Fin m => P.zeta x.castSucc) := by
      have := link_col_mem_iff P h Q hQx hQz (x := ((W.start + i.val : ℕ) : ℤ))
        (by exact_mod_cast hpos i) (htop i) hFcut
      rw [← e1] at this
      rw [this]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', hdC⟩⟩
    have a4 := (original_profile_proper_flag_words Paux (k := ((U.start + i.val : ℕ) : ℤ))
      (by exact_mod_cast (hpU i).1) (by exact_mod_cast (hpU i).2)).2
    rw [e2]
    rw [← a4, ← a2, ← hflags.2, a1]
    exact a3.symm

end Positions

section Wrapper

/-- **`gapPositions_of_reference` with the reference flags given as word bits.**  The window of
the reference diagram is read through its words, which is the form `link_gap_reference_words`
produces. -/
theorem gapPositions_of_reference_words {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hspanH : span H = span D * η.period.toNat + η.width)
    {G : Diagram} (hG : IsConnectedSkew G) {m k : ℕ}
    (hrec : NativeForwardWordReceipt η G m s t) (hk : k < m) {j : ℕ} (hj : j < span D)
    (hagR : ∀ r : ℕ, η.width < r → r < η.period.toNat →
      (((j * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.xi x.succ) ↔
        Xw G ((k * η.period.toNat + r : ℕ) : ℤ) = 1))
    (hagC : ∀ r : ℕ, η.width < r → r < η.period.toNat →
      (((j * η.period.toNat + r : ℕ) : ℤ) ∈
          Set.range (fun x : Fin (cellProfile H).1 => (cellProfile H).2.zeta x.castSucc) ↔
        Yw G ((k * η.period.toNat + r : ℕ) : ℤ) = 1)) :
    GapPositions η D H j := by
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hspanG : span G = m * η.period.toNat + η.width := by
    have := hrec.1
    have h2 : (span G : ℤ) = ((m * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast; rw [hpz]; exact this
    exact_mod_cast h2
  have hbound (r : ℕ) (hr : η.width < r) (hr1 : r < η.period.toNat) :
      0 < k * η.period.toNat + r ∧ k * η.period.toNat + r < span G := by
    have h1 : (k + 1) * η.period.toNat ≤ m * η.period.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (k + 1) * η.period.toNat = k * η.period.toNat + η.period.toNat := by ring
    omega
  refine gapPositions_of_reference hη hq hph hD hH hspanH hG hrec hk hj ?_ ?_
  · intro r hr hr1
    rw [hagR r hr hr1]
    exact (rows_mem_iff_word hG (hbound r hr hr1).1 (hbound r hr hr1).2).symm
  · intro r hr hr1
    rw [hagC r hr hr1]
    exact (cols_mem_iff_word hG (hbound r hr hr1).1 (hbound r hr hr1).2).symm

end Wrapper


end SkewRestorationBash
