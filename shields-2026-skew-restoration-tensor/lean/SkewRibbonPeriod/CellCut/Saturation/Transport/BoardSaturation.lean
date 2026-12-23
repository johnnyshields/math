-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/BoardSaturation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/BoardSaturation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/BoardSaturation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.VertexSaturation
import SkewRibbonPeriod.CellCut.Saturation.Transport.Gate
import SkewRibbonPeriod.CellCut.Saturation.Transport.TopCoefficient
import SkewRibbonPeriod.CellCut.Saturation.Transport.RibbonDetBridge
import SkewRibbonPeriod.CellCut.Saturation.Contraction.MinimumChild
import SkewRibbonPeriod.CellCut.Saturation.Contraction.CreationGates

/-!
# Vertex saturation on the original board

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), "Creation-gated vertex saturation" and
`eq:cell-mask-matching`.

For a gap-0/1 board `(X, Y)` with `c` gap-one edges whose whole currents are
`V_L Q = m Q_0`, `δ_L Q = α Q_0` with `Q_0` integral and `∂_{h_R} Q_0 = h_1^c`, the minimum layer
`ψ_{c+1} Q` is the ribbon polynomial of the minimum child, its vertex sum is `m ψ_{c+1} Q_0`, and
the ribbon-level vertex saturation gives the proper-cell matching: with
`e ↦ X_0 - 1 - y` the position of a retained column label `y` below the top bead, the retained
column labels are `L`-periodic in the interior, `m` is the number of live vertices.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

variable {s : ℕ} {X Y : Fin s → ℤ}

theorem childBoundary_zero (hs : 1 ≤ s) :
    childBoundary X Y hs 0 = 1 - X ⟨0, hs⟩ := by
  have h := childBoundary_row (X := X) (Y := Y) hs ⟨0, by omega⟩
  rw [rowE_zero hs (by rfl)] at h
  exact h

theorem childBoundary_last (hs : 1 ≤ s) :
    childBoundary X Y hs ((gapOne X Y).card + 1) = -Y ⟨s - 1, by omega⟩ := by
  unfold childBoundary
  rw [dif_neg (by omega)]

theorem toPNat_eq_toPNat' (n : ℕ) (h : 0 < n) : Nat.toPNat n h = Nat.toPNat' n :=
  PNat.eq (by simp [Nat.toPNat, Nat.toPNat'_coe, h])

open Classical in
/-- **The weighted coefficient is a vertex count**, so it is nonnegative: under the top gate
`∂_{h_R} Q_0 = h_1^c`, the coefficient `m` of `V_L Q_C = m Q_0` is the `H_d` coefficient of the
sum of the live vertex ribbons, each of top coefficient one (`eq:vertex-count`). -/
theorem board_m_nonneg (hs : 1 ≤ s) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hr : ∀ i, Y i < X i) (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hspan : X ⟨0, hs⟩ - Y ⟨s - 1, by omega⟩ = L + d + 1) (hY0 : Y ⟨s - 1, by omega⟩ = 0)
    (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i)
    {m : ℤ} {Q₀ : CompleteRing}
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card) :
    0 ≤ m := by
  set c := (gapOne X Y).card with hc
  set P := childRibbon X Y hs with hPdef
  have hmono : StrictMono P := childRibbon_strictMono hs hX hY hr hH hg hlast
  have hP0 : P 0 = 0 := childRibbon_zero hs
  have hPn : P (c + 1) = X ⟨0, hs⟩ - 1 - Y ⟨s - 1, by omega⟩ := by
    have h1 := childBoundary_zero (X := X) (Y := Y) hs
    have h2 := childBoundary_last (X := X) (Y := Y) hs
    rw [← hc] at h2
    rw [hPdef]
    unfold childRibbon
    rw [if_pos (by omega)]
    omega
  have hPb : ∀ b : Fin (c + 1), P (b.val + 1) = X ⟨0, hs⟩ - 1 - Y (colE X Y hs b) := by
    intro b
    have h1 := childBoundary_zero (X := X) (Y := Y) hs
    have h3 : childBoundary X Y hs (b.val + 1) = -Y (colE X Y hs b) :=
      childBoundary_col hs hY hr hH hg b
    have hb := b.2
    rw [hPdef]
    unfold childRibbon
    rw [if_pos (by omega)]
    omega
  have hN : P (c + 1) - P 0 = ((L + d : ℕ) : ℤ) := by push_cast; omega
  set Cset := (Ioo 0 (c + 1)).image (fun k => (P k - P 0).toNat) with hCset
  have hψ : psi (c + 1) (boardQ X Y) = ribQ Cset (L + d) := by
    rw [psi_boardQ_childRibbon hs hX hY hr hH hg, ribbonDet_eq_ribQ_shift hmono (by omega : 1 ≤ c + 1)]
    have : (P (c + 1) - P 0).toNat = L + d := by rw [hN]; exact Int.toNat_natCast _
    rw [Nat.add_sub_cancel, this, ← mul_assoc, ← mul_pow]
    simp
    rfl
  have hbounds : ∀ k ∈ Cset, 0 < k ∧ k < L + d := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Ioo] at hj
    have h1 := hmono hj.1
    have h2 := hmono hj.2
    omega
  have hW : vertDer L (ribQ Cset (L + d)) = (m : ℚ) • psi (c + 1) Q₀ := by
    rw [← hψ]
    unfold vertDer
    rw [← psi_weightDer (by omega), hV, psi_smul]
  have htop : (vertDer L (ribQ Cset (L + d))).coeff (Finsupp.single (Nat.toPNat' d) 1) = m := by
    have h1 := pderiv_psi_top (R := d + 1) (by omega) c Q₀ hder
    have e1 : Nat.toPNat (d + 1 - 1) (by omega) = Nat.toPNat' d := by
      rw [toPNat_eq_toPNat' _ (by omega)]; simp
    rw [e1] at h1
    have h2 := coeff_pderiv_zero (Nat.toPNat' d) (psi (c + 1) Q₀)
    rw [h1, MvPolynomial.coeff_one, if_pos rfl] at h2
    rw [hW, MvPolynomial.coeff_smul, ← h2]
    simp
  have h0 : 0 ∉ Cset := fun h => by have := (hbounds 0 h).1; omega
  rw [vertDer_ribQ_live (by omega) Cset h0 hd, MvPolynomial.coeff_sum] at htop
  have hnn : (0 : ℚ) ≤ ∑ p ∈ range (d + 1), (if VLive Cset L d p then
      ribQ (cutShift Cset L p) d else 0).coeff (Finsupp.single (Nat.toPNat' d) 1) := by
    apply Finset.sum_nonneg
    intro p _
    split_ifs
    · rw [coeff_ribQ_top _ hd]; norm_num
    · simp
  rw [htop] at hnn
  exact_mod_cast hnn

open Classical in
/-- **Vertex saturation on the original board** (`eq:vertex-saturation`, `eq:cell-mask-matching`).
With `c` gap-one edges, the retained column labels `y` of the minimum child, read as the
positions `X_0 - 1 - y`, are `L`-periodic in the interior `0 < e < d`, and `m` counts the live
vertices. -/
theorem board_vertex_saturation (hs : 1 ≤ s) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hr : ∀ i, Y i < X i) (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hspan : X ⟨0, hs⟩ - Y ⟨s - 1, by omega⟩ = L + d + 1) (hY0 : Y ⟨s - 1, by omega⟩ = 0)
    (hlast : s = 1 → ∀ i : Fin s, Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card) :
    ((∀ e : ℕ, 0 < e → e < d → ((∃ b, X ⟨0, hs⟩ - 1 - Y (colE X Y hs b) = (e : ℤ)) ↔
        ∃ b, X ⟨0, hs⟩ - 1 - Y (colE X Y hs b) = (e : ℤ) + L)) ∧
    m + (if ∃ b, X ⟨0, hs⟩ - 1 - Y (colE X Y hs b) = (L : ℤ) then 1 else 0) +
      (if ∃ b, X ⟨0, hs⟩ - 1 - Y (colE X Y hs b) = (d : ℤ) then 1 else 0) = d + 1) ∧
    ((¬ ∃ b, Y (colE X Y hs b) = (L : ℤ) - 1) ∧ ¬ ∃ b, Y (colE X Y hs b) = (d : ℤ) + 1) := by
  set c := (gapOne X Y).card with hc
  set P := childRibbon X Y hs with hPdef
  have hmono : StrictMono P := childRibbon_strictMono hs hX hY hr hH hg hlast
  have hP0 : P 0 = 0 := childRibbon_zero hs
  have hPn : P (c + 1) = X ⟨0, hs⟩ - 1 - Y ⟨s - 1, by omega⟩ := by
    have h1 := childBoundary_zero (X := X) (Y := Y) hs
    have h2 := childBoundary_last (X := X) (Y := Y) hs
    rw [← hc] at h2
    rw [hPdef]
    unfold childRibbon
    rw [if_pos (by omega)]
    omega
  have hPb : ∀ b : Fin (c + 1), P (b.val + 1) = X ⟨0, hs⟩ - 1 - Y (colE X Y hs b) := by
    intro b
    have h1 := childBoundary_zero (X := X) (Y := Y) hs
    have h3 : childBoundary X Y hs (b.val + 1) = -Y (colE X Y hs b) :=
      childBoundary_col hs hY hr hH hg b
    have hb := b.2
    rw [hPdef]
    unfold childRibbon
    rw [if_pos (by omega)]
    omega
  have hN : P (c + 1) - P 0 = ((L + d : ℕ) : ℤ) := by push_cast; omega
  set Cset := (Ioo 0 (c + 1)).image (fun k => (P k - P 0).toNat) with hCset
  have hψ : psi (c + 1) (boardQ X Y) = ribQ Cset (L + d) := by
    rw [psi_boardQ_childRibbon hs hX hY hr hH hg, ribbonDet_eq_ribQ_shift hmono (by omega : 1 ≤ c + 1)]
    have : (P (c + 1) - P 0).toNat = L + d := by rw [hN]; exact Int.toNat_natCast _
    rw [Nat.add_sub_cancel, this, ← mul_assoc, ← mul_pow]
    simp
    rfl
  have hbounds : ∀ k ∈ Cset, 0 < k ∧ k < L + d := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Ioo] at hj
    have h1 := hmono hj.1
    have h2 := hmono hj.2
    omega
  have hle : (unitRows X Y).card ≤ s := by simpa using Finset.card_le_univ (unitRows X Y)
  have hret := card_retained hs hX hY hr hH hg
  have hlow : ∀ d' ≤ c, psi d' (boardQ X Y) = 0 := fun d' hd' =>
    psi_boardQ_eq_zero hX hY (by omega)
  have hV' : weightDer L (boardQ X Y) = ((m : ℤ) : ℚ) • Q₀ := by simpa using hV
  have hδ' : hallDer L (boardQ X Y) = (α : ℚ) • Q₀ := hδ
  obtain ⟨hpd, _⟩ := creation_gates hL (m := (m : ℤ)) (by exact_mod_cast hm.ne') hlow hQ₀ hV' hδ'
  rw [hψ, toPNat_eq_toPNat' (L - 1) (by omega)] at hpd
  have hgate := gate_of_pderiv Cset (by omega : 0 < L + d) hbounds (i := L - 1) (by omega) hpd
  have hW : vertDer L (ribQ Cset (L + d)) = (m : ℚ) • psi (c + 1) Q₀ := by
    rw [← hψ]
    unfold vertDer
    rw [← psi_weightDer (by omega), hV, psi_smul]
  obtain ⟨Yz, hYz⟩ := psi_isInt hQ₀ (c + 1)
  have hdiv : ∀ e, ∃ z : ℤ, (vertDer L (ribQ Cset (L + d))).coeff e = (m : ℚ) * z := by
    intro e
    refine ⟨Yz.coeff e, ?_⟩
    rw [hW, MvPolynomial.coeff_smul, ← hYz, MvPolynomial.coeff_map]
    simp
  have htop : (vertDer L (ribQ Cset (L + d))).coeff (Finsupp.single (Nat.toPNat' d) 1) = m := by
    have h1 := pderiv_psi_top (R := d + 1) (by omega) c Q₀ hder
    have e1 : Nat.toPNat (d + 1 - 1) (by omega) = Nat.toPNat' d := by
      rw [toPNat_eq_toPNat' _ (by omega)]; simp
    rw [e1] at h1
    have h2 := coeff_pderiv_zero (Nat.toPNat' d) (psi (c + 1) Q₀)
    rw [h1, MvPolynomial.coeff_one, if_pos rfl] at h2
    rw [hW, MvPolynomial.coeff_smul, ← h2]
    simp
  obtain ⟨hmask, hcount, _⟩ := vertex_saturation hL hd Cset hbounds hgate hm hdiv htop
  have memC : ∀ e : ℕ, 0 < e → e < L + d →
      (e ∈ Cset ↔ ∃ b, X ⟨0, hs⟩ - 1 - Y (colE X Y hs b) = (e : ℤ)) := by
    intro e he1 he2
    constructor
    · intro he
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp he
      rw [Finset.mem_Ioo] at hj
      refine ⟨⟨j - 1, by omega⟩, ?_⟩
      have hcol := hPb ⟨j - 1, by omega⟩
      simp only [show j - 1 + 1 = j by omega] at hcol
      omega
    · rintro ⟨b, hb⟩
      have hcol := hPb b
      by_cases hbc : b.val + 1 < c + 1
      · apply Finset.mem_image.mpr
        refine ⟨b.val + 1, Finset.mem_Ioo.mpr ⟨by omega, hbc⟩, ?_⟩
        omega
      · exfalso
        have : b.val + 1 = c + 1 := by have := b.2; omega
        rw [this] at hcol
        omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he1 he2
    have h := hmask e he1 he2
    rw [memC e he1 (by omega), memC (e + L) (by omega) (by omega)] at h
    push_cast at h
    exact h
  · have e1 := memC L (by omega) (by omega)
    have e2 := memC d (by omega) (by omega)
    simp only [← e1, ← e2]
    exact hcount
  · rintro ⟨b, hb⟩
    have hmem := (memC (d + 1) (by omega) (by omega)).mpr ⟨b, by push_cast; omega⟩
    exact hgate (d + 1) (L + d) (Or.inr hmem) (Or.inl rfl) (by omega) (by omega)
  · rintro ⟨b, hb⟩
    have hmem := (memC (L - 1) (by omega) (by omega)).mpr ⟨b, by push_cast [Nat.cast_sub (by omega : 1 ≤ L)]; omega⟩
    exact hgate 0 (L - 1) (Or.inl rfl) (Or.inr hmem) (by omega) (by omega)

end SkewRibbonPeriod
