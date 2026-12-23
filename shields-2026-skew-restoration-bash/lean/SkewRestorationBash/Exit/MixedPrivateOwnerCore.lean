/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastPrivateBirth

/-!
# The product-birth data of the terminal prime, from the owner data

`all_east_private_birth_sides` with the owner data of the source as hypotheses.  The owner prime
`U` has span `d`, with `0 < d < w`; the mate has exact occupancy counts `(n + 1, n)` of its prime
in the two readings at the first site; the first-row connection differences vanish above `d` at
every interior stride and have a nonzero sum at the two outer strides; the stride-one difference
at index `d` has the residue `\pm 1` at `U` and is regular at every other selected prime.  The
all-east source (`all_east_private_birth_sides`) and the mixed (c) source supply these through their
own owner chains.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The product-birth data of the terminal prime, from the owner data.** -/
theorem private_birth_sides_of_owner {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (g : BalancedGridData χ.ω χ.D H hH hNH)
    (hwhole : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    {d : ℕ} (hd0 : 0 < d) (hdw : d < χ.ω.width + 1)
    (U : Diagram) (hU : IsConnectedSkew U) (hspanU : span U = d) (cU : SelectedCoordinate U hU)
    (σ : Bool)
    (hex : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U)
        χ.ω.width 0 =
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U)
        χ.ω.width 0 + 1)
    (hnorm0 : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z : cS.RegularRing, positiveRawEmbedding (cS.regularEmbedding z) =
        noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0)
    (hsite1 : ∃ z : cU.RegularRing,
      privatePhysicalLocal cU z = privatePhysicalLocal cU (selectedBirthMonic cU) *
        (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0) ∧
      cU.regularResidue z = if σ = true then (-1 : OtherField cU.top) else 1)
    (hzero : ∀ s, 1 ≤ s → s ≤ span χ.D - 1 → ∀ q, d < q →
      noTailConnection (oneTailOriginalRead H hH hNH false) (s * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (s * χ.ω.period.toNat) q 0 = 0)
    (hnz : (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false)
            ((span χ.D - 1) * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true)
            ((span χ.D - 1) * χ.ω.period.toNat) d 0) ≠ 0)
    (B : ℕ) (hB : B ≤ χ.ω.width) (hdB : privateAvgGradient χ H hH hNH ⟨B, by omega⟩ ≠ 0)
    (hAbove : ∀ q (hq : q ≤ χ.ω.width), B < q → privateAvgGradient χ H hH hNH ⟨q, by omega⟩ = 0)
    (hUpper : ∀ j, j + 1 < span χ.D → BalancedPrivateUpperCut B
        (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.width + 1 + (j + 1) * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.width + 1 + j * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1)))
    (j : ℕ) (hj : j + 1 < span χ.D) (i k : Fin (χ.ω.period.toNat - χ.ω.width - 1))
    (hik : k.val = i.val + B)
    (hne : (noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.width + 1 + (j + 1) * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1) -
          noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.width + 1 + j * χ.ω.period.toNat) (χ.ω.period.toNat - χ.ω.width - 1)) i k ≠ 0) :
    0 < B ∧ (BalancedBirthSide (χ.ω.compose χ.D) H hH hNH (χ.ω.period : ℤ) (χ.ω.width : ℤ) (B : ℤ) ∨
      BalancedBirthSide (rotate (χ.ω.compose χ.D)) (rotate H) (isConnectedSkew_rotate hH)
        (span_rotate.trans hNH) (χ.ω.period : ℤ) (χ.ω.width : ℤ) (B : ℤ)) := by
  classical
  -- the greatest nonzero index is the terminal span
  have hBd : B = d := by
    by_contra hBd
    rcases lt_or_gt_of_ne hBd with hlt | hgt
    · apply hnz
      have h0' := hAbove d (by omega) hlt
      have hq : (⟨d, by omega⟩ : Fin (χ.ω.width + 1)) = ⟨d, by omega⟩ := rfl
      simp only [privateAvgGradient] at h0'
      have := h0'
      field_simp at this
      linear_combination this
    · apply hdB
      have h1' := hzero 1 le_rfl (by omega) B hgt
      have h2' := hzero (span χ.D - 1) (by omega) le_rfl B hgt
      simp only [privateAvgGradient]
      rw [h1', h2']
      simp
  have hBd' : d = B := hBd.symm
  subst hBd'
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hpZ : ((χ.ω.period.toNat : ℕ) : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hsuf : OrdinaryCapHeadSuffix χ.ω χ.D := ordinary_cap_head_suffix hω hχ.1.1
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := g.hN
  have h2p : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
    Nat.mul_le_mul_right _ g.hM
  have hpos : 0 < χ.ω.period.toNat := by have := g.hp; omega
  have hBd' : d < χ.ω.period.toNat - χ.ω.width - 1 := by
    have := k.isLt
    omega
  have hπS : SkewGluing.cellSchur U = CornerGluing.cellSchur U hU.1 :=
    SkewRibbonPeriod.cellSchur_eq_corner hU
  have hfitS : χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by omega
  have hconn : ∀ τ : Bool,
      noTailConnection (oneTailOriginalRead H hH hNH τ) (1 * χ.ω.period.toNat)
          (d) 0 =
        noTailWindow (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width + 1) 0
          ⟨d, hdw⟩ := by
    intro τ
    have hlt : 1 * χ.ω.period.toNat + (d) < N + 1 := by omega
    rw [noTailConnection_eq_Q _ hlt, noTailWindow_apply' _ hfitS 0 ⟨_, hdw⟩]
    congr 1 <;> exact Fin.ext (by simp [strideWindow])
  have hnorm : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z : cS.RegularRing, positiveRawEmbedding (cS.regularEmbedding z) =
        noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
            (d) 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat)
            (d) 0 := by
    intro P hP cS hne'
    exact hnorm0 P hP cS hne'
  have hRfd : (oneTailOriginalRead H hH hNH false).diagram = H := by
    simp [oneTailOriginalRead]
  have hcRf : IsConnectedSkew (oneTailOriginalRead H hH hNH false).diagram := by
    rw [hRfd]; exact hH
  have hChange : ∃ (j' : Fin (span χ.D - 1))
      (k' : Fin (χ.ω.period.toNat - χ.ω.width - 1)),
      windowBit (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur U hU.1)
        (χ.ω.width + 1 + j'.val * χ.ω.period.toNat) (CornerGluing.span U) k'.val ≠
      windowBit (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur U hU.1)
        (χ.ω.width + 1 + (j'.val + 1) * χ.ω.period.toNat) (CornerGluing.span U) k'.val := by
    have obs := ordinary_balanced_private_traces_at_grid hF hH hwhole g.hNF hNH g.hN g.hp g.hM
      g.cF g.cFr g.cH g.cHr (g.hSource hF)
    have hcutL : ∀ j', j' < span χ.D → HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH false).diagram (χ.ω.width + 1 + j' * χ.ω.period.toNat) := by
      intro j' hj'
      rw [hRfd, add_comm (χ.ω.width + 1) (j' * χ.ω.period.toNat), ← Nat.add_assoc]
      exact g.cH.2 j' hj'
    have hcutR : ∀ j', j' < span χ.D → HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH false).diagram
        (χ.ω.width + 1 + j' * χ.ω.period.toNat + (χ.ω.period.toNat - χ.ω.width - 1)) := by
      intro j' hj'
      have hright : χ.ω.width + 1 + j' * χ.ω.period.toNat +
          (χ.ω.period.toNat - χ.ω.width - 1) = (j' + 1) * χ.ω.period.toNat := by
        rw [Nat.add_mul, one_mul]; have := g.hp; omega
      rw [hRfd, hright]
      exact g.cH.1 (j' + 1) (Nat.zero_lt_succ _) (Nat.succ_le_of_lt hj')
    have hfit : ∀ j', j' < span χ.D → χ.ω.width + 1 + j' * χ.ω.period.toNat +
        (χ.ω.period.toNat - χ.ω.width - 1) ≤ N + 1 := by
      intro j' hj'
      have := Nat.mul_le_mul_right χ.ω.period.toNat (show j' + 1 ≤ span χ.D by omega)
      rw [Nat.add_mul, one_mul] at this
      have := g.hp
      omega
    have hcutR' := hcutR
    have hfit' := hfit
    have hUp := hUpper
    have hBd'' := hBd'
    revert hne hik i k
    generalize hdd : χ.ω.period.toNat - χ.ω.width - 1 = d at obs hUp hBd'' hcutR' hfit' ⊢
    obtain ⟨w', rfl⟩ : ∃ w', d = w' + 1 := ⟨d - 1, by omega⟩
    intro i k hne hik
    exact private_terminal_change (M := span χ.D) (w := χ.ω.width) (B := d)
      (oneTailOriginalRead H hH hNH false) hcRf (fun j' => χ.ω.width + 1 + j' *
        χ.ω.period.toNat)
      (by intro j' hj'; have := hfit' j' hj'; omega) (by intro j' hj'; omega)
      (by intro j' hj'; exact hcutL j' hj') (by intro j' hj'; exact hcutR' j' hj') hd0 hBd''
      (fun s q => noTailConnection (oneTailOriginalRead H hH hNH false) (s * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (s * χ.ω.period.toNat) q 0)
      obs hUp hU hspanU hnorm ⟨j, hj, i, k, hik, hne⟩
  have hMg := g.hM
  have hwp := g.hp
  have hspanU' : CornerGluing.span U = d := hspanU
  have hB0U : 0 < CornerGluing.span U := by rw [hspanU']; exact hd0
  have hBwU : CornerGluing.span U ≤ χ.ω.width := by rw [hspanU']; omega
  have hBdU : CornerGluing.span U < χ.ω.period.toNat - χ.ω.width - 1 := by
    rw [hspanU']; exact hBd'
  -- the residue of the stride-one connection difference at the terminal prime
  obtain ⟨zz, hzzloc, hzzres⟩ := hsite1
  have hres : cU.regularResidue zz =
      (((if σ = true then (-1 : ℤ) else 1 : ℤ)) : OtherField cU.top) := by
    rw [hzzres]; cases σ <;> simp
  have hzc : privatePhysicalLocal cU zz =
      privatePhysicalLocal cU (selectedBirthMonic cU) *
        (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
            (CornerGluing.span U) 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat)
            (CornerGluing.span U) 0) := by
    rw [hzzloc, hspanU']
  -- the paired private count
  have hcutW : ∀ X : Diagram,
      OrdinaryRibbonGridCuts X (span χ.D) χ.ω.period.toNat χ.ω.width →
        HasPhysicalSquareCutBefore X (χ.ω.width + 1) := fun X cx => by
    simpa using cx.2 0 (by omega)
  have hcutP : ∀ X : Diagram,
      OrdinaryRibbonGridCuts X (span χ.D) χ.ω.period.toNat χ.ω.width →
        HasPhysicalSquareCutBefore X χ.ω.period.toNat := fun X cx => by
    simpa using cx.1 1 (by omega) (by omega)
  have hL0 := source_start_lists_of_suffix hF g.toOrdinarySourceGrid hsuf cU hB0U hBwU
  have hL1 : SourceStartLists (χ.ω.period.toNat : ℤ) (χ.ω.width : ℤ) (CornerGluing.span U : ℤ)
      (selectedNativeBirthStarts (hD := hU)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (χ.ω.compose χ.D))).2))
      (selectedNativeBirthStarts (hD := hU)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2)) := by
    rw [hpZ]; exact hL0
  have heq := private_counts_rotate_eq_of_lists hF g.hNF hL1 (hcutP _ g.cF) (hcutP _ g.cFr)
  have hsum := private_pair_sum_eq_source hF hH hwhole.symm g.hNF hNH g.hN g.hp g.hM g.cF g.cFr
    g.cH g.cHr (hP := hU) hBwU hBdU
  have hPair : ∑ k : Fin (χ.ω.period.toNat - χ.ω.width - 1),
        windowBit (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur U hU.1)
          (χ.ω.width + 1) (CornerGluing.span U) k.val +
      ∑ k : Fin (χ.ω.period.toNat - χ.ω.width - 1),
        windowBit (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur U hU.1)
          (χ.ω.width + 1 + (span χ.D - 1) * χ.ω.period.toNat) (CornerGluing.span U) k.val =
      2 * ((privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF g.hNF false)
          (CornerGluing.cellSchur U hU.1) (χ.ω.width + 1)
          (χ.ω.period.toNat - 1 - CornerGluing.span U) : ℕ) : ℤ) := by
    rw [hsum, heq]
    push_cast
    omega
  have hsgn := balanced_offset_counts_of_residue hF hH hwhole g.hNF hNH g.hN g.hp g.hM g.cF g.cFr
    g.cH g.cHr (g.hSource hF) (hP := hU) cU hBdU
    (fun j' hj' => by rw [hspanU']; exact hUpper j' hj') zz
    (if σ = true then (-1 : ℤ) else 1) hzc hres hChange _ hPair
  -- the exact counts of the mate
  have hspanS : ∀ U' : Diagram, IsConnectedSkew U' →
      SkewGluing.cellSchur U' = CornerGluing.cellSchur U hU.1 → span U' = d := by
    intro U' hU' hUπ
    have := span_eq_of_cellSchur_eq hU' hU (hUπ.trans hπS.symm)
    rw [this]; exact hspanU
  have hocc : ∀ τ : Bool, occCount (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat
      (d) (CornerGluing.cellSchur U hU.1) χ.ω.width 0 =
      (placedCount (oneTailOriginalRead H hH hNH τ) (CornerGluing.cellSchur U hU.1)
        (χ.ω.width - CornerGluing.span U) : ℤ) := by
    intro τ
    rw [hspanU']
    exact occCount_zero_eq_placedCount _ _ _ _ _ (by omega) hspanS
  have hexU : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
        (CornerGluing.cellSchur U hU.1) χ.ω.width 0 =
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (d)
        (CornerGluing.cellSchur U hU.1) χ.ω.width 0 + 1 := by
    rw [← hπS]; exact hex
  have hcounts :
      (placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur U hU.1)
          (χ.ω.width - CornerGluing.span U) <
        placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur U hU.1)
          (χ.ω.width - CornerGluing.span U) ∧
        privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF g.hNF false)
            (CornerGluing.cellSchur U hU.1) (χ.ω.width + 1)
            (χ.ω.period.toNat - 1 - CornerGluing.span U) <
          privatePlacedCount (oneTailOriginalRead H hH hNH false)
            (CornerGluing.cellSchur U hU.1) (χ.ω.width + 1)
            (χ.ω.period.toNat - 1 - CornerGluing.span U)) ∨
      (placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur U hU.1)
          (χ.ω.width - CornerGluing.span U) <
        placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur U hU.1)
          (χ.ω.width - CornerGluing.span U) ∧
        privatePlacedCount (oneTailOriginalRead (χ.ω.compose χ.D) hF g.hNF false)
            (CornerGluing.cellSchur U hU.1) (χ.ω.width + 1)
            (χ.ω.period.toNat - 1 - CornerGluing.span U) <
          privatePlacedCount (oneTailOriginalRead H hH hNH true)
            (CornerGluing.cellSchur U hU.1) (χ.ω.width + 1)
            (χ.ω.period.toNat - 1 - CornerGluing.span U)) := by
    have o0 := hocc false
    have o1 := hocc true
    rcases hsgn with ⟨hμ, hlt⟩ | ⟨hμ, hlt⟩
    · left
      cases σ
      · simp only [Bool.not_false] at hexU
        exact ⟨by omega, hlt⟩
      · simp at hμ
    · right
      cases σ
      · simp at hμ
      · simp only [Bool.not_true] at hexU
        exact ⟨by omega, hlt⟩
  have hwN : χ.ω.width ≤ N := by omega
  have hr' := hr_of_cap_products (F := χ.ω.compose χ.D) (H := H) hF hH hwhole.symm hwN g.hNF hNH
    (hcutW _ g.cH) (hcutW _ g.cF) (hcutW _ g.cHr) (hcutW _ g.cFr) (P := U) (hP := hU) hBwU
  have hres2 := balanced_birth_side_of_counts (M := span χ.D) (p := χ.ω.period.toNat)
    (w := χ.ω.width) hF hH g.hNF hNH g.hN g.hM g.hp cU hB0U hBwU hL1 (hcutW _ g.cF)
    (hcutP _ g.cF) (hcutW _ g.cFr) (hcutP _ g.cFr) _ rfl hr' hcounts
  rw [hpZ, hspanU'] at hres2
  exact ⟨hd0, hres2⟩



end SkewRestorationBash
