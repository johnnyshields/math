-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamAssemble.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamTop

/-!
# The top-degree determinant is a constant times the weighted seam polynomial

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant", `eq:marked-floor`,
`eq:weighted-seam-ribbon`): "The marked-to-private block is zero, and the private block is band
triangular with its actual diagonal blocks ... Across different bands the only remaining port has
row residue `u` and column residue `0`.  Its actual signed inverse ratio is
`q_i = (M(B_i)^{-1})_{0,u} = ∂_{h_u} s_{B_i} / s_{B_i}` ... Expansion of the ordered block inverse
gives the entire polynomial" `W_L(x; q)`.

`top_seam_split`: for natural beta lists with the heights of `𝒫(g, u)` and a port row `a g + u`
and port column `a g` in every internal band, the determinant of the top-degree matrix
`(topE (ρ i) (κ j))` is `portC Φ · W_L(x; q)` with `Φ ≠ 0` in the fraction field of `Λ`, and the
port `q_a` satisfies `s q_a = ∂_{h_u} s` for the Jacobi–Trudi determinant `s` of the betas of
`[a g, a g + u]`.

The pairing of rows with columns by fine label (`seam_pairing`) makes the matrix block triangular
for the coarse label (`topE_zero_of_lab`).  The private and cap blocks are Jacobi–Trudi blocks
free of the high variables (`topE_block_map`), nonzero by domination (`block_ne_zero`).  The seam
block, reindexed so that the row `L g + u` and the column `0` come last, is `seamBlockP`, whose
determinant is `det_seamBlockP`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset MvPolynomial SkewJacobiNegative Matrix

/-! ### Constants -/

/-- An `x`-free nonzero factor. -/
def IsPortConst (z : PortK) : Prop := ∃ Φ : PortField, Φ ≠ 0 ∧ z = portC Φ

theorem isPortConst_mul {z w : PortK} (hz : IsPortConst z) (hw : IsPortConst w) :
    IsPortConst (z * w) := by
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hw
  exact ⟨a * b, mul_ne_zero ha hb, by unfold portC; rw [map_mul, map_mul]⟩

theorem isPortConst_one : IsPortConst 1 := ⟨1, one_ne_zero, by unfold portC; simp⟩

theorem isPortConst_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι) :
    IsPortConst ((Equiv.Perm.sign e : ℤ) : PortK) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h
  · rw [h]; simpa using isPortConst_one
  · rw [h]; exact ⟨-1, by simp, by unfold portC; simp⟩

theorem isPortConst_prod {ι : Type*} (s : Finset ι) (f : ι → PortK)
    (h : ∀ i ∈ s, IsPortConst (f i)) : IsPortConst (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => isPortConst_mul) isPortConst_one h

theorem isPortConst_psi {d : Lambda} (hd : d ≠ 0) : IsPortConst (portPsi d) :=
  ⟨algebraMap Lambda PortField d, (map_ne_zero_iff _ algebraMap_portField_injective).mpr hd, rfl⟩

/-! ### Label facts -/

theorem fineR_eq_iff {g u L v c : ℕ} (hc1 : c ≠ L + 1) (hc3 : c < L + 3) :
    fineR g u L v = c ↔ labR g u L v = c := by
  unfold fineR
  by_cases h1 : labR g u L v = L + 1
  · rw [if_pos h1]; constructor <;> intro h <;> omega
  · rw [if_neg h1]

theorem seam_row_fine {g u L v : ℕ} (hu : u < g) (hL : 0 < L) (hv : v ≤ L * g + u)
    (hne : v ≠ L * g + u) (hl : labR g u L v = L + 1) : L + 4 ≤ fineR g u L v := by
  have h1 := (labR_seam_iff hu hv hL).mp hl
  have hf := (qr_facts hu hv).2.2.1
  unfold fineR; rw [if_pos hl]
  rcases h1.2 with h2 | h2
  · rw [if_pos h2.2]; omega
  · exact absurd (hf.mpr h2) hne

theorem fineC_eq_top {g u L v : ℕ} (hu : u < g) (hL : 0 < L) (hv : v ≤ L * g + u)
    (h : fineC g u L v = L + 3) : v = 0 := by
  have hf := qr_facts hu hv
  have hl := labC_lt g u L v
  unfold fineC at h
  by_cases h1 : labC g u L v = L + 1
  · rw [if_pos h1] at h
    have := (labC_seam_iff hu hv hL).mp h1
    by_cases h2 : 1 ≤ v / g
    · rw [if_pos h2] at h; omega
    · exact hf.2.2.2.mpr ⟨by omega, by omega⟩
  · rw [if_neg h1] at h; omega

/-- A beta of a window by quotient and residue. -/
theorem window_split {g u a v : ℕ} (hu : u < g) (h1 : a * g ≤ v) (h2 : v ≤ a * g + u) :
    v = a * g + (v - a * g) ∧ v - a * g ≤ u ∧ v - a * g < g ∧ v / g = a := by
  have := (quot_res_iff (a := a) (v := v) hu).mpr ⟨h1, h2⟩
  exact ⟨by omega, by omega, by omega, this.1⟩

/-! ### The split -/

variable {m : ℕ} {ρ κ : Fin m → ℕ} {g u L : ℕ}

set_option maxHeartbeats 800000 in
/-- **`eq:marked-floor` and `eq:weighted-seam-ribbon` on natural beta lists.** -/
theorem top_seam_split (h : SeamHeights ρ κ g u L)
    (hJ : ∀ a, 1 ≤ a → a < L → ∃ i, ρ i = a * g + u)
    (hK : ∀ a, 1 ≤ a → a < L → ∃ j, κ j = a * g) :
    ∃ (Φ : PortField) (q : ℕ → PortField), Φ ≠ 0 ∧
      (∀ a, 1 ≤ a → a < L → ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (rr cc : T → ℤ),
        Function.Injective rr ∧ Function.Injective cc ∧
        univ.image rr = (univ.image fun i => (ρ i : ℤ)).filter
          (fun x => ((a * g : ℕ) : ℤ) ≤ x ∧ x ≤ ((a * g : ℕ) : ℤ) + u) ∧
        univ.image cc = (univ.image fun j => (κ j : ℤ)).filter
          (fun x => ((a * g : ℕ) : ℤ) ≤ x ∧ x ≤ ((a * g : ℕ) : ℤ) + u) ∧
        algebraMap Lambda PortField (jtMat rr cc).det * q a =
          algebraMap Lambda PortField (pderiv (Nat.toPNat' u) (jtMat rr cc).det)) ∧
      (Matrix.of fun i j => topE g u portLo portX (ρ i) (κ j)).det =
        portC Φ * seamSum portX (fun i => portC (q i)) 0 L := by
  classical
  have hu := h.hu
  have hL := h.hL
  have hg : 0 < g := by omega
  have hu0 : 0 < u := by have := h.hu2; omega
  obtain ⟨e, he⟩ := seam_pairing h
  set A : Matrix (Fin m) (Fin m) PortK :=
    Matrix.of fun i j => topE g u portLo portX (ρ i) (κ j) with hAdef
  set A' := A.submatrix id e with hA'
  set bc : Fin m → ℕ := fun i => labR g u L (ρ i) with hbc
  have hcol : ∀ i, labC g u L (κ (e i)) = bc i := fun i => by
    rw [← coarse_fineC, he, coarse_fineR]
  have hT : A'.BlockTriangular bc := fun i j hij => by
    simp only [hA', hAdef, submatrix_apply, id, of_apply]
    exact topE_zero_of_lab portLo portX hu hL (h.ρle i) (h.κlt (e j)) (by rw [hcol]; exact hij)
  -- the top row and its column
  obtain ⟨i₀, hi₀⟩ := h.ρtop
  have hbc₀ : bc i₀ = L + 1 := by
    simp only [hbc, hi₀]
    rw [labR_seam_iff hu le_rfl hL, band_div hu, band_mod hu]; omega
  have hfine₀ : fineR g u L (ρ i₀) = L + 3 := by rw [hi₀]; exact fineR_top hu hL
  have hκ₀ : κ (e i₀) = 0 :=
    fineC_eq_top hu hL (h.κlt _).le (by rw [he, hfine₀])
  -- every non-seam block
  have hblock : ∀ c, c ≠ L + 1 → c < L + 3 →
      A'.toSquareBlock bc c = (jtMat (fun t : {i // bc i = c} => (ρ t.1 : ℤ))
        (fun t => (κ (e t.1) : ℤ))).map portPsi := by
    intro c hc1 hc3
    have hw : HasWin L c := ⟨hc1, by omega, by omega⟩
    obtain ⟨hR, hC⟩ := fine_window hu h.hu2 hL hw
    have hq : ∀ t s : {i // bc i = c}, ρ t.1 / g = κ (e s.1) / g := by
      intro t s
      have ht : fineR g u L (ρ t.1) = c := (fineR_eq_iff hc1 hc3).mpr t.2
      have hs : fineC g u L (κ (e s.1)) = c := by rw [he]; exact (fineR_eq_iff hc1 hc3).mpr s.2
      rw [window_quot hu hL hw ((hR _ (h.ρpos _) (h.ρle _)).mp ht),
        window_quot hu hL hw ((hC _ (h.κlt _)).mp hs)]
    rw [toSquareBlock_def, ← topE_block_map hg (fun t : {i // bc i = c} => ρ t.1)
      (fun s => κ (e s.1)) hq]
    rfl
  have hblock_ne : ∀ c, c ≠ L + 1 → c < L + 3 →
      (jtMat (fun t : {i // bc i = c} => (ρ t.1 : ℤ)) (fun t => (κ (e t.1) : ℤ))).det ≠ 0 := by
    intro c hc1 hc3
    refine block_ne_zero h e he ⟨hc1, by omega, by omega⟩ (fun t : {i // bc i = c} => t.1)
      Subtype.val_injective fun i => ?_
    rw [fineR_eq_iff hc1 hc3]
    exact ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩
  -- the seam block
  set T := {i // bc i = L + 1}
  set i0 : T := ⟨i₀, hbc₀⟩
  set ι := {t : T // t ≠ i0}
  have hne₀ : ∀ t : ι, ρ t.1.1 ≠ L * g + u := fun t he' =>
    t.2 (Subtype.ext (h.ρinj (he'.trans hi₀.symm)))
  have hfR : ∀ t : ι, L + 4 ≤ fineR g u L (ρ t.1.1) := fun t =>
    seam_row_fine hu hL (h.ρle _) (hne₀ t) t.1.2
  set b : ι → ℕ := fun t => fineR g u L (ρ t.1.1) - (L + 3) with hbdef
  have hint := fun t : ι => seam_internal h he (hfR t)
  -- the window facts of an internal row, in terms of `b`
  have hrow : ∀ t : ι, 1 ≤ b t ∧ b t < L ∧ b t * g ≤ ρ t.1.1 ∧ ρ t.1.1 ≤ b t * g + u ∧
      b t * g ≤ κ (e t.1.1) ∧ κ (e t.1.1) ≤ b t * g + u := fun t => hint t
  set J : ι → Prop := fun t => ρ t.1.1 = b t * g + u
  set Kp : ι → Prop := fun t => κ (e t.1.1) = b t * g
  set D : Matrix ι ι PortK := fun t s => topE g u portLo portX (ρ t.1.1) (κ (e s.1.1)) with hD
  -- an internal fine label determines membership
  have hmemT : ∀ i a, 1 ≤ a → fineR g u L (ρ i) = L + 3 + a →
      ∃ t : ι, t.1.1 = i ∧ b t = a := by
    intro i a ha hi
    have hl : bc i = L + 1 := by
      simp only [hbc]; rw [← coarse_fineR, hi]; unfold coarse; rw [if_pos (by omega)]
    have hne : (⟨i, hl⟩ : T) ≠ i0 := fun h' => by
      have := congrArg (fun t : T => fineR g u L (ρ t.1)) h'
      simp only [i0] at this; omega
    exact ⟨⟨⟨i, hl⟩, hne⟩, rfl, by simp only [hbdef]; omega⟩
  have hshape : SeamShapeP D b J Kp portX L := by
    refine
      { band := fun t => ⟨(hrow t).1, (hrow t).2.1⟩
        J_ex := fun a ha1 haL => ?_
        J_uniq := fun t t' ht ht' hb => ?_
        K_ex := fun a ha1 haL => ?_
        K_uniq := fun t t' ht ht' hb => ?_
        upper := fun t s hts => ?_
        lower := fun t s hts => ?_ }
    · obtain ⟨i, hi⟩ := hJ a ha1 haL
      obtain ⟨t, rfl, hb⟩ := hmemT i a ha1
        (fine_of_internal h ha1 haL (by omega) (by omega)).1
      exact ⟨t, hb, by simp only [J, hi, hb]⟩
    · have : ρ t.1.1 = ρ t'.1.1 := by
        simp only [J] at ht ht'; rw [ht, ht', hb]
      exact Subtype.ext (Subtype.ext (h.ρinj this))
    · obtain ⟨j, hj⟩ := hK a ha1 haL
      have hf := (fine_of_internal h ha1 haL (v := κ j) (by omega) (by omega)).2
        (by have := h.κlt j; omega)
      obtain ⟨t, ht, hb⟩ := hmemT (e.symm j) a ha1 (by rw [← he, e.apply_symm_apply, hf])
      refine ⟨t, hb, ?_⟩
      simp only [Kp, ht, e.apply_symm_apply, hj, hb]
    · have : κ (e t.1.1) = κ (e t'.1.1) := by
        simp only [Kp] at ht ht'; rw [ht, ht', hb]
      exact Subtype.ext (Subtype.ext (e.injective (h.κinj this)))
    · obtain ⟨-, -, h1, h2, -, -⟩ := hrow t
      obtain ⟨-, -, -, -, h3, h4⟩ := hrow s
      have q1 := (window_split hu h1 h2).2.2.2
      have q2 := (window_split hu h3 h4).2.2.2
      exact topE_zero_of_band g u portLo portX hg (by rw [q1, q2]; exact hts)
    · obtain ⟨-, -, h1, h2, -, -⟩ := hrow t
      obtain ⟨-, -, -, -, h3, h4⟩ := hrow s
      obtain ⟨e1, r1, g1, -⟩ := window_split hu h1 h2
      obtain ⟨e2, r2, g2, -⟩ := window_split hu h3 h4
      change topE g u portLo portX (ρ t.1.1) (κ (e s.1.1)) = _
      by_cases hr : κ (e s.1.1) - b s * g ≤ ρ t.1.1 - b t * g
      · have hv := topE_split (u := u) portLo portX g1 g2 hr hts
        rw [← e1, ← e2] at hv
        rw [hv]
        by_cases hc : ρ t.1.1 - b t * g - (κ (e s.1.1) - b s * g) = u
        · rw [if_pos hc, if_pos (show J t ∧ Kp s from ⟨by simp only [J]; omega,
            by simp only [Kp]; omega⟩)]
        · rw [if_neg hc, if_neg (fun (hh : J t ∧ Kp s) => hc (by
            have c1 := hh.1; have c2 := hh.2; simp only [J, Kp] at c1 c2; omega))]
      · have hz : topE g u portLo portX (ρ t.1.1) (κ (e s.1.1)) = 0 := by
          refine topE_zero_of_residue g u portLo portX ?_
          rw [e1, e2, band_mod g1, band_mod g2]; omega
        rw [hz, if_neg (fun (hh : J t ∧ Kp s) => hr (by
          have c1 := hh.1; have c2 := hh.2; simp only [J, Kp] at c1 c2; omega))]
  -- the diagonal blocks of `D`
  have hDblock : ∀ a, D.toSquareBlock b a = (jtMat (fun t : {t : ι // b t = a} => (ρ t.1.1.1 : ℤ))
      (fun t => (κ (e t.1.1.1) : ℤ))).map portPsi := by
    intro a
    have hq : ∀ t s : {t : ι // b t = a}, ρ t.1.1.1 / g = κ (e s.1.1.1) / g := by
      intro t s
      obtain ⟨-, -, h1, h2, -, -⟩ := hrow t.1
      obtain ⟨-, -, -, -, h3, h4⟩ := hrow s.1
      rw [(window_split hu h1 h2).2.2.2, (window_split hu h3 h4).2.2.2, t.2, s.2]
    rw [toSquareBlock_def, ← topE_block_map hg (fun t : {t : ι // b t = a} => ρ t.1.1.1)
      (fun s => κ (e s.1.1.1)) hq]
  have hDrange : ∀ a, 1 ≤ a → ∀ i, (∃ t : {t : ι // b t = a}, t.1.1.1 = i) ↔
      fineR g u L (ρ i) = L + 3 + a := by
    intro a ha i
    constructor
    · rintro ⟨t, rfl⟩
      have := hfR t.1
      have h2 := t.2
      simp only [hbdef] at h2
      omega
    · intro hi
      obtain ⟨t, ht, hb⟩ := hmemT i a ha hi
      exact ⟨⟨t, hb⟩, ht⟩
  have hDne : ∀ a, 1 ≤ a → a < L →
      (jtMat (fun t : {t : ι // b t = a} => (ρ t.1.1.1 : ℤ))
        (fun t => (κ (e t.1.1.1) : ℤ))).det ≠ 0 := by
    intro a ha1 haL
    exact block_ne_zero h e he ⟨by omega, by omega, by omega⟩
      (fun t : {t : ι // b t = a} => t.1.1.1)
      (fun x y hxy => Subtype.ext (Subtype.ext (Subtype.ext hxy))) (hDrange a ha1)
  have hd : ∀ a ∈ univ.image b, (D.toSquareBlock b a).det ≠ 0 := by
    intro a ha
    obtain ⟨t, -, rfl⟩ := mem_image.mp ha
    rw [hDblock, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ portPsi_injective).mpr (hDne _ (hrow t).1 (hrow t).2.1)
  obtain ⟨q, hq, hseam⟩ := det_seamBlockP hshape hd
  -- the seam block is `seamBlockP`
  set f : ι ⊕ Unit ≃ T := (Equiv.optionEquivSumPUnit ι).symm.trans (Equiv.optionSubtypeNe i0)
  have hf : (A'.toSquareBlock bc (L + 1)).submatrix f f = seamBlockP D b J Kp portX L := by
    ext (t | ⟨⟩) (s | ⟨⟩)
    · rfl
    · obtain ⟨-, -, h1, h2, -, -⟩ := hrow t
      obtain ⟨e1, r1, g1, -⟩ := window_split hu h1 h2
      change topE g u portLo portX (ρ t.1.1) (κ (e i₀)) = if J t then portX (b t) else 0
      have hv := topE_split (u := u) (a := b t) (b := 0) (s := 0) portLo portX g1 hg
        (Nat.zero_le _) (by have := (hrow t).1; omega)
      rw [← e1, zero_mul, zero_add, Nat.sub_zero, Nat.sub_zero] at hv
      rw [hκ₀, hv]
      by_cases hc : ρ t.1.1 - b t * g = u
      · rw [if_pos hc, if_pos (show J t by simp only [J]; omega)]
      · rw [if_neg hc, if_neg (fun (hh : J t) => hc (by simp only [J] at hh; omega))]
    · obtain ⟨-, hbL, -, -, h3, h4⟩ := hrow s
      obtain ⟨e2, r2, g2, -⟩ := window_split hu h3 h4
      change topE g u portLo portX (ρ i₀) (κ (e s.1.1)) = if Kp s then portX (L - b s) else 0
      have hv := topE_split (u := u) portLo portX hu g2 r2 hbL
      rw [← e2] at hv
      rw [hi₀, hv]
      by_cases hc : κ (e s.1.1) - b s * g = 0
      · rw [if_pos (by omega), if_pos (show Kp s by simp only [Kp]; omega)]
      · rw [if_neg (by omega), if_neg (fun (hh : Kp s) => hc (by simp only [Kp] at hh; omega))]
    · change topE g u portLo portX (ρ i₀) (κ (e i₀)) = portX L
      rw [hi₀, hκ₀, show (0 : ℕ) = 0 * g + 0 by simp,
        topE_split portLo portX hu hg (Nat.zero_le _) hL]
      simp
  have hseamdet : (A'.toSquareBlock bc (L + 1)).det =
      (∏ a ∈ univ.image b, (D.toSquareBlock b a).det) * seamSum portX q 0 L := by
    rw [← det_submatrix_equiv_self f, hf, hseam]
  -- the ports
  set α := algebraMap Lambda PortField
  set dA : ℕ → Lambda := fun a => (jtMat (fun t : {t : ι // b t = a} => (ρ t.1.1.1 : ℤ))
    (fun t => (κ (e t.1.1.1) : ℤ))).det with hdA
  set q' : ℕ → PortField := fun a => α (pderiv (Nat.toPNat' u) (dA a)) / α (dA a) with hq'
  have hαne : ∀ a, 1 ≤ a → a < L → α (dA a) ≠ 0 := fun a h1 h2 =>
    (map_ne_zero_iff _ algebraMap_portField_injective).mpr (hDne a h1 h2)
  have hqq : ∀ a, 0 < a → a < L → q a = portC (q' a) := by
    intro a ha1 haL
    obtain ⟨s, hsb, hsJ⟩ := hshape.J_ex a ha1 haL
    obtain ⟨t, htb, htK⟩ := hshape.K_ex a ha1 haL
    rw [hq a t s htb hsb htK hsJ]
    simp only [blockInv, dif_pos (And.intro htb hsb)]
    rw [hDblock, show portPsi = (portEmb.comp (MvPolynomial.C : PortField →+* PortPoly)).comp α
      from rfl, RingHom.coe_comp, ← Matrix.map_map, map_inv_of_field]
    simp only [map_apply]
    rw [show portC (q' a) = (portEmb.comp (MvPolynomial.C : PortField →+* PortPoly)) (q' a)
      from rfl]
    congr 1
    have hport : ∀ (x y : {t : ι // b t = a}),
        (ρ x.1.1.1 : ℤ) - (κ (e y.1.1.1) : ℤ) = u ↔ x = ⟨s, hsb⟩ ∧ y = ⟨t, htb⟩ := by
      intro x y
      obtain ⟨-, -, h1, h2, -, -⟩ := hrow x.1
      obtain ⟨-, -, -, -, h3, h4⟩ := hrow y.1
      rw [x.2] at h1 h2
      rw [y.2] at h3 h4
      constructor
      · intro hxy
        refine ⟨Subtype.ext (hshape.J_uniq _ _ ?_ hsJ (by rw [x.2, hsb])),
          Subtype.ext (hshape.K_uniq _ _ ?_ htK (by rw [y.2, htb]))⟩
        · show ρ x.1.1.1 = b x.1 * g + u; rw [x.2]; omega
        · show κ (e y.1.1.1) = b y.1 * g; rw [y.2]; omega
      · rintro ⟨rfl, rfl⟩
        have e1 : ρ s.1.1 = a * g + u := by rw [← hsb]; exact hsJ
        have e2 : κ (e t.1.1) = a * g := by rw [← htb]; exact htK
        simp only [e1, e2]; push_cast; ring
    have := jtMat_port α hu0 hport (hαne a ha1 haL)
    rw [eq_div_iff (hαne a ha1 haL), mul_comm]
    exact this
  -- assembling
  have hdet' := hT.det
  have hL1 : L + 1 ∈ univ.image bc := mem_image.mpr ⟨i₀, mem_univ _, hbc₀⟩
  rw [← Finset.mul_prod_erase _ _ hL1, hseamdet] at hdet'
  have hconst : IsPortConst ((Equiv.Perm.sign e : ℤ) *
      ((∏ a ∈ univ.image b, (D.toSquareBlock b a).det) *
        ∏ c ∈ (univ.image bc).erase (L + 1), (A'.toSquareBlock bc c).det)) := by
    refine isPortConst_mul (isPortConst_sign e) (isPortConst_mul ?_ ?_)
    · refine isPortConst_prod _ _ fun a ha => ?_
      obtain ⟨t, -, rfl⟩ := mem_image.mp ha
      rw [hDblock, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact isPortConst_psi (hDne _ (hrow t).1 (hrow t).2.1)
    · refine isPortConst_prod _ _ fun c hc => ?_
      obtain ⟨hc1, hc⟩ := mem_erase.mp hc
      obtain ⟨i, -, rfl⟩ := mem_image.mp hc
      have hc3 := labR_lt g u L (ρ i)
      rw [hblock _ hc1 hc3, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact isPortConst_psi (hblock_ne _ hc1 hc3)
  obtain ⟨Φ, hΦ, hΦe⟩ := hconst
  refine ⟨Φ, q', hΦ, fun a ha1 haL => ?_, ?_⟩
  · refine ⟨{t : ι // b t = a}, inferInstance, inferInstance,
      fun t => (ρ t.1.1.1 : ℤ), fun t => (κ (e t.1.1.1) : ℤ),
      fun x y hxy => Subtype.ext (Subtype.ext (Subtype.ext (h.ρinj (by
        simp only at hxy; exact_mod_cast hxy)))),
      fun x y hxy => Subtype.ext (Subtype.ext (Subtype.ext
        (e.injective (h.κinj (by simp only at hxy; exact_mod_cast hxy))))), ?_, ?_, ?_⟩
    · ext x
      simp only [mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨-, -, h1, h2, -, -⟩ := hrow t.1
        rw [t.2] at h1 h2
        exact ⟨⟨_, rfl⟩, by push_cast; omega, by push_cast; omega⟩
      · rintro ⟨⟨i, rfl⟩, h1, h2⟩
        have h1' : a * g ≤ ρ i := by push_cast at h1; omega
        have h2' : ρ i ≤ a * g + u := by push_cast at h2; omega
        obtain ⟨t, rfl, hb⟩ := hmemT i a ha1 (fine_of_internal h ha1 haL h1' h2').1
        exact ⟨⟨t, hb⟩, rfl⟩
    · ext x
      simp only [mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨-, -, -, -, h1, h2⟩ := hrow t.1
        rw [t.2] at h1 h2
        exact ⟨⟨_, rfl⟩, by push_cast; omega, by push_cast; omega⟩
      · rintro ⟨⟨j, rfl⟩, h1, h2⟩
        have h1' : a * g ≤ κ j := by push_cast at h1; omega
        have h2' : κ j ≤ a * g + u := by push_cast at h2; omega
        have hf := (fine_of_internal h ha1 haL h1' h2').2 (h.κlt j)
        obtain ⟨t, ht, hb⟩ := hmemT (e.symm j) a ha1 (by rw [← he, e.apply_symm_apply, hf])
        exact ⟨⟨t, hb⟩, by simp only [ht, e.apply_symm_apply]⟩
    · change α (dA a) * q' a = α (pderiv (Nat.toPNat' u) (dA a))
      rw [hq', mul_div_cancel₀ _ (hαne a ha1 haL)]
  · have hsign : A.det = (Equiv.Perm.sign e : ℤ) * A'.det := by
      rw [hA', det_permute']
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h' | h' <;> rw [h'] <;> simp
    rw [hsign, hdet', ← seamSum_congr portX (fun i hi1 hiL => (hqq i hi1 hiL).symm), ← hΦe]
    ring

end SkewRibbonPeriod
