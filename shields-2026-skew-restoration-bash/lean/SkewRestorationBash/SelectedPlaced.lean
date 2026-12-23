/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SourceCutBlocks

/-!
# The flags around an interior block

An interior block of a profile occupies the consecutive indices `φ ≤ k ≤ ℓ`.  Its least column is
`q = ζ_ℓ` and its top row is `T = ξ_{φ+1}`.  Every index before the block has row and column
above `T`, every index after it has row and column below `q`, and every index of the block has its
column and row in `[q, T]`.  So the profile has a square cut before `q` and before `T + 1`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

section BlockFlags

variable {n : ℕ} (P : CornerGluing.Profile n) {φ ℓ : Fin n}

/-- The index before a block start is a cut. -/
private theorem prev_cut_gap {i : Fin n} (hi : i ∈ interiorCuts P) :
    P.xi i.succ < P.zeta (previousIndex i).castSucc := by
  have := (Finset.mem_filter.mp hi).2
  exact this.2

/-- **The flags outside a block.**  Before the block both lists are above the top row, after it
both are below the least column. -/
theorem block_flags_outside (_hφℓ : φ ≤ ℓ)
    (hfirst : φ.val = 0 ∨ φ ∈ interiorCuts P)
    (hlast : ∀ hl : ℓ.val + 1 < n, (⟨ℓ.val + 1, hl⟩ : Fin n) ∈ interiorCuts P) :
    (∀ k : Fin n, k < φ → P.xi φ.succ < P.xi k.succ ∧ P.xi φ.succ < P.zeta k.castSucc) ∧
      ∀ k : Fin n, ℓ < k → P.xi k.succ < P.zeta ℓ.castSucc ∧
        P.zeta k.castSucc < P.zeta ℓ.castSucc := by
  constructor
  · intro k hk
    refine ⟨P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hk), ?_⟩
    rcases hfirst with h0 | hc
    · exact absurd (Fin.lt_def.mp hk) (by omega)
    · have hgap := prev_cut_gap P hc
      have hle : k ≤ previousIndex φ := by
        change k.val ≤ φ.val - 1
        have := Fin.lt_def.mp hk
        omega
      have hz : P.zeta (previousIndex φ).castSucc ≤ P.zeta k.castSucc :=
        P.zeta_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr hle)
      omega
  · intro k hk
    have hkl := Fin.lt_def.mp hk
    refine ⟨?_, P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hk)⟩
    have hl : ℓ.val + 1 < n := by have := k.isLt; omega
    have hc := hlast hl
    have hgap := prev_cut_gap P hc
    have hprev : previousIndex (⟨ℓ.val + 1, hl⟩ : Fin n) = ℓ := by
      apply Fin.ext
      simp [previousIndex]
    rw [hprev] at hgap
    have hle : (⟨ℓ.val + 1, hl⟩ : Fin n) ≤ k := by
      change ℓ.val + 1 ≤ k.val
      omega
    have hx : P.xi k.succ ≤ P.xi (⟨ℓ.val + 1, hl⟩ : Fin n).succ :=
      P.xi_strictAnti.antitone (Fin.succ_le_succ_iff.mpr hle)
    omega

/-- **The two square cuts of a block.**  A block with every row above its column has a square cut
before its least column `q` and before one more than its top row. -/
theorem block_square_cuts (hφℓ : φ ≤ ℓ)
    (hnon : ∀ k : Fin n, φ ≤ k → k ≤ ℓ → P.zeta k.castSucc < P.xi k.succ)
    (hout : (∀ k : Fin n, k < φ → P.xi φ.succ < P.xi k.succ ∧ P.xi φ.succ < P.zeta k.castSucc) ∧
      ∀ k : Fin n, ℓ < k → P.xi k.succ < P.zeta ℓ.castSucc ∧
        P.zeta k.castSucc < P.zeta ℓ.castSucc) :
    (∀ k : Fin n, P.xi k.succ < P.zeta ℓ.castSucc ↔ P.zeta k.castSucc < P.zeta ℓ.castSucc) ∧
      ∀ k : Fin n, P.xi k.succ < P.xi φ.succ + 1 ↔ P.zeta k.castSucc < P.xi φ.succ + 1 := by
  obtain ⟨hb, ha⟩ := hout
  have hzφ : P.zeta ℓ.castSucc ≤ P.zeta φ.castSucc :=
    P.zeta_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr hφℓ)
  have hφn := hnon φ le_rfl hφℓ
  have hin : ∀ k : Fin n, φ ≤ k → k ≤ ℓ → P.zeta ℓ.castSucc ≤ P.zeta k.castSucc ∧
      P.xi k.succ ≤ P.xi φ.succ ∧ P.zeta k.castSucc < P.xi k.succ := by
    intro k h1 h2
    exact ⟨P.zeta_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr h2),
      P.xi_strictAnti.antitone (Fin.succ_le_succ_iff.mpr h1), hnon k h1 h2⟩
  constructor
  · intro k
    rcases lt_or_ge k φ with h | h
    · have := hb k h
      constructor <;> intro hh <;> omega
    · rcases le_or_gt k ℓ with h2 | h2
      · have := hin k h h2
        constructor <;> intro hh <;> omega
      · have := ha k h2
        constructor <;> intro _ <;> omega
  · intro k
    rcases lt_or_ge k φ with h | h
    · have := hb k h
      constructor <;> intro hh <;> omega
    · rcases le_or_gt k ℓ with h2 | h2
      · have := hin k h h2
        constructor <;> intro _ <;> omega
      · have := ha k h2
        constructor <;> intro _ <;> omega

end BlockFlags

section ProfileCells

open SkewGluing in
/-- The proper flags of the cell diagram of a profile are its closed words in the interior. -/
theorem profile_cells_flag_words {m : ℕ} (PU : SkewGluing.Profile m) {k : ℤ} (hk0 : 0 < k)
    (hk : k < (SkewGluing.span PU.cells : ℤ)) :
    ((∃ l : Fin m, PU.xi l.succ = k) ↔ SkewGluing.Xw PU.cells k = 1) ∧
      ((∃ l : Fin m, PU.zeta l.castSucc = k) ↔ SkewGluing.Yw PU.cells k = 1) := by
  have h := diagram_flag_words PU.isConnectedSkew_cells hk0 hk
  rw [cellProfile_cells] at h
  exact h

end ProfileCells

open SkewGluing in
/-- A square cut of the proper flags of the profile of a diagram is a physical square cut. -/
theorem physical_cut_of_xi_zeta {F : SkewGluing.Diagram} {L : ℕ}
    (h : ∀ k : Fin (cellProfile F).1,
      ((SkewRibbonPeriod.toCornerProfile (cellProfile F).2).xi k.succ < (L : ℤ) ↔
        (SkewRibbonPeriod.toCornerProfile (cellProfile F).2).zeta k.castSucc < (L : ℤ))) :
    HasPhysicalSquareCutBefore F L := by
  unfold HasPhysicalSquareCutBefore
  dsimp only
  intro k
  simp only [SkewCoframeRigidity.Coframe.rowPos, SkewCoframeRigidity.Coframe.colPos,
    SkewAreaInduction.profileBetaDiagram]
  have hz : (cellProfile F).2.zeta (Fin.last (cellProfile F).1) = 0 := (cellProfile F).2.zeta_last
  rw [hz, sub_zero, sub_zero]
  have h1 : 0 ≤ (cellProfile F).2.xi k.succ := ((cellProfile F).2.xi_pos _).le
  have h2 : 0 ≤ (cellProfile F).2.zeta k.castSucc := (cellProfile F).2.zeta_nonneg _
  have e1 : (((cellProfile F).2.xi k.succ).toNat : ℤ) = (cellProfile F).2.xi k.succ :=
    Int.toNat_of_nonneg h1
  have e2 : (((cellProfile F).2.zeta k.castSucc).toNat : ℤ) = (cellProfile F).2.zeta k.castSucc :=
    Int.toNat_of_nonneg h2
  have hk := h k
  change (cellProfile F).2.xi k.succ < (L : ℤ) ↔ (cellProfile F).2.zeta k.castSucc < (L : ℤ) at hk
  constructor
  · intro hx
    have : (cellProfile F).2.xi k.succ < (L : ℤ) := by omega
    have := hk.mp this
    omega
  · intro hx
    have : (cellProfile F).2.zeta k.castSucc < (L : ℤ) := by omega
    have := hk.mpr this
    omega

open SkewGluing in
/-- **A selected block is a placed copy of the selected prime.**  Every start of the native birth
list is the position of a complete placed copy of the prime in the diagram, with its two physical
square cuts and its closed words: the block is a connected component whose function is divisible
by, hence (both being irreducible) equal to, the prime. -/
theorem selected_start_placed_window {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)) :
    ∃ i j : Fin (N + 1), (i.val : ℤ) = a ∧ 0 < i.val ∧
      (∀ L : ℕ, HasPhysicalSquareCutBefore R.diagram L → (i.val < L ↔ j.val < L)) ∧
      OrdinaryPlacedPrivatePrime R i j (CornerGluing.cellSchur D hD.1) := by
  classical
  let P := SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2
  obtain ⟨b, hb⟩ := (mem_selectedNativeBirthStarts_iff (hD := hD) P a).mp ha
  have hsel : originalBlockSelected (hD := hD) P b.val := b.property
  let f0 : Fin (cellProfile R.diagram).1 := b.val.val
  have hne0 : P.zeta f0.castSucc < P.xi f0.succ :=
    originalBlockSelected_nonempty (hD := hD) P b.val hsel
  let φ := interiorBlockFirst P f0
  let ℓ := interiorBlockLast P f0
  have hfib : ∀ k : Fin (cellProfile R.diagram).1,
      interiorBlock P k = interiorBlock P f0 ↔ φ ≤ k ∧ k ≤ ℓ := fun k => by
    rw [← mem_interiorBlockFiber, mem_interiorBlockFiber_iff]
  have hφℓ : φ ≤ ℓ := interiorBlockFirst_le_last P f0
  have hφfib : interiorBlock P φ = interiorBlock P f0 :=
    (mem_interiorBlockFiber P f0 φ).mp (interiorBlockFirst_mem P f0)
  have hℓfib : interiorBlock P ℓ = interiorBlock P f0 :=
    (mem_interiorBlockFiber P f0 ℓ).mp (interiorBlockLast_mem P f0)
  have hfirst : φ.val = 0 ∨ φ ∈ interiorCuts P := by
    by_contra hcon
    push Not at hcon
    have h1 := interiorBlock_eq_prev_of_not_cut P (Nat.pos_of_ne_zero hcon.1) hcon.2
    have h2 : interiorBlock P (previousIndex φ) = interiorBlock P f0 := h1 ▸ hφfib
    have h3 := ((hfib _).mp h2).1
    have h4 := Fin.le_def.mp h3
    change φ.val ≤ φ.val - 1 at h4
    omega
  have hlast : ∀ hl : ℓ.val + 1 < (cellProfile R.diagram).1,
      (⟨ℓ.val + 1, hl⟩ : Fin (cellProfile R.diagram).1) ∈ interiorCuts P := by
    intro hl
    by_contra hcon
    have h1 := interiorBlock_eq_prev_of_not_cut P (k := ⟨ℓ.val + 1, hl⟩) (by simp) hcon
    have hprev : previousIndex (⟨ℓ.val + 1, hl⟩ : Fin (cellProfile R.diagram).1) = ℓ := by
      apply Fin.ext; simp [previousIndex]
    rw [hprev, hℓfib] at h1
    have h3 := ((hfib _).mp h1).2
    have h4 := Fin.le_def.mp h3
    change ℓ.val + 1 ≤ ℓ.val at h4
    omega
  have hnon : ∀ k : Fin (cellProfile R.diagram).1, φ ≤ k → k ≤ ℓ →
      P.zeta k.castSucc < P.xi k.succ := fun k h1 h2 =>
    interior_block_row_nonempty P hne0 ((hfib k).mpr ⟨h1, h2⟩)
  have hout := block_flags_outside P hφℓ hfirst hlast
  have hcut := block_square_cuts P hφℓ hnon hout
  set m := interiorBlockLength P f0 with hm
  have hbound := interiorBlock_interval_bound P f0
  have hblock := interiorBlock_slice_same P f0
  have hne := interiorBlock_first_nonempty P f0 hne0
  set PU := interiorSliceProfile P (interiorBlockFirst P f0).val m hbound hblock hne with hPU
  obtain ⟨hxiPU, hzetaPU⟩ :=
    interiorSliceProfile_beta P (interiorBlockFirst P f0).val m hbound hblock hne
  have hsl0 : interiorSliceIndex (interiorBlockFirst P f0).val m hbound 0 = φ :=
    Fin.ext (by simp [interiorSliceIndex, φ])
  have hslL : interiorSliceIndex (interiorBlockFirst P f0).val m hbound (Fin.last m) = ℓ := by
    apply Fin.ext
    have := Fin.le_def.mp hφℓ
    simp only [interiorSliceIndex, Fin.val_last, hm, interiorBlockLength, φ, ℓ] at this ⊢
    omega
  have hxiv : ∀ l : Fin (m + 1), PU.xi l = P.xi (interiorSliceIndex
      (interiorBlockFirst P f0).val m hbound l).succ - P.zeta ℓ.castSucc := by
    intro l
    have := congrFun hxiPU l
    simpa only [interiorSliceBetaPair, hslL] using this
  have hzv : ∀ l : Fin (m + 1), PU.zeta l = P.zeta (interiorSliceIndex
      (interiorBlockFirst P f0).val m hbound l).castSucc - P.zeta ℓ.castSucc := by
    intro l
    have := congrFun hzetaPU l
    simpa only [interiorSliceBetaPair, hslL] using this
  let PU' : SkewGluing.Profile m := ⟨PU.r, PU.g, PU.r_pos, PU.g_lt_castSucc, PU.g_lt_succ⟩
  have hUc : IsConnectedSkew PU'.cells := PU'.isConnectedSkew_cells
  have hUspan : (span PU'.cells : ℤ) = PU.xi 0 := Profile.span_cells PU'
  have hπeq : CornerGluing.cellSchur D hD.1 = PU'.schur := by
    have h1 := (dvd_originalBlock_iff (hD := hD) P f0 hne0).mp hsel
    rw [h1, interiorBlockCells_schur P f0 hne0,
      interiorSliceProfile_matrix P _ _ hbound hblock hne]
    rfl
  -- the least column and the top row of the block
  let q := P.zeta ℓ.castSucc
  let T := P.xi φ.succ
  have hB : PU.xi 0 = T - q := by
    have := hxiv 0
    rw [hsl0] at this
    exact this
  have hBpos : 0 < PU.xi 0 := PU.xi_pos 0
  have hq0 : 0 < q := by
    have := P.zeta_strictAnti (Fin.castSucc_lt_last ℓ)
    have hl : P.zeta (Fin.last _) = 0 := P.zeta_last
    simp only [q]; omega
  have hspanR : (span R.diagram : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hR
  have hTlt : T < (span R.diagram : ℤ) := by
    rw [hspanR]
    exact P.xi_strictAnti (Fin.succ_pos φ)
  have hsliceOf : ∀ k : Fin (cellProfile R.diagram).1, φ ≤ k → k ≤ ℓ →
      ∃ l : Fin (m + 1), interiorSliceIndex (interiorBlockFirst P f0).val m hbound l = k := by
    intro k h1 h2
    have h1' := Fin.le_def.mp h1
    have h2' := Fin.le_def.mp h2
    refine ⟨⟨k.val - φ.val, ?_⟩, Fin.ext ?_⟩
    · simp only [hm, interiorBlockLength, φ, ℓ] at h1' h2' ⊢; omega
    · simp only [interiorSliceIndex, φ] at h1' ⊢; omega
  -- every index is before, in, or after the block
  have hrowsC : ∀ x : ℤ, 0 < x → x < PU.xi 0 →
      ((∃ k : Fin (cellProfile R.diagram).1, P.xi k.succ = q + x) ↔
        ∃ l : Fin m, PU'.xi l.succ = x) := by
    intro x hx0 hx1
    constructor
    · rintro ⟨k, hk⟩
      have hin : φ ≤ k ∧ k ≤ ℓ := by
        constructor
        · by_contra hlt
          have := (hout.1 k (not_le.mp hlt)).1
          omega
        · by_contra hlt
          have := (hout.2 k (not_le.mp hlt)).1
          omega
      obtain ⟨l₀, hl₀⟩ := hsliceOf k hin.1 hin.2
      have hv := hxiv l₀
      rw [hl₀, hk] at hv
      have hl0 : l₀ ≠ 0 := by
        rintro rfl
        omega
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hl0
      exact ⟨l, by change PU.xi l.succ = x; omega⟩
    · rintro ⟨l, hl⟩
      refine ⟨interiorSliceIndex (interiorBlockFirst P f0).val m hbound l.succ, ?_⟩
      have hv := hxiv l.succ
      change PU.xi l.succ = x at hl
      omega
  have hcolsC : ∀ x : ℤ, 0 < x → x < PU.xi 0 →
      ((∃ k : Fin (cellProfile R.diagram).1, P.zeta k.castSucc = q + x) ↔
        ∃ l : Fin m, PU'.zeta l.castSucc = x) := by
    intro x hx0 hx1
    constructor
    · rintro ⟨k, hk⟩
      have hin : φ ≤ k ∧ k ≤ ℓ := by
        constructor
        · by_contra hlt
          have := (hout.1 k (not_le.mp hlt)).2
          omega
        · by_contra hlt
          have := (hout.2 k (not_le.mp hlt)).2
          omega
      obtain ⟨l₀, hl₀⟩ := hsliceOf k hin.1 hin.2
      have hv := hzv l₀
      rw [hl₀, hk] at hv
      have hl0 : l₀ ≠ Fin.last m := by
        rintro rfl
        have := PU.zeta_last
        omega
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hl0
      exact ⟨l, by change PU.zeta l.castSucc = x; omega⟩
    · rintro ⟨l, hl⟩
      refine ⟨interiorSliceIndex (interiorBlockFirst P f0).val m hbound l.castSucc, ?_⟩
      have hv := hzv l.castSucc
      change PU.zeta l.castSucc = x at hl
      omega
  have hqT : q < T := by omega
  have h0N : P.xi 0 = ((N + 1 : ℕ) : ℤ) := R.top
  have hTN : T < ((N + 1 : ℕ) : ℤ) := by rw [hspanR] at hTlt; omega
  let i : Fin (N + 1) := ⟨q.toNat, by omega⟩
  let j : Fin (N + 1) := ⟨T.toNat, by omega⟩
  have hiq : (i.val : ℤ) = q := Int.toNat_of_nonneg hq0.le
  have hjT : (j.val : ℤ) = T := Int.toNat_of_nonneg (by omega)
  have hXR : ∀ z : ℤ, 0 < z → z < (span R.diagram : ℤ) →
      (Xw R.diagram z = 1 ↔ ∃ kk : Fin (cellProfile R.diagram).1, P.xi kk.succ = z) := by
    intro z h1 h2
    have := (diagram_flag_words hR h1 h2).1
    constructor
    · intro h; exact this.mpr h
    · rintro ⟨kk, hkk⟩; exact this.mp ⟨kk, hkk⟩
  have hYR : ∀ z : ℤ, 0 < z → z < (span R.diagram : ℤ) →
      (Yw R.diagram z = 1 ↔ ∃ kk : Fin (cellProfile R.diagram).1, P.zeta kk.castSucc = z) := by
    intro z h1 h2
    have := (diagram_flag_words hR h1 h2).2
    constructor
    · intro h; exact this.mpr h
    · rintro ⟨kk, hkk⟩; exact this.mp ⟨kk, hkk⟩
  have hrowNeQ : ∀ kk : Fin (cellProfile R.diagram).1, P.xi kk.succ ≠ q := by
    intro kk
    rcases lt_or_ge kk φ with h | h
    · have := (hout.1 kk h).1; omega
    · rcases le_or_gt kk ℓ with h2 | h2
      · have h3 := hnon kk h h2
        have h4 : P.zeta ℓ.castSucc ≤ P.zeta kk.castSucc :=
          P.zeta_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr h2)
        omega
      · have := (hout.2 kk h2).1; omega
  have hcolNeT : ∀ kk : Fin (cellProfile R.diagram).1, P.zeta kk.castSucc ≠ T := by
    intro kk
    rcases lt_or_ge kk φ with h | h
    · have := (hout.1 kk h).2; omega
    · rcases le_or_gt kk ℓ with h2 | h2
      · have h3 := hnon kk h h2
        have h4 : P.xi kk.succ ≤ P.xi φ.succ :=
          P.xi_strictAnti.antitone (Fin.succ_le_succ_iff.mpr h)
        omega
      · have := (hout.2 kk h2).2; omega
  refine ⟨i, j, ?_, ?_, ?_, PU'.cells, hUc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hiq]; exact hb
  · have : (0 : ℤ) < i.val := by rw [hiq]; exact hq0
    exact_mod_cast this
  · intro L hL
    have hcutL := physical_cut_xi_zeta hL
    have h1 := same_block_same_side P (L : ℤ) hcutL (i := ℓ) (j := φ)
      (by rw [hℓfib, hφfib])
    have h2 := hcutL φ
    have e1 : i.val < L ↔ q < (L : ℤ) := by omega
    have e2 : j.val < L ↔ T < (L : ℤ) := by omega
    rw [e1, e2]
    exact h1.trans h2.symm
  · rw [cellSchur_of_isConnectedSkew hUc, cellProfile_cells]
    exact hπeq.symm
  · have h1 : ((j.val : ℕ) : ℤ) = (i.val : ℤ) + (span PU'.cells : ℤ) := by
      rw [hjT, hiq, hUspan]; omega
    exact_mod_cast h1
  · exact physical_cut_of_xi_zeta (L := i.val) (fun k => by rw [hiq]; exact hcut.1 k)
  · refine physical_cut_of_xi_zeta (L := j.val + 1) (fun k => ?_)
    have e : (((j.val + 1 : ℕ) : ℤ)) = T + 1 := by push_cast; rw [hjT]
    rw [e]
    exact hcut.2 k
  · intro k hk
    have hkz : (k : ℤ) ≤ PU.xi 0 := by
      have : (k : ℤ) ≤ (span PU'.cells : ℤ) := by exact_mod_cast hk
      omega
    have hpos : ((i.val + k : ℕ) : ℤ) = q + k := by push_cast; rw [hiq]
    have hsp1 : 1 ≤ (span PU'.cells : ℤ) := by omega
    rw [hpos]
    rcases (show (k : ℤ) = 0 ∨ (k : ℤ) = PU.xi 0 ∨ (0 < (k : ℤ) ∧ (k : ℤ) < PU.xi 0) by omega)
      with h0 | hBk | ⟨hx0, hx1⟩
    · rw [h0, add_zero, Xw_zero, Yw_zero]
      constructor
      · rcases Xw_bit hR (show 0 ≤ q by omega) (show q ≤ (span R.diagram : ℤ) by omega) with h | h
        · exact h
        · exact absurd (((hXR q hq0 (by omega)).mp h).choose_spec) (hrowNeQ _)
      · exact (hYR q hq0 (by omega)).mpr ⟨ℓ, rfl⟩
    · have hkU : (k : ℤ) = (span PU'.cells : ℤ) := by rw [hBk, hUspan]
      have hpT : q + (k : ℤ) = T := by omega
      rw [hkU, Xw_span hsp1, Yw_span hsp1, ← hkU, hpT]
      constructor
      · exact (hXR T (by omega) hTlt).mpr ⟨φ, rfl⟩
      · rcases Yw_bit hR (show 0 ≤ T by omega) hTlt.le with h | h
        · exact h
        · exact absurd (((hYR T (by omega) hTlt).mp h).choose_spec) (hcolNeT _)
    · have hx1' : (k : ℤ) < (span PU'.cells : ℤ) := by omega
      have hqk : 0 < q + (k : ℤ) := by omega
      have hqk' : q + (k : ℤ) < (span R.diagram : ℤ) := by omega
      have hXU := (profile_cells_flag_words PU' hx0 hx1').1
      have hYU := (profile_cells_flag_words PU' hx0 hx1').2
      have hX := (hXR _ hqk hqk')
      have hY := (hYR _ hqk hqk')
      have hrc := hrowsC k hx0 hx1
      have hcc := hcolsC k hx0 hx1
      have bR1 := Xw_bit hR (show 0 ≤ q + (k : ℤ) by omega) hqk'.le
      have bR2 := Yw_bit hR (show 0 ≤ q + (k : ℤ) by omega) hqk'.le
      have bU1 := Xw_bit hUc (show 0 ≤ (k : ℤ) by omega) hx1'.le
      have bU2 := Yw_bit hUc (show 0 ≤ (k : ℤ) by omega) hx1'.le
      have hXiff : Xw R.diagram (q + (k : ℤ)) = 1 ↔ Xw PU'.cells (k : ℤ) = 1 :=
        hX.trans (hrc.trans hXU)
      have hYiff : Yw R.diagram (q + (k : ℤ)) = 1 ↔ Yw PU'.cells (k : ℤ) = 1 :=
        hY.trans (hcc.trans hYU)
      exact ⟨by omega, by omega⟩

/-- **A selected block is a placed copy of the selected prime.** -/
theorem selected_start_placed {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)) :
    ∃ i j : Fin (N + 1), (i.val : ℤ) = a ∧ 0 < i.val ∧
      OrdinaryPlacedPrivatePrime R i j (CornerGluing.cellSchur D hD.1) := by
  obtain ⟨i, j, h1, h2, -, h3⟩ := selected_start_placed_window R hR ha
  exact ⟨i, j, h1, h2, h3⟩

end SkewRestorationBash
