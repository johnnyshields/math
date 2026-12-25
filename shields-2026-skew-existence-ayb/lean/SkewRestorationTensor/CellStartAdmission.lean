/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellStartAdmission.lean (cited tensor)
-- (cell flag transport)
import SkewRestorationClock.Cell.AdmCellMain
import SkewRestorationClock.Cell.CellBlocksPaper
import SkewRestorationClock.Cell.FreeFirstAll
import SkewRestorationClock.Cell.OneStartHopp
import SkewRestorationClock.Cell.PropAdmissionOfFinal
import SkewRestorationTensor.CellAdmissionExit
import SkewRestorationTensor.HeadAdmission
import SkewRestorationTensor.NonribbonChainStep
import SkewRestorationTensor.PairedProper

/-!
# The cell admission tests at the first head

In `lem:cell`, a start has the initial positive rows. With one start, the free member
inherits those rows by paired subtraction. With two starts, the projected edge variation
is tested on the low-field radical, and polarization extends the test to the full radical.
-/

namespace SkewRestorationTensor.CellAdmission

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Cell
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Domino SkewRestorationClock.Compensation
  Matrix PowerSeries

private theorem inKe_iff_positive_zero {K : Type*} [Field K] {w : ℕ} (v : Fin (w + 1) → K) :
    InKe w v ↔ ∀ i, i ≠ 0 → v i = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ i hi
    simp [e0, hi]
  · intro hv
    refine ⟨v 0, ?_⟩
    ext i
    by_cases hi : i = 0
    · subst i; simp [e0]
    · simp [e0, hi, hv i hi]

/-- In the free read the initial positive rows follow by paired subtraction; free-first
then identifies them on `R₀` with the terminal positive rows. The paired end identity gives
admission in the starting read as well. -/
theorem projected_one_first_start {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}
    (E : EndHeads K w W) (B : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (σ : ℤˣ)
    (start : ∀ i j, i ≠ 0 → B σ i j = E.A σ i j)
    (pairedRows : ∀ i j, i ≠ 0 → (B 1 - E.A 1) i j + (B (-1) - E.A (-1)) i j = 0)
    (free : ∀ x, rhoRow w W ⬝ᵥ x = 0 → B (-σ) *ᵥ x = E.T (-σ) *ᵥ x) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) := by
  intro x hx
  have freeRows : ∀ i j, i ≠ 0 → B (-σ) i j = E.A (-σ) i j := by
    intro i j hi
    have hz := sub_eq_zero.mpr (start i j hi)
    have h := pairedRows i j hi
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [Matrix.sub_apply, hz, zero_add] at h
      exact sub_eq_zero.mp h
    · simp only [Matrix.sub_apply, hz, add_zero] at h
      simpa only [neg_neg] using sub_eq_zero.mp h
  have freeΔ : InKe w (E.Δ (-σ) *ᵥ x) := by
    apply (inKe_iff_positive_zero _).mpr
    intro i hi
    have he : (E.A (-σ) *ᵥ x) i = (B (-σ) *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by rw [freeRows i j hi]
    rw [EndHeads.Δ, Matrix.sub_mulVec, Pi.sub_apply, he, free x hx, sub_self]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have hsum := E.paired x hx
    change InKe w ((E.Δ 1 + E.Δ (-1)) *ᵥ x) at hsum
    rw [Matrix.add_mulVec] at hsum
    simpa only [add_neg_cancel_right] using hsum.add freeΔ.neg
  · simpa only [neg_neg] using freeΔ

private theorem mate_weight_eq {n : ℕ} (P : Profile n) :
    jtSeries * uSer jtSeries (Prof.properPaddedInverse P) *
      uSer jtSeries (antiT (Prof.properPaddedInverse P)) =
    boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries := by
  rw [boardW, wOf, mul_assoc, uSer_eq_unitU, uSer_eq_unitU]

private theorem admit_cell_projection {k p w : ℕ} (K : Profile k)
    (hp : 0 < p) (hK : Prof.span K = p + w)
    (c0 : IsCut (Prof.properPaddedInverse K) (w + 1)) (cp : IsCut (Prof.properPaddedInverse K) p)
    {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    (hA : E.A 1 = headA (p + w) w (castBoard K hK) jtSeries)
    (hT : E.T 1 = headT (p + w) w p (castBoard K hK) jtSeries)
    (hρ : rhoRow w W = rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
    (h : ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x)) :
    TerminalInInitial p w K.cells := by
  apply terminalInInitial_of_operator K hp hK c0 cp
  intro x hx
  have hv := h x (by rwa [hρ])
  rwa [EndHeads.Δ, hA, hT, headA_castBoard, headT_castBoard] at hv

/-- The literal cell has terminal support contained in the initial support when exactly one
first head starts a cell. The free head is measured by the compensated border comparison:
shorter source end borders are excluded as matches, not compared beyond their range. -/
theorem terminal_in_initial_one_first_start {r k p w : ℕ} {P H : Profile (r + 1)}
    (K : Profile k) {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hP : χ.IsChartOf P.cells)
    (hw : χ.ω.width = w) (hS : P.schur = H.schur) (hK : Prof.span K = p + w)
    (c0 : IsCut (Prof.properPaddedInverse K) (w + 1)) (cp : IsCut (Prof.properPaddedInverse K) p)
    (win : WindowsAgree p K.cells H.cells)
    (cells : ∀ a b, IsPosComp (profRows H, profCols H) a b → p ≤ b - a → b = a + (p + w))
    (flags : ∀ g, IsPosComp (profRows H, profCols H) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols H ↔ x ∈ profCols K)) ∧
      (∀ x, x < p + w → (g + x ∈ profRows H ↔ x ∈ profRows K)))
    (one : ((∃ l, LargeComp H p w 1 l) ∧
          ¬ ∃ a l, LargeComp H p w a l ∧ a + l = span χ.D - 1) ∨
        ((¬ ∃ l, LargeComp H p w 1 l) ∧
          ∃ a l, LargeComp H p w a l ∧ a + l = span χ.D - 1)) :
    TerminalInInitial p w K.cells := by
  have hm := operator_span_eq_of_schur_eq P H hS
  obtain ⟨hspanP, -, hM, hp, hwp⟩ := hχ.span_data hP
  rw [hw] at hspanP hwp
  have hs : Prof.span H = span χ.D * p + w := hm.symm.trans (Prof.span_cells.symm.trans hspanP)
  have hs₂ : 2 * p + w ≤ Prof.span H := by
    have := Nat.mul_le_mul_right p hM
    omega
  obtain ⟨hini, hterm⟩ := words_of_WA H K hwp hK (by omega) win
  have hL := Prof.isPaddedInverse_properPaddedInverse H
  have h0 := Prof.properPadded_zero_notMem H
  have hl := Prof.properPadded_last_notMem H
  have hmχ := chi_eq_of_schur_eq P H hm rfl hS (by omega)
  obtain ⟨⟨cw, cw'⟩, -⟩ := chart_source_cuts_wp hχ hP P 0 SkewGluing.translate_zero.symm
  rw [hw] at cw cw'
  obtain ⟨_, _, hLP, h0P, hlP⟩ := isPaddedInverse_cast P (Prof.span H) hm
  obtain ⟨cm, cm'⟩ := Ribbon.isCut_transfer hLP hL h0P h0 hlP hl hmχ
    (n17_cast_cut P hm cw) (n17_cast_cutT P hm cw')
  have hb : Prof.span H - w + w = Prof.span H := by omega
  obtain ⟨fC, fI, fCt, fIt⟩ := selections_of_words H H K rfl (b := Prof.span H - w)
    hwp (by omega) hb hK.symm hL hl
    (fun j hj => hini j (by omega)) (fun j hj => by
      have ht := hterm (w - j) (by omega)
      rwa [show Prof.span H - (w - j) = Prof.span H - w + j by omega,
        show p + w - (w - j) = p + j by omega] at ht)
  obtain ⟨hAp, hW, hTp, hAm, hTm⟩ := mateHeads_of_sel hK.symm hb (by omega)
    hL h0 hl (Prof.isPaddedInverse_properPaddedInverse K) (Prof.properPadded_zero_notMem K)
    (Prof.properPadded_last_notMem K) c0 cp cm cm' fC fI fCt fIt
  have go (g : ℕ) (hg : g + (p + w) ≤ Prof.span H)
      (hc : IsPosComp (profRows H, profCols H) g (g + (p + w))) (σ : ℤˣ)
      (hindex : if σ = 1 then g = p else Prof.span H - (g + (p + w)) = p)
      (hfree : ∀ x, rhoRow w (boardW (Prof.span H) (Prof.properPaddedInverse H) jtSeries) ⬝ᵥ x = 0 →
        let L := if -σ = 1 then Prof.properPaddedInverse H else antiT (Prof.properPaddedInverse H)
        headT (Prof.span H) w p L jtSeries *ᵥ x =
          headT (Prof.span H) w (Prof.span H - w) L jtSeries *ᵥ x) :
      TerminalInInitial p w K.cells := by
    obtain ⟨E, hA, hT, _, _, B, C, hblock, hBp, hBm, _, _⟩ :=
      cell_blocks_paper hχ hP hw P H K 0 SkewGluing.translate_zero.symm hS hm hK c0 cp hini hterm
        g hg hc (flags g hc).1 (flags g hc).2
    let J : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun τ =>
      headT (Prof.span H) w p
        (if τ = 1 then Prof.properPaddedInverse H else antiT (Prof.properPaddedInverse H)) jtSeries
    have hρm := rhoRow_congr (w := w) (fun i hi => (hW i hi).symm)
    have hρ : rhoRow w (jtSeries * uSer jtSeries (Prof.properPaddedInverse H) *
        uSer jtSeries (antiT (Prof.properPaddedInverse H))) =
        rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) := by
      rw [mate_weight_eq, hρm]
    have hGW := (congrArg (Operators.gram w) (mate_weight_eq H)).trans
      (Operators.gram_congr fun i hi => (hW i hi).symm)
    have hTurn := E.turn 1
    rw [hGW, hT, headT_castBoard] at hTurn
    have hW0 := constantCoeff_boardW_ne_zero (Prof.isPaddedInverse_properPaddedInverse K)
      (Prof.properPadded_zero_notMem K) (Prof.properPadded_last_notMem K)
    have hAm' : E.A (-1) = headA (Prof.span H) w (antiT (Prof.properPaddedInverse H)) jtSeries := by
      change headA (Prof.span H) w (antiT (Prof.properPaddedInverse H)) jtSeries =
        adj (Operators.gram _ _)
          (headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) at hAm
      rw [hAm, hTurn, adj_adj (isUnit_det_gram hW0) (gram_symm _)]
    have hTminus : E.T (-1) = headT (Prof.span H) w (Prof.span H - w)
        (antiT (Prof.properPaddedInverse H)) jtSeries := by
      rw [E.turn (-1), neg_neg, hGW, hA, headA_castBoard]
      exact hTm.symm
    have hTplus : E.T 1 = headT (Prof.span H) w (Prof.span H - w)
        (Prof.properPaddedInverse H) jtSeries := by
      rw [hT, headT_castBoard]
      exact hTp.symm
    have hOpp := hopp_chart_source hχ hP P 0 SkewGluing.translate_zero.symm hw hm E hL h0 hl hmχ
      (by rw [hA, headA_castBoard]; exact hAp.symm) hAm' (by omega)
    have hJ : B σ = J σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simp only [ite_true] at hindex
        simp [J, hBp, hindex, headT]
      · have hn : (-1 : ℤˣ) ≠ 1 := by decide
        simp only [hn, ite_false] at hindex
        simp [J, hBm, hindex, headT, hn]
    refine admit_cell_projection K (by omega) hK c0 cp E hA hT hρ
      (projected_one_first_start E J σ
        (by rw [← hJ]; exact fun _ j hi => hblock.first_rows σ hi j) ?_ ?_)
    · intro i j hi
      simpa [J, headT, cblk_eq_blk, bigP_eq_projOp, show (-1 : ℤˣ) ≠ 1 by decide] using hOpp i hi j
    · intro x hx
      rw [mate_weight_eq] at hx
      have he := hfree x hx
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa [J, hTminus, show (-1 : ℤˣ) ≠ 1 by decide] using he
      · simpa [J, hTplus] using he
  obtain ⟨M, hM'⟩ : ∃ M, span χ.D = M + 1 := ⟨span χ.D - 1, by omega⟩
  rw [hM'] at one
  rcases one with hLeft | hRight
  · obtain ⟨l, hl⟩ := hLeft.1
    obtain ⟨-, hlc⟩ := largeComp_cell (by omega : 0 < p) cells hl
    rw [one_mul] at hlc
    apply go p (by omega) hlc 1 (by simp)
    exact hFreeT_of_border_data_all K hS hχ.1 hP hχ.2 hw hM' hK hini hterm cells flags hLeft
  · obtain ⟨a, l, hl, hal⟩ := hRight.2
    obtain ⟨hl₁, hlc⟩ := largeComp_cell (by omega : 0 < p) cells hl
    have hg : a * p + (p + w) + p = Prof.span H := by
      rw [hs, hM']
      have ha : a + 2 = M + 1 := by omega
      rw [← ha, Nat.add_mul, two_mul]; omega
    have he : Prof.span H - (a * p + (p + w)) = p := by omega
    apply go (a * p) (by omega) hlc (-1) (by simpa using he)
    exact hFreeP_of_border_data_all K hS hχ.1 hP hχ.2 hw hM' hK hini hterm cells flags hRight

/-- The second-derivative observation is needed only for low drivers. Polarize on their
radical using the native admission test, then extend the positive rows to the full field
using the low basis of `R₀`. -/
theorem projected_of_two_start_variations {w : ℕ} {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField w W) (F : Subfield LambdaField) (hW : constantCoeff W ≠ 0)
    (hρ : ∀ j, rhoRow w W j ∈ F) (hG : ∀ i j, Operators.gram w W i j ∈ F)
    (hΔ : ∀ i j, E.Δ 1 i j ∈ F)
    (variation : ∀ u, LowVec F u → rhoRow w W ⬝ᵥ u = 0 → Nonempty (StartVariation E u)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) := by
  let U : Submodule F (Fin (w + 1) → LambdaField) :=
    { carrier := {x | LowVec F x ∧ rhoRow w W ⬝ᵥ x = 0}
      zero_mem' := ⟨fun _ => F.zero_mem, dotProduct_zero _⟩
      add_mem' := fun hx hy =>
        ⟨fun j => F.add_mem (hx.1 j) (hy.1 j), by rw [dotProduct_add, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun a x hx =>
        ⟨fun j => F.mul_mem a.property (hx.1 j), by
          change rhoRow w W ⬝ᵥ ((a : LambdaField) • x) = 0
          rw [dotProduct_smul, hx.2, smul_zero]⟩ }
  let L : U →ₗ[F] (Fin w → LambdaField) :=
    { toFun := fun u j => (E.Δ 1 *ᵥ u.val) j.succ
      map_add' := by
        intro u v
        ext j
        change (E.Δ 1 *ᵥ (u.val + v.val)) j.succ =
          (E.Δ 1 *ᵥ u.val) j.succ + (E.Δ 1 *ᵥ v.val) j.succ
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := by
        intro a u
        ext j
        change (E.Δ 1 *ᵥ ((a : LambdaField) • u.val)) j.succ =
          (a : LambdaField) * (E.Δ 1 *ᵥ u.val) j.succ
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  have mulVec_low (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
      (hQ : ∀ i j, Q i j ∈ F) (x : Fin (w + 1) → LambdaField) (hx : LowVec F x) :
      LowVec F (Q *ᵥ x) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact F.sum_mem fun j _ => F.mul_mem (hQ i j) (hx j)
  have bil_low (u v : U) : bilG W v.val (E.Δ 1 *ᵥ u.val) ∈ F := by
    change (∑ j, v.val j * (Operators.gram w W *ᵥ (E.Δ 1 *ᵥ u.val)) j) ∈ F
    exact F.sum_mem fun j _ => F.mul_mem (v.property.1 j)
      (mulVec_low _ hG _ (mulVec_low _ hΔ _ u.property.1) j)
  let B : U →ₗ[F] U →ₗ[F] F :=
    { toFun := fun u =>
        { toFun := fun v => ⟨bilG W v.val (E.Δ 1 *ᵥ u.val), bil_low u v⟩
          map_add' := by
            intro a b
            apply Subtype.ext
            exact Cell.bilG_add_left W a.val b.val (E.Δ 1 *ᵥ u.val)
          map_smul' := by
            intro a v
            apply Subtype.ext
            change bilG W ((a : LambdaField) • v.val) (E.Δ 1 *ᵥ u.val) =
              (a : LambdaField) * bilG W v.val (E.Δ 1 *ᵥ u.val)
            rw [bilG, smul_dotProduct, smul_eq_mul]; rfl }
      map_add' := by
        intro a b
        ext v
        change bilG W v.val (E.Δ 1 *ᵥ (a.val + b.val)) =
          bilG W v.val (E.Δ 1 *ᵥ a.val) + bilG W v.val (E.Δ 1 *ᵥ b.val)
        rw [Matrix.mulVec_add, Cell.bilG_add_right]
      map_smul' := by
        intro a u
        ext v
        change bilG W v.val (E.Δ 1 *ᵥ ((a : LambdaField) • u.val)) =
          (a : LambdaField) * bilG W v.val (E.Δ 1 *ᵥ u.val)
        rw [Matrix.mulVec_smul, Cell.bilG_smul_right] }
  have lzero (u : U) (hu : InKe w (E.Δ 1 *ᵥ u.val)) : L u = 0 :=
    funext fun j => (inKe_iff_positive_zero _).mp hu j.succ j.succ_ne_zero
  have hL : L = 0 := projected_eq_zero_of_symmetric_quadratic L B (fun u v => by
    apply Subtype.ext
    exact symm_of_paired hW (E.Δ 1) (E.Δ (-1)) (E.adj_Δ hW) E.paired v.property.2 u.property.2)
    (fun u hu => by
      apply lzero u
      apply eq_smul_e0_of_orth hW
      intro x hx
      rw [bilG, dotProduct_comm]
      exact span_low F hW hρ _ (fun v hv hvrho => by
        have h := congrArg Subtype.val (hu ⟨v, hv, hvrho⟩)
        simpa only [B, LinearMap.coe_mk, AddHom.coe_mk, bilG, dotProduct_comm, Subfield.coe_zero]
          using h) hx)
    (fun u => by
      by_cases hzero : B u u = 0
      · rw [hzero, zero_smul]
      · obtain ⟨V⟩ := variation u.val u.property.1 u.property.2
        have hq : bilG W u.val (E.Δ 1 *ᵥ u.val) ≠ 0 := fun h => hzero (Subtype.ext h)
        have hv := two_starts_jet hW E V.D V.χ_ne V.fix_χ V.b u.property.2 V.fix_u V.fix_A V.fix_T
          V.fix_ρ V.fix_G V.dot_b V.sum_AQ V.const hq
        rw [lzero u hv, smul_zero])
  intro x hx
  apply (inKe_iff_positive_zero _).mpr
  intro i hi
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
  change E.Δ 1 j.succ ⬝ᵥ x = 0
  refine span_low F hW hρ _ (fun u hu hy => ?_) hx
  exact congrFun (LinearMap.congr_fun hL ⟨u, hu, hy⟩) j

/-- Both first heads start actual components of the mate cut out by the flags of `K`.
The two exterior cuts and the source's initial positive rows give the full bordered edge
variation, which is polarized on `R₀` before applying the terminal seat test. -/
theorem terminal_in_initial_two_first_starts {r k p w g : ℕ} {P H : Profile (r + 1)}
    (K : Profile k) {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hP : χ.IsChartOf P.cells)
    (hw : χ.ω.width = w) (hS : P.schur = H.schur) (hK : Prof.span K = p + w)
    (c0 : IsCut (Prof.properPaddedInverse K) (w + 1)) (cp : IsCut (Prof.properPaddedInverse K) p)
    (win : WindowsAgree p K.cells H.cells)
    (first : IsPosComp (profRows H, profCols H) p (p + (p + w)))
    (last : IsPosComp (profRows H, profCols H) g (g + (p + w)))
    (hg : g + (p + w) + p = Prof.span H)
    (flags : ∀ a, a = p ∨ a = g →
      (∀ x, 1 ≤ x → x ≤ p + w → (a + x ∈ profCols H ↔ x ∈ profCols K)) ∧
      (∀ x, x < p + w → (a + x ∈ profRows H ↔ x ∈ profRows K))) :
    TerminalInInitial p w K.cells := by
  have hm := operator_span_eq_of_schur_eq P H hS
  obtain ⟨hspan, -, hM, hp, hwp⟩ := hχ.span_data hP
  rw [hw] at hspan hwp
  have hs : Prof.span H = span χ.D * p + w := hm.symm.trans (Prof.span_cells.symm.trans hspan)
  have hlast : p + (p + w) < Prof.span H := rows_lt_span H (posComp_b first).1
  have hM3 : 2 < span χ.D := by
    by_contra! hn
    have := Nat.mul_le_mul_right p hn
    omega
  obtain ⟨hini, hterm⟩ := words_of_WA H K hwp hK (by omega) win
  obtain ⟨E, hA, hT, hAm, hTm, -⟩ := cell_blocks_paper hχ hP hw P H K 0
    SkewGluing.translate_zero.symm hS hm hK c0 cp hini hterm p hlast.le first
    (flags p (Or.inl rfl)).1 (flags p (Or.inl rfl)).2
  let L := Prof.properPaddedInverse H
  let Y := castBoard K hK
  let C := Finset.univ.image (Prof.properCol H)
  let I := Finset.univ.image (Prof.properRow H)
  have hL := Prof.isPaddedInverse_properPaddedInverse H
  have h0 := Prof.properPadded_zero_notMem H
  have hl := Prof.properPadded_last_notMem H
  have hχv := chi_eq_of_schur_eq P H hm rfl hS (by omega)
  obtain ⟨⟨sw, sw'⟩, ⟨sp, sp'⟩⟩ := chart_source_cuts_wp hχ hP P 0 SkewGluing.translate_zero.symm
  rw [hw] at sw sw'
  obtain ⟨CF, IF, hF, h0F, hlF⟩ := isPaddedInverse_cast P (Prof.span H) hm
  have transfer (d : ℕ) (a : IsCut (Prof.properPaddedInverse P) d)
      (b : IsCut (antiT (Prof.properPaddedInverse P)) d) : IsCut L d ∧ IsCut (antiT L) d :=
    Ribbon.isCut_transfer hF hL h0F h0 hlF hl hχv (n17_cast_cut P hm a) (n17_cast_cutT P hm b)
  obtain ⟨hw1, hw1t⟩ := transfer _ sw sw'
  obtain ⟨hp1, hp1t⟩ := transfer _ sp sp'
  obtain ⟨winC, winI, winCt, winIt⟩ := window_flags_of_words H K hK (by omega) hini hterm
  have rel (a : ℕ) (ha : a = p ∨ a = g) :=
    comp_window_flags H K winC winI winCt winIt hwp (flags a ha).1 (flags a ha).2
  obtain ⟨c₁, i₁, ct₁, it₁⟩ := rel p (Or.inl rfl)
  obtain ⟨c₂, i₂, ct₂, it₂⟩ := rel g (Or.inr rfl)
  let R := cellRead_of_posComp H (by omega) hlast.le first rfl hwp hp1 hp1t c₁ i₁ ct₁ it₁
  let S := cellRead_of_posComp H (by omega) (by omega) last rfl hwp hp1 hp1t c₂ i₂ ct₂ it₂
  have hrev : ((⟨g + (p + w), by omega⟩ : Fin (Prof.span H + 1)).rev : ℕ) = p := by
    simp only [Fin.val_rev]
    omega
  have cpos₁ (x : ℕ) (hx₀ : 1 ≤ x) (hx : x < p) :
      x ∈ posSet C ↔ p + x ∈ posSet C :=
    (Cell.mem_posSet_properCol H (by omega)).trans ((c₁ x hx₀ hx).trans
      (Cell.mem_posSet_properCol H (by omega)).symm)
  have ipos₁ (x : ℕ) (hx : x < p) : x ∈ posSet I ↔ p + x ∈ posSet I :=
    (Cell.mem_posSet_properRow H (by omega)).trans ((i₁ x hx).trans
      (Cell.mem_posSet_properRow H (by omega)).symm)
  have cpos₂ (x : ℕ) (hx₀ : 1 ≤ x) (hx : x < p) :
      x ∈ posSet (I.map Fin.revPerm.toEmbedding) ↔
        p + x ∈ posSet (I.map Fin.revPerm.toEmbedding) := by
    rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span H - (p + x) = g + (p + w) - x by omega]
    exact (Cell.mem_posSet_properRow H (by omega)).trans ((ct₂ x hx₀ hx).trans
      (Cell.mem_posSet_properRow H (by omega)).symm)
  have ipos₂ (x : ℕ) (hx : x < p) :
      x ∈ posSet (C.map Fin.revPerm.toEmbedding) ↔
        p + x ∈ posSet (C.map Fin.revPerm.toEmbedding) := by
    rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span H - (p + x) = g + (p + w) - x by omega]
    exact (Cell.mem_posSet_properCol H (by omega)).trans ((it₂ x hx).trans
      (Cell.mem_posSet_properCol H (by omega)).symm)
  have hC (j : Fin (Prof.span H + 1)) : j ∈ C ↔ (j : ℕ) ∈ profCols H := mem_imageCol_iff H j
  have hI (j : Fin (Prof.span H + 1)) : j ∈ I ↔ (j : ℕ) ∈ profRows H := mem_imageRow_iff H j
  have noCol : 0 ∉ profCols K := fun ha =>
    Prof.properPadded_zero_notMem K ((mem_imageCol_iff K 0).2 ha)
  have noRow : p + w ∉ profRows K := fun ha => Prof.properPadded_last_notMem K
    ((mem_imageRow_iff K (Fin.last _)).2 (by rwa [Fin.val_last, hK]))
  have winCol (a : ℕ) (ha : a = p ∨ a = g) (hb : a + (p + w) ≤ Prof.span H) :=
    fin_flag_left hC (g := ⟨a, by omega⟩) (y := ⟨a + (p + w), by omega⟩)
      (s := p + w) rfl noCol (flags a ha).1
  have winRow (a : ℕ) (ha : a = p ∨ a = g) (hb : a + (p + w) ≤ Prof.span H) :=
    fin_flag_right hI (g := ⟨a, by omega⟩) (y := ⟨a + (p + w), by omega⟩)
      (s := p + w) rfl noRow (flags a ha).2
  have cr := winCol p (Or.inl rfl) hlast.le
  have ir := winRow p (Or.inl rfl) hlast.le
  have cs := winCol g (Or.inr rfl) (by omega)
  have is := winRow g (Or.inr rfl) (by omega)
  have hY := castBoard_padded K hK
  have boardR : Operators.blk (compInv L (⟨p, by omega⟩ : Fin (Prof.span H + 1))
      (⟨p + (p + w), by omega⟩ : Fin (Prof.span H + 1))) p p (p + w + 1) = Y :=
    child_eq_board R hY cr ir
  have boardS := child_eq_board S hY cs is
  have boardSt : Operators.blk (compInv (antiT L)
      (⟨g + (p + w), by omega⟩ : Fin (Prof.span H + 1)).rev
      (⟨g, by omega⟩ : Fin (Prof.span H + 1)).rev)
      ((⟨g + (p + w), by omega⟩ : Fin (Prof.span H + 1)).rev : ℕ)
      ((⟨g + (p + w), by omega⟩ : Fin (Prof.span H + 1)).rev : ℕ) (p + w + 1) = antiT Y := by
    rw [compInv_antiT_eq, blk_antiT_window _ (g := ⟨g, by omega⟩) (s := p + w) rfl, boardS]
  obtain ⟨cAr, cTr⟩ := compInv_cuts_of_board R.comp R.hy hwp h0 hw1 hp1 cpos₁ ipos₁
  obtain ⟨cAs, cTs⟩ := compInv_cuts_of_board S.turn.comp S.turn.hy hwp S.turn.zero_not_col hw1t hp1t
    (by rw [hrev]; exact cpos₂) (by rw [hrev]; exact ipos₂)
  have b1 : p + w < Prof.span H + 1 := by omega
  have b2 : p + p + w < Prof.span H + 1 := by omega
  have b1t : ((⟨g + (p + w), by omega⟩ : Fin (Prof.span H + 1)).rev : ℕ) + w <
      Prof.span H + 1 := by rw [hrev]; exact b1
  have b2t : ((⟨g + (p + w), by omega⟩ : Fin (Prof.span H + 1)).rev : ℕ) + p + w <
      Prof.span H + 1 := by rw [hrev]; exact b2
  have ha₁ := (blk_properP_first R cAr b1).trans
    (congrArg (fun B => headA (p + w) w B jtSeries) boardR)
  have ht₁ := (blk_properP_last R cTr b2).trans
    (congrArg (fun B => headT (p + w) w p B jtSeries) boardR)
  have ha₂ := (blk_properP_first S.turn cAs b1t).trans
    (congrArg (fun B => headA (p + w) w B jtSeries) boardSt)
  have ht₂ := (blk_properP_last S.turn cTs b2t).trans
    (congrArg (fun B => headT (p + w) w p B jtSeries) boardSt)
  have hA₀ := (hA.trans ha₁.symm).trans (cell_first_head_eq_window R cAr hw1 cpos₁ ipos₁ b1)
  have hA₀t := (hAm.trans ha₂.symm).trans
    (cell_first_head_eq_window S.turn cAs hw1t (by rw [hrev]; exact cpos₂)
      (by rw [hrev]; exact ipos₂) b1t)
  obtain ⟨hr₁, hr₁t⟩ := chart_source_rows_initial hχ hP P 0 SkewGluing.translate_zero.symm
    (j := 1) le_rfl (by omega)
  obtain ⟨hr₂, hr₂t⟩ := chart_source_rows_initial hχ hP P 0 SkewGluing.translate_zero.symm
    (j := 2) (by omega) hM3
  rw [one_mul, hw] at hr₁ hr₁t
  rw [two_mul, hw] at hr₂ hr₂t
  have hcoeff (i : ℕ) (hi : i ≤ w) :
      coeff i (jtSeries * uSer jtSeries L * uSer jtSeries (antiT L)) =
        coeff i (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) := by
    have h := coeffBlock_eq R i hi
    rwa [boardR, boardW_castBoard_span, eq_comm] at h
  have hρ := rhoRow_congr (w := w) hcoeff
  have hG := Operators.gram_congr (w := w) hcoeff
  have hW0 := constantCoeff_boardW_ne_zero (Prof.isPaddedInverse_properPaddedInverse K)
    (Prof.properPadded_zero_notMem K) (Prof.properPadded_last_notMem K)
  have hW : constantCoeff (jtSeries * uSer jtSeries L * uSer jtSeries (antiT L)) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeff 0 (Nat.zero_le _),
      coeff_zero_eq_constantCoeff_apply]
    exact hW0
  obtain ⟨lowA, lowT, lowρ, lowG⟩ := lowFree_heads_board (Prof.span H) hK (by omega) hwp
    (Prof.isPaddedInverse_properPaddedInverse K) (Prof.properPadded_zero_notMem K)
    (Prof.properPadded_last_notMem K) c0 cp
  apply admit_cell_projection K (by omega) hK c0 cp E hA hT hρ
  refine projected_of_two_start_variations E (lowFree p (Prof.span H)) hW
    (by rw [hρ]; exact lowρ) (by rw [hG]; exact lowG) (fun i j => ?_) fun u hu hru => ?_
  · rw [EndHeads.Δ, hA, hT, headA_castBoard, headT_castBoard, Matrix.sub_apply]
    exact Subfield.sub_mem _ (lowA i j) (lowT i j)
  · refine startVariation_of_cells_source R S E b1 b2 b1t b2t
      (hA.trans ha₁.symm) (hT.trans ht₁.symm) (hAm.trans ha₂.symm) (hTm.trans ht₂.symm)
      (fun x => (cr x).trans (cs x).symm) (fun x => (ir x).trans (is x).symm)
      (fun x => by
        let j : Fin (p + w + 1) := ⟨p + w - x, by omega⟩
        exact (turn_flag_iff_right rfl x).trans
          (((ir j).trans (is j).symm).trans (turn_flag_iff_right rfl x).symm))
      (fun x => by
        let j : Fin (p + w + 1) := ⟨p + w - x, by omega⟩
        exact (turn_flag_iff_left rfl x).trans
          (((cr j).trans (cs j).symm).trans (turn_flag_iff_left rfl x).symm))
      rfl hrev cAr cTr cAs cTs hA₀ hA₀t hF h0F hlF hχv
      (n17_cast_cut P hm sw) (n17_cast_cutT P hm sw') ?_ ?_ ?_ ?_ hu hru
    · simpa only [Strip.blk_projOp_cast] using hr₁
    · simpa only [Strip.antiT_cast, Strip.blk_projOp_cast] using hr₁t
    · simpa only [Strip.blk_projOp_cast] using hr₂
    · simpa only [Strip.antiT_cast, Strip.blk_projOp_cast] using hr₂t

/-- **`lem:cell`, at least one first start.** The common windows identify the flags and the
private singleton cuts of the literal cell. After the one- or two-start comparison, the
two-slot construction is transported onto the specified inner `K`. -/
theorem legal_mark_on_of_first_start {r₁ r₂ p : ℕ} {P : Profile (r₁ + 1)} {H : Profile (r₂ + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hP : χ.IsChartOf P.cells)
    (hS : P.schur = H.schur) (cells : AllLargeAreCells H p χ.ω.width) (K : Diagram)
    (common : CommonCells P H p χ.ω.width K)
    (starts : (∃ l, LargeComp H p χ.ω.width 1 l) ∨
      ∃ a l, LargeComp H p χ.ω.width a l ∧ a + l = span χ.D - 1) :
    LegalMarkOn p χ.ω.width K := by
  classical
  obtain rfl : r₁ = r₂ := by have := Probes.profile_index_eq P H hS; omega
  let w := χ.ω.width
  change AllLargeAreCells H p w at cells
  have cellEnd (a b : ℕ) (h : IsPosComp (profRows H, profCols H) a b) (hl : p ≤ b - a) :
      b = a + (p + w) := by
    have := cells a b h hl
    have := h.1
    omega
  obtain ⟨hN, -, hM, hp, hwp⟩ := hχ.span_data hP
  have hs : Prof.span H = span χ.D * p + w :=
    (operator_span_eq_of_schur_eq P H hS).symm.trans (Prof.span_cells.symm.trans hN)
  have hpM : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  obtain ⟨a, l, hlarge⟩ : ∃ a l, LargeComp H p w a l := by
    rcases starts with ⟨l, hl⟩ | ⟨a, l, hl, -⟩
    · exact ⟨1, l, hl⟩
    · exact ⟨a, l, hl⟩
  obtain ⟨-, hcomp⟩ := largeComp_cell (by omega : 0 < p) cellEnd hlarge
  obtain ⟨S, htranslate⟩ := common _ _ hcomp (by omega)
  have hR := S.O₂.r_pos
  let hQ := S.O₂.flags.comp 0 hR
  let Q := compProfile hQ
  have hlen : S.O₂.e 0 = S.O₂.a 1 + (p + w) := by
    have h := S.O₂.e_eq 0 hR
    simpa only [Nat.add_sub_cancel_left] using h
  have hQspan : Prof.span Q = p + w := by
    rw [span_compProfile hQ]
    change S.O₂.e 0 - S.O₂.a 1 = p + w
    omega
  have win : WindowsAgree p Q.cells H.cells :=
    compWindows_of_chart hS hχ.1 hP hχ.2 rfl hM hp hwp rfl hN hQ
      (by change p ≤ S.O₂.e 0 - S.O₂.a 1; omega)
      (by change S.O₂.e 0 - S.O₂.a 1 = p + w; omega)
  have flags := kwin_of_windows H Q hwp hQspan win (fun g h =>
    compWindows_of_chart hS hχ.1 hP hχ.2 rfl hM hp hwp rfl hN h (by omega) (by omega))
  obtain ⟨hini, -⟩ := words_of_WA H Q hwp hQspan (by omega) win
  obtain ⟨m, hM'⟩ : ∃ m, span χ.D = m + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : span P.cells = (m + 1) * p + w := by rw [← hM']; exact hN
  obtain ⟨⟨hw₀, -⟩, ⟨hp₀, -⟩, -, -⟩ :=
    chart_source_end_cuts_of_lt hS hχ.1 hP hχ.2 rfl hp (by omega) hwp hN'
  have height (j : ℕ) (hj : j < p) : heightB Q.cells j = heightB H.cells j :=
    heightB_congr_words (fun i hi => ⟨(hini i (by omega)).1.symm, (hini i (by omega)).2.symm⟩)
  have hwQ : heightB Q.cells w = 1 := by
    rw [height _ hwp]
    simpa using Domino.heightB_of_isCut H (d := w + 1) (by omega) (by omega) hw₀
  have hpQ : heightB Q.cells (p - 1) = 1 := by
    rw [height _ (by omega)]
    exact Domino.heightB_of_isCut H (by omega) (by omega) hp₀
  have cw := Strip.isCut_properPadded_generic Q (d := w + 1) (by omega) (by omega)
    (by simpa using hwQ)
  have cp := Strip.isCut_properPadded_generic Q (d := p) (by omega) (by omega) hpQ
  have incl : TerminalInInitial p w Q.cells := by
    by_cases hLeft : ∃ l, LargeComp H p w 1 l
    · by_cases hRight : ∃ a l, LargeComp H p w a l ∧ a + l = span χ.D - 1
      · obtain ⟨l, hl⟩ := hLeft
        obtain ⟨b, l', hl', he⟩ := hRight
        obtain ⟨-, hc⟩ := largeComp_cell (by omega : 0 < p) cellEnd hl
        obtain ⟨hl₁, hd⟩ := largeComp_cell (by omega : 0 < p) cellEnd hl'
        rw [one_mul] at hc
        have hg : b * p + (p + w) + p = Prof.span H := by
          rw [hs, show span χ.D = b + 2 by omega, Nat.add_mul, two_mul]
          omega
        exact terminal_in_initial_two_first_starts Q hχ hP rfl hS hQspan cw cp win hc hd hg
          (fun g h => by
            rcases h with rfl | rfl
            · exact flags _ hc
            · exact flags _ hd)
      · exact terminal_in_initial_one_first_start Q hχ hP rfl hS hQspan cw cp win cellEnd flags
          (Or.inl ⟨hLeft, hRight⟩)
    · exact terminal_in_initial_one_first_start Q hχ hP rfl hS hQspan cw cp win cellEnd flags
        (Or.inr ⟨hLeft, starts.resolve_left hLeft⟩)
  obtain ⟨u, hu⟩ := htranslate 1 le_rfl hR
  change S.cellOf (0 + 1) = translate u K at hu
  have hQeq : Q.cells = translate u K := by
    simpa only [Setting.cellOf, hR, dite_true] using hu
  exact legalMarkOn_of_admits (u := u) (by
    rw [← hQeq]
    exact admit_test Q.isConnectedSkew_cells hp hwp (Prof.span_cells.trans hQspan) hwQ hpQ incl)

end SkewRestorationTensor.CellAdmission
