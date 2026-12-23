-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosAssemble3.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosAssemble3.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosAssemble3.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosAssemble2

/-!
# The scalar formula of a positive finer with selected endpoints

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": for `s = v` (so `t = 0` and the cap is `Z = 0`) both extreme flags are coarse
ports, and the global scalar of `E = V ∘_μ J` is the port channel alone,
`𝒢_Q(E) = D² Φ_0^{2(m-1)} ∑_{i,j} ψ(a_i b_j) C_{M-i,M-j}` (`pos_scalar_formula_sel`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section posAssemble3

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV

set_option maxHeartbeats 6400000 in
-- the port and sandwich rewrites unfold large matrix expressions
theorem pos_scalar_formula_sel (hRef : μ.rotate.EquivTranslate μ) (hsv : s = μ.width) {Lv : ℕ}
    (hLv : 2 * span V + 1 ≤ Lv) {g q : ℕ → ℕ → FractionRing Lambda}
    (hrec : ChartRecurrenceP μ.period.toNat Lv t.toNat (posC0 μ t) (posB0 μ)
      (fun n => hΛK n) g q) (hq0 : q s.toNat 0 ≠ 0)
    (hLv2 : span V + 2 ≤ Lv) {τ : ℤ} (hτ : τ < μ.width) (Q : ℤ)
    (hQ : Q = (span V : ℤ) * μ.period.toNat + τ - μ.width) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
    (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
        (eCM_card hl hc hph hW V)).det ^ 2 *
      q s.toNat 0 ^ (2 * (cellProfile V).1) *
      (∑ i ∈ range (span V), ∑ j ∈ range (span V),
        psiOf (chartPhi (posPhi q s.toNat))
          (diagramAdj V ((span V : ℤ) - i) 0 * diagramAdj V (span V) j) *
          kerCP μ.period.toNat μ.width t.toNat τ (posB0 μ) (posC0 μ t) q g (span V - i)
            (span V - j)) := by
  classical
  have hRef0 := hRef
  obtain ⟨u, hu⟩ := hRef
  have hEu : μ.E = translate u (rotate μ.E) := by
    have := congrArg MarkedInner.E hu
    rw [← MarkedInner.translate_eq_translateBy, MarkedInner.translate_E,
      MarkedInner.rotate_E] at this
    exact this
  obtain ⟨hr, hsp⟩ := period_span hl
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hs1, hsv', ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hst := pos_s_add_t hl hc hph hW hEu
  have hd := ordinaryNativeData hl hc hph hW
  obtain ⟨hBf, hCf, hcard⟩ := posB0_facts hl hc hph hW
  have hsn : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hst' : s.toNat + t.toNat = μ.width := by omega
  have ht00 : t = 0 := by omega
  obtain ⟨x0, hx0⟩ := exists_port_x0 hV
  obtain ⟨y0, hy0⟩ := exists_port_y0 hV
  have hR := mem_eIM_pos hl hc hph hW V
  have hCl := mem_eCM_pos hl hc hph hW V
  have hrpos : 0 < μ.period.toNat := by omega
  have hvr : μ.width < μ.period.toNat := by have := hd.hv; omega
  -- the global scalar as the sandwich at the two port flags
  have hE := hl.isConnectedSkew_compose hV
  have ha : eRows (μ := μ) (s := s) V (Sum.inr x0) = (cellProfile (μ.compose V)).2.xi 0 := by
    have h1 := Comparison.span_eq_xi_zero hE
    have h2 := MarkedInner.span_compose hV hl
    rw [← h1, h2]
    simp only [eRows, hx0, hsv, Sum.elim_inr]
    ring
  have hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inr y0) =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _) := by
    rw [(cellProfile (μ.compose V)).2.zeta_last]
    simp [eCols, hy0, ht00]
  have hglob : algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      ∑ a, ∑ b, adjugate (fromBlocks (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V)
              (eCM μ t V) rfl (eCM_card hl hc hph hW V))
            (posQ0 μ.period.toNat t.toNat (eIM μ V) rfl (portYs V) (fun n : ℕ => hΛK (n : ℤ)))
            (posP μ.period.toNat s.toNat (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V)
              (fun n : ℕ => hΛK (n : ℤ)))
            (posHh μ.period.toNat s.toNat t.toNat (portXs V) (portYs V)
              (fun n : ℕ => hΛK (n : ℤ)))) (Sum.inr y0) a *
          posK μ.period.toNat s.toNat t.toNat (eIM μ V) (eCM μ t V) rfl
            (eCM_card hl hc hph hW V) (portXs V) (portYs V) (fun n : ℕ => hΛK (n : ℤ)) Q a b *
          adjugate (fromBlocks (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V)
              (eCM μ t V) rfl (eCM_card hl hc hph hW V))
            (posQ0 μ.period.toNat t.toNat (eIM μ V) rfl (portYs V) (fun n : ℕ => hΛK (n : ℤ)))
            (posP μ.period.toNat s.toNat (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V)
              (fun n : ℕ => hΛK (n : ℤ)))
            (posHh μ.period.toNat s.toNat t.toNat (portXs V) (portYs V)
              (fun n : ℕ => hΛK (n : ℤ)))) b (Sum.inr x0) := by
    rw [e_globalScalar_sandwich hl hc hph hW hV Q (Sum.inr x0) (Sum.inr y0) ha hb,
      pos_raised_eq hl hc hph hW Q, pos_bordered_eq hl hc hph hW (V := V)]
    exact (sum_sandwich _ _ _ _ _).symm
  have hNeq : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) =
      jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) := by
    unfold natN
    congr 1
    exact hΛ_eq_Hl
  have hdetne : (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V)).det ≠ 0 :=
    nat_det_ne (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
      (eCM_card hl hc hph hW V) (ordinary_B_ne_zero hl hc hph hW) (ordinary_C_ne_zero hl hc hph hW)
  have hN : IsUnit (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
      (eCM_card hl hc hph hW V)).det := by
    rw [← hNeq]; exact isUnit_iff_ne_zero.2 hdetne
  set r := μ.period.toNat with hrdef
  set M := span V with hMdef
  set v := μ.width with hvdef
  have hchartN : ∀ N : ℕ, N ≤ 2 * M * r + v →
      posZ r t.toNat (posC0 μ t) (fun n : ℕ => hΛK (n : ℤ)) g (r * M + v + 1 + 2 * M + 2) (N : ℤ) =
        qSz r (posB0 μ) q (N : ℤ) := by
    intro N hN
    refine posZ_eq_qSz hrpos hrec ?_ ?_
    · have h1 : r * (Lv + 1) ≥ r * (2 * M + 2) := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * (2 * M + 2) = 2 * M * r + 2 * r := by ring
      omega
    · have hlt : N < (2 * M + 1) * r := by nlinarith
      have : N / r < 2 * M + 1 := (Nat.div_lt_iff_lt_mul hrpos).2 (by nlinarith)
      omega
  have hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ posB0 μ →
      posZ r t.toNat (posC0 μ t) (fun n : ℕ => hΛK (n : ℤ)) g (r * M + v + 1) n = 0 := by
    intro n hn0 hnX hnB
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    have hNle : N ≤ r * M + v := by exact_mod_cast hnX
    rw [← posZ_indep hrpos (by omega : r * M + v + 1 ≤ r * M + v + 1 + 2 * M + 2)
      (by omega : ((N : ℕ) : ℤ) < ((r * M + v + 1 : ℕ) : ℤ)),
      hchartN N (by nlinarith), qSz_eq_zero_of_mem q hnB hrpos]
  have hReflBC := pos_hBC hl hc hph hW hEu
  have hReflCB := pos_hCB hl hc hph hW hEu
  rw [hglob, adj_sandwich_ports _ _ _ _ hN]
  have hRK : ∀ x y, restoreKernel (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
      (eCM_card hl hc hph hW V)) (posQ0 r t.toNat (eIM μ V) rfl (portYs V)
        (fun n : ℕ => hΛK (n : ℤ))) (posP r s.toNat (eCM μ t V) (eCM_card hl hc hph hW V)
        (portXs V) (fun n : ℕ => hΛK (n : ℤ)))
      (posK r s.toNat t.toNat (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
        (portYs V) (fun n : ℕ => hΛK (n : ℤ)) Q) x y =
      kerCP r v t.toNat τ (posB0 μ) (posC0 μ t) q g (portXs V x) (M - portYs V y) := fun x y =>
    pos_restore_kerCP hrpos hvr hst' hτ hCf (fun b hb => ⟨(hBf b hb).1, (hBf b hb).2⟩)
      hReflBC hReflCB hR hCl rfl (eCM_card hl hc hph hW V) (portXs V) (portYs V)
      (K := r * M + v + 1 + 2 * M + 2) (by omega) (by omega) (Ntop := 2 * M * r + v)
      (by nlinarith) (by push_cast; nlinarith [(by exact_mod_cast hτ : τ < (v : ℤ))])
      (fun N hN => hchartN N hN) hN Q hQ x y (portXs_le hV x) (portYs_le hV y)
  simp only [hRK]
  have hbord := pos_bordered_eq hl hc hph hW (V := V)
  unfold eBordered at hbord
  obtain ⟨e1, e2, e3, e4⟩ := Matrix.fromBlocks_inj.1 hbord
  have hZeq := posEZ_eq_psi hl hc hph hW hRef0 hV hLv2 hrec hq0
  rw [e1, e2, e3, e4] at hZeq
  rw [hZeq]
  set D := (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
    (eCM_card hl hc hph hW V)).det with hDdef
  set ψ := psiOf (chartPhi (posPhi q s.toNat)) with hψdef
  set Φ0 := q s.toNat 0 with hΦ0def
  have hΦ : chartPhi (posPhi q s.toNat) 0 = 1 := by simp [chartPhi]
  have hadjL : ∀ x, adjugate ((posZmat (chartPhi (posPhi q s.toNat)) Φ0 (cellProfile V).2).submatrix
      (portEquiv V) (portEquiv V)) y0 x = Φ0 ^ (cellProfile V).1 *
        ψ (diagramAdj V (portXs V x) 0) := fun x => adj_left_psi hV _ hΦ Φ0 y0 x hy0
  have hadjR : ∀ y, adjugate ((posZmat (chartPhi (posPhi q s.toNat)) Φ0 (cellProfile V).2).submatrix
      (portEquiv V) (portEquiv V)) y x0 = Φ0 ^ (cellProfile V).1 *
        ψ (diagramAdj V (span V) (portYs V y)) := fun y => adj_right_psi hV _ hΦ Φ0 x0 y hx0
  simp only [hadjL, hadjR]
  set n := (cellProfile V).1 with hn
  have hψ0 : ψ 0 = 0 := map_zero _
  have e3' : ∑ x, ∑ y, Φ0 ^ n * ψ (diagramAdj V (portXs V x) 0) *
        kerCP r v t.toNat τ (posB0 μ) (posC0 μ t) q g (portXs V x) (M - portYs V y) *
        (Φ0 ^ n * ψ (diagramAdj V (span V) (portYs V y))) =
      Φ0 ^ n * Φ0 ^ n * ∑ i ∈ range M, ∑ j ∈ range M,
        ψ (diagramAdj V ((span V : ℤ) - i) 0) * kerCP r v t.toNat τ (posB0 μ) (posC0 μ t) q g
          (M - i) (M - j) * ψ (diagramAdj V (span V) j) := by
    rw [← ports_double_sum hV hψ0 (fun e e' => kerCP r v t.toNat τ (posB0 μ) (posC0 μ t) q g e e'),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e3']
  simp only [hMdef] at *
  have hm1 : ∀ i j : ℕ, ψ (diagramAdj V ((span V : ℤ) - i) 0 * diagramAdj V (span V) j) =
      ψ (diagramAdj V ((span V : ℤ) - i) 0) * ψ (diagramAdj V (span V) j) := fun i j => map_mul ψ _ _
  simp only [hm1]
  have hkk : ∑ i ∈ range (span V), ∑ j ∈ range (span V),
      ψ (diagramAdj V ((span V : ℤ) - i) 0) * ψ (diagramAdj V (span V) j) *
        kerCP r v t.toNat τ (posB0 μ) (posC0 μ t) q g (span V - i) (span V - j) =
      ∑ i ∈ range (span V), ∑ j ∈ range (span V),
        ψ (diagramAdj V ((span V : ℤ) - i) 0) * kerCP r v t.toNat τ (posB0 μ) (posC0 μ t) q g
          (span V - i) (span V - j) * ψ (diagramAdj V (span V) j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hkk]
  ring

end posAssemble3

end SkewRibbonRecognition
