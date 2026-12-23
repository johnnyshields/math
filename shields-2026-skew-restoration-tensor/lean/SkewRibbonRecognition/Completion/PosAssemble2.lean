-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosAssemble2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosAssemble2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosAssemble2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosPorts

/-!
# The scalar formula of a positive finer with native flags

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-global-records`, `rt:self-positive-scalar`): with the cap `Z` and
`θ = [H Z]_v`, the global scalar of `E = V ∘_μ J` satisfies

`θ² 𝒢_Q(E) = D² Φ_0^{2(m-1)} (Φ_0² ψ(s_V)² S₀ + relP)`,

where `D = det N`, `Φ_0 = q_{s,0}`, `S₀` is the native square of the cap, and `relP` is the relation
of `PosKernel` with the weights `c_{ij} = ψ(a_i b_j)`, `e_i = Φ_0 ψ(s_V) ψ(a_i + b_i)`
(`pos_scalar_formula`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section posAssemble2

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV

-- the port and sandwich rewrites unfold large matrix expressions
set_option maxHeartbeats 6400000 in
theorem pos_scalar_formula (hRef : μ.rotate.EquivTranslate μ) (hsv : s < μ.width) {Lv : ℕ}
    (hLv : 2 * span V + 1 ≤ Lv) {g q : ℕ → ℕ → FractionRing Lambda}
    (hrec : ChartRecurrenceP μ.period.toNat Lv t.toNat (posC0 μ t) (posB0 μ)
      (fun n => hΛK n) g q) (hq0 : q s.toNat 0 ≠ 0)
    (Zp : ℕ → FractionRing Lambda)
    (hZsupp : ∀ k, Zp k ≠ 0 → k ∈ posC0 μ t ∧ k < μ.width)
    (hZrows : ∀ b ∈ (betaX μ.W).erase (μ.width : ℤ),
      ∑ k ∈ range μ.width, hΛ (b - k) * Zp k = if b = s then 1 else 0)
    (hLv2 : span V + 2 ≤ Lv) {τ : ℤ} (hτ : τ < μ.width) (Q : ℤ)
    (hQ : Q = (span V : ℤ) * μ.period.toNat + τ - μ.width) :
    (∑ k ∈ range μ.width, Zp k * Hl (fun n : ℕ => hΛK (n : ℤ)) ((μ.width : ℤ) - k)) ≠ 0 ∧
    (∑ k ∈ range μ.width, Zp k * Hl (fun n : ℕ => hΛK (n : ℤ)) ((μ.width : ℤ) - k)) ^ 2 *
      algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
    (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
        (eCM_card hl hc hph hW V)).det ^ 2 *
      q s.toNat 0 ^ (2 * (cellProfile V).1) *
      (q s.toNat 0 ^ 2 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur V) ^ 2 *
          posS0 μ.period.toNat (span V) μ.width Zp (fun n : ℕ => hΛK (n : ℤ)) Q (eIM μ V)
            (eCM μ t V) +
        relP μ.period.toNat μ.width t.toNat τ (posB0 μ) (posC0 μ t) Zp (span V)
          (fun i j => psiOf (chartPhi (posPhi q s.toNat))
            (diagramAdj V ((span V : ℤ) - i) 0 * diagramAdj V (span V) j))
          (fun i => q s.toNat 0 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur V) *
            psiOf (chartPhi (posPhi q s.toNat))
              (diagramAdj V ((span V : ℤ) - i) 0 + diagramAdj V (span V) i))
          q g) := by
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
  have ht0' : t ≠ 0 := by omega
  have hsv'' : s ≠ μ.width := by omega
  obtain ⟨pi, qi, hpi, hqi, hglob⟩ := pos_global_sandwich hl hc hph hW hV Q hsv'' ht0'
  have hR := mem_eIM_pos hl hc hph hW V
  have hCl := mem_eCM_pos hl hc hph hW V
  have hrpos : 0 < μ.period.toNat := by omega
  have hvr : μ.width < μ.period.toNat := by have := hd.hv; omega
  set r := μ.period.toNat with hrdef
  set M := span V with hMdef
  set v := μ.width with hvdef
  -- the chart rows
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
  have hZN := pos_cap_native hl hc hph hW Zp hZrows (M := M) hR hCl hZsupp
  have hZs0 := pos_cap_s hl hc hph hW Zp hZrows hsv
  have hZs : ∑ k ∈ range μ.width, Zp k * Hl (fun n : ℕ => hΛK (n : ℤ)) ((s.toNat : ℤ) - k) = 1 := by
    rw [hsn]; exact hZs0
  have hReflBC := pos_hBC hl hc hph hW hEu
  have hReflCB := pos_hCB hl hc hph hW hEu
  obtain ⟨hθ, Hn⟩ := posNat_scaled (k := (eIM μ V).card) (r := r) (M := M) (v := v)
    (s := s.toNat) (t := t.toNat) (B0 := posB0 μ) (C0 := posC0 μ t) (R := eIM μ V)
    (Cl := eCM μ t V) (hRk := rfl) (hCk := eCM_card hl hc hph hW V)
    (h := fun n : ℕ => hΛK (n : ℤ)) (g := g) hrpos hvr hst' hCf (fun b hb => (hBf b hb).2)
    hReflBC hReflCB hR hCl hrow hN Zp _ (fun j _ hj => (hZsupp j hj).1) hZN hZs qi hqi
  obtain ⟨x0, hx0⟩ := exists_port_x0 hV
  obtain ⟨y0, hy0⟩ := exists_port_y0 hV
  have hsand := pos_adj_sandwich (τ := τ) (q := q) Hn (by omega) hτ (fun b hb => (hBf b hb).1)
    (portXs V) (portYs V) (fun x => portXs_le hV x) (fun y => (portYs_lt hV y).le)
    (Ln := r * M + v + 1 + 2 * M + 2) (by omega) (by omega) (Ntop := 2 * M * r + v)
    (by nlinarith) (by push_cast; nlinarith [(by exact_mod_cast hτ : τ < (v : ℤ))]) 
    (fun N hN => hchartN N hN) Q hQ qi pi hqi hpi x0 y0 hx0 hy0
    (fun x hx => portXs_injective hV (hx.trans hx0.symm))
    (fun y hy => portYs_injective hV (hy.trans hy0.symm))
  refine ⟨hθ, ?_⟩
  rw [hglob, hsand]
  have hbord := pos_bordered_eq hl hc hph hW (V := V)
  unfold eBordered at hbord
  obtain ⟨e1, e2, e3, e4⟩ := Matrix.fromBlocks_inj.1 hbord
  have hZeq := posEZ_eq_psi hl hc hph hW hRef0 hV hLv2 hrec hq0
  rw [e1, e2, e3, e4] at hZeq
  rw [hZeq]
  set θ := ∑ k ∈ range μ.width, Zp k * Hl (fun n : ℕ => hΛK (n : ℤ)) ((μ.width : ℤ) - k) with hθdef
  set D := (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
    (eCM_card hl hc hph hW V)).det with hDdef
  set ψ := psiOf (chartPhi (posPhi q s.toNat)) with hψdef
  set Φ0 := q s.toNat 0 with hΦ0def
  have hΦ : chartPhi (posPhi q s.toNat) 0 = 1 := by simp [chartPhi]
  have hdet := det_psi hV (chartPhi (posPhi q s.toNat)) Φ0
  have hadjL : ∀ x, adjugate ((posZmat (chartPhi (posPhi q s.toNat)) Φ0 (cellProfile V).2).submatrix
      (portEquiv V) (portEquiv V)) y0 x = Φ0 ^ (cellProfile V).1 *
        ψ (diagramAdj V (portXs V x) 0) := fun x => adj_left_psi hV _ hΦ Φ0 y0 x hy0
  have hadjR : ∀ y, adjugate ((posZmat (chartPhi (posPhi q s.toNat)) Φ0 (cellProfile V).2).submatrix
      (portEquiv V) (portEquiv V)) y x0 = Φ0 ^ (cellProfile V).1 *
        ψ (diagramAdj V (span V) (portYs V y)) := fun y => adj_right_psi hV _ hΦ Φ0 x0 y hx0
  rw [hdet]
  simp only [hadjL, hadjR]
  have hθne : θ ≠ 0 := hθ
  have hw : ∑ j ∈ range v, Zp j / θ * Hl (fun n : ℕ => hΛK (n : ℤ)) ((s.toNat : ℤ) - j) = 1 / θ := by
    have : ∑ j ∈ range v, Zp j / θ * Hl (fun n : ℕ => hΛK (n : ℤ)) ((s.toNat : ℤ) - j) =
        (∑ j ∈ range v, Zp j * Hl (fun n : ℕ => hΛK (n : ℤ)) ((s.toNat : ℤ) - j)) / θ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hZs]
  have hS0 : posS0 r M v (fun j => Zp j / θ) (fun n : ℕ => hΛK (n : ℤ)) Q (eIM μ V) (eCM μ t V) =
      posS0 r M v Zp (fun n : ℕ => hΛK (n : ℤ)) Q (eIM μ V) (eCM μ t V) / θ ^ 2 := by
    unfold posS0
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [posZs_div, posZs_div]
    field_simp
  have hcap : ∀ n, capCV r v t.toNat (posC0 μ t) (fun n : ℕ => hΛK (n : ℤ)) g
      (r * M + v + 1 + 2 * M + 2) (fun j => Zp j / θ) τ n =
      capCV r v t.toNat (posC0 μ t) (fun n : ℕ => hΛK (n : ℤ)) g (r * M + v + 1 + 2 * M + 2) Zp τ n
        / θ := by
    intro n
    unfold capCV
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcapP : ∀ n, n ≤ M → capCV r v t.toNat (posC0 μ t) (fun n : ℕ => hΛK (n : ℤ)) g
      (r * M + v + 1 + 2 * M + 2) Zp τ n = capP r v τ (posB0 μ) Zp q n := by
    intro n hn
    refine capCV_eq_capP hrpos hτ Zp (fun N hNle => hchartN N ?_)
    have : ((n : ℤ) * r) ≤ M * r := by nlinarith [(by exact_mod_cast hn : (n : ℤ) ≤ M)]
    have h2 : (N : ℤ) ≤ 2 * M * r + v := by nlinarith [(by exact_mod_cast hτ : τ < (v : ℤ))]
    exact_mod_cast h2
  have hψ0 : ψ 0 = 0 := map_zero _
  simp only [hw, hS0, hcap]
  set n := (cellProfile V).1 with hn
  have e1 : ∑ y, capCV r v t.toNat (posC0 μ t) (fun n : ℕ => hΛK (n : ℤ)) g
        (r * M + v + 1 + 2 * M + 2) Zp τ (M - portYs V y) / θ *
        (Φ0 ^ n * ψ (diagramAdj V (span V) (portYs V y))) =
      Φ0 ^ n / θ * ∑ j ∈ range M, capP r v τ (posB0 μ) Zp q (M - j) *
        ψ (diagramAdj V (span V) j) := by
    rw [← ports_single_sumY hV hψ0 (fun m => capP r v τ (posB0 μ) Zp q m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcapP _ (by omega)]
    ring
  have e2 : ∑ x, Φ0 ^ n * ψ (diagramAdj V (portXs V x) 0) *
        (capCV r v t.toNat (posC0 μ t) (fun n : ℕ => hΛK (n : ℤ)) g
          (r * M + v + 1 + 2 * M + 2) Zp τ (portXs V x) / θ) =
      Φ0 ^ n / θ * ∑ i ∈ range M, ψ (diagramAdj V ((span V : ℤ) - i) 0) *
        capP r v τ (posB0 μ) Zp q (M - i) := by
    rw [← ports_single_sumX hV hψ0 (fun m => capP r v τ (posB0 μ) Zp q m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcapP _ (portXs_le hV x)]
    ring
  have e3 : ∑ x, ∑ y, Φ0 ^ n * ψ (diagramAdj V (portXs V x) 0) *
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
  rw [e1, e2, e3]
  unfold relP
  have hm1 : ∀ i j : ℕ, ψ (diagramAdj V ((span V : ℤ) - i) 0 * diagramAdj V (span V) j) =
      ψ (diagramAdj V ((span V : ℤ) - i) 0) * ψ (diagramAdj V (span V) j) := fun i j => map_mul ψ _ _
  have hm2 : ∀ i : ℕ, ψ (diagramAdj V ((span V : ℤ) - i) 0 + diagramAdj V (span V) i) =
      ψ (diagramAdj V ((span V : ℤ) - i) 0) + ψ (diagramAdj V (span V) i) := fun i => map_add ψ _ _
  simp only [hMdef] at hm1 hm2 ⊢
  simp only [hm1, hm2]
  have hcs : ∑ i ∈ range (span V), Φ0 * ψ (cellSchur V) * (ψ (diagramAdj V ((span V : ℤ) - i) 0) +
        ψ (diagramAdj V (span V) i)) * capP r v τ (posB0 μ) Zp q (span V - i) =
      Φ0 * ψ (cellSchur V) * ((∑ i ∈ range (span V), ψ (diagramAdj V ((span V : ℤ) - i) 0) *
          capP r v τ (posB0 μ) Zp q (span V - i)) +
        ∑ j ∈ range (span V), capP r v τ (posB0 μ) Zp q (span V - j) *
          ψ (diagramAdj V (span V) j)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hkk : ∑ i ∈ range (span V), ∑ j ∈ range (span V),
      ψ (diagramAdj V ((span V : ℤ) - i) 0) * ψ (diagramAdj V (span V) j) *
        kerCP r v t.toNat τ (posB0 μ) (posC0 μ t) q g (span V - i) (span V - j) =
      ∑ i ∈ range (span V), ∑ j ∈ range (span V),
        ψ (diagramAdj V ((span V : ℤ) - i) 0) * kerCP r v t.toNat τ (posB0 μ) (posC0 μ t) q g
          (span V - i) (span V - j) * ψ (diagramAdj V (span V) j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hcs, hkk]
  field_simp
  ring

end posAssemble2

end SkewRibbonRecognition
