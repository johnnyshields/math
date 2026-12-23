-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorLinks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorLinks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorLinks.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorSplits

/-!
# The link identities of the ordered conormal chain

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): the
normalized link identities
`g_{F,+} g_{V_1,-} ≡ g_{V_i,+} g_{V_{i+1},-} ≡ g_{V_e,+} g_{F,-} (mod z^q)`,
each equal to the native two-cap product of a row probe.

For a numerator of the chain, `link_trunc` identifies its cap product modulo `z^q` with that of
the row probe `Row_j ∘_η U`, `jq + u` its top label; the splits of `NumeratorSplits` read the
same product as the product of the upper window of its top end and the lower window of its bottom
end.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Polynomial

/-- The cap product of the row probe `Row_j ∘_η U`, as a polynomial. -/
noncomputable def rowCapProd (η : MarkedInner) (j : ℕ) : LamK[X] :=
  lowC (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2 *
    upC (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2

/-- **The top label of an occurrence.**  An occurrence of `s_{Z ∘_η U}` has top label
`(span Z) q + u`. -/
theorem block_top_eq {η : MarkedInner} (hη : η.IsLegal) {Z : Diagram} (hZ : IsConnectedSkew Z)
    {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) :
    xN P ((s : ℕ) + 1) - zN P e =
      ((span Z * η.period.toNat + η.width : ℕ) : ℤ) := by
  have hle := hb.le
  have he := e.2
  have hZc := hη.isConnectedSkew_compose hZ
  obtain ⟨Pr, hPs, h1, -⟩ := block_data P hb hZc hdiv
  have hZne : 1 ≤ span Z := by have := SkewGluing.span_pos hZ; omega
  have hQp : cellSchur (η.compose Z) = (cellProfile (η.compose Z)).2.schur :=
    cellSchur_of_isConnectedSkew hZc
  have hT : Pr.topVar = (pivotSystemOfMark hη).x (span Z) := by
    rw [← topVar_compose_eq hη hZ]
    exact (topVar_eq_of_associated _ _ (hQp ▸ hPs ▸ Associated.refl _)).symm
  have h3 : (((Pr.topVar : ℕ+) : ℕ) : ℤ) = Pr.xi 0 := by
    have h := Pr.topVar_coe
    have z := Pr.zeta_last
    omega
  have h4 : Pr.xi 0 = xN P ((s : ℕ) + 1) - zN P e := by rw [h1]; simp
  have h5 := pivotSystemOfMark_x hη hZne
  rw [← h4, ← h3, hT, h5]


/-- **A numerator reaching above the occurrence is aligned.**  A signed profile function that is
flat modulo `Q = s_{Z ∘_η U}`, with proper corner prime to `Q` and top label above that of `Q`,
has top label `jq + u` with `j > span Z`. -/
theorem numerator_top_aligned {η : MarkedInner} (hη : η.IsLegal) {Z : Diagram}
    (hZ : IsConnectedSkew Z) {J : ℕ} {m : ℕ} (Pr : Profile m) (ε : ℤˣ)
    (hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) →
      (pivotSystemOfMark hη).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark hη).primeExt (cellSchur (η.compose Z)))
    (hmin : ¬ cellSchur (η.compose Z) ∣
      betaDet (fun i : Fin m => Pr.xi i.succ) (fun i : Fin m => Pr.zeta i.castSucc))
    (hge : ((span Z * η.period.toNat + η.width : ℕ) : ℤ) < Pr.xi 0) :
    ∃ j, span Z < j ∧ Pr.xi 0 = ((j * η.period.toNat + η.width : ℕ) : ℤ) := by
  have hZc' := hη.isConnectedSkew_compose hZ
  have hQ : Prime (cellSchur (η.compose Z)) := (irreducible_cellSchur_connected hZc').prime
  have hZne : 1 ≤ span Z := by have := SkewGluing.span_pos hZ; omega
  have he := pivot_span_mem_vars hη hZ
  have heq : η.period.toNat ≤ (((pivotSystemOfMark hη).x (span Z) : ℕ+) : ℕ) :=
    (pivotSystemOfMark hη).q_le (span Z) hZne
  have hpos : 0 < Pr.xi 0 := Pr.xi_pos 0
  have hq1 : η.period.toNat ≤ span Z * η.period.toNat := Nat.le_mul_of_pos_left _ hZne
  set d : ℕ+ := ⟨(Pr.xi 0).toNat, by omega⟩ with hdd
  have hd : (d : ℤ) = Pr.xi 0 := by
    show (((Pr.xi 0).toNat : ℕ) : ℤ) = Pr.xi 0
    exact Int.toNat_of_nonneg hpos.le
  have hdq : η.period.toNat ≤ (d : ℕ) := by
    have : (((span Z * η.period.toNat + η.width : ℕ) : ℤ)) < (d : ℤ) := by rw [hd]; exact hge
    omega
  obtain ⟨j, -, hdj⟩ := profile_numerator_aligned hη hQ he heq Pr ε hflat hd hdq
    (pderiv_top_prime Pr hQ hd hmin)
  have hxj : Pr.xi 0 = ((j * η.period.toNat + η.width : ℕ) : ℤ) := by
    rw [← hd, hdj]
  refine ⟨j, ?_, hxj⟩
  have h1 : span Z * η.period.toNat < j * η.period.toNat := by
    have : (span Z * η.period.toNat + η.width : ℕ) < j * η.period.toNat + η.width := by
      have := hge
      rw [hxj] at this
      exact_mod_cast this
    omega
  exact Nat.lt_of_mul_lt_mul_right h1

-- The final unification of `link_trunc` with the abbreviations `lowC`, `upC` is expensive.
set_option maxHeartbeats 1000000 in
/-- **The link identity of a numerator modulo `z^q`.**  A signed profile function of top label
`jq + u`, `span Z < j ≤ K < J`, flat modulo `Q = s_{Z ∘_η U}` with proper corner prime to `Q` and
low, whose cut heights are one, has the cap product of the row probe `Row_j ∘_η U`. -/
theorem numerator_link {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {Z : Diagram}
    (hZ : IsConnectedSkew Z) {J j : ℕ} (hj : 2 ≤ j) (hZ1 : 1 ≤ span Z) (hjJ : j < J) {m : ℕ}
    (Pn : Profile m) (ε : ℤˣ)
    (htop : ((j * η.period.toNat + η.width : ℕ) : ℤ) = Pn.xi 0)
    (hlo : height (Finset.univ.image Pn.xi) (Finset.univ.image Pn.zeta) (η.period - 1) = 1)
    (hup : height (Finset.univ.image Pn.xi) (Finset.univ.image Pn.zeta) (Pn.xi 0 - η.period) = 1)
    (hlow : betaDet (fun i : Fin m => Pn.xi i.succ) (fun i : Fin m => Pn.zeta i.castSucc) ∈
      LowVars ((j - 1) * η.period.toNat + η.width))
    (hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) →
      (pivotSystemOfMark hη).Dlt s J (((ε : ℤ) : Lambda) * Pn.schur) ∈
        (pivotSystemOfMark hη).primeExt (cellSchur (η.compose Z)))
    (hmin : ¬ cellSchur (η.compose Z) ∣
      betaDet (fun i : Fin m => Pn.xi i.succ) (fun i : Fin m => Pn.zeta i.castSucc)) :
    TruncEq η.period.toNat (lowC Pn * upC Pn) (rowCapProd η j) := by
  have hZc' := hη.isConnectedSkew_compose hZ
  have hQ : Prime (cellSchur (η.compose Z)) := (irreducible_cellSchur_connected hZc').prime
  have hZne : 1 ≤ span Z := by omega
  have he := pivot_span_mem_vars hη hZ
  have heq : η.period.toNat ≤ (((pivotSystemOfMark hη).x (span Z) : ℕ+) : ℕ) :=
    (pivotSystemOfMark hη).q_le (span Z) hZne
  have hband := numerator_band hη (j := j) (J := J) (by omega) Pn ε htop hlow hflat
  have hκ := numerator_kappa hη (j := j) (by omega) hQ Pn htop hmin
  have key := link_trunc hη hq (j := j) (by omega) hjJ hQ he heq Pn htop hlo hup hband hκ
  exact key


theorem TruncEq.of_eq {K : Type*} [Field K] {q : ℕ} {a b : K[X]} (h : a = b) : TruncEq q a b :=
  fun t _ => by rw [h]

theorem sub_pred_mul (j q u : ℕ) (hj : 1 ≤ j) : j * q + u - q = (j - 1) * q + u := by
  have h1 : (j - 1) * q + q = j * q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  omega

/-- The arithmetic of a numerator reaching above an occurrence: with top label `jq + u` and the
occurrence's `vq + u`, `v < j`, the occurrence sits at least a period below. -/
theorem occurrence_gap (q u v j : ℕ) (hv : v < j) : v * q + u + q ≤ j * q + u := by
  have : (v + 1) * q ≤ j * q := Nat.mul_le_mul_right _ hv
  rw [Nat.succ_mul] at this
  omega

set_option maxHeartbeats 1000000 in -- many linear-arithmetic side goals
/-- **The left endpoint link.**  The upper source window and the lower window of the first
occurrence have the cap product of a row probe modulo `z^q`. -/
theorem first_numerator_link {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hcut : CutsOf η Z) {n : ℕ} (P : Profile n)
    {s' e' : Fin n} (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e')
    (hdiv' : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s' + 1) s' (e' - s' + 1))
    (hP1 : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (η.period - 1) = 1)
    (hP2 : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (P.xi 0 - η.period) = 1)
    {K J : ℕ} (hKJ : K < J) (hPtop : P.xi 0 = ((K * η.period.toNat + η.width : ℕ) : ℤ))
    (Pr : Profile e') (h1 : ∀ i : Fin (e' + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (h2 : ∀ i : Fin (e' + 1), Pr.zeta i =
      zN P (Chain.skip (e' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (ε : ℤˣ)
    (hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) →
      (pivotSystemOfMark hη).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark hη).primeExt (cellSchur (η.compose Z)))
    (hmin : ¬ cellSchur (η.compose Z) ∣
      betaDet (fun i : Fin e' => Pr.xi i.succ) (fun i : Fin e' => Pr.zeta i.castSucc))
    (G' : Profile (e' - s'))
    (hG1 : ∀ i : Fin (e' - s' + 1), G'.xi i = xN P ((s' : ℕ) + 1 + i) - zN P e')
    (hG2 : ∀ i : Fin (e' - s' + 1), G'.zeta i = zN P ((s' : ℕ) + i) - zN P e') :
    ∃ j, span Z < j ∧ j ≤ K ∧ TruncEq η.period.toNat (upC P * lowC G') (rowCapProd η j) := by
  have hle := hb'.le
  have he := e'.2
  have hq0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hq2 : 2 ≤ η.period.toNat := by omega
  have hZ1 : 1 ≤ span Z := by have := SkewGluing.span_pos hZ; omega
  have hVU := block_top_eq hη hZ P hb' hdiv'
  have hq1 : η.period.toNat ≤ span Z * η.period.toNat := Nat.le_mul_of_pos_left _ hZ1
  have elast : Chain.skip ((e' : ℕ) + 1) 0 (e' : ℕ) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  have e1 : Chain.skip ((s' : ℕ) + 1) 0 0 = 0 := by unfold Chain.skip; split_ifs <;> omega
  have hx0 : Pr.xi 0 = xN P 0 - zN P e' := by
    rw [h1, elast]; simp only [Fin.val_zero, e1]
  have hxP : xN P 0 = P.xi 0 := xN_eq_xi P (by omega)
  have hz0 : 0 ≤ zN P e' := by rw [zN_eq_zeta P (by omega)]; exact P.zeta_nonneg _
  have hlt : xN P ((s' : ℕ) + 1) < xN P 0 := xN_lt P (by omega) (by omega)
  have hgt : ((span Z * η.period.toNat + η.width : ℕ) : ℤ) < Pr.xi 0 := by omega
  obtain ⟨j, hvj, hxj⟩ := numerator_top_aligned hη hZ Pr ε hflat hmin hgt
  have hgap := occurrence_gap η.period.toNat η.width (span Z) j hvj
  have hjK : j ≤ K := by
    have : (j * η.period.toNat + η.width : ℕ) ≤ K * η.period.toNat + η.width := by
      have h3 : (((j * η.period.toNat + η.width : ℕ) : ℤ)) ≤
          ((K * η.period.toNat + η.width : ℕ) : ℤ) := by omega
      exact_mod_cast h3
    exact Nat.le_of_mul_le_mul_right (by omega) hq0
  have hT : xN P 0 - zN P e' = ((j * η.period.toNat + η.width : ℕ) : ℤ) := by omega
  have hxs : (η.period.toNat : ℤ) + xN P ((s' : ℕ) + 1) ≤ P.xi 0 := by
    push_cast at hVU hxj hgap ⊢
    have : ((span Z * η.period.toNat + η.width + η.period.toNat : ℕ) : ℤ) ≤
        ((j * η.period.toNat + η.width : ℕ) : ℤ) := by exact_mod_cast hgap
    push_cast at this
    omega
  have hcuts := first_numerator_cuts hη hq hZ hcut P hb' hdiv' hP1 hP2 (by
    have := hxs
    have hd : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg (by omega)
    omega) Pr h1 h2
  have hlow0 := first_corner_low P hb' (q := η.period.toNat) (VU := span Z * η.period.toNat + η.width)
    (TU := j * η.period.toNat + η.width) (by omega) hgap hVU hT Pr h1 h2
  rw [sub_pred_mul _ _ _ (by omega)] at hlow0
  have hlink := numerator_link hη hq hZ (by omega) hZ1 (by omega) Pr ε hxj.symm hcuts.1 hcuts.2 hlow0 hflat
    hmin
  refine ⟨j, hvj, hjK, ?_⟩
  have hL := first_lowC_split P hb' (q := η.period.toNat) (VU := span Z * η.period.toNat + η.width)
    (by omega) hVU Pr G' h1 h2 hG1 hG2
  have hU := first_upC_split P hb' hxs Pr h1 h2 (by omega) (first_sep P hb' Pr h1 h2)
  have hprod := TruncEq.mul hU hL
  exact hprod.symm.trans ((TruncEq.of_eq (mul_comm _ _)).trans hlink)


set_option maxHeartbeats 1000000 in -- many linear-arithmetic side goals
/-- **The consecutive link.**  The upper window of an occurrence and the lower window of the next
have the cap product of a row probe modulo `z^q`. -/
theorem mid_numerator_link {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hcut : CutsOf η Z) {n : ℕ} (P : Profile n)
    {s e s' e' : Fin n} (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hlt : (e : ℕ) < s')
    (hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1))
    (hdiv' : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s' + 1) s' (e' - s' + 1))
    {K J : ℕ} (hKJ : K < J) (hPtop : P.xi 0 = ((K * η.period.toNat + η.width : ℕ) : ℤ))
    (Pr : Profile (e' - s - 1))
    (h1 : ∀ i : Fin (e' - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) (s + 1) i) - zN P (Chain.skip e s (e' - s - 1)))
    (h2 : ∀ i : Fin (e' - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (e' - s - 1)))
    (ε : ℤˣ)
    (hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) →
      (pivotSystemOfMark hη).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark hη).primeExt (cellSchur (η.compose Z)))
    (hmin : ¬ cellSchur (η.compose Z) ∣
      betaDet (fun i : Fin (e' - s - 1) => Pr.xi i.succ)
        (fun i : Fin (e' - s - 1) => Pr.zeta i.castSucc))
    (G : Profile (e - s))
    (hG1 : ∀ i : Fin (e - s + 1), G.xi i = xN P ((s : ℕ) + 1 + i) - zN P e)
    (hG2 : ∀ i : Fin (e - s + 1), G.zeta i = zN P ((s : ℕ) + i) - zN P e)
    (G' : Profile (e' - s'))
    (hG1' : ∀ i : Fin (e' - s' + 1), G'.xi i = xN P ((s' : ℕ) + 1 + i) - zN P e')
    (hG2' : ∀ i : Fin (e' - s' + 1), G'.zeta i = zN P ((s' : ℕ) + i) - zN P e') :
    ∃ j, span Z < j ∧ j ≤ K ∧ TruncEq η.period.toNat (upC G * lowC G') (rowCapProd η j) := by
  have hle := hb.le
  have hle' := hb'.le
  have he' := e'.2
  have hq0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hq2 : 2 ≤ η.period.toNat := by omega
  have hZ1 : 1 ≤ span Z := by have := SkewGluing.span_pos hZ; omega
  have hVU := block_top_eq hη hZ P hb hdiv
  have hVU' := block_top_eq hη hZ P hb' hdiv'
  have hq1 : η.period.toNat ≤ span Z * η.period.toNat := Nat.le_mul_of_pos_left _ hZ1
  have elast : Chain.skip (e : ℕ) s (e' - s - 1) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  have e1 : Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) 0 = (s : ℕ) + 1 := by
    unfold Chain.skip; split_ifs <;> omega
  have hx0 : Pr.xi 0 = xN P ((s : ℕ) + 1) - zN P e' := by
    rw [h1, elast]; simp only [Fin.val_zero, e1]
  have hxP : xN P 0 = P.xi 0 := xN_eq_xi P (by omega)
  have hz0 : 0 ≤ zN P e' := by rw [zN_eq_zeta P (by omega)]; exact P.zeta_nonneg _
  have hlt1 : xN P ((s : ℕ) + 1) ≤ xN P 0 := xN_anti P (by omega) (by omega)
  have hlt2 : zN P e' < zN P e := zN_lt P (by omega) (by omega)
  have hgt : ((span Z * η.period.toNat + η.width : ℕ) : ℤ) < Pr.xi 0 := by omega
  obtain ⟨j, hvj, hxj⟩ := numerator_top_aligned hη hZ Pr ε hflat hmin hgt
  have hgap := occurrence_gap η.period.toNat η.width (span Z) j hvj
  have hjK : j ≤ K := by
    have : (j * η.period.toNat + η.width : ℕ) ≤ K * η.period.toNat + η.width := by
      have h3 : (((j * η.period.toNat + η.width : ℕ) : ℤ)) ≤
          ((K * η.period.toNat + η.width : ℕ) : ℤ) := by omega
      exact_mod_cast h3
    exact Nat.le_of_mul_le_mul_right (by omega) hq0
  have hT : xN P ((s : ℕ) + 1) - zN P e' = ((j * η.period.toNat + η.width : ℕ) : ℤ) := by omega
  have hcuts := mid_numerator_cuts hη hq hZ hcut P hb hb' hlt hdiv hdiv' Pr h1 h2
  have hlow0 := mid_corner_low P hb hb' hlt (q := η.period.toNat)
    (VU := span Z * η.period.toNat + η.width) (TU := j * η.period.toNat + η.width) (by omega)
    hgap hVU hVU' hT Pr h1 h2
  rw [sub_pred_mul _ _ _ (by omega)] at hlow0
  have hlink := numerator_link hη hq hZ (by omega) hZ1 (by omega) Pr ε hxj.symm hcuts.1 hcuts.2 hlow0 hflat
    hmin
  refine ⟨j, hvj, hjK, ?_⟩
  have hL := mid_lowC_split P hb hb' hlt (q := η.period.toNat)
    (VU := span Z * η.period.toNat + η.width) (by omega) hVU' Pr G' h1 h2 hG1' hG2'
  have hU := mid_upC_split P hb hb' hlt (q := η.period.toNat)
    (VU := span Z * η.period.toNat + η.width) (by omega) hVU Pr G h1 h2 hG1 hG2
  have hprod := TruncEq.mul hU hL
  exact hprod.symm.trans ((TruncEq.of_eq (mul_comm _ _)).trans hlink)

set_option maxHeartbeats 1000000 in -- many linear-arithmetic side goals
/-- **The right endpoint link.**  The upper window of the last occurrence and the lower source
window have the cap product of a row probe modulo `z^q`. -/
theorem last_numerator_link {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hcut : CutsOf η Z) {n : ℕ} (P : Profile n)
    {s e : Fin n} (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1))
    (hP1 : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (η.period - 1) = 1)
    {K J : ℕ} (hKJ : K < J) (hPtop : P.xi 0 = ((K * η.period.toNat + η.width : ℕ) : ℤ))
    (Pr : Profile (n - s - 1))
    (h1 : ∀ i : Fin (n - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (n + 1) (s + 1) i) - zN P (Chain.skip e s (n - s - 1)))
    (h2 : ∀ i : Fin (n - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (n - s - 1)))
    (ε : ℤˣ)
    (hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) → (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) →
      (pivotSystemOfMark hη).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark hη).primeExt (cellSchur (η.compose Z)))
    (hmin : ¬ cellSchur (η.compose Z) ∣
      betaDet (fun i : Fin (n - s - 1) => Pr.xi i.succ)
        (fun i : Fin (n - s - 1) => Pr.zeta i.castSucc))
    (G : Profile (e - s))
    (hG1 : ∀ i : Fin (e - s + 1), G.xi i = xN P ((s : ℕ) + 1 + i) - zN P e)
    (hG2 : ∀ i : Fin (e - s + 1), G.zeta i = zN P ((s : ℕ) + i) - zN P e) :
    ∃ j, span Z < j ∧ j ≤ K ∧ TruncEq η.period.toNat (upC G * lowC P) (rowCapProd η j) := by
  have hle := hb.le
  have he := e.2
  have hq0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hq2 : 2 ≤ η.period.toNat := by omega
  have hZ1 : 1 ≤ span Z := by have := SkewGluing.span_pos hZ; omega
  have hVU := block_top_eq hη hZ P hb hdiv
  have hq1 : η.period.toNat ≤ span Z * η.period.toNat := Nat.le_mul_of_pos_left _ hZ1
  have elast : Chain.skip (e : ℕ) s (n - s - 1) = n := by
    unfold Chain.skip; split_ifs <;> omega
  have e1 : Chain.skip (n + 1) ((s : ℕ) + 1) 0 = (s : ℕ) + 1 := by
    unfold Chain.skip; split_ifs <;> omega
  have hn0 : zN P n = 0 := zN_last P
  have hx0 : Pr.xi 0 = xN P ((s : ℕ) + 1) - zN P n := by
    rw [h1, elast]; simp only [Fin.val_zero, e1]
  have hxP : xN P 0 = P.xi 0 := xN_eq_xi P (by omega)
  have hlt1 : xN P ((s : ℕ) + 1) ≤ xN P 0 := xN_anti P (by omega) (by omega)
  have hlt2 : zN P n < zN P e := zN_lt P (by omega) le_rfl
  have hgt : ((span Z * η.period.toNat + η.width : ℕ) : ℤ) < Pr.xi 0 := by omega
  obtain ⟨j, hvj, hxj⟩ := numerator_top_aligned hη hZ Pr ε hflat hmin hgt
  have hgap := occurrence_gap η.period.toNat η.width (span Z) j hvj
  have hjK : j ≤ K := by
    have : (j * η.period.toNat + η.width : ℕ) ≤ K * η.period.toNat + η.width := by
      have h3 : (((j * η.period.toNat + η.width : ℕ) : ℤ)) ≤
          ((K * η.period.toNat + η.width : ℕ) : ℤ) := by omega
      exact_mod_cast h3
    exact Nat.le_of_mul_le_mul_right (by omega) hq0
  have hT : xN P ((s : ℕ) + 1) - zN P n = ((j * η.period.toNat + η.width : ℕ) : ℤ) := by omega
  have hcuts := last_numerator_cuts hη hq hZ hcut P hb hdiv hP1 Pr h1 h2
  have hlow0 := last_corner_low P hb (q := η.period.toNat)
    (VU := span Z * η.period.toNat + η.width) (TU := j * η.period.toNat + η.width) (by omega)
    hgap hVU hT Pr h1 h2
  rw [sub_pred_mul _ _ _ (by omega)] at hlow0
  have hlink := numerator_link hη hq hZ (by omega) hZ1 (by omega) Pr ε hxj.symm hcuts.1 hcuts.2 hlow0 hflat
    hmin
  refine ⟨j, hvj, hjK, ?_⟩
  have hL := last_lowC_split P hb (q := η.period.toNat) (VU := span Z * η.period.toNat + η.width)
    (TU := j * η.period.toNat + η.width) hgap hVU hT Pr h1 h2
  have hU := last_upC_split P hb (q := η.period.toNat)
    (VU := span Z * η.period.toNat + η.width) (by omega) hVU Pr G h1 h2 hG1 hG2
  have hprod := TruncEq.mul hU hL
  exact hprod.symm.trans ((TruncEq.of_eq (mul_comm _ _)).trans hlink)


set_option maxHeartbeats 1000000 in -- unification of `link_trunc` with the coframe abbreviations
/-- **The native link identity of an occurrence.**  A profile function equal to `s_{Z ∘_η U}` has
the cap product of the row probe `Row_{span Z} ∘_η U` modulo `z^q`. -/
theorem block_native_link {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZ2 : 2 ≤ span Z) {J : ℕ} (hJ : span Z < J) {m : ℕ}
    (G : Profile m) (hGs : G.schur = cellSchur (η.compose Z))
    (htop : ((span Z * η.period.toNat + η.width : ℕ) : ℤ) = G.xi 0) :
    TruncEq η.period.toNat (lowC G * upC G) (rowCapProd η (span Z)) := by
  have hZc' := hη.isConnectedSkew_compose hZ
  have hQ : Prime (cellSchur (η.compose Z)) := (irreducible_cellSchur_connected hZc').prime
  have hq0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hZne : 1 ≤ span Z := by omega
  have he := pivot_span_mem_vars hη hZ
  have heq : η.period.toNat ≤ (((pivotSystemOfMark hη).x (span Z) : ℕ+) : ℕ) :=
    (pivotSystemOfMark hη).q_le (span Z) hZne
  obtain ⟨hlo, hup⟩ := profile_cuts_of_schur_eq hη hq hZ hZ2 G hGs
  have hmin := not_dvd_minor_of_dvd_schur G hQ (hGs ▸ dvd_rfl)
  have hκ := numerator_kappa hη (j := span Z) hZne hQ G htop hmin
  have hS : compositionMap η (cellSchur Z) = fullNormalizer η Z * G.schur := by
    rw [compositionMap_cellSchur hη hZ, hGs, cellSchur_of_isConnectedSkew hZc']
  have hband : ∀ s : ℕ+, (span Z - 1) * η.period.toNat + η.width < s →
      (s : ℕ) < span Z * η.period.toNat + η.width →
      pderiv s (pderiv ((pivotSystemOfMark hη).x (span Z)) G.schur) = 0 ∧
        (pivotSystemOfMark hη).Dlt s J G.schur ∈ (pivotSystemOfMark hη).primeExt
          (cellSchur (η.compose Z)) := by
    intro s hs1 hs2
    have hjq : η.period.toNat ≤ (span Z - 1) * η.period.toNat :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hsq : η.period.toNat ≤ (s : ℕ) := by omega
    have hsx : ∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i := by
      intro i hi hsi
      have hx := pivotSystemOfMark_x hη hi
      rw [← hsi] at hx
      have h1 : (span Z - 1) * η.period.toNat < i * η.period.toNat := by omega
      have h2 : i * η.period.toNat < span Z * η.period.toNat := by omega
      have := Nat.lt_of_mul_lt_mul_right h1
      have := Nat.lt_of_mul_lt_mul_right h2
      omega
    refine ⟨?_, ?_⟩
    · have key := last_band_top_fixed hη hZ ⟨span Z, by omega⟩ rfl (fullNormalizer_ne_zero hη Z)
        (fullNormalizer_mem_supported hη Z) hS hsq hs1 hs2.le
      rw [pivotSystemOfMark_x_eq hη hZne]
      exact key
    · rw [hGs]
      have h0 := Dlt_cellSchur_compose hη hZ hsq hsx (J := J) (by omega)
      rw [h0]
      exact ⟨0, 1, dvd_zero _, (pivotSystemOfMark hη).isLowUnit_one, by simp⟩
  have key := link_trunc hη hq (j := span Z) hZ2 hJ hQ he heq G htop hlo hup hband hκ
  exact key

end SkewRibbonPeriod
