-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/ChainWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/ChainWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/ChainWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.OccurrenceWindows
import SkewRibbonPeriod.Aligned.Lift.NumeratorExpose

/-!
# The window identities along the ordered conormal chain

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): the left
endpoint, consecutive and right endpoint identities
`g_{F,+} g_{V_1,-} ≡ g_{V_i,+} g_{V_{i+1},-} ≡ g_{V_e,+} g_{F,-} ≡ g_{U,+} g_{U,-} (mod z^q)`
in the windows of the ordered occurrences `V_1, …, V_e` of the high prime.

`ChainCtx` collects what `chain_links_flat_all` and the singleton cuts of the parent supply for a
parent profile `P`.  `occ_props` gives each occurrence's window facts, and `first_link`,
`mid_link`, `last_link` the three kinds of link, each against the native product `T` of the row
probe of the occurrence, through the independence `RowProbeCapIndep` of the row probes' native
two-cap products.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Polynomial SkewCoframeRigidity.CapRecognition

/-- **The native two-cap product of the row probes does not depend on the probe.** -/
def RowProbeCapIndep (η : MarkedInner) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
    TruncEq η.period.toNat (rowCapProd η j) (rowCapProd η k)

/-- **The data of the ordered conormal chain** of the occurrences `L` of `Q = s_{Z ∘_η U}` in the
proper matrix of a parent profile `P`. -/
structure ChainCtx (η : MarkedInner) (Z : Diagram) {n : ℕ} (P : Profile n) (J K : ℕ)
    (L : List (ℕ × ℕ)) : Prop where
  legal : η.IsLegal
  period2 : 2 ≤ η.period
  conn : IsConnectedSkew Z
  occ : OccurrenceData η Z
  cut1 : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (η.period - 1) = 1
  cut2 : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (P.xi 0 - η.period) = 1
  top : P.xi 0 = ((K * η.period.toNat + η.width : ℕ) : ℤ)
  topJ : K < J
  topK : 1 ≤ K
  blocks : BlockList P L
  disj : Chain.Disjoint L
  ord : L.Pairwise (fun x y => x.1 < y.1)
  div : ∀ x ∈ L, cellSchur (η.compose Z) ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2
  comp : ∀ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
    cellSchur (η.compose Z) ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
    ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L
  flat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) →
    (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark legal).x i) →
    ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L,
      (pivotSystemOfMark legal).Dlt s J N ∈
        (pivotSystemOfMark legal).primeExt (cellSchur (η.compose Z))

variable {η : MarkedInner} {Z : Diagram} {n : ℕ} {P : Profile n} {J K : ℕ} {L : List (ℕ × ℕ)}

theorem ChainCtx.prime (c : ChainCtx η Z P J K L) : Prime (cellSchur (η.compose Z)) :=
  (irreducible_cellSchur_connected (c.legal.isConnectedSkew_compose c.conn)).prime

theorem ChainCtx.span_pos' (c : ChainCtx η Z P J K L) : 1 ≤ span Z := by
  have := SkewGluing.span_pos c.conn; omega

theorem ChainCtx.q_pos (c : ChainCtx η Z P J K L) : 0 < η.period.toNat := by
  have := c.period2; omega

theorem ChainCtx.period_cast (c : ChainCtx η Z P J K L) :
    ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg (by have := c.period2; omega)

/-- **The window facts of an occurrence.** -/
theorem occ_props (c : ChainCtx η Z P J K L) {x : ℕ × ℕ} (hx : x ∈ L) :
    (occUp P x η.period.toNat).coeff 0 = 1 ∧ (occLow P x η.period.toNat).coeff 0 = 1 ∧
      (occUp P x η.period.toNat).natDegree < η.period.toNat ∧
      (occLow P x η.period.toNat).natDegree < η.period.toNat ∧
      TruncEq η.period.toNat (occUp P x η.period.toNat * occLow P x η.period.toNat)
        (rowCapProd η (span Z)) := by
  obtain ⟨s, e, hb, rfl⟩ := c.blocks x hx
  have hle := hb.le
  have hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) := by
    simpa using c.div _ hx
  have hZc := c.legal.isConnectedSkew_compose c.conn
  obtain ⟨G, hGs, hG1, hG2⟩ := block_data P hb hZc hdiv
  have hVU := block_top_eq c.legal c.conn P hb hdiv
  have hN : G.xi 0 = ((span Z * η.period.toNat + η.width : ℕ) : ℤ) := by
    rw [← hVU, hG1 0]; simp
  obtain ⟨hlo, hup⟩ := c.occ.1 _ G hGs
  have hd := c.period_cast
  have hq1 : η.period.toNat ≤ span Z * η.period.toNat :=
    Nat.le_mul_of_pos_left _ c.span_pos'
  have hq0 := c.q_pos
  obtain ⟨⟨hl1, hl2, hl3⟩, ⟨hu1, hu2, hu3⟩⟩ := profile_win_facts G (q := η.period.toNat) hq0
    (by rw [hN]; push_cast; omega) (by rw [hd]; exact hlo) (by rw [hd]; exact hup)
  rw [occUp_eq P hle, occLow_eq P hle, blockUpW_eq P G hG1 hG2, blockLowW_eq P G hG1 hG2]
  refine ⟨hu3, hl3, hu2, hl2, ?_⟩
  have h1 : TruncEq η.period.toNat (upW G η.period.toNat * lowW G η.period.toNat)
      (upC G * lowC G) := TruncEq.mul hu1.symm hl1.symm
  have h2 := c.occ.2 _ G hGs hN
  exact h1.trans ((TruncEq.of_eq (mul_comm _ _)).trans h2)


/-- **A profile of each occurrence.** -/
theorem occ_profile (c : ChainCtx η Z P J K L) {x : ℕ × ℕ} (hx : x ∈ L) :
    ∃ (s e : Fin n) (_ : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
      (G : Profile (e - s)), x = ((s : ℕ) + 1, (e : ℕ) - s + 1) ∧
      (∀ i : Fin ((e : ℕ) - s + 1), G.xi i = xN P ((s : ℕ) + 1 + i) - zN P e) ∧
      (∀ i : Fin ((e : ℕ) - s + 1), G.zeta i = zN P ((s : ℕ) + i) - zN P e) ∧
      cellSchur (η.compose Z) ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) ∧
      TruncEq η.period.toNat (lowC G) (occLow P x η.period.toNat) ∧
      TruncEq η.period.toNat (upC G) (occUp P x η.period.toNat) ∧
      occLow P x η.period.toNat = lowW G η.period.toNat ∧
      occUp P x η.period.toNat = upW G η.period.toNat := by
  obtain ⟨s, e, hb, rfl⟩ := c.blocks x hx
  have hle := hb.le
  have hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) := by
    simpa using c.div _ hx
  have hZc := c.legal.isConnectedSkew_compose c.conn
  obtain ⟨G, hGs, hG1, hG2⟩ := block_data P hb hZc hdiv
  have hVU := block_top_eq c.legal c.conn P hb hdiv
  have hN : G.xi 0 = ((span Z * η.period.toNat + η.width : ℕ) : ℤ) := by
    rw [← hVU, hG1 0]; simp
  obtain ⟨hlo, hup⟩ := c.occ.1 _ G hGs
  have hd := c.period_cast
  have hq1 : η.period.toNat ≤ span Z * η.period.toNat :=
    Nat.le_mul_of_pos_left _ c.span_pos'
  have hq0 := c.q_pos
  obtain ⟨⟨hl1, -, -⟩, ⟨hu1, -, -⟩⟩ := profile_win_facts G (q := η.period.toNat) hq0
    (by rw [hN]; push_cast; omega) (by rw [hd]; exact hlo) (by rw [hd]; exact hup)
  refine ⟨s, e, hb, G, rfl, hG1, hG2, hdiv, ?_, ?_, ?_, ?_⟩
  · rw [occLow_eq P hle, blockLowW_eq P G hG1 hG2]; exact hl1
  · rw [occUp_eq P hle, blockUpW_eq P G hG1 hG2]; exact hu1
  · rw [occLow_eq P hle, blockLowW_eq P G hG1 hG2]
  · rw [occUp_eq P hle, blockUpW_eq P G hG1 hG2]

/-- The windows of the parent. -/
theorem parent_win (c : ChainCtx η Z P J K L) :
    TruncEq η.period.toNat (lowC P) (lowW P η.period.toNat) ∧
      TruncEq η.period.toNat (upC P) (upW P η.period.toNat) ∧
      (lowW P η.period.toNat).natDegree < η.period.toNat ∧
      (upW P η.period.toNat).natDegree < η.period.toNat ∧
      (lowW P η.period.toNat).coeff 0 = 1 ∧ (upW P η.period.toNat).coeff 0 = 1 := by
  have hd := c.period_cast
  have hq0 := c.q_pos
  have hq1 : η.period.toNat ≤ K * η.period.toNat := Nat.le_mul_of_pos_left _ c.topK
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ := profile_win_facts P (q := η.period.toNat) hq0
    (by rw [c.top]; push_cast; omega) (by rw [hd]; exact c.cut1) (by rw [hd]; exact c.cut2)
  exact ⟨h1, h4, h2, h5, h3, h6⟩

set_option maxHeartbeats 1000000 in -- many linear-arithmetic side goals
/-- **The left endpoint link.** -/
theorem first_link (c : ChainCtx η Z P J K L) (hRow : RowProbeCapIndep η) {y : ℕ × ℕ}
    {l : List (ℕ × ℕ)} (hL : L = y :: l) :
    TruncEq η.period.toNat (upW P η.period.toNat * occLow P y η.period.toNat)
      (rowCapProd η (span Z)) := by
  have hy : y ∈ L := by rw [hL]; exact List.mem_cons_self
  obtain ⟨s', e', hb', G', rfl, hG1', hG2', hdiv', hL1, -, -, -⟩ := occ_profile c hy
  have hz := first_hz c.disj c.ord hL
  obtain ⟨Pr, ε, h1, h2, hN, hmin⟩ := first_numerator_data P c.prime L c.disj c.div c.comp hb' hy hz
  have hNmem : Chain.win (Chain.moved L (jtFun P)) 0 0
      ((s' : ℕ) + 1 + ((e' : ℕ) - s' + 1) - 1 - 0) ∈
        Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L := by
    rw [hL]; exact Chain.mem_chainList_first _ _ _ _
  have hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) →
      (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark c.legal).x i) →
      (pivotSystemOfMark c.legal).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark c.legal).primeExt (cellSchur (η.compose Z)) := fun s hs hns => by
    have := c.flat s hs hns _ hNmem
    rwa [hN] at this
  obtain ⟨j, hvj, hjK, hlink⟩ := first_numerator_link c.legal c.period2 c.conn c.occ.1 P hb' hdiv'
    c.cut1 c.cut2 c.topJ c.top Pr h1 h2 ε hflat hmin G' hG1' hG2'
  obtain ⟨hl1, hu1, -, -, -, -⟩ := parent_win c
  have h3 : TruncEq η.period.toNat (upW P η.period.toNat * occLow P ((s' : ℕ) + 1, (e' : ℕ) - s' + 1)
      η.period.toNat) (upC P * lowC G') := TruncEq.mul hu1.symm hL1.symm
  exact h3.trans (hlink.trans (hRow j (span Z) (by omega) c.span_pos'))

set_option maxHeartbeats 1000000 in -- many linear-arithmetic side goals
/-- **A consecutive link.** -/
theorem mid_link (c : ChainCtx η Z P J K L) (hRow : RowProbeCapIndep η) {x y : ℕ × ℕ}
    {pre post : List (ℕ × ℕ)} (hL : L = pre ++ x :: y :: post) :
    TruncEq η.period.toNat (occUp P x η.period.toNat * occLow P y η.period.toNat)
      (rowCapProd η (span Z)) := by
  have hx : x ∈ L := by rw [hL]; simp
  have hy : y ∈ L := by rw [hL]; simp
  obtain ⟨hxy, hz⟩ := mid_hz c.disj c.ord hL
  obtain ⟨s, e, hb, G, rfl, hG1, hG2, hdiv, -, hU1, -, -⟩ := occ_profile c hx
  obtain ⟨s', e', hb', G', rfl, hG1', hG2', hdiv', hL1', -, -, -⟩ := occ_profile c hy
  have hle := hb.le
  have hle' := hb'.le
  have hlt : (e : ℕ) < s' := by simp only at hxy; omega
  obtain ⟨Pr, ε, h1, h2, hN, hmin⟩ := mid_numerator_data P c.prime L c.disj c.div c.comp hb hb' hlt
    hx hy hz
  have hNmem : Chain.win (Chain.moved L (jtFun P)) ((s : ℕ) + 1) ((s : ℕ) + 1)
      ((s' : ℕ) + 1 + ((e' : ℕ) - s' + 1) - 1 - ((s : ℕ) + 1)) ∈
        Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L := by
    rw [hL]; exact Chain.mem_chainList_mid _ _ _ _ _ _ _
  have hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) →
      (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark c.legal).x i) →
      (pivotSystemOfMark c.legal).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark c.legal).primeExt (cellSchur (η.compose Z)) := fun s hs hns => by
    have := c.flat s hs hns _ hNmem
    rwa [hN] at this
  obtain ⟨j, hvj, hjK, hlink⟩ := mid_numerator_link c.legal c.period2 c.conn c.occ.1 P hb hb' hlt
    hdiv hdiv' c.topJ c.top Pr h1 h2 ε hflat hmin G hG1 hG2 G' hG1' hG2'
  have h3 := TruncEq.mul hU1.symm hL1'.symm
  exact h3.trans (hlink.trans (hRow j (span Z) (by omega) c.span_pos'))

set_option maxHeartbeats 1000000 in -- many linear-arithmetic side goals
/-- **The right endpoint link.** -/
theorem last_link (c : ChainCtx η Z P J K L) (hRow : RowProbeCapIndep η) {x : ℕ × ℕ}
    {pre : List (ℕ × ℕ)} (hL : L = pre ++ [x]) :
    TruncEq η.period.toNat (occUp P x η.period.toNat * lowW P η.period.toNat)
      (rowCapProd η (span Z)) := by
  have hx : x ∈ L := by rw [hL]; simp
  obtain ⟨s, e, hb, G, rfl, hG1, hG2, hdiv, -, hU1, -, -⟩ := occ_profile c hx
  have hle := hb.le
  have hz := last_hz c.disj c.ord hL
  obtain ⟨Pr, ε, h1, h2, hN, hmin⟩ := last_numerator_data P c.prime L c.disj c.div c.comp hb hx hz
  have hpre : ∀ z ∈ pre, z.1 ≤ n + 1 := fun z hz' => by
    have hzL : z ∈ L := by rw [hL]; exact List.mem_append_left _ hz'
    obtain ⟨s2, e2, -, rfl⟩ := c.blocks z hzL
    have := e2.2
    simp only; omega
  have hNmem : Chain.win (Chain.moved L (jtFun P)) ((s : ℕ) + 1) ((s : ℕ) + 1)
      (n + 1 - ((s : ℕ) + 1)) ∈ Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L := by
    rw [hL]
    exact Chain.mem_chainList_last _ (n + 1) pre _ 0 (n + 1) (by omega) hpre
  have hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) →
      (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark c.legal).x i) →
      (pivotSystemOfMark c.legal).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark c.legal).primeExt (cellSchur (η.compose Z)) := fun s hs hns => by
    have := c.flat s hs hns _ hNmem
    rwa [hN] at this
  obtain ⟨j, hvj, hjK, hlink⟩ := last_numerator_link c.legal c.period2 c.conn c.occ.1 P hb hdiv
    c.cut1 c.topJ c.top Pr h1 h2 ε hflat hmin G hG1 hG2
  obtain ⟨hl1, -, -, -, -, -⟩ := parent_win c
  have h3 := TruncEq.mul hU1.symm hl1.symm
  exact h3.trans (hlink.trans (hRow j (span Z) (by omega) c.span_pos'))

end SkewRibbonPeriod
