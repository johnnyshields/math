-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeResponseAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeResponseAssembly.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeResponseAssembly.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeOutsideGeometry

/-!
# Actual chart response assembly

For `thm:ordinary-probes`, parent equality pairs the actual outside responses as a multiset.
The paired pivots determine the section grid. In the two-minimal-end case the two actual
response congruences identify the endpoint component words once the outer end collars agree.
-/

noncomputable section

namespace SkewPeriodComparison

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open SkewRibbonCoarsenings (IsCutSet ribbon)

private lemma pv_eq_of_inherited_component {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : Plan.IsRibbon V) {m : ℕ+} (hm : (m : ℕ) = span V)
    (hE : cellSchur (η.compose V) = cellSchur ω.E) :
    pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m := by
  have hωspan : span ω.E = ω.period.toNat + ω.width := by
    have h := hω.1.span_eq
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hηspan : span ω.E = span V * η.period.toNat + η.width := by
    have he := span_eq_of_cellSchur_eq hω.1.1 (hη.isConnectedSkew_compose hV.1) hE.symm
    have h := MarkedInner.span_compose hV.1 hη
    rw [← he, ← Int.toNat_of_nonneg hη.period_pos.le] at h
    exact_mod_cast h
  apply PNat.eq
  simpa only [pv_coe, PNat.one_coe, one_mul, periodPNat_coe, hm] using hωspan.symm.trans hηspan

private lemma probe_inherited_normalizer {ω η : MarkedInner} (hη : η.IsLegal)
    {V : Diagram} (hV : Plan.IsRibbon V) {m : ℕ+} {R : Finset ℕ}
    (hRV : MvPolynomial.map (Int.castRingHom ℚ) (ribbon m R) = cellSchur V)
    (hE : cellSchur (η.compose V) = cellSchur ω.E) :
    ∃ ν : Lambda, ν ≠ 0 ∧ IsBelow η.period.toNat ν ∧
      compositionMap η (probeMonicRibbon m R) = ν * cellSchur ω.E ∧
      probeMonicRibbon m R ∣ cellSchur V := by
  let ε : Lambda := (-1) ^ R.card
  have hG : probeMonicRibbon m R = ε * cellSchur V := by rw [probeMonicRibbon, hRV]
  have hε : IsSign ε := IsSign.neg_one.pow _
  have hεs : IsBelow η.period.toNat ε := hε.mem_supported' _
  refine ⟨ε * fullNormalizer η V, mul_ne_zero hε.ne_zero'
    (SkewRibbonPeriod.fullNormalizer_ne_zero hη V),
    Subalgebra.mul_mem _ hεs (SkewRibbonPeriod.fullNormalizer_mem_supported hη V), ?_, ?_⟩
  · have he : compositionMap η ε = ε := by simp [ε]
    rw [hG, map_mul, he, compositionMap_cellSchur hη hV.1, hE, mul_assoc]
  · refine ⟨ε, ?_⟩
    rw [hG, mul_comm ε (cellSchur V), mul_assoc, hε.mul_self, mul_one]

/-- A matched actual pivot with both diagonal lengths above their component spans gives one
positive integral section increment, common to the two charts. -/
theorem probe_section_grid_of_same_pivot {p q m i j : ℕ+} {w u a b : ℕ} {d : ℤ}
    (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d) (hb : 0 < b)
    (hp : (p : ℤ) = a * d) (hq : (q : ℤ) = b * d)
    (hbase : pv p w 1 = pv q u m) (hpivot : pv p w i = pv q u j)
    (hi : 1 < i) :
    ∃ k : ℕ, 0 < k ∧ (i : ℕ) = 1 + b * k ∧ (j : ℕ) = (m : ℕ) + a * k := by
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have hbase' : (p : ℤ) + w = (m : ℤ) * (q : ℤ) + u := by
    exact_mod_cast (show (p : ℕ) + w = (m : ℕ) * (q : ℕ) + u by
      simpa only [pv_coe, PNat.one_coe, one_mul] using congrArg PNat.val hbase)
  have hpivot' : (i : ℤ) * (p : ℤ) + w = (j : ℤ) * (q : ℤ) + u := by
    exact_mod_cast (show (i : ℕ) * (p : ℕ) + w = (j : ℕ) * (q : ℕ) + u by
      simpa only [pv_coe] using congrArg PNat.val hpivot)
  have hgrid : (a * d) * ((i : ℤ) - 1) = (b * d) * ((j : ℤ) - (m : ℤ)) := by
    rw [← hp, ← hq]
    linear_combination hpivot' - hbase'
  obtain ⟨k, hik, hjk⟩ := section_grid hcop hbZ.ne' hd hgrid
  have hiZ : (2 : ℤ) ≤ (i : ℤ) := by
    have hi' : 1 < (i : ℕ) := hi
    exact_mod_cast (show 2 ≤ (i : ℕ) by omega)
  have hk : 1 ≤ k := section_increment_pos hbZ (hik ▸ hiZ)
  have hK : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  refine ⟨k.toNat, by omega, ?_, ?_⟩
  · exact_mod_cast (show (i : ℤ) = 1 + (b : ℤ) * (k.toNat : ℤ) by rw [hK]; exact hik)
  · exact_mod_cast (show (j : ℤ) = (m : ℤ) + (a : ℤ) * (k.toNat : ℤ) by rw [hK]; exact hjk)

private lemma probe_inherited_span_lt {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {m : ℕ+} {a b : ℕ} {d : ℤ} (hd : 0 < d) (hb : 2 ≤ b)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m) :
    (m : ℕ) < a := by
  have he : (periodPNat ω hω : ℤ) + ω.width =
      (m : ℤ) * (periodPNat η hη : ℤ) + η.width := by
    exact_mod_cast (show ((periodPNat ω hω : ℕ+) : ℕ) + ω.width =
        (m : ℕ) * (periodPNat η hη : ℕ) + η.width by
      simpa only [pv_coe, PNat.one_coe, one_mul] using congrArg PNat.val hL)
  have hw : (ω.width : ℤ) < (periodPNat ω hω : ℤ) := by
    have h : ω.width < ((periodPNat ω hω : ℕ+) : ℕ) := hω.span_W_lt
    exact_mod_cast h
  rw [hp, hq] at he
  rw [hp] at hw
  have hm := selected_span_lt hd (by exact_mod_cast hb : (2 : ℤ) ≤ b)
    (Int.natCast_nonneg η.width) hw (Int.natCast_nonneg (m : ℕ)) he.symm
  exact_mod_cast hm

private def responseSource {D : Diagram} {n : ℕ} (B : ProbeOutsideBoard D n) (i : Fin n) : ℤ :=
  (OutsideDeterminant.zetaSet B.profile \ OutsideDeterminant.xiSet B.profile).orderEmbOfFin
    B.source_count i

private def responseSink {D : Diagram} {n : ℕ} (B : ProbeOutsideBoard D n) (i : Fin n) : ℤ :=
  (OutsideDeterminant.xiSet B.profile \ OutsideDeterminant.zetaSet B.profile).orderEmbOfFin
    B.sink_count i

private def responseStripCuts (T : Finset ℤ) (c r : ℤ) : Finset ℕ :=
  (OutsideDeterminant.innerCuts T c r).image (fun x => (x - c).toNat)

private lemma responseStripCuts_first (T : Finset ℤ) {c s r : ℤ} {m : ℕ}
    (hs : s - c = (m : ℤ)) (hr : s ≤ r) :
    responseStripCuts T c r ∩ Ioo 0 m = responseStripCuts T c s := by
  ext k
  simp only [responseStripCuts, OutsideDeterminant.innerCuts, mem_inter, mem_Ioo, mem_image,
    mem_filter]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, -, hk⟩
    exact ⟨x, ⟨hx.1, hx.2.1, by omega⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx.1, hx.2.1, by omega⟩, rfl⟩, by omega, by omega⟩

private lemma responseStripCuts_last (T : Finset ℤ) {c s r : ℤ} {a m : ℕ}
    (hs : s - c = (a : ℤ)) (hr : r - s = (m : ℤ)) :
    responseStripCuts T c r ∩ Ioo a (a + m) =
      (responseStripCuts T s r).image (a + ·) := by
  ext k
  simp only [responseStripCuts, OutsideDeterminant.innerCuts, mem_inter, mem_Ioo, mem_image,
    mem_filter]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hl, -⟩
    exact ⟨(x - s).toNat, ⟨x, ⟨hx.1, by omega, hx.2.2⟩, rfl⟩, by omega⟩
  · rintro ⟨i, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨x, ⟨hx.1, by omega, hx.2.2⟩, by omega⟩, by omega, by omega⟩

private lemma strip_eq_component_cuts {V : Diagram} (hV : Plan.IsRibbon V)
    {m : ℕ+} (hm : (m : ℕ) = span V) {R : Finset ℕ}
    (hRV : MvPolynomial.map (Int.castRingHom ℚ) (ribbon m R) = cellSchur V)
    (T : Finset ℤ) {c r : ℤ}
    (he : OutsideDeterminant.stripSchur CornerGluing.hh T c r = cellSchur V) :
    r - c = (m : ℤ) ∧ IsCutSet m (responseStripCuts T c r) ∧
      ribbon m (responseStripCuts T c r) = ribbon m R := by
  have hprime := (irreducible_cellSchur_connected hV.1).prime
  have hcr : c < r := by
    rcases lt_trichotomy c r with h | rfl | h
    · exact h
    · rw [OutsideDeterminant.stripSchur_self, CornerGluing.hh_zero] at he
      exact (hprime.not_isUnit (he ▸ isUnit_one)).elim
    · rw [OutsideDeterminant.stripSchur_of_lt CornerGluing.hh
        (fun _ h => CornerGluing.hh_of_neg h) _ h] at he
      exact (hprime.ne_zero he.symm).elim
  obtain ⟨s, Q, -, hQlen, -, hQ⟩ := OutsideDeterminant.stripSchur_eq_cellSchur T hcr
  have hSQ : cellSchur Q.cells = cellSchur V := by
    rw [skewCellSchur_eq_corner Q.isSkew_cells, hQ, he]
  have hspan := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells hV.1 hSQ
  have hlen : r - c = (m : ℤ) := by
    have h := CornerGluing.span_eq_of_isConnectedSkew Q.isConnectedSkew_cells
    rw [Q.minContent_cells, Q.maxContent_cells] at h
    have h' : (CornerGluing.span Q.cells : ℕ) = span V := hspan
    rw [h', ← hm] at h
    omega
  let S := responseStripCuts T c r
  have hS : IsCutSet m S := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨-, hl, hr⟩ := mem_filter.mp hx
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hmonic := probe_strip_eq_monic T hcr
  change OutsideDeterminant.stripSchur CornerGluing.hh T c r =
    (-1 : Lambda) ^ S.card * probeMonicRibbon (r - c).toNat S at hmonic
  have hNat : (r - c).toNat = (m : ℕ) := by omega
  rw [hNat, probeMonicRibbon, ← mul_assoc, ← pow_add, ← two_mul, pow_mul] at hmonic
  simp only [neg_one_sq, one_pow, one_mul] at hmonic
  refine ⟨hlen, hS, MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  exact hmonic.symm.trans (he.trans hRV.symm)

lemma literal_end_cuts_of_relative {D V : Diagram} {t a : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) (ht : 0 < t)
    (hb : ∀ i j : Fin (t + 1), (j : ℕ) + 1 = i → B.entry i j = cellSchur V)
    (hV : Plan.IsRibbon V) {m : ℕ+} (hm : (m : ℕ) = span V) (hma : (m : ℕ) < a)
    {R : Finset ℕ} (hR : IsCutSet m R)
    (hRV : MvPolynomial.map (Int.castRingHom ℚ) (ribbon m R) = cellSchur V)
    (hl : (B.length 0 : ℕ) = a + (m : ℕ))
    (hr : (B.length (Fin.last t) : ℕ) = a + (m : ℕ))
    (houtL : B.cuts 0 ∩ Ioo 0 (m : ℕ) = R)
    (houtR : B.cuts (Fin.last t) ∩ Ioo a (a + (m : ℕ)) = R.image (a + ·))
    (hrel : probeMonicRibbon m R ∣ B.diagonal 0 - B.diagonal (Fin.last t)) :
    B.cuts 0 ∩ Ioo a (a + (m : ℕ)) = R.image (a + ·) ∧
      B.cuts (Fin.last t) ∩ Ioo 0 (m : ℕ) = R := by
  let jf : Fin t := ⟨0, ht⟩
  let jt : Fin t := ⟨t - 1, by omega⟩
  have hfj : jf.castSucc = (0 : Fin (t + 1)) := Fin.ext rfl
  have htj : jt.succ = Fin.last t := Fin.ext (by simp [jt]; omega)
  let T := OutsideDeterminant.xiSet B.profile ∩ OutsideDeterminant.zetaSet B.profile
  let cL := responseSource B 0
  let sL := responseSource B jf.succ
  let rL := responseSink B 0
  let cR := responseSource B (Fin.last t)
  let sR := responseSink B jt.castSucc
  let rR := responseSink B (Fin.last t)
  have heL : OutsideDeterminant.stripSchur CornerGluing.hh T sL rL = cellSchur V := by
    have he := hb jf.succ jf.castSucc rfl
    rw [hfj] at he
    exact he
  have heR : OutsideDeterminant.stripSchur CornerGluing.hh T cR sR = cellSchur V := by
    have he := hb jt.succ jt.castSucc rfl
    rw [htj] at he
    exact he
  obtain ⟨hlowL, hVL, hVLf⟩ := strip_eq_component_cuts hV hm hRV T heL
  obtain ⟨hlowR, hVR, hVRf⟩ := strip_eq_component_cuts hV hm hRV T heR
  have hlenL : rL - cL = (a : ℤ) + (m : ℤ) := by
    have he : (B.length 0 : ℤ) = rL - cL := B.length_eq 0
    exact_mod_cast (by omega : rL - cL = (a : ℤ) + (m : ℤ))
  have hlenR : rR - cR = (a : ℤ) + (m : ℤ) := by
    have he : (B.length (Fin.last t) : ℤ) = rR - cR := B.length_eq _
    exact_mod_cast (by omega : rR - cR = (a : ℤ) + (m : ℤ))
  have hcL : B.cuts 0 = responseStripCuts T cL rL := B.cuts_eq 0
  have hcR : B.cuts (Fin.last t) = responseStripCuts T cR rR := B.cuts_eq _
  have hiL : B.cuts 0 ∩ Ioo a (a + (m : ℕ)) = (responseStripCuts T sL rL).image (a + ·) := by
    rw [hcL]
    exact responseStripCuts_last T (by omega) hlowL
  have hiR : B.cuts (Fin.last t) ∩ Ioo 0 (m : ℕ) = responseStripCuts T cR sR := by
    rw [hcR]
    exact responseStripCuts_first T hlowR (by omega)
  have hA : IsCutSet (a + (m : ℕ)) (B.cuts 0) := hl ▸ B.cuts_valid 0
  have hC : IsCutSet (a + (m : ℕ)) (B.cuts (Fin.last t)) := hr ▸ B.cuts_valid _
  have hrelative : probeMonicRibbon m R ∣
      probeMonicRibbon (a + (m : ℕ)) (B.cuts 0) -
        probeMonicRibbon (a + (m : ℕ)) (B.cuts (Fin.last t)) := by
    simpa only [ProbeOutsideBoard.diagonal, hl, hr] using hrel
  obtain ⟨hL, hR'⟩ := two_minimal_endpoint_words_of_ribbon m.pos hma hA hC hR hVL hVR
    houtL hiL hiR houtR hVLf hVRf hrelative
  exact ⟨hiL.trans (congrArg (Finset.image (a + ·)) hL), hiR.trans hR'⟩

private lemma source_index_step_unique {b x k : ℕ} (hb : 0 < b)
    (h : x = 1 + b * k) : (x - 1) / b = k := by
  rw [h, Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_div_cancel _ hb]

private lemma fine_index_step_unique {a m y k : ℕ} (ha : 0 < a)
    (h : y = m + a * k) : (y - m) / a = k := by
  rw [h, Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_div_cancel _ ha]

lemma probe_grid_index_inventory {D E : Diagram} {nω nη a b m : ℕ}
    (Bω : ProbeOutsideBoard D nω) (Bη : ProbeOutsideBoard E nη) (ha : 0 < a) (hb : 0 < b)
    (h : Multiset.Rel (fun i j => ∃ k : ℕ, 0 < k ∧ (Bω.length i : ℕ) = 1 + b * k ∧
      (Bη.length j : ℕ) = m + a * k)
      (Finset.univ : Finset (Fin nω)).val (Finset.univ : Finset (Fin nη)).val) :
    (Finset.univ : Finset (Fin nω)).val.map (fun i => ((Bω.length i : ℕ) - 1) / b) =
      (Finset.univ : Finset (Fin nη)).val.map (fun j => ((Bη.length j : ℕ) - m) / a) ∧
    ∃ K : ℕ, nω ≤ K ∧ nη ≤ K ∧
      K = ∑ i : Fin nω, ((Bω.length i : ℕ) - 1) / b ∧
      K = ∑ j : Fin nη, ((Bη.length j : ℕ) - m) / a := by
  have hi := Multiset.rel_eq.mp (Multiset.rel_map.mpr (h.mono (by
    intro i _ j _ hij
    obtain ⟨k, -, hi, hj⟩ := hij
    exact (source_index_step_unique hb hi).trans (fine_index_step_unique ha hj).symm)) :
      Multiset.Rel (· = ·)
        ((Finset.univ : Finset (Fin nω)).val.map (fun i => ((Bω.length i : ℕ) - 1) / b))
        ((Finset.univ : Finset (Fin nη)).val.map (fun j => ((Bη.length j : ℕ) - m) / a)))
  have hcard := Multiset.card_eq_card_of_rel h
  have hcount : nω = nη := by simpa using hcard
  let K := ∑ i : Fin nω, ((Bω.length i : ℕ) - 1) / b
  have h1 : (∑ _i : Fin nω, (1 : ℕ)) ≤ K := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨j, -, k, hk, he, -⟩ := Multiset.exists_mem_of_rel_of_mem h
      (show i ∈ (Finset.univ : Finset (Fin nω)).val from Finset.mem_univ i)
    rw [source_index_step_unique hb he]
    exact hk
  have hbound : nω ≤ K := by simpa using h1
  exact ⟨hi, K, hbound, hcount ▸ hbound, rfl, congrArg Multiset.sum hi⟩

/-- The actual source and fine charts admit positively spaced outside responses matched as a
multiset. If both fine endpoints are minimal, the relative congruence holds; when the independent
outer end collars are the common reference word, the two inner endpoint words equal it literally.
The reference is a cut presentation of the actual inherited component function.
-/
theorem probe_responses_and_endpoint_words {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {a b : ℕ} {d : ℤ} (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d) (hb : 2 ≤ b)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    {D E V : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (hV : Plan.IsRibbon V)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hDpos : 0 < (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card)
    (hEpos : 0 < (CornerGluing.edgeComponents (CornerGluing.diagramInterior E)).card)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior E),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose E))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {m : ℕ+} (hm : (m : ℕ) = span V) {R : Finset ℕ} (hR : IsCutSet m R)
    (hRV : MvPolynomial.map (Int.castRingHom ℚ) (ribbon m R) = cellSchur V) :
    let tω := (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card
    let tη := (CornerGluing.edgeComponents (CornerGluing.diagramInterior E)).card
    ∃ (Bω : ProbeOutsideBoard D (tω + 1)) (Bη : ProbeOutsideBoard E (tη + 1)),
      Multiset.Rel
        (fun i j =>
          (∃ k : ℕ, 0 < k ∧ (Bω.length i : ℕ) = 1 + b * k ∧
            (Bη.length j : ℕ) = (m : ℕ) + a * k) ∧
          cellSchur ω.E ∣ ooGamma ω hω (Bω.length i) * compositionMap η (Bη.diagonal j) -
            ooGamma η hη (Bη.length j) * compositionMap ω (Bω.diagonal i))
        (Finset.univ : Finset (Fin (tω + 1))).val (Finset.univ : Finset (Fin (tη + 1))).val ∧
      ((Finset.univ : Finset (Fin (tω + 1))).val.map (fun i => ((Bω.length i : ℕ) - 1) / b) =
        (Finset.univ : Finset (Fin (tη + 1))).val.map (fun j => ((Bη.length j : ℕ) - m) / a) ∧
        ∃ K : ℕ, tω + 1 ≤ K ∧ tη + 1 ≤ K ∧
          K = ∑ i : Fin (tω + 1), ((Bω.length i : ℕ) - 1) / b ∧
          K = ∑ j : Fin (tη + 1), ((Bη.length j : ℕ) - m) / a) ∧
      ((Bη.length 0 : ℕ) = a + (m : ℕ) →
        (Bη.length (Fin.last tη) : ℕ) = a + (m : ℕ) →
        (probeMonicRibbon m R ∣ Bη.diagonal 0 - Bη.diagonal (Fin.last tη)) ∧
        (Bη.cuts 0 ∩ Ioo 0 (m : ℕ) = R →
          Bη.cuts (Fin.last tη) ∩ Ioo a (a + (m : ℕ)) = R.image (a + ·) →
          Bη.cuts 0 ∩ Ioo a (a + (m : ℕ)) = R.image (a + ·) ∧
            Bη.cuts (Fin.last tη) ∩ Ioo 0 (m : ℕ) = R)) := by
  intro tω tη
  obtain ⟨Bω, hbω, hlenω⟩ := ProbeOutsideGeometry.exists_source_board_of_discrete hD hdis hDpos
  obtain ⟨Bη, hbη, hlenη⟩ :=
    ProbeOutsideGeometry.exists_fine_board_of_uniform_ribbons hE hV hcomp hEpos
  have hlenη' (i : Fin (tη + 1)) : m < Bη.length i := by
    change (m : ℕ) < (Bη.length i : ℕ)
    rw [hm]
    exact hlenη i
  have hL := pv_eq_of_inherited_component hω hη hV hm hinner
  have hma := probe_inherited_span_lt hω hη hd hb hp hq hL
  obtain ⟨ν, hν0, hν, hG, hGdvd⟩ := probe_inherited_normalizer hη hV hRV hinner
  have hdvdω (i j : Fin (tω + 1)) (h : (j : ℕ) + 1 = i) : X 1 ∣ Bω.entry i j := by
    rw [hbω i j h]
  have hdvdη (i j : Fin (tη + 1)) (h : (j : ℕ) + 1 = i) :
      probeMonicRibbon m R ∣ Bη.entry i j := by
    rw [hbη i j h]
    exact hGdvd
  have hmatch := probe_outside_response_matching hω hη hL Bω Bη hparent hG
    hdvdω hdvdη hlenω hlenη'
  have hgrid : Multiset.Rel
      (fun i j =>
        (∃ k : ℕ, 0 < k ∧ (Bω.length i : ℕ) = 1 + b * k ∧
          (Bη.length j : ℕ) = (m : ℕ) + a * k) ∧
        cellSchur ω.E ∣ ooGamma ω hω (Bω.length i) * compositionMap η (Bη.diagonal j) -
          ooGamma η hη (Bη.length j) * compositionMap ω (Bω.diagonal i))
      (Finset.univ : Finset (Fin (tω + 1))).val (Finset.univ : Finset (Fin (tη + 1))).val :=
    hmatch.mono fun i _ j _ hij =>
      ⟨probe_section_grid_of_same_pivot hcop hd (by omega) hp hq hL hij.1 (hlenω i), hij.2⟩
  have hinv := probe_grid_index_inventory Bω Bη (lt_of_le_of_lt m.pos.le hma) (by omega)
    (hgrid.mono fun _ _ _ _ hij => hij.1)
  refine ⟨Bω, Bη, hgrid, hinv, ?_⟩
  · intro hl hr
    have hrel := probe_two_minimal_relative_dvd_of_parents hω hη hoω hoη hcop hd hp hq hL Bω Bη
      hparent hR hν0 hν hG hdvdω hdvdη hlenω hlenη' 0 (Fin.last tη) hl hr
    exact ⟨hrel, fun hL' hR' =>
      literal_end_cuts_of_relative Bη hEpos hbη hV hm hma hR hRV hl hr hL' hR' hrel⟩

end SkewPeriodComparison
