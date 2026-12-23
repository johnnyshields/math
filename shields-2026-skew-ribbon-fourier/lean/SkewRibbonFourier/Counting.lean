/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Setting
import SkewRibbonCoarsenings.DepthDefs
import SkewRibbonCoarsenings.Seam
import SkewRibbonCoarsenings.Unsigned

/-!
# From equal inventories to the spectral data

Formalizes `shields-2026-skew-ribbon-fourier.tex`, sections `sec:marked-gaps` (`eq:pairs`,
`prop:spectral-support`) and `sec:frequencies` (`eq:discrepancy`, `ex:period`, the corollary after
`prop:orientation`).

Equal inventories `G N F = G N H` give equal ordinary coefficients (`mult`) at every partition,
hence the two-block equality `eq:pairs` and the three-block equality; the siblings turn these into
the oddness, disjointness and functional equation of the cut differences.  The polarized
correlation `corr` of `SpectralData` follows from the functional equation by summing it over one
variable (`spectralData_of_G_eq`).  `gapCount3` counts the gaps of the three-part coarsenings;
`gapCount3_add` is the counting identity of `prop:spectral-support`, and `corr_iff_gapCount3`
identifies the equality of folded counts with the vanishing of the polarized correlation.
`discrepancy_identity` is `eq:discrepancy`.  `converse_inventory` and `spectralData_converse_pair`
give the ribbons of the corollary after `prop:orientation`, a nonvacuous instance of the spectral
data.  The `period_*` theorems formalize the weight-15 pair of `ex:period` (equality through three
parts, the supports of the cut differences, and the absence of inner weights `3` and `5`).

**Differs from the paper's route.** The paper reaches `corr` by the counting identity and the
Fourier transform.  Here `corr` is derived from `fe` directly (`corr_of_fe`); the counting identity
and its equivalence with `corr` are proved separately and do not feed the headline.  The
statements about Fourier supports of `prop:spectral-support` are not formalized in this module.
Sorry-free.
-/

namespace SkewRibbonFourier

open SkewRibbonCoarsenings Finset

section Headline

variable {N : ℕ} [NeZero N] {F H : Finset ℕ}

/-- Equal inventories give equal ordinary coefficients at every partition of `N` into at most
three positive parts. -/
theorem eqThroughThree_of_G_eq (hF : IsCutSet N F) (hH : IsCutSet N H) (hG : G N F = G N H) :
    EqThroughThree N F H := by
  intro lam hlam
  obtain ⟨hpos, hsum, _⟩ := hlam
  have := (G_eq_iff_mult (Nat.pos_of_ne_zero (NeZero.ne N)) hF hH).mp hG
    ⟨lam, fun {i} hi => hpos i hi, hsum⟩
  exact this

/-- Equal inventories give the two-block equality of `eq:pairs`. -/
theorem twoBlockEq_of_G_eq (hF : IsCutSet N F) (hH : IsCutSet N H) (hG : G N F = G N H) :
    TwoBlockEq N F H := by
  intro p q hp hq hpq
  refine eqThroughThree_of_G_eq hF hH hG {p, q} ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    omega
  · simpa using hpq
  · simp

/-- `eq:pairs`: equal two-part inventories give `c_i + c_{-i} = f_i + f_{-i}`. -/
theorem pairs_of_G_eq (hF : IsCutSet N F) (hH : IsCutSet N H) (hG : G N F = G N H)
    (x : ZMod N) :
    cutInd N F x + cutInd N F (-x) = cutInd N H x + cutInd N H (-x) :=
  tau_eq_of_twoBlockEq (Nat.pos_of_ne_zero (NeZero.ne N)) hF hH
    (twoBlockEq_of_G_eq hF hH hG) x

/-- **Differs from the paper's route.** The polarized correlation
`∑_i (a_i b_{i+t} + b_i a_{i+t}) = 0` follows from the functional equation of an odd pair: put
`y = t` in `fe`, sum over `x`, and use that odd functions have sum zero.  The paper obtains it from
the equality of folded gap counts. -/
theorem corr_of_fe {a b : ZMod N → ℤ} (ha : IsOdd a) (hb : IsOdd b) (hfe : FEq b a)
    (t : ZMod N) : ∑ i, (a i * b (i + t) + b i * a (i + t)) = 0 := by
  have sum_odd : ∀ g : ZMod N → ℤ, IsOdd g → ∑ i, g i = 0 := by
    intro g hg
    have h1 : ∑ i, g (-i) = ∑ i, g i := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
    have h2 : ∑ i, g (-i) = -∑ i, g i := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => hg i
    linarith
  have shift : ∀ g : ZMod N → ℤ, ∑ i, g (i + t) = ∑ i, g i := fun g =>
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  have hsum : ∑ i, (b i * a t + a i * b t) =
      ∑ i, (b (i + t) * (a i + a t) + a (i + t) * (b i + b t)) :=
    Finset.sum_congr rfl (fun i _ => hfe i t)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_odd b hb,
    sum_odd a ha] at hsum
  have e : ∀ i, b (i + t) * (a i + a t) + a (i + t) * (b i + b t) =
      (a i * b (i + t) + b i * a (i + t)) + a t * b (i + t) + b t * a (i + t) := by
    intro i; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, shift b, shift a, sum_odd a ha,
    sum_odd b hb] at hsum
  rw [Finset.sum_add_distrib]
  linarith

omit [NeZero N] in
/-- Agreement through three parts gives the two-block equality of `eq:pairs`. -/
theorem twoBlockEq_of_eqThroughThree (h : EqThroughThree N F H) : TwoBlockEq N F H := by
  intro p q hp hq hpq
  refine h {p, q} ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    omega
  · simpa using hpq
  · simp

/-- `eq:pairs`, `prop:spectral-support`: agreement through three parts gives the spectral data of
the cut differences `a = c - f`, `b = c - f*`. -/
theorem spectralData_of_eqThroughThree (hF : IsCutSet N F) (hH : IsCutSet N H)
    (h3 : EqThroughThree N F H) : SpectralData N (vFun N F H) (uFun N F H) := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2 := twoBlockEq_of_eqThroughThree h3
  have htau := tau_eq_of_twoBlockEq hn hF hH h2
  have hfe : FEq (uFun N F H) (vFun N F H) := (eqThroughThree_iff_fe hn hF hH h2).mp h3
  have hv := vFun_odd htau
  have hu := uFun_odd htau
  exact ⟨hv, hu, fun x => by rw [mul_comm]; exact uFun_mul_vFun htau x,
    corr_of_fe hv hu hfe, hfe⟩

/-- `eq:pairs`, `prop:spectral-support`: equal inventories give the spectral data of the cut
differences `a = c - f`, `b = c - f*`. -/
theorem spectralData_of_G_eq (hF : IsCutSet N F) (hH : IsCutSet N H) (hG : G N F = G N H) :
    SpectralData N (vFun N F H) (uFun N F H) :=
  spectralData_of_eqThroughThree hF hH (eqThroughThree_of_G_eq hF hH hG)

end Headline

section NonVanishing

set_option linter.unusedSectionVars false

variable {N : ℕ} [NeZero N] {F H : Finset ℕ}

omit [NeZero N] in
theorem cutInd_natCast_eq_one {S : Finset ℕ} (hS : IsCutSet N S) {n : ℕ} (hn : n ∈ S) :
    cutInd N S (n : ZMod N) = 1 := by
  have := Finset.mem_Ioo.mp (hS hn)
  rw [cutInd_natCast this.2]
  simp [hn]

omit [NeZero N] in
/-- `a = c - f` vanishes exactly when the two cut sets coincide. -/
theorem vFun_eq_zero_iff (hF : IsCutSet N F) (hH : IsCutSet N H) :
    vFun N F H = 0 ↔ H = F := by
  constructor
  · intro h
    have key : ∀ {S T : Finset ℕ}, IsCutSet N S → IsCutSet N T →
        (∀ x, cutInd N S x = cutInd N T x) → ∀ n ∈ S, n ∈ T := by
      intro S T hS hT hST n hn
      have h1 := hST (n : ZMod N)
      rw [cutInd_natCast_eq_one hS hn] at h1
      have hlt := (Finset.mem_Ioo.mp (hS hn)).2
      rw [cutInd_natCast hlt] at h1
      by_contra hnT
      simp [hnT] at h1
    have hv : ∀ x, cutInd N F x = cutInd N H x := fun x => by
      have := congrFun h x
      simp only [vFun, Pi.zero_apply] at this
      linarith
    ext n
    exact ⟨fun hn => key hH hF (fun x => (hv x).symm) n hn, fun hn => key hF hH hv n hn⟩
  · rintro rfl
    funext x
    simp [vFun]

/-- `b = c - f*` vanishes exactly when `f` is the reversal of `c`. -/
theorem uFun_eq_zero_iff (hF : IsCutSet N F) (hH : IsCutSet N H) :
    uFun N F H = 0 ↔ H = revCuts N F := by
  constructor
  · intro h
    have hu : ∀ x, cutInd N F x = cutInd N H (-x) := fun x => by
      have := congrFun h x
      simp only [uFun, Pi.zero_apply] at this
      linarith
    ext n
    rw [revCuts_mem]
    constructor
    · intro hn
      have hn' := Finset.mem_Ioo.mp (hH hn)
      refine ⟨N - n, ?_, by omega⟩
      have h1 := hu ((N - n : ℕ) : ZMod N)
      rw [neg_natCast_eq (by omega), show N - (N - n) = n by omega,
        cutInd_natCast_eq_one hH hn] at h1
      rw [cutInd_natCast (by omega)] at h1
      by_contra hc
      simp [hc] at h1
    · rintro ⟨y, hy, rfl⟩
      have hy' := Finset.mem_Ioo.mp (hF hy)
      have h1 := hu (y : ZMod N)
      rw [cutInd_natCast_eq_one hF hy, neg_natCast_eq hy'.2.le,
        cutInd_natCast (by omega)] at h1
      by_contra hc
      simp [hc] at h1
  · rintro rfl
    funext x
    simp only [uFun, Pi.zero_apply]
    by_cases hx : x = 0
    · subst hx
      simp [cutInd_zero hF, cutInd_zero hH]
    · unfold cutInd
      have : NeZero x := ⟨hx⟩
      have hxv : 0 < x.val := (ZMod.val_pos).mpr hx
      have hxl := ZMod.val_lt x
      rw [ZMod.val_neg_of_ne_zero x]
      have : (N - x.val ∈ revCuts N F) ↔ x.val ∈ F := by
        rw [revCuts_mem]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have := Finset.mem_Ioo.mp (hF hy)
          have : y = x.val := by omega
          rwa [← this]
        · intro hm
          have := Finset.mem_Ioo.mp (hF hm)
          exact ⟨x.val, hm, rfl⟩
      by_cases hm : x.val ∈ F
      · simp [hm, this.mpr hm]
      · simp [hm, mt this.mp hm]

omit [NeZero N] in
/-- The cut difference `a = c - f` is nonzero exactly when `H ≠ F`. -/
theorem vFun_ne_zero_iff (hF : IsCutSet N F) (hH : IsCutSet N H) :
    vFun N F H ≠ 0 ↔ H ≠ F :=
  not_congr (vFun_eq_zero_iff hF hH)

/-- The cut difference `b = c - f*` is nonzero exactly when `H ≠ F*`. -/
theorem uFun_ne_zero_iff (hF : IsCutSet N F) (hH : IsCutSet N H) :
    uFun N F H ≠ 0 ↔ H ≠ revCuts N F :=
  not_congr (uFun_eq_zero_iff hF hH)

end NonVanishing

section GapCount

open SkewRibbonCoarsenings Finset

/-- The block lengths of the coarsening that retains two cuts `p < q`. -/
theorem gaps_pair {N p q : ℕ} (hpq : p < q) (hqN : q < N) :
    gaps N {p, q} = {N - q, p, q - p} := by
  unfold gaps
  have h1 : N ∉ ({p, q} : Finset ℕ) := by simp; omega
  have h2 : p ∉ ({q} : Finset ℕ) := by simp; omega
  rw [Finset.insert_val_of_notMem h1, Finset.insert_val_of_notMem h2]
  simp only [Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton]
  have e1 : ((({p, q} : Finset ℕ).filter (· < N)).sup id) = q := by
    have : ({p, q} : Finset ℕ).filter (· < N) = {p, q} := by
      ext x; simp; omega
    rw [this]; simp [Finset.sup_insert]; omega
  have e2 : ((({p, q} : Finset ℕ).filter (· < p)).sup id) = 0 := by
    have : ({p, q} : Finset ℕ).filter (· < p) = ∅ := by
      ext x; simp; omega
    rw [this]; simp
  have e3 : ((({p, q} : Finset ℕ).filter (· < q)).sup id) = p := by
    have : ({p, q} : Finset ℕ).filter (· < q) = {p} := by
      ext x; simp; omega
    rw [this]; simp
  rw [e1, e2, e3]
  simp

/-- The number of occurrences of a gap of length `t` over all three-part coarsenings of the ribbon
with cut set `F` (the retained cut sets are the `2`-element subsets of `F`), each occurrence
counted separately.  This is `L_c(t)` of `prop:spectral-support`. -/
def gapCount3 (N : ℕ) (F : Finset ℕ) (t : ℕ) : ℕ :=
  ∑ T ∈ F.powersetCard 2, (gaps N T).count t

/-- The `2`-element subsets of `F` are the pairs `{p, q}` with `p < q` in `F`. -/
theorem powersetCard_two_eq_image (F : Finset ℕ) :
    F.powersetCard 2 =
      ((F ×ˢ F).filter fun x => x.1 < x.2).image fun x => ({x.1, x.2} : Finset ℕ) := by
  ext T
  simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨hTF, hc⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    have hx : x ∈ F := hTF (by simp)
    have hy : y ∈ F := hTF (by simp)
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨(x, y), ⟨⟨hx, hy⟩, h⟩, rfl⟩
    · exact ⟨(y, x), ⟨⟨hy, hx⟩, h⟩, Finset.pair_comm _ _⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, h⟩, rfl⟩
    refine ⟨?_, Finset.card_pair (ne_of_lt h)⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

/-- `gapCount3` as a sum over ordered pairs of cuts `p < q`: the three gaps of the coarsening
retaining them have lengths `p`, `q - p`, `N - q`. -/
theorem gapCount3_eq_pairs {N : ℕ} {F : Finset ℕ} (hF : IsCutSet N F) (t : ℕ) :
    gapCount3 N F t = ∑ p ∈ F, ∑ q ∈ F, if p < q then
      ((if N - q = t then 1 else 0) + (if p = t then 1 else 0) + (if q - p = t then 1 else 0))
        else 0 := by
  unfold gapCount3
  rw [powersetCard_two_eq_image, Finset.sum_image]
  · rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    by_cases h : p < q
    · simp only [h, ↓reduceIte]
      have hp' := Finset.mem_Ioo.mp (hF hp)
      have hq' := Finset.mem_Ioo.mp (hF hq)
      rw [gaps_pair h hq'.2]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte]
  · rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq hpq'
    have heq' : ({p, q} : Finset ℕ) = {p', q'} := heq
    have a : p ∈ ({p', q'} : Finset ℕ) := heq' ▸ by simp
    have b : q ∈ ({p', q'} : Finset ℕ) := heq' ▸ by simp
    have c : p' ∈ ({p, q} : Finset ℕ) := heq'.symm ▸ by simp
    have d : q' ∈ ({p, q} : Finset ℕ) := heq'.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at a b c d
    simp only [Prod.mk.injEq]
    omega

/-- The first, last and middle gaps of `gapCount3`, counted separately (proof of
`prop:spectral-support`): a cut at `t` gives a first gap `t` for each later cut, a cut at `N - t`
gives a last gap `t` for each earlier cut, and the middle gaps are the pairs at ordinary
distance `t`. -/
theorem gapCount3_eq {N : ℕ} {F : Finset ℕ} (hF : IsCutSet N F) (t : ℕ) :
    gapCount3 N F t =
      (if t ∈ F then (F.filter (t < ·)).card else 0) +
      (if N - t ∈ F then (F.filter (· < N - t)).card else 0) +
      ∑ p ∈ F, ∑ q ∈ F, if p < q ∧ q - p = t then 1 else 0 := by
  rw [gapCount3_eq_pairs hF]
  have hpt : ∀ p q : ℕ, (if p < q then
      ((if N - q = t then 1 else 0) + (if p = t then 1 else 0) + (if q - p = t then 1 else 0))
        else 0) = (if p < q ∧ N - q = t then 1 else 0) + (if p < q ∧ p = t then 1 else 0)
          + (if p < q ∧ q - p = t then 1 else 0) := by
    intro p q; split_ifs <;> omega
  simp only [hpt, Finset.sum_add_distrib]
  have h1 : ∑ p ∈ F, ∑ q ∈ F, (if p < q ∧ p = t then 1 else 0) =
      if t ∈ F then (F.filter (t < ·)).card else 0 := by
    by_cases ht : t ∈ F
    · simp only [ht, ↓reduceIte]
      rw [Finset.sum_eq_single t]
      · rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun q _ => by simp
      · intro p _ hpt; exact Finset.sum_eq_zero fun q _ => by simp [hpt]
      · intro h; exact absurd ht h
    · simp only [ht, ↓reduceIte]
      exact Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q _ => by
        have : p ≠ t := fun h => ht (h ▸ hp)
        simp [this]
  have h2 : ∑ p ∈ F, ∑ q ∈ F, (if p < q ∧ N - q = t then 1 else 0) =
      if N - t ∈ F then (F.filter (· < N - t)).card else 0 := by
    rw [Finset.sum_comm]
    by_cases ht : N - t ∈ F
    · simp only [ht, ↓reduceIte]
      rw [Finset.sum_eq_single (N - t)]
      · rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        have := Finset.mem_Ioo.mp (hF ht)
        by_cases h : p < N - t
        · simp [h]; omega
        · simp [h]
      · intro q hq hqt
        have := Finset.mem_Ioo.mp (hF hq)
        exact Finset.sum_eq_zero fun p _ => by
          have : N - q ≠ t := by omega
          simp [this]
      · intro h; exact absurd ht h
    · simp only [ht, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
      have := Finset.mem_Ioo.mp (hF hq)
      have : N - q ≠ t := fun h => ht (by
        have : q = N - t := by omega
        exact this ▸ hq)
      simp [this]
  rw [h1, h2]
  ring

/-- A sum over `ℤ/N` is the sum over the representatives `0, …, N - 1`. -/
theorem sum_zmod_eq_sum_range (N : ℕ) [NeZero N] (g : ZMod N → ℤ) :
    ∑ i : ZMod N, g i = ∑ n ∈ Finset.range N, g (n : ZMod N) := by
  refine Finset.sum_nbij' (fun i => i.val) (fun n => (n : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro i _; simp [ZMod.val_lt]
  · intro n _; simp
  · intro i _; simp
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp [ZMod.val_natCast_of_lt hn]
  · intro i _; simp

/-- The autocorrelation `D_c(t) = ∑_i c_i c_{i+t}` of `prop:spectral-support` counts the ordered
pairs of cuts at cyclic displacement `t`: those at ordinary distance `t`, and those at ordinary
distance `N - t` read the other way round (the pairs crossing zero). -/
theorem sum_cutInd_shift {N : ℕ} [NeZero N] {F : Finset ℕ} (hF : IsCutSet N F) {t : ℕ}
    (ht0 : 0 < t) (htN : t < N) :
    ∑ i : ZMod N, cutInd N F i * cutInd N F (i + (t : ZMod N)) =
      ((∑ p ∈ F, ∑ q ∈ F, if p < q ∧ q - p = t then 1 else 0 : ℕ) : ℤ) +
      ((∑ p ∈ F, ∑ q ∈ F, if p < q ∧ q - p = N - t then 1 else 0 : ℕ) : ℤ) := by
  rw [sum_zmod_eq_sum_range]
  have hsub : F ⊆ Finset.range N := fun x hx => Finset.mem_range.mpr (Finset.mem_Ioo.mp (hF hx)).2
  rw [← Finset.sum_subset hsub (fun n _ hn => by
    have : n ∉ F := hn
    have hn' : n < N := Finset.mem_range.mp ‹_›
    simp [cutInd_natCast hn', this])]
  push_cast
  rw [Finset.sum_comm (f := fun p q => (if p < q ∧ q - p = N - t then (1 : ℤ) else 0))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_add_distrib]
  have hp' := Finset.mem_Ioo.mp (hF hp)
  have hcp : cutInd N F (p : ZMod N) = 1 := cutInd_natCast_eq_one hF hp
  have hq : ∀ x ∈ F, ((if p < x ∧ x - p = t then 1 else 0) +
      (if x < p ∧ p - x = N - t then 1 else 0) : ℤ) = if x = (p + t) % N then 1 else 0 := by
    intro x hx
    have hx' := Finset.mem_Ioo.mp (hF hx)
    by_cases h : p + t < N
    · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
    · have : (p + t) % N = p + t - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]; split_ifs <;> omega
  rw [Finset.sum_congr rfl hq, Finset.sum_ite_eq', hcp, one_mul]
  have : (p : ZMod N) + (t : ZMod N) = ((p + t : ℕ) : ZMod N) := by push_cast; rfl
  rw [this]
  unfold cutInd
  rw [ZMod.val_natCast]

/-- The cuts of `F` split into those below `s`, `s` itself and those above `s`. -/
theorem card_filter_lt_add_card_filter_gt {F : Finset ℕ} {s : ℕ} (hs : s ∈ F) :
    (F.filter (s < ·)).card + (F.filter (· < s)).card + 1 = F.card := by
  have h := Finset.card_filter_add_card_filter_not (s := F.erase s) (fun x => x < s)
  have e1 : (F.erase s).filter (fun x => x < s) = F.filter (· < s) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
    · rintro ⟨⟨_, hx⟩, h⟩; exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩; exact ⟨⟨by omega, hx⟩, h⟩
  have e2 : (F.erase s).filter (fun x => ¬ x < s) = F.filter (s < ·) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
    · rintro ⟨⟨hne, hx⟩, h⟩; exact ⟨hx, by omega⟩
    · rintro ⟨hx, h⟩; exact ⟨⟨by omega, hx⟩, by omega⟩
  rw [e1, e2, Finset.card_erase_of_mem hs] at h
  have := Finset.card_pos.mpr ⟨s, hs⟩
  omega

/-- The counting identity of `prop:spectral-support`: for `0 < t < N` and `k` cuts,
`L_c(t) + L_c(N - t) = (k - 1) (c_t + c_{-t}) + D_c(t)`.  The fold counts twice an occurrence of
a gap of length `N / 2` (`2 t = N`), and `D_c(t)` counts both orders of the endpoints of a middle
gap, so no case split is needed. -/
theorem gapCount3_add {N : ℕ} [NeZero N] {F : Finset ℕ} (hF : IsCutSet N F) {t : ℕ}
    (ht0 : 0 < t) (htN : t < N) :
    (gapCount3 N F t : ℤ) + gapCount3 N F (N - t) =
      ((F.card : ℤ) - 1) * (cutInd N F (t : ZMod N) + cutInd N F (-(t : ZMod N))) +
        ∑ i : ZMod N, cutInd N F i * cutInd N F (i + (t : ZMod N)) := by
  rw [sum_cutInd_shift hF ht0 htN, gapCount3_eq hF t, gapCount3_eq hF (N - t),
    cutInd_natCast htN, cutInd_neg_natCast hF htN, show N - (N - t) = t by omega]
  push_cast
  by_cases h1 : t ∈ F <;> by_cases h2 : N - t ∈ F
  · have c1 := card_filter_lt_add_card_filter_gt h1
    have c2 := card_filter_lt_add_card_filter_gt h2
    simp only [h1, h2, ↓reduceIte]
    push_cast
    have c1' : (_ : ℤ) = _ := congrArg (Nat.cast (R := ℤ)) c1
    have c2' : (_ : ℤ) = _ := congrArg (Nat.cast (R := ℤ)) c2
    push_cast at c1' c2'
    linarith
  · have c1 := card_filter_lt_add_card_filter_gt h1
    simp only [h1, h2, ↓reduceIte]
    push_cast; have c1' : (_ : ℤ) = _ := congrArg (Nat.cast (R := ℤ)) c1; push_cast at c1'; linarith
  · have c2 := card_filter_lt_add_card_filter_gt h2
    simp only [h1, h2, ↓reduceIte]
    push_cast; have c2' : (_ : ℤ) = _ := congrArg (Nat.cast (R := ℤ)) c2; push_cast at c2'; linarith
  · simp only [h1, h2, ↓reduceIte]
    push_cast; ring

/-- A cut indicator sums to the number of cuts. -/
theorem sum_cutInd {N : ℕ} [NeZero N] {F : Finset ℕ} (hF : IsCutSet N F) :
    ∑ x : ZMod N, cutInd N F x = F.card := by
  rw [sum_zmod_eq_sum_range]
  have hsub : F ⊆ Finset.range N := fun x hx => Finset.mem_range.mpr (Finset.mem_Ioo.mp (hF hx)).2
  rw [← Finset.sum_subset hsub (fun n hr hn => by
    have hn' : n < N := Finset.mem_range.mp hr
    simp [cutInd_natCast hn', show n ∉ F from hn])]
  rw [Finset.sum_congr rfl (fun n hn => cutInd_natCast_eq_one hF hn)]
  simp

/-- Equal two-part inventories give the same number of cuts (`prop:spectral-support`). -/
theorem card_eq_of_twoBlockEq {N : ℕ} [NeZero N] {F H : Finset ℕ} (hF : IsCutSet N F)
    (hH : IsCutSet N H) (h : TwoBlockEq N F H) : F.card = H.card := by
  have htau := tau_eq_of_twoBlockEq (Nat.pos_of_ne_zero (NeZero.ne N)) hF hH h
  have neg_sum : ∀ S : Finset ℕ, ∑ x : ZMod N, cutInd N S (-x) = ∑ x : ZMod N, cutInd N S x :=
    fun S => Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have h1 : ∑ x : ZMod N, tauFun N F x = ∑ x : ZMod N, tauFun N H x :=
    Finset.sum_congr rfl fun x _ => htau x
  simp only [tauFun, Finset.sum_add_distrib, neg_sum, sum_cutInd hF, sum_cutInd hH] at h1
  omega

section Odd

variable {N : ℕ} [NeZero N]

/-- The cross terms of an even and an odd function cancel under the shift `t`. -/
theorem sum_cross_zero {E O : ZMod N → ℤ} (hE : ∀ x, E (-x) = E x) (hO : IsOdd O) (t : ZMod N) :
    ∑ i, (E i * O (i + t) + O i * E (i + t)) = 0 := by
  have h : ∑ i, O i * E (i + t) = ∑ i, O (-i - t) * E (-i - t + t) :=
    (Fintype.sum_equiv ((Equiv.neg _).trans (Equiv.subRight t)) _ _ (fun _ => rfl)).symm
  have h2 : ∀ i, O (-i - t) * E (-i - t + t) = -(E i * O (i + t)) := by
    intro i
    have e1 : -i - t = -(i + t) := by ring
    have e2 : -i - t + t = -i := by ring
    rw [e2, e1, hO, hE]; ring
  rw [Finset.sum_add_distrib, h]
  simp only [h2, Finset.sum_neg_distrib]
  ring

/-- The polarized correlation of `a = c - f` and `b = c - f*` is twice the difference of the
autocorrelations `D_c - D_f`, when `c` and `f` have the same even part (`eq:pairs`). -/
theorem corr_expand (c f : ZMod N → ℤ) (hE : ∀ x, c x + c (-x) = f x + f (-x)) (t : ZMod N) :
    ∑ i, ((c i - f i) * (c (i + t) - f (-(i + t))) + (c i - f (-i)) * (c (i + t) - f (i + t))) =
      2 * (∑ i, c i * c (i + t) - ∑ i, f i * f (i + t)) := by
  set E : ZMod N → ℤ := fun x => c x + c (-x) with hEdef
  set Oc : ZMod N → ℤ := fun x => c x - c (-x) with hOc
  set Of : ZMod N → ℤ := fun x => f x - f (-x) with hOf
  have hEe : ∀ x, E (-x) = E x := fun x => by simp only [hEdef, neg_neg]; ring
  have hOco : IsOdd Oc := fun x => by simp only [hOc, neg_neg]; ring
  have hOfo : IsOdd Of := fun x => by simp only [hOf, neg_neg]; ring
  have k1 := sum_cross_zero hEe hOco t
  have k2 := sum_cross_zero hEe hOfo t
  have pc : ∀ i, 4 * (c i * c (i + t)) = E i * E (i + t) + (E i * Oc (i + t) + Oc i * E (i + t))
      + Oc i * Oc (i + t) := by intro i; simp only [hEdef, hOc]; ring
  have pf : ∀ i, 4 * (f i * f (i + t)) = E i * E (i + t) + (E i * Of (i + t) + Of i * E (i + t))
      + Of i * Of (i + t) := by
    intro i
    have := hE i
    have := hE (i + t)
    simp only [hEdef, hOf]
    have e1 : c i + c (-i) = f i + f (-i) := hE i
    have e2 : c (i + t) + c (-(i + t)) = f (i + t) + f (-(i + t)) := hE (i + t)
    rw [e1, e2]; ring
  have pa : ∀ i, 4 * ((c i - f i) * (c (i + t) - f (-(i + t))) +
      (c i - f (-i)) * (c (i + t) - f (i + t))) =
        2 * (Oc i * Oc (i + t)) - 2 * (Of i * Of (i + t)) := by
    intro i
    have e1 : f (-i) = c i + c (-i) - f i := by linarith [hE i]
    have e2 : f (-(i + t)) = c (i + t) + c (-(i + t)) - f (i + t) := by linarith [hE (i + t)]
    simp only [hOc, hOf]
    rw [e1, e2]; ring
  have sc : 4 * ∑ i, c i * c (i + t) = ∑ i, E i * E (i + t) + ∑ i, Oc i * Oc (i + t) := by
    have : 4 * ∑ i, c i * c (i + t) = ∑ i, (E i * E (i + t) +
        (E i * Oc (i + t) + Oc i * E (i + t)) + Oc i * Oc (i + t)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => pc i
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, k1]; ring
  have sf : 4 * ∑ i, f i * f (i + t) = ∑ i, E i * E (i + t) + ∑ i, Of i * Of (i + t) := by
    have : 4 * ∑ i, f i * f (i + t) = ∑ i, (E i * E (i + t) +
        (E i * Of (i + t) + Of i * E (i + t)) + Of i * Of (i + t)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => pf i
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, k2]; ring
  have sa : 4 * ∑ i, ((c i - f i) * (c (i + t) - f (-(i + t))) +
      (c i - f (-i)) * (c (i + t) - f (i + t))) =
      2 * ∑ i, Oc i * Oc (i + t) - 2 * ∑ i, Of i * Of (i + t) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => pa i
  linarith

end Odd

section Fold

variable {N : ℕ} [NeZero N] {F H : Finset ℕ}

/-- `corr_expand` for the cut differences of two cut sets with equal even parts. -/
theorem corr_eq_two_mul (htau : ∀ x : ZMod N, cutInd N F x + cutInd N F (-x) =
    cutInd N H x + cutInd N H (-x)) (t : ZMod N) :
    ∑ i, (vFun N F H i * uFun N F H (i + t) + uFun N F H i * vFun N F H (i + t)) =
      2 * (∑ i, cutInd N F i * cutInd N F (i + t) - ∑ i, cutInd N H i * cutInd N H (i + t)) :=
  corr_expand (cutInd N F) (cutInd N H) htau t

/-- `D_c(0) = k`: a cut indicator is idempotent. -/
theorem sum_cutInd_mul_self (S : Finset ℕ) :
    ∑ i : ZMod N, cutInd N S i * cutInd N S (i + 0) = ∑ i : ZMod N, cutInd N S i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_zero]
  rcases cutInd_eq_zero_or_one (S := S) i with h | h <;> simp [h]

/-- `prop:spectral-support`: for equal two-part inventories, the vanishing of the polarized
correlation of the cut differences (the pointwise product of their Fourier transforms) is
equivalent to the equality of the folded three-part gap counts `L_c(t) + L_c(N - t)` for
`0 < t < N`.  **Differs from the paper's route.** The paper passes through the Fourier transform;
here the autocorrelations are compared directly (`corr_expand`). -/
theorem corr_iff_gapCount3 (hF : IsCutSet N F) (hH : IsCutSet N H) (h2 : TwoBlockEq N F H) :
    (∀ t : ZMod N, ∑ i, (vFun N F H i * uFun N F H (i + t) +
        uFun N F H i * vFun N F H (i + t)) = 0) ↔
      ∀ t : ℕ, 0 < t → t < N →
        gapCount3 N F t + gapCount3 N F (N - t) = gapCount3 N H t + gapCount3 N H (N - t) := by
  have htau := tau_eq_of_twoBlockEq (Nat.pos_of_ne_zero (NeZero.ne N)) hF hH h2
  have htau' : ∀ x : ZMod N, cutInd N F x + cutInd N F (-x) = cutInd N H x + cutInd N H (-x) :=
    htau
  have hk := card_eq_of_twoBlockEq hF hH h2
  constructor
  · intro hc t ht0 htN
    have h1 := hc (t : ZMod N)
    rw [corr_eq_two_mul htau'] at h1
    have a := gapCount3_add hF ht0 htN
    have b := gapCount3_add hH ht0 htN
    have c := htau' (t : ZMod N)
    rw [hk] at a
    have : ((gapCount3 N F t + gapCount3 N F (N - t) : ℕ) : ℤ) =
        ((gapCount3 N H t + gapCount3 N H (N - t) : ℕ) : ℤ) := by
      push_cast
      rw [a, b, c]
      linarith
    exact_mod_cast this
  · intro hf t
    rw [corr_eq_two_mul htau']
    have : ∑ i, cutInd N F i * cutInd N F (i + t) = ∑ i, cutInd N H i * cutInd N H (i + t) := by
      by_cases h0 : t.val = 0
      · have : t = 0 := (ZMod.val_eq_zero t).mp h0
        subst this
        rw [sum_cutInd_mul_self, sum_cutInd_mul_self, sum_cutInd hF, sum_cutInd hH, hk]
      · have ht0 : 0 < t.val := Nat.pos_of_ne_zero h0
        have htN := ZMod.val_lt t
        have a := gapCount3_add hF ht0 htN
        have b := gapCount3_add hH ht0 htN
        have c := htau' (t.val : ZMod N)
        rw [ZMod.natCast_zmod_val] at a b c
        have hfe := hf t.val ht0 htN
        have e : ((gapCount3 N F t.val + gapCount3 N F (N - t.val) : ℕ) : ℤ) =
            ((gapCount3 N H t.val + gapCount3 N H (N - t.val) : ℕ) : ℤ) := by rw [hfe]
        push_cast at e
        rw [a, b, hk, c] at e
        linarith
    rw [this]; ring

end Fold

end GapCount

section Discrepancy

/-- The partitions of `N` into three positive parts, as the block-length multisets of the
coarsenings that retain two cuts. -/
def threePartitions (N : ℕ) : Finset (Multiset ℕ) :=
  ((Finset.Ioo 0 N).powersetCard 2).image (gaps N)

/-- The elements of `threePartitions N` are the multisets of three positive parts with sum `N`. -/
theorem mem_threePartitions {N : ℕ} {lam : Multiset ℕ} :
    lam ∈ threePartitions N ↔
      (∀ p ∈ lam, 0 < p) ∧ lam.sum = N ∧ Multiset.card lam = 3 := by
  unfold threePartitions
  rw [Finset.mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨hTs, hc⟩ := hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    have hx := Finset.mem_Ioo.mp (hTs (by simp : x ∈ ({x, y} : Finset ℕ)))
    have hy := Finset.mem_Ioo.mp (hTs (by simp : y ∈ ({x, y} : Finset ℕ)))
    have key : ∀ p q : ℕ, 0 < p → p < q → q < N →
        (∀ r ∈ gaps N {p, q}, 0 < r) ∧ (gaps N {p, q}).sum = N ∧
          Multiset.card (gaps N {p, q}) = 3 := by
      intro p q hp hpq hq
      rw [gaps_pair hpq hq]
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
        omega
      · simp; omega
      · simp
    rcases lt_or_gt_of_ne hxy with h | h
    · exact key x y hx.1 h hy.2
    · rw [Finset.pair_comm]; exact key y x hy.1 h hx.2
  · rintro ⟨hpos, hsum, hcard⟩
    obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp hcard
    have hx := hpos x (by simp)
    have hy := hpos y (by simp)
    have hz := hpos z (by simp)
    have hs : x + y + z = N := by simpa [add_assoc] using hsum
    refine ⟨{x, x + y}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (by omega)⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_Ioo]; omega
    · rw [gaps_pair (by omega) (by omega)]
      have : N - (x + y) = z := by omega
      rw [this, show x + y - x = y by omega]
      ext w
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega

/-- The coefficient of `x y` in the product of the weights `1 + x a_j + y b_j` over the gap
lengths `j` in `g`: the sum of `a_i b_j` over ordered pairs of distinct gaps. -/
def xyCoeff (a b : ℕ → ℤ) (g : Multiset ℕ) : ℤ :=
  (g.map a).sum * (g.map b).sum - (g.map fun j => a j * b j).sum

/-- `W_c` of `sec:frequencies`: the coefficient of `x y` in the three-part inventory of the ribbon
with cut set `S`, after giving a gap of length `j` the weight `1 + x a_j + y b_j`. -/
def xyWeight3 (N : ℕ) (S : Finset ℕ) (a b : ℕ → ℤ) : ℤ :=
  ∑ T ∈ S.powersetCard 2, xyCoeff a b (gaps N T)

/-- The weight `1 + x a_j + y b_j` of a gap of length `j`, in the polynomial ring in the two
variables `x = X 0`, `y = X 1`. -/
noncomputable def gapWeight (a b : ℕ → ℤ) (j : ℕ) : MvPolynomial (Fin 2) ℤ :=
  1 + MvPolynomial.C (a j) * MvPolynomial.X 0 + MvPolynomial.C (b j) * MvPolynomial.X 1

open MvPolynomial in
/-- The constant term, the coefficients of `x` and of `y`, and the coefficient of `x y` of a
product of gap weights are `1`, `∑ a_j`, `∑ b_j` and `xyCoeff a b g`. -/
theorem coeff_prod_gapWeight (a b : ℕ → ℤ) (g : Multiset ℕ) :
    (g.map (gapWeight a b)).prod.coeff 0 = 1 ∧
    (g.map (gapWeight a b)).prod.coeff (Finsupp.single 0 1) = (g.map a).sum ∧
    (g.map (gapWeight a b)).prod.coeff (Finsupp.single 1 1) = (g.map b).sum ∧
    (g.map (gapWeight a b)).prod.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
      xyCoeff a b g := by
  induction g using Multiset.induction_on with
  | empty =>
    simp [xyCoeff, coeff_one, Finsupp.ext_iff]
  | cons j g ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set P := (g.map (gapWeight a b)).prod
    have e : gapWeight a b j * P =
        P + C (a j) * (X 0 * P) + C (b j) * (X 1 * P) := by unfold gapWeight; ring
    rw [e]
    have t0 : (0 : Fin 2) ∈ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).support := by
      simp [Finsupp.mem_support_iff]
    have t1 : (1 : Fin 2) ∈ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).support := by
      simp [Finsupp.mem_support_iff]
    have d0 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 - Finsupp.single 0 1 =
        Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp
    have d1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 - Finsupp.single 1 1 =
        Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp
    have add3 : ∀ (p q r : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ),
        (p + q + r).coeff m = p.coeff m + q.coeff m + r.coeff m := by intros; simp
    have cx : ∀ (α : ℤ) (i : Fin 2) (m : Fin 2 →₀ ℕ) (p : MvPolynomial (Fin 2) ℤ),
        (C α * (X i * p)).coeff m =
          if i ∈ m.support then α * p.coeff (m - Finsupp.single i 1) else 0 := by
      intro α i m p
      rw [coeff_C_mul, coeff_X_mul']
      split_ifs <;> simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add3, cx, cx]; simp [h0]
    · rw [add3, cx, cx]; simp [h0, h1]; ring
    · rw [add3, cx, cx]; simp [h0, h2]; ring
    · rw [add3, cx, cx]
      simp only [t0, t1, ite_true, d0, d1, h1, h2, h3]
      simp only [xyCoeff, Multiset.map_cons, Multiset.sum_cons]
      ring

/-- `xyWeight3` is the coefficient of `x y` in the three-part inventory
`∑_T ∏_{gaps j of T} (1 + x a_j + y b_j)`.

**No consumer here:** states the `xy` coefficient that `eq:discrepancy` is read from; the
identity itself is `discrepancy_identity`, which does not need the polynomial form. -/
theorem xyWeight3_eq_coeff (N : ℕ) (S : Finset ℕ) (a b : ℕ → ℤ) :
    xyWeight3 N S a b =
      (∑ T ∈ S.powersetCard 2, ((gaps N T).map (gapWeight a b)).prod).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  unfold xyWeight3
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun T _ => (coeff_prod_gapWeight a b (gaps N T)).2.2.2.symm

/-- A sum over the three-part coarsenings of `S` groups by the block-length partition: the number
of coarsenings with block lengths `lam` is `mult N S lam`. -/
theorem sum_powersetCard_two_gaps {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S)
    (f : Multiset ℕ → ℤ) :
    ∑ T ∈ S.powersetCard 2, f (gaps N T) =
      ∑ lam ∈ threePartitions N, (mult N S lam : ℤ) * f lam := by
  have hmaps : ∀ T ∈ S.powersetCard 2, gaps N T ∈ threePartitions N := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    exact Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr
      ⟨hT.1.trans (fun x hx => hS hx), hT.2⟩, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  have hcard := (mem_threePartitions.mp hlam).2.2
  have hfib : (S.powersetCard 2).filter (fun T => gaps N T = lam) =
      S.powerset.filter (fun T => gaps N T = lam) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      have := card_gaps (T := T) (h1.trans (fun x hx => hS hx))
      rw [h3, hcard] at this
      exact ⟨⟨h1, by omega⟩, h3⟩
  rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2] : ∀ T ∈
    (S.powersetCard 2).filter (fun T => gaps N T = lam), f (gaps N T) = f lam),
    Finset.sum_const, hfib]
  simp [mult]

section Triangle

variable {N : ℕ} [NeZero N] {F H : Finset ℕ}

/-- For a triple of positive gap lengths summing to `N`, the cross sum of the cut differences is
`-κ(λ) Δ_λ` (`eq:discrepancy`, the display `μ_λ Δ_λ = -∑ a b`). -/
theorem triangleSum_eq_neg_kappa (hF : IsCutSet N F) (hH : IsCutSet N H) (h2 : TwoBlockEq N F H)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x + y + z = N) :
    triangleSum (uFun N F H) (vFun N F H) (x : ZMod N) (y : ZMod N) (z : ZMod N) =
      -((kappa {x, y, z} : ℤ) * ((mult N F {x, y, z} : ℤ) - mult N H {x, y, z})) := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have htau : ∀ x : ZMod N, cutInd N F x + cutInd N F (-x) =
      cutInd N H x + cutInd N H (-x) := tau_eq_of_twoBlockEq hn hF hH h2
  have hlist : ∀ i, 0 < (![x, y, z] : Fin 3 → ℕ) i := by
    intro i; fin_cases i <;> simpa
  have hsum : ∑ i, (![x, y, z] : Fin 3 → ℕ) i = N := by
    rw [Fin.sum_univ_three]; simpa using hs
  have h3 := three_difference hF hH htau hlist hsum
  have hlab : ∀ i, lab N ![x, y, z] i = ((![x, y, z] : Fin 3 → ℕ) i : ZMod N) := fun i => rfl
  rw [hlab 0, hlab 1, hlab 2] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
  have hd := labeled_diff_eq hn hF hH ![x, y, z] hlist hsum
  rw [h3, sortParts_triple] at hd
  linarith

omit [NeZero N] in
/-- `xyCoeff` of a triple of gap lengths is the cross sum `triangleSum` of the cut differences
`a = c - f`, `b = c - f*`. -/
theorem xyCoeff_triple (x y z : ℕ) :
    xyCoeff (fun j => vFun N F H (j : ZMod N)) (fun j => uFun N F H (j : ZMod N)) {x, y, z} =
      triangleSum (uFun N F H) (vFun N F H) (x : ZMod N) (y : ZMod N) (z : ZMod N) := by
  simp only [xyCoeff, triangleSum, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  ring

/-- `eq:discrepancy`: with weights `1 + x a_j + y b_j` on the gaps, `a = c - f`, `b = c - f*`,
the difference of the `x y` coefficients `W_f - W_c` of the three-part inventories is
`∑_λ μ_λ Δ_λ²` over the partitions `λ` of `N` into three parts, `μ_λ = κ(λ)` the product of the
factorials of the multiplicities of the parts and `Δ_λ = m_α(λ) - m_β(λ)` the coefficient of
`h_λ` in `G_α - G_β`. -/
theorem discrepancy_identity (hF : IsCutSet N F) (hH : IsCutSet N H) (h2 : TwoBlockEq N F H) :
    xyWeight3 N H (fun j => vFun N F H (j : ZMod N)) (fun j => uFun N F H (j : ZMod N)) -
      xyWeight3 N F (fun j => vFun N F H (j : ZMod N)) (fun j => uFun N F H (j : ZMod N)) =
    ∑ lam ∈ threePartitions N,
      (kappa lam : ℤ) * ((mult N F lam : ℤ) - mult N H lam) ^ 2 := by
  unfold xyWeight3
  rw [sum_powersetCard_two_gaps hH, sum_powersetCard_two_gaps hF, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  obtain ⟨hpos, hsum, hcard⟩ := mem_threePartitions.mp hlam
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp hcard
  have hx := hpos x (by simp)
  have hy := hpos y (by simp)
  have hz := hpos z (by simp)
  have hs : x + y + z = N := by simpa [add_assoc] using hsum
  rw [xyCoeff_triple, triangleSum_eq_neg_kappa hF hH h2 hx hy hz hs]
  ring

/-- `eq:discrepancy`, consequence: `W_c = W_f` if and only if the ordinary coefficients agree at
every partition of `N` into three parts. -/
theorem xyWeight3_eq_iff (hF : IsCutSet N F) (hH : IsCutSet N H) (h2 : TwoBlockEq N F H) :
    xyWeight3 N F (fun j => vFun N F H (j : ZMod N)) (fun j => uFun N F H (j : ZMod N)) =
        xyWeight3 N H (fun j => vFun N F H (j : ZMod N)) (fun j => uFun N F H (j : ZMod N)) ↔
      ∀ lam ∈ threePartitions N, mult N F lam = mult N H lam := by
  have key := discrepancy_identity hF hH h2
  constructor
  · intro h lam hlam
    rw [← h, sub_self] at key
    have hnn : ∀ l ∈ threePartitions N,
        0 ≤ (kappa l : ℤ) * ((mult N F l : ℤ) - mult N H l) ^ 2 :=
      fun l _ => mul_nonneg (by positivity) (sq_nonneg _)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp key.symm lam hlam
    have hk : (0 : ℤ) < kappa lam := by exact_mod_cast kappa_pos lam
    rcases mul_eq_zero.mp this with h0 | h0
    · omega
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h0
      omega
  · intro h
    have : ∑ lam ∈ threePartitions N,
        (kappa lam : ℤ) * ((mult N F lam : ℤ) - mult N H lam) ^ 2 = 0 :=
      Finset.sum_eq_zero fun lam hlam => by rw [h lam hlam]; simp
    linarith

end Triangle

end Discrepancy

section Converse

/-- The corollary after `prop:orientation`: for `d, m ≥ 3`, the ribbons `(1, m-1) ∘ (1, d-1)` and
`(m-1, 1) ∘ (1, d-1)` (cut sets `compCuts m {1} d {1}`, `compCuts m {m-1} d {1}`) have equal
inventories by `prop:substitution`, and neither equals the other nor is its reversal. -/
theorem converse_inventory {d m : ℕ} (hd : 3 ≤ d) (hm : 3 ≤ m) :
    IsCutSet (m * d) (compCuts m {1} d {1}) ∧ IsCutSet (m * d) (compCuts m {m - 1} d {1}) ∧
      G (m * d) (compCuts m {1} d {1}) = G (m * d) (compCuts m {m - 1} d {1}) ∧
      compCuts m {m - 1} d {1} ≠ compCuts m {1} d {1} ∧
      compCuts m {m - 1} d {1} ≠ revCuts (m * d) (compCuts m {1} d {1}) := by
  have hd0 : 0 < d := by omega
  have hE : IsCutSet d ({1} : Finset ℕ) := by
    intro x hx; simp only [mem_singleton] at hx; subst hx; simp; omega
  have hA : IsCutSet m ({1} : Finset ℕ) := by
    intro x hx; simp only [mem_singleton] at hx; subst hx; simp; omega
  have hA' : IsCutSet m ({m - 1} : Finset ℕ) := by
    intro x hx; simp only [mem_singleton] at hx; subst hx; simp; omega
  have hF := compCuts_isCutSet hd0 hA hE
  have hH := compCuts_isCutSet hd0 hA' hE
  refine ⟨hF, hH, ?_, ?_, ?_⟩
  · rw [← Psi_G d {1} hd0 hE m {1} hA, ← Psi_G d {1} hd0 hE m {m - 1} hA']
    have : revCuts m ({1} : Finset ℕ) = {m - 1} := by simp [revCuts]
    rw [← this, G_revCuts m {1} hA]
  · intro h
    have h1 : d ∈ compCuts m {1} d {1} := by
      rw [mem_compCuts]; left; exact ⟨1, by simp, by simp⟩
    rw [← h, mem_compCuts] at h1
    rcases h1 with ⟨y, hy, hyd⟩ | ⟨j, hj, e, he, hje⟩
    · simp only [mem_singleton] at hy; subst hy
      have : d * (m - 1) = d * 1 := by omega
      have := Nat.eq_of_mul_eq_mul_left hd0 this
      omega
    · simp only [mem_singleton] at he; subst he
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · omega
      · have := Nat.le_mul_of_pos_left d hj0
        omega
  · intro h
    have h1 : 1 ∈ compCuts m {m - 1} d {1} := by
      rw [mem_compCuts]; right; exact ⟨0, by omega, 1, by simp, by simp⟩
    rw [h, revCuts_mem] at h1
    obtain ⟨y, hy, hy1⟩ := h1
    have hy' := Finset.mem_Ioo.mp (hF hy)
    rw [mem_compCuts] at hy
    have hmd : 3 * d ≤ m * d := Nat.mul_le_mul_right d hm
    rcases hy with ⟨z, hz, hzd⟩ | ⟨j, hj, e, he, hje⟩
    · simp only [mem_singleton] at hz; subst hz
      omega
    · simp only [mem_singleton] at he; subst he
      have : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj
      have e2 : (j + 1) * d = j * d + d := by ring
      omega

/-- Non-vacuity of `spectralData_of_G_eq`: the two ribbons of `converse_inventory` have equal
inventories, so their cut differences form spectral data, and both differences are nonzero. -/
theorem spectralData_converse_pair {d m : ℕ} [NeZero (m * d)] (hd : 3 ≤ d) (hm : 3 ≤ m) :
    SpectralData (m * d) (vFun (m * d) (compCuts m {1} d {1}) (compCuts m {m - 1} d {1}))
        (uFun (m * d) (compCuts m {1} d {1}) (compCuts m {m - 1} d {1})) ∧
      vFun (m * d) (compCuts m {1} d {1}) (compCuts m {m - 1} d {1}) ≠ 0 ∧
      uFun (m * d) (compCuts m {1} d {1}) (compCuts m {m - 1} d {1}) ≠ 0 := by
  obtain ⟨hF, hH, hG, hne, hrev⟩ := converse_inventory hd hm
  exact ⟨spectralData_of_G_eq hF hH hG, (vFun_ne_zero_iff hF hH).mpr hne,
    (uFun_ne_zero_iff hF hH).mpr hrev⟩

end Converse

section Period

/-- `ex:period`: the weight-15 ribbons `C(α) = {1, 2, 5, 6, 11, 13}`, `C(β) = {1, 2, 6, 10, 11, 13}`
have equal two-part inventories. -/
theorem period_twoBlockEq :
    TwoBlockEq 15 {1, 2, 5, 6, 11, 13} {1, 2, 6, 10, 11, 13} := by
  intro p q hp hq hpq
  have hq' : q = 15 - p := by omega
  subst hq'
  have : p < 15 := by omega
  interval_cases p <;> decide

/-- `ex:period`: the cut differences of the weight-15 pair satisfy the functional equation
`shields-2026-skew-ribbon-coarsenings.tex#eq:FE`. -/
theorem period_fe : FEq (uFun 15 {1, 2, 5, 6, 11, 13} {1, 2, 6, 10, 11, 13})
    (vFun 15 {1, 2, 5, 6, 11, 13} {1, 2, 6, 10, 11, 13}) := by
  unfold FEq
  decide +kernel

/-- `ex:period`: the support of `a = c - f` for the weight-15 pair is `{5, 10}`.

**No consumer here:** a documented instance of `ex:period`, checked against the paper's text. -/
theorem period_support_a (x : ZMod 15) :
    vFun 15 {1, 2, 5, 6, 11, 13} {1, 2, 6, 10, 11, 13} x ≠ 0 ↔ x.val ∈ ({5, 10} : Finset ℕ) := by
  revert x
  decide +kernel

/-- `ex:period`: `b = c - f*` for the weight-15 pair repeats `0, 1, 0, 0, -1` starting at `0`.

**No consumer here:** a documented instance of `ex:period`, checked against the paper's text. -/
theorem period_b (x : ZMod 15) :
    uFun 15 {1, 2, 5, 6, 11, 13} {1, 2, 6, 10, 11, 13} x =
      ![0, 1, 0, 0, -1] ⟨x.val % 5, by omega⟩ := by
  revert x
  decide +kernel

/-- `ex:period`: the weight-15 pair agrees through three parts. -/
theorem period_eqThroughThree :
    EqThroughThree 15 {1, 2, 5, 6, 11, 13} {1, 2, 6, 10, 11, 13} :=
  (eqThroughThree_iff_fe (by norm_num) (by unfold IsCutSet; decide) (by unfold IsCutSet; decide)
    period_twoBlockEq).mpr period_fe

/-- `ex:period`: `α` has no inner weight `3`, since its cut indicator differs at the positions
`1` and `4`. -/
theorem period_not_inner_three (A E : Finset ℕ) (hE : IsCutSet 3 E) :
    compCuts 5 A 3 E ≠ {1, 2, 5, 6, 11, 13} := by
  intro h
  have e1 := mem_compCuts_of_not_dvd (m := 5) (A := A) (by norm_num) hE (x := 1)
    (by decide) (by norm_num)
  have e4 := mem_compCuts_of_not_dvd (m := 5) (A := A) (by norm_num) hE (x := 4)
    (by decide) (by norm_num)
  rw [h] at e1 e4
  simp only [mem_insert, OfNat.one_ne_ofNat, mem_singleton, or_self, or_false, Nat.one_mod,
    true_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.reduceMod, false_iff] at e1 e4
  exact e4 e1

/-- `ex:period`: `α` has no inner weight `5`, since its cut indicator differs at the positions
`2` and `7`. -/
theorem period_not_inner_five (A E : Finset ℕ) (hE : IsCutSet 5 E) :
    compCuts 3 A 5 E ≠ {1, 2, 5, 6, 11, 13} := by
  intro h
  have e2 := mem_compCuts_of_not_dvd (m := 3) (A := A) (by norm_num) hE (x := 2)
    (by decide) (by norm_num)
  have e7 := mem_compCuts_of_not_dvd (m := 3) (A := A) (by norm_num) hE (x := 7)
    (by decide) (by norm_num)
  rw [h] at e2 e7
  simp only [mem_insert, OfNat.ofNat_ne_one, Nat.reduceEqDiff, mem_singleton, or_self, or_false,
    or_true, Nat.reduceMod, true_iff, Nat.succ_ne_self, false_iff] at e2 e7
  exact e7 e2

end Period

end SkewRibbonFourier
