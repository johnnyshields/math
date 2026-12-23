-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CounterpartBand.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CounterpartBand.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CounterpartBand.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CounterpartHeights
import SkewRibbonPeriod.Reduction.BandSingle

/-!
# One component per band on a counterpart with a coincident chart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): "An original coincident
ribbon seam has whole height `Ω_r + 1` on its marked band.  The `g`-periodic height propagates this
to every internal marked band.  Each such band is consequently one connected actual proper
component `B_i` of span `u`", and (`lem:one-coincident-entry`) "Each marked band is one actual
connected span-`u` component on both sides.  On the coincident side a true original seam gives
height `Ω + 1`, propagated by `𝒫`."

* `band_single_of_heights`: a diagram with `𝒫(g, u)` and height at least two throughout every
  internal marked band has one component of span `u` on each.
* `coin_block_two`: a diagram with an original coincident chart of period `p` has height at least
  two at `p + a`, `a` below the width.  Case (b) is read through antitransposition, which keeps
  contents and heights.
* `counterpartHeights_two`, `counterpartBandSingle_two`: `CounterpartHeights` and
  `CounterpartBandSingle` in the two-coincident regime.
* `CounterpartHeightsOne`, `CounterpartBandSingleOne`: the one-coincident regime, named inputs;
  `counterpartHeights_of`, `counterpartBandSingle_of`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

attribute [local instance 10] Classical.propDecidable

/-- **One component of span `u` per internal band, from the heights.** -/
theorem band_single_of_heights {X : Diagram} {g u L : ℕ} (hH : HasPHeights X g u)
    (hL : span X / g = L) (hu2 : 2 ≤ u)
    (h2 : ∀ i a, 1 ≤ i → i < L → a < u →
      2 ≤ SkewGluing.height X (minContent X + ((i * g + a : ℕ) : ℤ)))
    {i : ℕ} (hi0 : 0 < i) (hiL : i < L) : ∃ C, bandComponents X g u i = {C} ∧ span C = u := by
  have hXc := hH.1
  have hug := hH.2.1
  have hg : 0 < g := by omega
  have hc : ∀ {k : ℤ}, k ∈ contents X ↔ minContent X ≤ k ∧ k ≤ maxContent X :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hXc).mem_contents_iff (k := k)
  have hsp := span_eq_of_isConnectedSkew hXc
  have hspan : span X = L * g + u := by
    have := hH.2.2.1; rw [hL] at this; exact this
  have hiu : i * g + u < span X := by
    rw [hspan]; have : i * g < L * g := Nat.mul_lt_mul_of_pos_right hiL hg; omega
  set lo := minContent X + ((i * g : ℕ) : ℤ) with hlo
  have hocc : ∀ c', lo ≤ c' → c' ≤ lo + u - 1 → ∃ z ∈ interior X, content z = c' := by
    intro c' h1 h2'
    set a : ℕ := (c' - lo).toNat with hadef
    have hau : a < u := by omega
    have e : c' = minContent X + ((i * g + a : ℕ) : ℤ) := by push_cast; omega
    have hmem : c' ∈ contents X := by rw [hc]; constructor <;> omega
    rw [e] at hmem ⊢
    exact exists_interior_of_height hXc.1 hmem (h2 i a (by omega) hiL hau)
  -- the band is nonempty
  obtain ⟨z₀, hz₀I, hz₀c⟩ := hocc lo le_rfl (by omega)
  obtain ⟨C, hCm, hz₀C⟩ : ∃ C ∈ edgeComponents (interior X), z₀ ∈ C :=
    ⟨_, mem_edgeComponents.mpr ⟨z₀, hz₀I, rfl⟩,
      Finset.mem_filter.mpr ⟨hz₀I, Relation.ReflTransGen.refl⟩⟩
  obtain ⟨-, -, hN, -, hsing⟩ := hH
  rw [hL] at hN hsing
  have hsg1 := (hsing (i - 1) (by omega)).2
  have hsg2 := (hsing i hiL).1
  rw [isSingletonAt_iff_height] at hsg1 hsg2
  have e1 : (((((i - 1) + 1) * g - 1 : ℕ)) : ℤ) = ((i * g : ℕ) : ℤ) - 1 := by
    have : 1 ≤ i * g := Nat.mul_pos (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega]; push_cast [Nat.cast_sub this]; ring
  have e2 : (((u + i * g : ℕ)) : ℤ) = ((i * g : ℕ) : ℤ) + u := by push_cast; ring
  rw [e1] at hsg1
  rw [e2] at hsg2
  -- a component meeting the window lies in the window
  have hwin : ∀ Cz ∈ edgeComponents (interior X), ∀ z ∈ Cz, lo ≤ content z →
      content z ≤ lo + u - 1 → Cz ∈ bandComponents X g u i := by
    intro Cz hCzm z hzCz h1 h2'
    have hav : ∀ y ∈ Cz, content y ≠ lo - 1 ∧ content y ≠ lo + u := by
      intro y hy
      have := height_ge_two_of_interior (component_subset hCzm hy)
      constructor
      · intro he; rw [he, hlo, show minContent X + ((i * g : ℕ) : ℤ) - 1 =
          minContent X + (((i * g : ℕ) : ℤ) - 1) by ring] at this; omega
      · intro he; rw [he, hlo, add_assoc] at this; omega
    have hbt := component_contents_between (isEdgeConnected_component hCzm) hzCz
      (lo := lo - 1) (hi := lo + u) (by omega) (by omega) hav
    exact Finset.mem_filter.mpr ⟨hCzm, ⟨z, hzCz⟩, fun y hy => by have := hbt y hy; omega⟩
  have hC : C ∈ bandComponents X g u i := hwin C hCm z₀ hz₀C (by omega) (by omega)
  have hsingle : bandComponents X g u i = {C} := by
    ext C'
    rw [Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ hC⟩
    obtain ⟨hCm', -, hCw'⟩ := Finset.mem_filter.mp h
    obtain ⟨-, -, hCw⟩ := Finset.mem_filter.mp hC
    exact band_component_unique hXc.1 (fun c' h1 h2' => hocc c' h1 (by omega)) hCm' hCm hCw' hCw
  refine ⟨C, hsingle, ?_⟩
  have hcover : ∀ a < u, ∃ z ∈ C, content z = lo + a := by
    intro a hau
    obtain ⟨z, hzI, hzc⟩ := hocc (lo + a) (by omega) (by omega)
    obtain ⟨Cz, hCzm, hzCz⟩ : ∃ Cz ∈ edgeComponents (interior X), z ∈ Cz :=
      ⟨_, mem_edgeComponents.mpr ⟨z, hzI, rfl⟩,
        Finset.mem_filter.mpr ⟨hzI, Relation.ReflTransGen.refl⟩⟩
    have hCzb := hwin Cz hCzm z hzCz (by omega) (by omega)
    rw [hsingle, Finset.mem_singleton] at hCzb
    exact ⟨z, hCzb ▸ hzCz, hzc⟩
  have hCw := (Finset.mem_filter.mp hC).2.2
  have hcont : contents C = Finset.Ico lo (lo + u) := by
    ext k
    simp only [contents, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨z, hz, rfl⟩; have := hCw z hz; omega
    · rintro ⟨h1, h2'⟩
      obtain ⟨z, hz, hzc⟩ := hcover (k - lo).toNat (by omega)
      exact ⟨z, hz, by rw [hzc]; omega⟩
  unfold span
  rw [hcont, Int.card_Ico]
  omega

/-- The case-(a) core of `coin_block_two`, on the parent of the chart. -/
theorem coin_block_two_a {ρ : Chart} (hρ : ρ.IsProperLegal) (ha : ρ.ω.case = .a)
    (hk : markKind ρ.ω = .coincident) {a : ℕ} (hau : a < ρ.ω.width)
    (_hlt : ρ.ω.period.toNat + a < span ρ.parent) :
    2 ≤ SkewGluing.height ρ.parent (minContent ρ.parent + ((ρ.ω.period.toNat + a : ℕ) : ℤ)) := by
  have hw : ρ.ω.width ≠ 0 := by omega
  have hW : ρ.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; apply hw; simp [width, span, contents, h]
  have hl : ρ.ω.IsLegalNonempty := ⟨hρ.2.2.2, hW⟩
  obtain ⟨s, t', hph⟩ := hl.exists_phases
  have hst : s = t' := by
    obtain ⟨e1, e2⟩ := phase_eq hl hph
    have : phaseS ρ.ω = phaseT ρ.ω := by
      unfold markKind at hk; rw [if_neg hw] at hk
      by_contra h; rw [if_neg h] at hk; exact absurd hk (by decide)
    rw [← e1, ← e2]; exact this
  rw [← hst] at hph
  have hmix : ¬ ρ.ω.case.IsMixed := by rw [ha]; simp [AttachCase.IsMixed]
  have hD := hρ.1
  have hp : 0 < ρ.ω.period := hρ.2.2.2.period_pos
  have hpc : ((ρ.ω.period.toNat : ℕ) : ℤ) = ρ.ω.period := Int.toNat_of_nonneg hp.le
  have hwq := hl.width_lt_period
  have hspD : 2 ≤ span ρ.D := two_le_span_of_two_le_card hD hρ.2.1
  have hwz : ρ.ω.widthZ = (ρ.ω.width : ℤ) := rfl
  have key := height_compose_coin hl hmix hph hD (j := 1) (a := (a : ℤ)) (by positivity)
    (by rw [hwz] at hwq; omega) (by norm_num) (by exact_mod_cast (by omega : 1 < span ρ.D))
    (fun _ => le_rfl)
  have hrow : ∀ c, minContent ρ.D ≤ c → c ≤ maxContent ρ.D → 1 ≤ SkewGluing.height ρ.D c := by
    intro c h1 h2
    have hc : c ∈ contents ρ.D :=
      (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨h1, h2⟩
    unfold SkewGluing.height
    have := diagLo_le_diagHi hc
    omega
  change 2 ≤ SkewGluing.height (ρ.ω.compose ρ.D)
    (minContent (ρ.ω.compose ρ.D) + ((ρ.ω.period.toNat + a : ℕ) : ℤ))
  have e : ((ρ.ω.period.toNat + a : ℕ) : ℤ) = 1 * ρ.ω.period + a := by push_cast; rw [hpc]; ring
  rw [e, key]
  have hsp := span_eq_of_isConnectedSkew hD
  split_ifs with hc
  · have h1 : ρ.ω.lo a ≤ ρ.ω.hi a := hl.lo_le_hi (by positivity) (by rw [hwz]; omega)
    have := hrow (minContent ρ.D + 1 - 1) (by omega) (by omega)
    omega
  · have hsa : s ≤ (a : ℤ) := by
      by_contra h'; exact hc ⟨by rw [hwz]; omega, by omega⟩
    have h1 := lo_lt_hi_of_tail hl hph hsa (by rw [hwz]; omega)
    have := hrow (minContent ρ.D + 1) (by omega) (by omega)
    omega

/-- **Height two on the first block of an original coincident chart.** -/
theorem coin_block_two {ρ : Chart} (hρ : ρ.IsProperLegal) (hk : markKind ρ.ω = .coincident)
    {Q : Diagram} (hQ : ρ.IsChartOf Q) {a : ℕ} (hau : a < ρ.ω.width)
    (hlt : ρ.ω.period.toNat + a < span Q) :
    2 ≤ SkewGluing.height Q (minContent Q + ((ρ.ω.period.toNat + a : ℕ) : ℤ)) := by
  have ho := coincident_ordinary hρ.2.2.2 hk
  have hP : IsConnectedSkew ρ.parent := connected_of_chart_parent hρ
  obtain ⟨t, rfl⟩ := hQ
  rw [span_translate] at hlt
  rw [height_translate_at hP t hlt]
  by_cases hb : ρ.ω.case = .b
  · have hw : ρ.ω.width ≠ 0 := by omega
    have hW : ρ.ω.W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; apply hw; simp [width, span, contents, h]
    have hat := hρ.at hW
    have hpar := Chart.at_parent hρ ho
    have hkat : markKind ρ.at.ω = .coincident := by
      change markKind ρ.ω.anti = _; rw [markKind_anti]; exact hk
    have hper : ρ.at.ω.period = ρ.ω.period := Chart.at_period ρ
    have hwid : ρ.at.ω.width = ρ.ω.width := MarkedInner.width_anti ρ.ω
    have hsp' : span ρ.at.parent = span ρ.parent := by
      rw [hpar]; exact span_antitranspose
    have hlt' : ρ.at.ω.period.toNat + a < span ρ.at.parent := by
      rw [hsp', hper]; exact hlt
    have h := coin_block_two_a hat (at_case_a hb) hkat (by rw [hwid]; exact hau) hlt'
    rw [hper] at h
    have hm : minContent ρ.at.parent + ((ρ.ω.period.toNat + a : ℕ) : ℤ) =
        minContent (antitranspose ρ.parent) + ((ρ.ω.period.toNat + a : ℕ) : ℤ) := by rw [hpar]
    rw [hm, show SkewGluing.height ρ.at.parent = SkewGluing.height (antitranspose ρ.parent) by
      rw [hpar], height_antitranspose_at hP hlt] at h
    exact h
  · have ha : ρ.ω.case = .a := by
      unfold MarkedInner.IsOrdinary AttachCase.IsMixed at ho
      cases hc : ρ.ω.case <;> simp_all
    exact coin_block_two_a hρ ha hk hau hlt

/-! ### The two-coincident counterpart -/

/-- **`𝒫(g, u)` and one component per band on a counterpart diagram with an original coincident
chart.**  `T` is a transport of the parent `Q`, which carries a proper legal coincident chart `ρ` of
period `B g` and is Schur-equal to a parent `P` that carries a proper legal chart of period `A g`
and is transported to the source. -/
theorem counterpart_parts_coin {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {S P Q T : Diagram} {χS ρ ρ' : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hcase : CoincidentCase c)
    (hsrc : CoincidentSource c S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q) (hQn : Q.card = n)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hk : markKind ρ.ω = .coincident) (hρ' : ρ'.IsProperLegal) (hρ'P : ρ'.IsChartOf P)
    (hper' : ρ'.period = ((A * g : ℕ) : ℤ)) (hTQ : IsTransportOf T Q) :
    HasPHeights T g u ∧
      ∀ i, 0 < i → i < L → ∃ C, bandComponents T g u i = {C} ∧ span C = u := by
  have hfr := hsrc.frame
  have hug := hfr.width_lt
  have hg : 0 < g := by omega
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨hHQ, hwid⟩ := counterpart_heights_coin c hnd hcase hsrc hSP hPc hρ hρQ hQn hs hper hk
    hρ' hρ'P hper'
  -- heights pass to the transport `T`
  have hspTQ : span T = span Q := span_of_transport hTQ
  have hhtT : ∀ x : ℕ, x < span Q →
      SkewGluing.height T (minContent T + x) = SkewGluing.height Q (minContent Q + x) := by
    intro x hx
    obtain ⟨t, rfl | rfl⟩ := hTQ
    · exact height_translate_at hQc t hx
    · have hQa := isConnectedSkew_antitranspose hQc
      rw [height_translate_at hQa t (by rw [span_antitranspose]; exact hx),
        height_antitranspose_at hQc hx]
  have hTc : IsConnectedSkew T := by
    obtain ⟨t, rfl | rfl⟩ := hTQ
    · exact isConnectedSkew_translate t hQc
    · exact isConnectedSkew_translate t (isConnectedSkew_antitranspose hQc)
  have hHT : HasPHeights T g u := hHQ.of_heights hTc hspTQ (fun x hx => hhtT x hx)
  refine ⟨hHT, fun i hi0 hiL => ?_⟩
  have hspQ : span Q = L * g + u := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hfr.span_eq]
  have hLQ : span Q / g = L := by rw [hspQ, span_div hug]
  have hL : span T / g = L := by rw [hspTQ, hLQ]
  have hpB : ρ.ω.period.toNat = B * g := by
    have : ρ.ω.period = ((B * g : ℕ) : ℤ) := hper
    rw [this, Int.toNat_natCast]
  have hBL : B < L := by have := hfr.add_le; have := hfr.A_two; omega
  have hB1 : 1 ≤ B := by have := hfr.B_two; omega
  refine band_single_of_heights hHT hL hfr.width_two (fun i' a h1 h2 hau => ?_) hi0 hiL
  have hlt : i' * g + a < span Q := by
    rw [hspQ]; have : i' * g < L * g := Nat.mul_lt_mul_of_pos_right h2 hg; omega
  rw [hhtT _ hlt]
  have h0 := coin_block_two hρ hk hρQ (a := a) (by rw [hwid]; exact hau)
    (by rw [hpB, hspQ]; have : B * g < L * g := Nat.mul_lt_mul_of_pos_right hBL hg; omega)
  rw [hpB] at h0
  rcases le_total i' B with h | h
  · rw [band_height_eq hHQ hLQ hug (by omega) h1 h hBL] at h0; exact h0
  · rw [band_height_eq hHQ hLQ hug (by omega) hB1 h h2]; exact h0

/-- Two coprime multiples of `g`, both at least `2`, differ. -/
theorem mul_ne_of_coprime {A B g : ℕ} (hA : 2 ≤ A) (hco : Nat.Coprime A B) (hg : 0 < g)
    (h : ((A * g : ℕ) : ℤ) = ((B * g : ℕ) : ℤ)) : False := by
  have h1 : A * g = B * g := by exact_mod_cast h
  have h2 : A = B := Nat.eq_of_mul_eq_mul_right hg h1
  subst h2
  have := Nat.Coprime.eq_one_of_dvd hco dvd_rfl
  omega

/-- **The two-coincident counterpart**: `𝒫(g, u)` and one component of span `u` per internal
band. -/
theorem counterpart_parts_two {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {S T : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hk : markKind χ.ω = .coincident) (hk' : markKind χ'.ω = .coincident)
    (hsrc : CoincidentSource c S χS A B g u m j k L r) (hT : CounterpartOf c S T B g) :
    HasPHeights T g u ∧
      ∀ i, 0 < i → i < L → ∃ C, bandComponents T g u i = {C} ∧ span C = u := by
  have hcase : CoincidentCase c := Or.inr ⟨hk, hk'⟩
  have hfr := hsrc.frame
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  obtain ⟨t, t', ⟨hq, h⟩ | ⟨hp, h⟩⟩ := hT
  · have hTH : IsTransportOf T H := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨t', Or.inl rfl⟩
      · exact ⟨t', Or.inr rfl⟩
    rcases hsrc.side with ⟨-, hSF, hpA, -, -⟩ | ⟨-, -, hqA, -, -⟩
    · exact counterpart_parts_coin c hnd hcase hsrc hSF hFc c.minH.1 c.minH.2.1 hHn c.schur hq hk'
        c.minF.1 c.minF.2.1 hpA hTH
    · exact (mul_ne_of_coprime hfr.A_two hfr.coprime hg (hqA.symm.trans hq)).elim
  · have hTF : IsTransportOf T F := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨t', Or.inl rfl⟩
      · exact ⟨t', Or.inr rfl⟩
    rcases hsrc.side with ⟨-, -, hpA, -, -⟩ | ⟨-, hSH, hqA, -, -⟩
    · exact (mul_ne_of_coprime hfr.A_two hfr.coprime hg (hpA.symm.trans hp)).elim
    · exact counterpart_parts_coin c hnd hcase hsrc hSH hHc c.minF.1 c.minF.2.1 c.area
        c.schur.symm hp hk c.minH.1 c.minH.2.1 hqA hTF

/-- **`CounterpartHeights` in the one-coincident regime** (`lem:one-coincident-entry`, "On the wide
side strengthen the zero-offset height induction in `lem:coincident-width`"), a named input. -/
def CounterpartHeightsOne : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → OneCoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g → HasPHeights T g u

/-- **`CounterpartBandSingle` in the one-coincident regime** (`lem:one-coincident-entry`, "Each
marked band is one actual connected span-`u` component on both sides"), a named input. -/
def CounterpartBandSingleOne : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → OneCoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g →
      ∀ i, 0 < i → i < L → ∃ C, bandComponents T g u i = {C} ∧ span C = u

/-- **`CounterpartHeights`** from its one-coincident half. -/
theorem counterpartHeights_of (h1 : CounterpartHeightsOne) : CounterpartHeights := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS T hT
  rcases hcase with h | ⟨hk, hk'⟩
  · exact h1 c S χS A B g u m j k L r hnd h hS T hT
  · exact (counterpart_parts_two c hnd hk hk' hS hT).1

/-- **`CounterpartBandSingle`** from its one-coincident half. -/
theorem counterpartBandSingle_of (h1 : CounterpartBandSingleOne) : CounterpartBandSingle := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS T hT
  rcases hcase with h | ⟨hk, hk'⟩
  · exact h1 c S χS A B g u m j k L r hnd h hS T hT
  · exact (counterpart_parts_two c hnd hk hk' hS hT).2

/-- **`IndicatorSeamEquality`** from the one-coincident counterpart inputs and the shift. -/
theorem indicatorSeamEquality_of_one (hH1 : CounterpartHeightsOne)
    (hB1 : CounterpartBandSingleOne) (hSh : CounterpartShift) : IndicatorSeamEquality :=
  indicatorSeamEquality_of_counterpart (counterpartHeights_of hH1) (counterpartBandSingle_of hB1)
    hSh

end SkewRibbonPeriod
