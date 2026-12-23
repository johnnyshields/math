/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.MarkedFlagCalibration
import SkewAreaInduction.MarkedCapTransport

/-!
# The zero-separation finite calibration

At zero coarse separation, the two typed operations act on a final partial period.
Their surviving physical flags are those of the actual lower marked copy. For an empty
mark the partial basis is empty and the two inserted ports have the same label.
-/

namespace SkewAreaInduction

open SkewGluing
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (letterOf)
open scoped Matrix

private theorem markedRowCells_one (η : MarkedInner) : markedRowCells η 1 = η.E := by
  have hr : rowCells 0 (1 : ℤ) = ({(0, 0)} : Diagram) := by decide
  change η.compose (rowCells 0 1) = η.E
  rw [hr, compose_zero_cell]

/-- The complete final partial period of the one-row calibration, with its two ports
activated in that period, gives the native flags of the actual mark, translated by τ. -/
theorem markedZeroFlags_nonempty {η : MarkedInner} (hη : η.IsLegalNonempty)
    {s t : ℤ} (hph : η.IsPhases s t) :
    let f := η.period
    let G := markedGenericFlags η s t 1
    let X := G.1.filter (f ≤ ·)
    let Y := G.2.filter (f ≤ ·)
    let x := f + s
    let y := f + t
    let A := betaX η.W
    let B := betaY η.W
    (match η.case with
    | .a => (insert x X, insert y Y)
    | .b => (X.erase y, Y.erase x)
    | .c => (insert x (X.erase y), Y)
    | .d => (X, insert y (Y.erase x))) =
      (A.image (f + ·), B.image (f + ·)) := by
  intro f G X Y x y A B
  have hf : 0 < f := hη.1.period_pos
  have hw : η.widthZ < f := hη.width_lt_period
  have hs₀ : 1 ≤ s := hph.1
  have hsN : s ≤ η.widthZ := hph.2.1
  have ht₀ : 0 ≤ t := hph.2.2.1
  have htN : t < η.widthZ := hph.2.2.2.1
  have hspan : (span η.E : ℤ) = f + η.widthZ := hη.1.1.span_eq
  have hcase : η.case = .a ∨ η.case = .b ∨ η.case = .c ∨ η.case = .d := by
    cases η.case <;> simp
  have finish {S T : Finset ℤ} (hT : T ⊆ Finset.Icc 0 η.widthZ)
      (hS : S ⊆ Finset.Icc f (f + η.widthZ))
      (hr : ∀ k : ℤ, 0 ≤ k → k ≤ η.widthZ → (f + k ∈ S ↔ k ∈ T)) :
      S = T.image (f + ·) := by
    ext z
    change z ∈ S ↔ z ∈ T.image (f + ·)
    constructor
    · intro hz
      have hb := Finset.mem_Icc.mp (hS hz)
      have e : f + (z - f) = z := by ring
      exact Finset.mem_image.mpr ⟨z - f, (hr _ (by omega) (by omega)).mp (e.symm ▸ hz), e⟩
    · intro hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      have hb := Finset.mem_Icc.mp (hT hk)
      exact (hr _ hb.1 hb.2).mpr hk
  have ⟨hA, hB⟩ := native_beta_bounds hη.nonemptyMark.2.1
  have ⟨hGX, hGY⟩ := markedGenericFlags_bounds hη.1 (Or.inr ⟨hη.2, hph⟩) Nat.one_pos
  rw [markedRowCells_one] at hGX hGY
  have hX : X ⊆ Finset.Icc f (f + η.widthZ) := by
    intro z hz
    obtain ⟨hz, h₀⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_Icc.mpr ⟨h₀, (Finset.mem_Icc.mp (hGX hz)).2.trans_eq hspan⟩
  have hY : Y ⊆ Finset.Icc f (f + η.widthZ) := by
    intro z hz
    obtain ⟨hz, h₀⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_Icc.mpr ⟨h₀, (Finset.mem_Icc.mp (hGY hz)).2.trans_eq hspan⟩
  have hx : x ∈ Finset.Icc f (f + η.widthZ) := Finset.mem_Icc.mpr ⟨by dsimp [x]; omega,
    by dsimp [x]; omega⟩
  have hy : y ∈ Finset.Icc f (f + η.widthZ) := Finset.mem_Icc.mpr ⟨by dsimp [y]; omega,
    by dsimp [y]; omega⟩
  have ins {S : Finset ℤ} {z : ℤ} (hS : S ⊆ Finset.Icc f (f + η.widthZ))
      (hz : z ∈ Finset.Icc f (f + η.widthZ)) : insert z S ⊆ Finset.Icc f (f + η.widthZ) :=
    Finset.insert_subset_iff.mpr ⟨hz, hS⟩
  have read (k : ℤ) (hk : 0 ≤ k) (hkN : k ≤ η.widthZ) :
      (k ∈ A ↔ Xw η.W k = 1) ∧ (k ∈ B ↔ Yw η.W k = 1) :=
    native_beta_words hη.nonemptyMark.2.1 hk hkN
  have step (k : ℤ) (hk : 0 ≤ k) (hkN : k ≤ η.widthZ) :
      (f + k ∈ betaX η.E ↔ Xw η.E (f + k) = 1) ∧
      (f + k ∈ betaY η.E ↔ Yw η.E (f + k) = 1) :=
    native_beta_words hη.isConnectedSkew_E (by omega) (by omega)
  have hsrow : span (rowCells 0 (1 : ℤ)) = 1 := by decide
  have active := congrArg Prod.fst
    (hη.1.compose_ports (Or.inr ⟨hη.2, hph⟩) (A := rowCells 0 (1 : ℤ))
      (isConnectedSkew_rowCells (by norm_num : (0 : ℤ) < 1)) 1 (by norm_num)
      (by rw [hsrow]; norm_num))
  have hR : Xw (rowCells 0 (1 : ℤ)) 1 = 1 := by
    have h := Xw_span (span_pos (isConnectedSkew_rowCells (by norm_num : (0 : ℤ) < 1)))
    simpa only [hsrow, Nat.cast_one] using h
  change (portDecode η.case s t f (markedRowCells η 1) 1).1 = _ at active
  rw [markedRowCells_one, hR] at active
  have hxR : x ∈ betaX η.E ↔ Xw η.E x = 1 := (step s (by omega) hsN).1
  have hxC : x ∈ betaY η.E ↔ Yw η.E x = 1 := (step s (by omega) hsN).2
  have basic (k : ℤ) (hk : 0 ≤ k) (hkN : k ≤ η.widthZ) :=
    native_upper_mark_words hη hph hk hkN
  dsimp only [f] at x y hX hY hx hy ins read step active hxR hxC ⊢
  rcases hcase with hc | hc | hc | hc <;> simp only [hc]
  · have hx' : x ∈ betaX η.E := hxR.mpr (by simpa [hc, portDecode, x] using active)
    refine Prod.ext (finish hA (ins hX hx) ?_) (finish hB (ins hY hy) ?_)
    · intro k hk hkN
      have hb := (basic k hk hkN).1
      simp only [hc, reduceCtorEq, or_self, false_and, ite_false, sub_zero] at hb
      have hr := (step k hk hkN).1.trans (hb ▸ (read k hk hkN).1.symm)
      by_cases hks : k = s
      · subst k; exact iff_of_true (Finset.mem_insert_self _ _) (hr.mp hx')
      · simpa [X, G, markedGenericFlags, markedRowCells_one, hc, x, f, hks, hk] using hr
    · intro k hk hkN
      have hb := (basic k hk hkN).2
      have ht' : η.period + k ≠ t := by dsimp [f] at hw; omega
      have h₀ : f ≤ η.period + k := by dsimp [f]; omega
      simp only [hc, reduceCtorEq, or_self, not_false_eq_true, true_and] at hb
      simp only [Y, G, markedGenericFlags, markedRowCells_one, hc, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_erase, f, h₀, y]
      rw [(step k hk hkN).2, (read k hk hkN).2, hb]
      by_cases he : k = t
      · subst k
        have hl : Yw η.W t = 0 ∨ Yw η.W t = 1 := Yw_bit hη.nonemptyMark.2.1 hk hkN
        rw [ite_eq_left (show t = t from rfl)] at hb
        have hz : Yw η.E (η.period + t) = 0 := by
          rcases hl with h | h <;> rcases
            Yw_bit hη.isConnectedSkew_E (k := η.period + t) (by omega) (by omega) with g | g <;>
            omega
        simp [hz]
      · simp [he, ht']
  · have hx' : x ∉ betaY η.E := fun h => by
      have he := hxC.mp h
      simp only [hc, portDecode, one_mul] at active
      change Yw η.E (η.period + s) = 1 at he
      omega
    refine Prod.ext (finish hA ((Finset.erase_subset _ _).trans hX) ?_)
      (finish hB ((Finset.erase_subset _ _).trans hY) ?_)
    · intro k hk hkN
      have hb := (basic k hk hkN).1
      have ht' : η.period + k ≠ t := by dsimp [f] at hw; omega
      have h₀ : f ≤ η.period + k := by dsimp [f]; omega
      simp only [hc, reduceCtorEq, true_or, true_and] at hb
      simp only [X, G, markedGenericFlags, markedRowCells_one, hc, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_insert, f, ht', h₀, false_or, y]
      rw [(step k hk hkN).1, (read k hk hkN).1, hb]
      by_cases he : k = t
      · subst k
        have hl : Xw η.W t = 0 ∨ Xw η.W t = 1 := Xw_bit hη.nonemptyMark.2.1 hk hkN
        rw [ite_eq_left (show t = t from rfl)] at hb
        have hz : Xw η.E (η.period + t) = 1 := by
          rcases hl with h | h <;> rcases
            Xw_bit hη.isConnectedSkew_E (k := η.period + t) (by omega) (by omega) with g | g <;>
            omega
        simp [hz]
      · simp [he]
    · intro k hk hkN
      have hb := (basic k hk hkN).2
      simp only [hc, reduceCtorEq, true_or, not_true_eq_false, false_and, ite_false, add_zero] at hb
      have hr := (step k hk hkN).2.trans (hb ▸ (read k hk hkN).2.symm)
      by_cases hks : k = s
      · subst k; exact iff_of_false (Finset.notMem_erase _ _) (fun h => hx' (hr.mpr h))
      · simpa [Y, G, markedGenericFlags, markedRowCells_one, hc, x, f, hks, hk] using hr
  · have hx' : x ∈ betaX η.E := hxR.mpr (by simpa [hc, portDecode, x] using active)
    have hts : t < s := hη.phases_lt (Or.inl hc) hph
    refine Prod.ext (finish hA (ins ((Finset.erase_subset _ _).trans hX) hx) ?_)
      (finish hB hY ?_)
    · intro k hk hkN
      have hb := (basic k hk hkN).1
      have ht' : η.period + k ≠ t := by dsimp [f] at hw; omega
      have h₀ : f ≤ η.period + k := by dsimp [f]; omega
      simp only [hc, reduceCtorEq, or_true, true_and] at hb
      simp only [X, G, markedGenericFlags, markedRowCells_one, hc, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_insert, f, ht', h₀, false_or, and_true, x, y]
      rw [(step k hk hkN).1, (read k hk hkN).1, hb]
      by_cases hs : k = s
      · subst k; simpa [hts.ne'] using (hxR.mp hx' : Xw η.E (η.period + s) = 1)
      · by_cases he : k = t
        · subst k
          have hl : Xw η.W t = 0 ∨ Xw η.W t = 1 := Xw_bit hη.nonemptyMark.2.1 hk hkN
          rw [ite_eq_left (show t = t from rfl)] at hb
          have hz : Xw η.E (η.period + t) = 1 := by
            rcases hl with h | h <;> rcases
              Xw_bit hη.isConnectedSkew_E (k := η.period + t) (by omega) (by omega) with g | g <;>
              omega
          simp [hz, hts.ne]
        · simp [hs, he]
    · intro k hk hkN
      have hb := (basic k hk hkN).2
      simp only [hc, reduceCtorEq, or_true, not_true_eq_false, false_and, ite_false, add_zero] at hb
      have hr := (step k hk hkN).2.trans (hb ▸ (read k hk hkN).2.symm)
      simpa [Y, G, markedGenericFlags, markedRowCells_one, hc, f, hk] using hr
  · have hx' : x ∉ betaY η.E := fun h => by
      have he := hxC.mp h
      simp only [hc, portDecode, one_mul] at active
      change Yw η.E (η.period + s) = 1 at he
      omega
    have hts : t < s := hη.phases_lt (Or.inr hc) hph
    refine Prod.ext (finish hA hX ?_) (finish hB (ins ((Finset.erase_subset _ _).trans hY) hy) ?_)
    · intro k hk hkN
      have hb := (basic k hk hkN).1
      simp only [hc, reduceCtorEq, or_self, false_and, ite_false, sub_zero] at hb
      have hr := (step k hk hkN).1.trans (hb ▸ (read k hk hkN).1.symm)
      simpa [X, G, markedGenericFlags, markedRowCells_one, hc, f, hk] using hr
    · intro k hk hkN
      have hb := (basic k hk hkN).2
      have ht' : η.period + k ≠ t := by dsimp [f] at hw; omega
      have h₀ : f ≤ η.period + k := by dsimp [f]; omega
      simp only [hc, reduceCtorEq, or_self, not_false_eq_true, true_and] at hb
      simp only [Y, G, markedGenericFlags, markedRowCells_one, hc, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_insert, f, h₀, x, y]
      rw [(step k hk hkN).2, (read k hk hkN).2, hb]
      by_cases hs : k = s
      · subst k
        have hn : Yw η.E (η.period + s) ≠ 1 := fun h => hx' (hxC.mpr h)
        simp [hts.ne', hn]
      · by_cases he : k = t
        · subst k
          have hl : Yw η.W t = 0 ∨ Yw η.W t = 1 := Yw_bit hη.nonemptyMark.2.1 hk hkN
          rw [ite_eq_left (show t = t from rfl)] at hb
          have hz : Yw η.E (η.period + t) = 0 := by
            rcases hl with h | h <;> rcases
              Yw_bit hη.isConnectedSkew_E (k := η.period + t) (by omega) (by omega) with g | g <;>
              omega
          simp [hz, hts.ne]
        · simp [hs, he, ht']

/-- The final partial period is the shifted initial prefix through the marked width.
Both ends of the interval are retained: this includes the zero-width singleton cut. -/
theorem markedGenericFlags_partial_period {η : MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t) :
    let G := markedGenericFlags η s t 1
    let d := η.period
    let w := η.widthZ
    G.1.filter (d ≤ ·) = (G.1.filter (· ≤ w)).image (· + d) ∧
    G.2.filter (d ≤ ·) = (G.2.filter (· ≤ w)).image (· + d) := by
  intro G d w
  obtain ⟨hx, hy⟩ := markedGenericFlags_suffix hη hf hph 1 1 Nat.one_pos
  obtain ⟨hu, hv⟩ := markedGenericFlags_prefix hη hf hph (a := 1) (m := 2)
    Nat.one_pos (by omega)
  simp only [Nat.cast_one, one_mul] at hx hy hu hv
  have eqn (U V : Finset ℤ) (hs : U.filter (d ≤ ·) = V.image (· + d))
      (hp : U.filter (· ≤ d + w) = V) :
      V.filter (d ≤ ·) = (V.filter (· ≤ w)).image (· + d) := by
    conv_lhs => rw [← hp, Finset.filter_comm, hs]
    ext k
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hk⟩
      exact ⟨z, ⟨hz, by omega⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by omega⟩
  exact ⟨eqn _ _ hx hu, eqn _ _ hy hv⟩

/-- The empty Mark has no generic flag at its zero-width final partial period. Its
zero-separation border therefore consists of the one physical unit entry. -/
theorem markedZeroFlags_empty {η : MarkedInner} (hη : η.IsLegalEmpty) :
    ((markedGenericFlags η 0 0 1).1.filter (η.period ≤ ·) = ∅) ∧
    ((markedGenericFlags η 0 0 1).2.filter (η.period ≤ ·) = ∅) := by
  have hwidth : (η.width : ℤ) = 0 := by
    change (span η.W : ℤ) = 0
    rw [hη.2]
    rfl
  have hN : (span η.E : ℤ) = η.period := by rw [hη.1.1.span_eq, hwidth, add_zero]
  have hphase : η.HasPhases 0 0 := Or.inl ⟨hη.2, rfl, rfl⟩
  obtain ⟨hr, hc⟩ := markedGenericFlags_bounds hη.1 hphase Nat.one_pos
  rw [markedRowCells_one, hN] at hr hc
  have hp := markedGenericFlags_ports hη.1 hphase Nat.one_pos (j := 1) (by norm_num)
    (by norm_num)
  simp only [hη.case_a, one_mul, add_zero] at hp
  have he (S : Finset ℤ) (hb : S ⊆ Finset.Icc 0 η.period) (hn : η.period ∉ S) :
      S.filter (η.period ≤ ·) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx hk
    have h := (Finset.mem_Icc.mp (hb hx)).2
    exact hn (le_antisymm h hk ▸ hx)
  exact ⟨he _ hr hp.1, he _ hc hp.2⟩

private theorem below_cut_partition (S : Finset ℤ) {d x : ℤ} (h : d ≤ x) :
    (S.filter (· < x)).card =
      (S.filter (· < d)).card + ((S.filter (d ≤ ·)).filter (· < x)).card := by
  have h₁ : (S.filter (· < x)).filter (· < d) = S.filter (· < d) := by
    ext k
    simp only [Finset.mem_filter]
    exact ⟨fun H => ⟨H.1.1, H.2⟩, fun H => ⟨⟨H.1, H.2.trans_le h⟩, H.2⟩⟩
  have h₂ : (S.filter (· < x)).filter (fun k => ¬ k < d) =
      (S.filter (d ≤ ·)).filter (· < x) := by
    ext k
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun H => ⟨⟨H.1.1, H.2⟩, H.1.2⟩, fun H => ⟨⟨H.1.1, H.2⟩, H.1.2⟩⟩
  rw [← h₁, ← h₂]
  exact (Finset.card_filter_add_card_filter_not (s := S.filter (· < x)) (· < d)).symm

/-- The true final partial block has the same constant sorting factor as the positive
row calibrations after removal of exactly one whole-period sign. -/
theorem markedZeroOrderExponent {η : MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t) :
    let G := markedGenericFlags η s t 1
    let d := η.period
    let X := G.1.filter (d ≤ ·)
    let Y := G.2.filter (d ≤ ·)
    let ℓ := (G.1.filter (· < d)).card
    oneRowPortOrderExponent η.case G.1 G.2 (d + s) t =
      ℓ + oneRowPortOrderExponent η.case X Y (d + s) (d + t) := by
  intro G d X Y ℓ
  have hf₀ : 0 < d := hη.period_pos
  have hwidth : η.widthZ < d := hη.2.2.1.2
  obtain ⟨hs₀, hs, ht₀, ht⟩ : 0 ≤ s ∧ s ≤ η.widthZ ∧ 0 ≤ t ∧ t ≤ η.widthZ := by
    rcases hph with ⟨_, rfl, rfl⟩ | ⟨_, h⟩
    · exact ⟨le_rfl, by unfold MarkedInner.widthZ; positivity,
        le_rfl, by unfold MarkedInner.widthZ; positivity⟩
    · exact ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1.le⟩
  obtain ⟨hx', hy'⟩ := markedGenericFlags_partial_period hη hf hph
  have hbelow (U V : Finset ℤ) (hV : V = (U.filter (· ≤ η.widthZ)).image (· + d)) :
      (V.filter (· < d + t)).card = (U.filter (· < t)).card := by
    rw [hV]
    have e : ((U.filter (· ≤ η.widthZ)).image (· + d)).filter (· < d + t) =
        (U.filter (· < t)).image (· + d) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨z, ⟨hz, _⟩, rfl⟩, hb⟩
        exact ⟨z, ⟨hz, by omega⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hb⟩, rfl⟩
        exact ⟨⟨z, ⟨hz, hb.le.trans ht⟩, rfl⟩, by omega⟩
    rw [e, Finset.card_image_of_injective _ (add_left_injective d)]
  have hXt := hbelow G.1 X hx'
  have hYt := hbelow G.2 Y hy'
  have hXx := below_cut_partition G.1 (d := d) (x := d + s) (by omega)
  have hYx : Y.filter (d + s < ·) = G.2.filter (d + s < ·) := by
    ext k
    simp only [Y, Finset.mem_filter]
    exact ⟨fun H => ⟨H.1.1, H.2⟩, fun H => ⟨⟨H.1, by omega⟩, H.2⟩⟩
  have hXcard : G.1.card = ℓ + X.card := by
    simpa only [X, ℓ, not_lt] using
      (Finset.card_filter_add_card_filter_not (s := G.1) (· < d)).symm
  have hcase : η.case = .a ∨ η.case = .b ∨ η.case = .c ∨ η.case = .d := by
    cases η.case <;> simp
  have hport := markedGenericFlags_ports hη hph Nat.one_pos (j := 1) (by norm_num)
    (by norm_num)
  rcases hcase with hc | hc | hc | hc <;> simp only [hc, oneRowPortOrderExponent]
  · rw [hXx, hYt]
    exact Nat.add_assoc _ _ _
  · have hmem : d + t ∈ X := by
      simp only [hc, one_mul] at hport
      exact Finset.mem_filter.mpr ⟨hport.2, by omega⟩
    have hcut : (X.filter (· < d + t)).card < X.card := by
      have hsub : X.filter (· < d + t) ⊆ X.erase (d + t) := by
        intro k hk
        obtain ⟨h, hk'⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_erase.mpr ⟨hk'.ne, h⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at hle
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    rw [hXcard, hYx, hXt] at *
    omega
  · rw [hXx, hXt]
    exact Nat.add_assoc _ _ _
  · rw [hXcard, hYx, hYt]
    omega

set_option maxHeartbeats 1000000 in
/-- The determinant of the zero-separation border really is the whole of the lower
marked copy, multiplied by its exact one-pair sorting sign. -/
theorem markedZeroBorder_det {η : MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {n : ℕ} (X Y : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t 1).1.filter (η.period ≤ ·))
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t 1).2.filter (η.period ≤ ·)) :
    let G := markedGenericFlags η s t 1
    let P := (G.1.filter (η.period ≤ ·), G.2.filter (η.period ≤ ·))
    let x := η.period + s
    let y := η.period + t
    (markedPortBorder X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)
      (markedInsertRow η) (markedInsertCol η)).det =
    (-1 : PhysicalCoframeField) ^ oneRowPortOrderExponent η.case P.1 P.2 x y *
      algebraMap Lambda PhysicalCoframeField (cellSchur η.W) := by
  intro G P x y
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hphase⟩
  · let h : η.IsLegalEmpty := ⟨hη, hW⟩
    obtain ⟨he, _⟩ := markedZeroFlags_empty h
    have hn : n = 0 := by
      have hcard := congrArg Finset.card (hSX.trans he)
      simpa only [Finset.card_image_of_injective _ hX.injective, Finset.card_univ,
        Fintype.card_fin, Finset.card_empty] using hcard
    subst n
    let : Unique (Fin 0 ⊕ Fin 1) :=
      { default := Sum.inr 0
        uniq := fun z => match z with
          | .inl i => Fin.elim0 i
          | .inr j => congrArg Sum.inr (Fin.ext (by have := j.isLt; omega)) }
    have hP : P.1 = ∅ ∧ P.2 = ∅ := markedZeroFlags_empty h
    rw [markedPortBorder, show markedInsertRow η = true by simp [markedInsertRow, h.case_a],
      show markedInsertCol η = true by simp [markedInsertCol, h.case_a],
      coordinatePortBorder_hh, Matrix.det_unique]
    rw [show oneRowPortOrderExponent η.case P.1 P.2 x y = 0 by
      simp [oneRowPortOrderExponent, h.case_a, hP.1, hP.2]]
    rw [hW]
    change letterOf physicalCoframeLetters ((η.period + 0) - (η.period + 0)) = _
    simp [letterOf, cellSchur_empty]
  · let h : η.IsLegalNonempty := ⟨hη, hW⟩
    let R := (cellProfile η.W).2
    let U (i : Fin ((cellProfile η.W).1 + 1)) := η.period + R.xi i
    let V (j : Fin ((cellProfile η.W).1 + 1)) := η.period + R.zeta j
    have hU : StrictAnti U := by
      intro i j hij
      change η.period + R.xi j < η.period + R.xi i
      exact add_lt_add_right (R.xi_strictAnti hij) _
    have hV : StrictAnti V := by
      intro i j hij
      change η.period + R.zeta j < η.period + R.zeta i
      exact add_lt_add_right (R.zeta_strictAnti hij) _
    have hUX : Finset.univ.image U = (betaX η.W).image (η.period + ·) :=
      Finset.image_image.symm
    have hVY : Finset.univ.image V = (betaY η.W).image (η.period + ·) :=
      Finset.image_image.symm
    have hflags := (markedZeroFlags_nonempty h hphase).symm
    change _ = (match η.case with
      | .a => (insert x P.1, insert y P.2)
      | .b => (P.1.erase y, P.2.erase x)
      | .c => (insert x (P.1.erase y), P.2)
      | .d => (P.1, insert y (P.2.erase x))) at hflags
    rw [← hUX, ← hVY] at hflags
    have hp := markedGenericFlags_ports hη (Or.inr ⟨hW, hphase⟩) Nat.one_pos (j := 1)
      (by norm_num) (by norm_num)
    have hx : η.period ≤ x := by have := hphase.1; dsimp [x]; omega
    have hy : η.period ≤ y := by have := hphase.2.2.1; dsimp [y]; omega
    have hOcc : (fun ac : AttachCase => match ac with
      | .a => x ∉ P.1 ∧ y ∉ P.2
      | .b => x ∈ P.2 ∧ y ∈ P.1
      | .c => x ∉ P.1 ∧ y ∈ P.1 ∧ y < x
      | .d => x ∈ P.2 ∧ y ∉ P.2 ∧ y < x) η.case := by
      rcases (show η.case = .a ∨ η.case = .b ∨ η.case = .c ∨ η.case = .d by
        cases η.case <;> simp) with hc | hc | hc | hc <;>
        simp only [hc, P, Finset.mem_filter, hx, hy, and_true] <;>
        simp only [hc, one_mul] at hp
      · exact hp
      · exact hp
      · exact ⟨hp.1, hp.2, add_lt_add_right (h.phases_lt (Or.inl hc) hphase) _⟩
      · exact ⟨hp.1, hp.2, add_lt_add_right (h.phases_lt (Or.inr hc) hphase) _⟩
    have he := onePairActualBorder_orderExponent η.case x y X Y U V hX hY hU hV P
      hSX hSY hflags hOcc (fun u v => SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters (u - v))
    have hcases : η.case = .a ∨ η.case = .b ∨ η.case = .c ∨ η.case = .d := by
      cases η.case <;> simp
    have hread : (markedPortBorder X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)
        (markedInsertRow η) (markedInsertCol η)).det =
        (-1 : PhysicalCoframeField) ^ oneRowPortOrderExponent η.case P.1 P.2 x y *
          (Matrix.of fun i j => letterOf physicalCoframeLetters (U i - V j)).det := by
      rcases hcases with hc | hc | hc | hc <;>
        simpa [markedPortBorder, markedInsertRow, markedInsertCol, hc] using he
    rw [hread]
    congr 1
    have hM : (Matrix.of fun i j =>
        SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters (U i - V j)) =
        SkewCoframeRigidity.Coframe.fullMatrixOf physicalCoframeLetters (profileBetaDiagram R) := by
      ext i j
      change SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
        (η.period + R.xi i - (η.period + R.zeta j)) = _
      rw [show η.period + R.xi i - (η.period + R.zeta j) = R.xi i - R.zeta j by ring]
      rfl
    rw [hM]
    change SkewCoframeRigidity.Coframe.schurOf physicalCoframeLetters (profileBetaDiagram R) = _
    rw [physical_schur_eq, ← cellSchur_of_isConnectedSkew h.nonemptyMark.2.1]

set_option maxHeartbeats 1400000 in
/-- The cap-free same-level response is the signed lower marked whole divided
by the determinant of the actual final partial basis. The first period has
nonzero determinant and contributes its own sorting sign to the common scale. -/
theorem markedZeroResponse_and_basis {η : MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {n k : ℕ} (X Y : Fin n → ℤ) (L M : Fin k → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hL : StrictAnti L) (hM : StrictAnti M)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t 1).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t 1).2)
    (hSL : Finset.univ.image L = (markedGenericFlags η s t 1).1.filter (· < η.period))
    (hSM : Finset.univ.image M = (markedGenericFlags η s t 1).2.filter (· < η.period)) :
    let d := η.period
    let G := markedGenericFlags η s t 1
    let B := (Matrix.of fun i j => letterOf physicalCoframeLetters (X i - Y j)).det
    let Δ := (Matrix.of fun i j => letterOf physicalCoframeLetters (L i - M j)).det
    let ℓ := (G.1.filter (· < d)).card
    let e := oneRowPortOrderExponent η.case G.1 G.2 (d + s) t
    Δ ≠ 0 ∧
    markedRightResponse X Y (span (markedRowCells η 1)) (d + s) (d + t) 0
      (markedInsertRow η) (markedInsertCol η) =
      (((-1 : PhysicalCoframeField) ^ ℓ * Δ) *
        ((-1 : PhysicalCoframeField) ^ e *
          algebraMap Lambda PhysicalCoframeField (cellSchur η.W))) / B := by
  intro d G B Δ ℓ e
  let N := (span (markedRowCells η 1) : ℤ)
  let x := d + s
  let y := d + t
  let br := markedInsertRow η
  let bc := markedInsertCol η
  let A : Matrix (Fin n) (Fin n) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters (X i - Y j)
  have hA : A.det ≠ 0 := by
    simpa only [terminalRowLabel_zero] using
      actualCappedBasis_ne_zero hη hph Nat.one_pos X Y hX hY hSX hSY 0
  have hbal := markedGenericFlags_prefix_card_eq hη hf hph Nat.one_pos
  change (G.1.filter (· < d)).card = (G.2.filter (· < d)).card at hbal
  have hh : SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) (d - 1) = 0 := by
    rw [hSX, hSY]
    have he (S : Finset ℤ) : S.filter (· ≤ d - 1) = S.filter (· < d) :=
      Finset.filter_congr fun _ _ => by omega
    change ((G.2.filter (· ≤ d - 1)).card : ℤ) - (G.1.filter (· ≤ d - 1)).card = 0
    rw [he, he, hbal, sub_self]
  have hc := markedSquareCut_common X Y hX hY d hh
  let J := {i : Fin n // ¬ X i < d}
  let E := Equiv.sumCompl (fun i : Fin n => X i < d)
  let P := A.submatrix (E ∘ Sum.inl) (E ∘ Sum.inl)
  let C := A.submatrix (E ∘ Sum.inr) (E ∘ Sum.inl)
  let Q := A.submatrix (E ∘ Sum.inr) (E ∘ Sum.inr)
  have hN : d ≤ N := by
    change η.period ≤ (span (markedRowCells η 1) : ℤ)
    rw [markedRowCells_one, hη.1.span_eq]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hy : d ≤ y := le_add_of_nonneg_right (hph.facts hη).1.2.2.1
  have hDec : A.submatrix E E = Matrix.fromBlocks P 0 C Q := by
    simpa only [terminalRowLabel_zero] using markedCappedBasis_split X Y hc hN 0
  have hprod : B = Δ * Q.det := by
    change A.det = _
    rw [← Matrix.det_submatrix_equiv_self E A, hDec, Matrix.det_fromBlocks_zero₁₂]
    have hfirst := markedGenericFlags_firstPeriod_det hη hf hph Nat.one_pos X Y L M
      hX hY hL hM hSX hSY hSL hSM
    change P.det = Δ at hfirst
    rw [hfirst]
  have hB : B ≠ 0 := hA
  have hΔQ : Δ ≠ 0 ∧ Q.det ≠ 0 := mul_ne_zero_iff.mp (hprod ▸ hB)
  let T : Finset ℤ × Finset ℤ := (G.1.filter (d ≤ ·), G.2.filter (d ≤ ·))
  have split_card (Z : Finset ℤ) :
      (Z.filter (· < d)).card + (Z.filter (d ≤ ·)).card = Z.card := by
    simpa only [not_lt] using (Finset.card_filter_add_card_filter_not (s := Z) (· < d))
  have hT : T.2.card = T.1.card := by
    have h₁ := split_card G.1
    have h₂ := split_card G.2
    have hcard := (markedGenericFlags_height hη hph Nat.one_pos).1
    change G.1.card = G.2.card at hcard
    change (G.2.filter (d ≤ ·)).card = (G.1.filter (d ≤ ·)).card
    omega
  obtain ⟨U, hU, hSU⟩ := exists_beta_enumeration T.1 rfl
  obtain ⟨V, hV, hSV⟩ := exists_beta_enumeration T.2 hT
  have hx' : (Finset.univ.image X).filter (d ≤ ·) = (Finset.univ.image U).image (· + 0) := by
    rw [hSX, hSU]
    simp [T, G, d]
  have hy' : (Finset.univ.image Y).filter (d ≤ ·) = (Finset.univ.image V).image (· + 0) := by
    rw [hSY, hSV]
    simp [T, G, d]
  obtain ⟨r, hr⟩ := exists_translatedFilteredOrder X U hX.injective hU.injective (d ≤ ·) hx'
  obtain ⟨c, hcol⟩ := exists_translatedFilteredOrder Y V hY.injective hV.injective (d ≤ ·) hy'
  let er : {i : Fin n // d ≤ X i} ≃ J :=
    Equiv.subtypeEquivRight (fun _ => not_lt.symm)
  let ec : {i : Fin n // d ≤ Y i} ≃ J :=
    Equiv.subtypeEquivRight (fun i => not_lt.symm.trans (not_congr (hc i)).symm)
  let u := r.trans er
  let v := c.trans ec
  have hu (i) : X (u i).val = U i := by
    change X (r i).val = U i
    simpa only [add_zero] using hr i
  have hv (j) : Y (v j).val = V j := by
    change Y (c j).val = V j
    simpa only [add_zero] using hcol j
  have he := orderedTranslations_eq X Y U V (d := 0) hX hY hU hV u v
    (by simpa only [add_zero] using hu) (by simpa only [add_zero] using hv)
  let H := Matrix.of fun i j => letterOf physicalCoframeLetters (U i - V j)
  have hQ : Q.submatrix u u = H := by
    ext i j
    change letterOf physicalCoframeLetters (X (u i).val - Y (u j).val) =
      letterOf physicalCoframeLetters (U i - V j)
    rw [hu, he, hv]
  have hD : Q.det = H.det := by rw [← Matrix.det_submatrix_equiv_self u Q, hQ]
  have hH : H.det ≠ 0 := hD ▸ hΔQ.2
  have hresp : markedRightResponse X Y N x y 0 br bc =
      markedRightResponse U V N x y 0 br bc := by
    let w := fun j : J => cappedOperation br N 0 x (Y j.val)
    let q := fun i : J => cappedOperation bc N 0 (X i.val) y
    have hcut := markedRightResponse_crop_suffix X Y (x := x) hc hN hy 0 br bc
    have hAn : (Matrix.of fun i j => letterOf physicalCoframeLetters
        (terminalRowLabel N 0 (X i) - Y j)).det ≠ 0 := by
      simpa only [terminalRowLabel_zero] using hA
    have hM : (Matrix.of fun (i j : J) => letterOf physicalCoframeLetters (X i.val - Y j.val)) = Q := by
      ext i j
      rfl
    have hs : markedRightResponse X Y N x y 0 br bc =
      (if br && bc then letterOf physicalCoframeLetters (x - y) else 0) -
        w ⬝ᵥ (Q⁻¹ *ᵥ q) := by
      have h := (hcut hAn).2
      simp only [terminalRowLabel_zero] at h
      change _ = (if br && bc then letterOf physicalCoframeLetters (x - y) else 0) -
        w ⬝ᵥ ((Matrix.of fun (i j : J) =>
          letterOf physicalCoframeLetters (X i.val - Y j.val))⁻¹ *ᵥ q) at h
      rw [hM] at h
      exact h
    have hi := markedResponse_reindex Q u u q w hΔQ.2 (hQ.symm ▸ hH)
    have hw : w ∘ u = fun i => cappedOperation br N 0 x (V i) := by
      funext i
      change cappedOperation br N 0 x (Y (u i).val) = _
      rw [he, hv]
    have hq : q ∘ u = fun i => cappedOperation bc N 0 (U i) y := by
      funext i
      change cappedOperation bc N 0 (X (u i).val) y = _
      rw [hu]
    rw [hs, ← hi, hQ, hw, hq]
    simp only [markedRightResponse, terminalRowLabel_zero, H]
  let F := markedPortBorder U V (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) br bc
  have hF := markedPortEffective_det F hH
  have hscalar : (markedPortEffective F).det = markedRightResponse U V N x y 0 br bc := by
    let : Unique (Fin 1) :=
      { default := 0, uniq := fun i => Fin.ext (by have := i.isLt; omega) }
    rw [Matrix.det_unique]
    change markedPortEffective F 0 0 = _
    have h := markedPortEffective_eq_rightResponse U V (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)
      br bc N 0 0 0
    simpa only [terminalRowLabel_zero, F, markedPortBorder] using h
  rw [hscalar] at hF
  change F.det = H.det * _ at hF
  have hzero := markedZeroBorder_det hη hph U V hU hV hSU hSV
  change F.det = _ at hzero
  have hexp := markedZeroOrderExponent hη hf hph
  change e = ℓ + oneRowPortOrderExponent η.case T.1 T.2 x y at hexp
  have hsign : (-1 : PhysicalCoframeField) ^ ℓ * (-1) ^ e =
      (-1 : PhysicalCoframeField) ^ oneRowPortOrderExponent η.case T.1 T.2 x y := by
    rw [hexp, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  refine ⟨hΔQ.1, ?_⟩
  change markedRightResponse X Y N x y 0 br bc = _
  rw [hresp]
  apply (eq_div_iff hB).2
  rw [hprod, hD, mul_left_comm, mul_comm _ H.det, ← hF, hzero]
  linear_combination -(Δ * algebraMap Lambda PhysicalCoframeField (cellSchur η.W)) * hsign

end SkewAreaInduction
