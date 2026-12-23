/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedHeadFlagsAtPins
import SkewRestorationBash.Exit.MixedWindowFlags
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.Exit.LiveFlagsBeta
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOpposite
import SkewRestorationBash.OrdinaryPinch

/-!
# The flags of the heads of the mate, from the pin-level data at every live pin

`MixedLivePinCaps W Hf w p Cc rc j` is the conclusion of `mixed_live_caps_at_pin` at the live pin `j`,
for a mate `Hf` read forward and turned, with the caps `(Cc σ, rc σ)` of the two readings: window
components `U' σ` of span `w` with the Schur function of the mark `W` whose words are those of the two
windows, the beta diagrams `E σ` of the two heads, the dictionary between their closed flags and the
flags of `U' σ`, and the cap shape (the deficient cap with exactly the proper columns of its head and
all rows but one, the other cap with all rows and one inserted column).  It is to be discharged at
every live pin for an all-live chart by `mixed_live_pin_data_of_chart`.

`mixed_pin_flags_consistent` derives from that family the closed flags `XN σ`, `YN σ` of the heads
(the same at every pin), the reflection `XN (!σ) = reflect (YN σ)`, the words of every window in terms
of them, and the cap shapes in terms of them.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (rowSet colSet span)
open SkewCofactorIndependence (BetaDiagram)

/-- Natural-number flags as integer flags. -/
def castFlags (S : Finset ℕ) : Finset ℤ := S.image (fun x : ℕ => (x : ℤ))

theorem mem_castFlags {S : Finset ℕ} {x : ℕ} : (x : ℤ) ∈ castFlags S ↔ x ∈ S := by
  unfold castFlags
  rw [Finset.mem_image]
  exact ⟨fun ⟨n, hn, e⟩ => by rwa [← Int.ofNat_inj.mp e], fun h => ⟨x, h, rfl⟩⟩

theorem castFlags_inj : Function.Injective (fun x : ℕ => (x : ℤ)) := fun _ _ h => Int.ofNat_inj.mp h

theorem card_castFlags (S : Finset ℕ) : (castFlags S).card = S.card :=
  Finset.card_image_of_injective _ castFlags_inj

theorem sum_castFlags (S : Finset ℕ) : ∑ i ∈ castFlags S, i = ∑ x ∈ S, (x : ℤ) :=
  Finset.sum_image fun _ _ _ _ h => castFlags_inj h

theorem castFlags_erase (S : Finset ℕ) (a : ℕ) :
    castFlags (S.erase a) = (castFlags S).erase (a : ℤ) :=
  Finset.image_erase castFlags_inj S a

theorem castFlags_insert (S : Finset ℕ) (a : ℕ) :
    castFlags (insert a S) = insert (a : ℤ) (castFlags S) :=
  Finset.image_insert _ _ _

theorem castFlags_eq_of_nonneg {S : Finset ℕ} {T : Finset ℤ} (hT : ∀ z ∈ T, 0 ≤ z)
    (h : ∀ x : ℕ, x ∈ S ↔ (x : ℤ) ∈ T) : castFlags S = T := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact (h n).mp hn
  · intro hz
    have h0 := hT z hz
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact mem_castFlags.mpr ((h n).mpr hz)

/-- **The closed flags of a connected diagram have nonnegative height, positive inside the span.** -/
theorem betaXY_height {U : Diagram} (hU : IsConnectedSkew U) :
    (∀ k : ℤ, 0 ≤ height (betaX U) (betaY U) k) ∧
      (∀ k : ℤ, 0 ≤ k → k < (SkewGluing.span U : ℤ) →
        1 ≤ height (betaX U) (betaY U) k) := by
  classical
  have hsq : (betaX U).card = (betaY U).card := by
    rw [SkewRibbonPeriod.betaX, SkewRibbonPeriod.betaY,
      Finset.card_image_of_injective _ (cellProfile U).2.xi_strictAnti.injective,
      Finset.card_image_of_injective _ (cellProfile U).2.zeta_strictAnti.injective]
  have hpos : ∀ k : ℤ, 0 ≤ k → k < (SkewGluing.span U : ℤ) →
      1 ≤ height (betaX U) (betaY U) k := by
    intro k hk0 hk1
    rw [asym_betaX_eq_fullRows hU, asym_betaY_eq_fullCols hU]
    exact ordinary_flag_height_pos hU hk0 hk1
  refine ⟨fun k => ?_, hpos⟩
  by_cases h₀ : k < 0
  · unfold SkewRibbonPeriod.height
    rw [Finset.filter_false_of_mem (fun i hi hik => by have := (mem_betaY_le U hU hi).1; omega),
      Finset.filter_false_of_mem (fun i hi hik => by have := (mem_betaX_le U hU hi).1; omega)]
    simp
  · by_cases h₁ : k < (SkewGluing.span U : ℤ)
    · have := hpos k (by omega) h₁
      omega
    · unfold SkewRibbonPeriod.height
      rw [Finset.filter_true_of_mem (fun i hi => (mem_betaY_le U hU hi).2.le.trans (by omega)),
        Finset.filter_true_of_mem (fun i hi => (mem_betaX_le U hU hi).2.trans (by omega)), hsq,
        sub_self]

/-- **The pin-level conclusion at the live pin `j`.** -/
def MixedLivePinCaps (W Hf : Diagram) (w p : ℕ) (Cc rc : Bool → Finset ℕ) (j : ℕ) : Prop :=
  ∃ (E : Bool → BetaDiagram ((cellProfile W).1 + 1)) (U' : Bool → Diagram),
    (∀ σ, IsConnectedSkew (U' σ)) ∧ (∀ σ, SkewGluing.span (U' σ) = w) ∧
    (∀ σ, cellSchur (U' σ) = cellSchur W) ∧
    (∀ σ (k : ℕ), k ≤ w →
      Xw (if σ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = Xw (U' σ) (k : ℤ) ∧
        Yw (if σ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = Yw (U' σ) (k : ℤ)) ∧
    (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧
    (∀ σ, (∀ x : ℕ, x ∈ insert w (rowSet (E σ)) ↔ (x : ℤ) ∈ betaX (U' σ)) ∧
      (∀ y : ℕ, y ∈ insert 0 (colSet (E σ)) ↔ (y : ℤ) ∈ betaY (U' σ))) ∧
    ∃ τ : Bool,
      (Cc τ = colSet (E τ) ∧ ∃ a ∈ insert w (rowSet (E τ)), a ∉ rc τ ∧
        rc τ = (insert w (rowSet (E τ))).erase a) ∧
      (∃ u, u ∉ colSet (E (!τ)) ∧ Cc (!τ) = insert u (colSet (E (!τ))) ∧
        rc (!τ) = insert w (rowSet (E (!τ))))

/-- **The closed head flags of the mate from the pin-level data at every live pin.** -/
theorem mixed_pin_flags_consistent {W Hf : Diagram} {w p M : ℕ} (hWc : IsConnectedSkew W)
    (hf : IsConnectedSkew Hf) (hsp : SkewGluing.span Hf = M * p + w) (hM : 2 ≤ M)
    (Cc rc : Bool → Finset ℕ) (h0Cc : ∀ σ, 0 ∉ Cc σ)
    (hpin : ∀ j, 0 < j → j < M → MixedLivePinCaps W Hf w p Cc rc j) :
    ∃ (XN YN : Bool → Finset ℕ) (τ : Bool) (a u : ℕ),
      (∀ σ, (XN σ).card = (cellProfile W).1 + 1 ∧ (YN σ).card = (cellProfile W).1 + 1) ∧
      (∀ σ, (∀ x ∈ XN σ, x ≤ w) ∧ (∀ y ∈ YN σ, y ≤ w) ∧ w ∈ XN σ ∧ 0 ∈ YN σ) ∧
      (∀ j, 0 < j → j < M → ∀ σ (k : ℕ), k ≤ w →
        (Xw (if σ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = 1 ↔ k ∈ XN σ) ∧
        (Yw (if σ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = 1 ↔ k ∈ YN σ)) ∧
      (∀ σ (k : ℕ), k ≤ w → (k ∈ XN (!σ) ↔ w - k ∈ YN σ) ∧ (k ∈ YN (!σ) ↔ w - k ∈ XN σ)) ∧
      (Cc τ = (YN τ).erase 0 ∧ a ∈ XN τ ∧ a ∉ rc τ ∧ rc τ = (XN τ).erase a ∧
        u ∉ YN (!τ) ∧ Cc (!τ) = insert u ((YN (!τ)).erase 0) ∧ rc (!τ) = XN (!τ)) ∧
      (∀ σ, (∑ x ∈ XN σ, (x : ℤ)) - ∑ y ∈ YN σ, (y : ℤ) = (W.card : ℤ)) ∧
      (∀ σ (k : ℤ), 0 ≤ height (castFlags (XN σ)) (castFlags (YN σ)) k) ∧
      (∀ σ (k : ℤ), 0 ≤ k → k < (w : ℤ) → 1 ≤ height (castFlags (XN σ)) (castFlags (YN σ)) k) := by
  classical
  obtain ⟨E, U, hUc, hUw, hUS, hword, hE, hEw, hdict, τ, hcapsτ⟩ := hpin 1 one_pos (by omega)
  have hw0 : ∀ (F : BetaDiagram ((cellProfile W).1 + 1)), span F = w → w ∉ rowSet F := by
    intro F hF h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hlt := SkewCoframeRigidity.Coframe.rowPos_lt_span F j
    rw [hF, hj] at hlt
    exact (lt_irrefl _) hlt
  have h00 : ∀ (F : BetaDiagram ((cellProfile W).1 + 1)), 0 ∉ colSet F := by
    intro F h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have := SkewCoframeRigidity.Coframe.colPos_pos F j
    omega
  -- the closed flags of the heads at the pin 1
  let XN : Bool → Finset ℕ := fun σ => insert w (rowSet (E σ))
  let YN : Bool → Finset ℕ := fun σ => insert 0 (colSet (E σ))
  -- pin independence
  have hind : ∀ j, 0 < j → j < M → ∃ (Ej : Bool → BetaDiagram ((cellProfile W).1 + 1))
      (Uj : Bool → Diagram), (∀ σ, IsConnectedSkew (Uj σ)) ∧ (∀ σ, SkewGluing.span (Uj σ) = w) ∧
      (∀ σ (k : ℕ), k ≤ w →
        Xw (if σ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = Xw (Uj σ) (k : ℤ) ∧
          Yw (if σ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = Yw (Uj σ) (k : ℤ)) ∧
      (∀ σ, (∀ x : ℕ, x ∈ XN σ ↔ (x : ℤ) ∈ betaX (Uj σ)) ∧
        (∀ y : ℕ, y ∈ YN σ ↔ (y : ℤ) ∈ betaY (Uj σ))) := by
    intro j hj hjM
    obtain ⟨Ej, Uj, hUjc, hUjw, hUjS, hwordj, hEj, hEwj, hdictj, τj, hcapsj⟩ := hpin j hj hjM
    have key := mixed_live_head_flags_two_pins (w := w) (r := (cellProfile W).1) hWc Cc rc h0Cc E Ej
      hEw hEwj U Uj hUc hUjc hUw hUjw hUS hUjS (fun σ x => (hdict σ).1 x) (fun σ y => (hdict σ).2 y)
      (fun σ x => (hdictj σ).1 x) (fun σ y => (hdictj σ).2 y) ⟨τ, hcapsτ⟩ ⟨τj, hcapsj⟩
    refine ⟨Ej, Uj, hUjc, hUjw, hwordj, fun σ => ⟨fun x => ?_, fun y => ?_⟩⟩
    · have e : x ∈ XN σ ↔ x ∈ insert w (rowSet (Ej σ)) := by simp only [XN, (key σ).1]
      exact e.trans ((hdictj σ).1 x)
    · have e : y ∈ YN σ ↔ y ∈ insert 0 (colSet (Ej σ)) := by simp only [YN, (key σ).2]
      exact e.trans ((hdictj σ).2 y)
  -- the window words at every live pin
  have hwin : ∀ j, 0 < j → j < M → ∀ σ (k : ℕ), k ≤ w →
      (Xw (if σ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = 1 ↔ k ∈ XN σ) ∧
      (Yw (if σ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = 1 ↔ k ∈ YN σ) := by
    intro j hj hjM σ k hk
    obtain ⟨Ej, Uj, hUjc, hUjw, hwordj, hdj⟩ := hind j hj hjM
    obtain ⟨h1, h2⟩ := hwordj σ k hk
    have a0 := mixed_words_iff_closed_flags (hUjc σ) (k := k) (by rw [hUjw σ]; exact hk)
    rw [h1, h2]
    exact ⟨a0.1.trans ((hdj σ).1 k).symm, a0.2.trans ((hdj σ).2 k).symm⟩
  -- the half-turn of the head
  obtain ⟨Em, Um, hUmc, hUmw, hwordm, hdm⟩ := hind (M - 1) (by omega) (by omega)
  have hturn : ∀ k : ℕ, k ≤ w → (k ∈ XN true ↔ w - k ∈ YN false) ∧
      (k ∈ YN true ↔ w - k ∈ XN false) := by
    intro k hk
    have hw0' : ∀ k' : ℕ, k' ≤ w → Xw Hf ((1 * p + k' : ℕ) : ℤ) = Xw (U false) (k' : ℤ) ∧
        Yw Hf ((1 * p + k' : ℕ) : ℤ) = Yw (U false) (k' : ℤ) := fun k' hk' => hword false k' hk'
    have hw1' : ∀ k' : ℕ, k' ≤ w →
        Xw (rotate Hf) (((M - 1) * p + k' : ℕ) : ℤ) = Xw (Um true) (k' : ℤ) ∧
        Yw (rotate Hf) (((M - 1) * p + k' : ℕ) : ℤ) = Yw (Um true) (k' : ℤ) :=
      fun k' hk' => hwordm true k' hk'
    obtain ⟨t1, t2⟩ := mixed_turned_head_flags hf (hUc false) (hUmc true) (M := M) (p := p) (w := w)
      (j := 1) hsp (by omega) (hUw false) (hUmw true) hw0' hw1' hk
    exact ⟨(((hdm true).1 k).trans t1).trans ((hdict false).2 (w - k)).symm,
      (((hdm true).2 k).trans t2).trans ((hdict false).1 (w - k)).symm⟩
  have hturn' : ∀ σ (k : ℕ), k ≤ w → (k ∈ XN (!σ) ↔ w - k ∈ YN σ) ∧
      (k ∈ YN (!σ) ↔ w - k ∈ XN σ) := by
    intro σ k hk
    cases σ
    · exact hturn k hk
    · have h1 := hturn (w - k) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hk] at h1
      exact ⟨h1.2.symm, h1.1.symm⟩
  have hbound : ∀ σ, (∀ x ∈ XN σ, x ≤ w) ∧ (∀ y ∈ YN σ, y ≤ w) := by
    intro σ
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases Finset.mem_insert.mp hx with h | h
      · omega
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        have hlt := SkewCoframeRigidity.Coframe.rowPos_lt_span (E σ) j
        rw [hEw σ, hj] at hlt
        omega
    · rcases Finset.mem_insert.mp hy with h | h
      · omega
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        have hlt := SkewCoframeRigidity.Coframe.colPos_lt_span (E σ) j
        rw [hEw σ, hj] at hlt
        omega
  have hcard : ∀ σ, (XN σ).card = (cellProfile W).1 + 1 ∧ (YN σ).card = (cellProfile W).1 + 1 := by
    intro σ
    refine ⟨?_, ?_⟩
    · show (insert w (rowSet (E σ))).card = _
      rw [Finset.card_insert_of_notMem (hw0 _ (hEw σ)), SkewCoframeRigidity.Coframe.card_rowSet]
    · show (insert 0 (colSet (E σ))).card = _
      rw [Finset.card_insert_of_notMem (h00 _), SkewCoframeRigidity.Coframe.card_colSet]
  obtain ⟨⟨hc1, a, haX, hanr, hr1⟩, ⟨u, huY, hc2, hr2⟩⟩ := hcapsτ
  have hu0 : u ≠ 0 := fun h => h0Cc (!τ) (by rw [hc2, h]; exact Finset.mem_insert_self _ _)
  have hcastX : ∀ σ, castFlags (XN σ) = betaX (U σ) := fun σ =>
    castFlags_eq_of_nonneg (fun z hz => (mem_betaX_le _ (hUc σ) hz).1) (fun x => (hdict σ).1 x)
  have hcastY : ∀ σ, castFlags (YN σ) = betaY (U σ) := fun σ =>
    castFlags_eq_of_nonneg (fun z hz => (mem_betaY_le _ (hUc σ) hz).1) (fun x => (hdict σ).2 x)
  refine ⟨XN, YN, τ, a, u, hcard, fun σ => ⟨(hbound σ).1, (hbound σ).2, Finset.mem_insert_self _ _,
    Finset.mem_insert_self _ _⟩, hwin, hturn', ⟨?_, haX, hanr, hr1, ?_, ?_, hr2⟩, ?_, ?_, ?_⟩
  · show Cc τ = (insert 0 (colSet (E τ))).erase 0
    rw [Finset.erase_insert (h00 _)]; exact hc1
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hu0 h
    · exact huY h
  · show Cc (!τ) = insert u ((insert 0 (colSet (E (!τ)))).erase 0)
    rw [Finset.erase_insert (h00 _)]; exact hc2
  · intro σ
    rw [mixed_closed_flags_area (hUc σ) (hUw σ) (XN σ) (YN σ) (fun x => (hdict σ).1 x)
      (fun y => (hdict σ).2 y), card_eq_of_cellSchur_eq (hUc σ) hWc ((hUS σ).trans rfl)]
  · intro σ k
    rw [hcastX σ, hcastY σ]
    exact (betaXY_height (hUc σ)).1 k
  · intro σ k hk0 hk1
    rw [hcastX σ, hcastY σ]
    exact (betaXY_height (hUc σ)).2 k hk0 (by rw [hUw σ]; exact hk1)

end SkewRestorationBash
