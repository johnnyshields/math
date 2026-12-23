-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/BandSingle.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/BandSingle.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/BandSingle.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.BandClassParts

/-!
# Each internal marked band is one component

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, "The whole marked-band determinant"): "An original coincident ribbon seam has
whole height `Ω_r + 1` on its marked band.  The `g`-periodic height propagates this to every
internal marked band.  Each such band is consequently one connected actual proper component `B_i`
of span `u`."

* `lo_lt_hi_of_tail`: on a marked residue `s ≤ a < w` the inner has height at least two, a cell of
  the lower tail beside a cell of the mark.
* `frame_height_two_at`: on the frame chart of the coincident source the first internal block has
  height at least two at every marked residue `a < u` (`height_compose_coin`; the outer is a row).
* `band_height_two`: `𝒫(g, u)` carries that height to every internal band `1 ≤ i < L`.
* `reach_of_contents`: in a skew diagram, two cells are joined as soon as every content between
  them is occupied; cells on one diagonal or on adjacent diagonals are joined through a rectangle
  (`reach_rect`, `reach_adjacent`).
* `bandSingleComponent`: **`BandSingleComponent`**, proved.

`reduction_of_lift_indicator` is the reduction with the band class reduced to `IndicatorWhole`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-! ### Height two on the marked residues -/

/-- **The inner has height two on the lower tail residues of the mark.** -/
theorem lo_lt_hi_of_tail {ω : MarkedInner} (hl : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) {a : ℤ} (hs : s ≤ a) (hw : a ≤ ω.widthZ - 1) : ω.lo a < ω.hi a := by
  have ha0 : 0 ≤ a := by have := hph.1; omega
  have ht : ω.TailLower a := (hph.2.2.2.2.1 a ha0 hw).mpr hs
  obtain ⟨r₁, h₁⟩ := hl.exists_tail_cell ha0 hw ht
  obtain ⟨r₂, h₂⟩ := hl.exists_W ha0 hw
  have hne : r₁ ≠ r₂ := by
    rintro rfl
    exact (Finset.mem_sdiff.mp h₁).2 h₂
  have e1 := (hl.mem_sdiff_cell.mp h₁).1
  have e2 := hl.mem_W.mp h₂
  omega

/-- **Height two on the first internal block of the frame, at every marked residue.** -/
theorem frame_height_two_at {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) {a : ℕ} (hau : a < u) :
    2 ≤ SkewGluing.height S (minContent S + ((A * g + a : ℕ) : ℤ)) := by
  obtain ⟨hχS, ⟨t, hSt⟩, -⟩ := hfr.minimal
  have hwpos : 0 < χS.ω.width := by rw [hfr.width]; have := hfr.width_two; omega
  have hW : χS.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : χS.ω.width = 0 := by simp [width, span, contents, h]
    omega
  have hl : χS.ω.IsLegalNonempty := ⟨hχS.2.2.2, hW⟩
  obtain ⟨s, t', hph⟩ := hl.exists_phases
  have hst : s = t' := by
    obtain ⟨e1, e2⟩ := phase_eq hl hph
    rw [← e1, ← e2]
    exact hfr.coincident.1
  rw [← hst] at hph
  have hmix : ¬ χS.ω.case.IsMixed := by
    rw [hfr.case_a]; simp [AttachCase.IsMixed]
  have hD := hχS.1
  have hP : IsConnectedSkew (χS.ω.compose χS.D) := hχS.2.2.2.isConnectedSkew_compose hD
  have hper := hfr.period
  have hp : 0 < χS.ω.period := hχS.2.2.2.period_pos
  have hm2 := hfr.outer_two
  have hspD := hfr.outer_span
  have hwz : χS.ω.widthZ = (u : ℤ) := by
    have : χS.ω.widthZ = (χS.ω.width : ℤ) := rfl
    rw [this, hfr.width]
  have hug := hfr.width_lt
  have hAg : (u : ℤ) < χS.ω.period := by
    rw [hper]; have := hfr.A_two
    have : u < A * g := by nlinarith
    exact_mod_cast this
  have key := height_compose_coin hl hmix hph hD (j := 1) (a := (a : ℤ)) (by positivity)
    (by omega) (by norm_num) (by rw [hspD]; exact_mod_cast (by omega : 1 < m)) (fun _ => le_rfl)
  have hrow : ∀ c, minContent χS.D ≤ c → c ≤ maxContent χS.D → 1 ≤ SkewGluing.height χS.D c := by
    intro c h1 h2
    have hc : c ∈ contents χS.D :=
      (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨h1, h2⟩
    unfold SkewGluing.height
    have := diagLo_le_diagHi hc
    omega
  have hspP : ((A * g + a : ℕ) : ℕ) < span (χS.ω.compose χS.D) := by
    have := hfr.span_eq
    rw [hSt, span_translate] at this
    change span χS.parent > _
    rw [this, hfr.L_eq]
    have : A * g + a < m * A * g := by
      have h1 : 2 * (A * g) ≤ m * (A * g) := Nat.mul_le_mul_right _ hm2
      have : a < A * g := by have := hfr.A_two; nlinarith
      nlinarith
    omega
  rw [hSt]
  change 2 ≤ SkewGluing.height (SkewGluing.translate t (χS.ω.compose χS.D))
    (minContent (SkewGluing.translate t (χS.ω.compose χS.D)) + ((A * g + a : ℕ) : ℤ))
  rw [height_translate_at hP t hspP]
  have e : ((A * g + a : ℕ) : ℤ) = 1 * χS.ω.period + a := by rw [hper]; push_cast; ring
  rw [e, key]
  have hsp := span_eq_of_isConnectedSkew hD
  split_ifs with hc
  · have h1 : χS.ω.lo a ≤ χS.ω.hi a := hl.lo_le_hi (by positivity) (by omega)
    have := hrow (minContent χS.D + 1 - 1) (by omega) (by rw [hspD] at hsp; omega)
    omega
  · have hsa : s ≤ (a : ℤ) := by
      by_contra h'; exact hc ⟨by omega, by omega⟩
    have h1 := lo_lt_hi_of_tail hl hph hsa (by omega)
    have := hrow (minContent χS.D + 1) (by omega) (by rw [hspD] at hsp; omega)
    omega

/-- **`𝒫(g, u)` carries the marked height to every internal band.** -/
theorem band_height_eq {S : Diagram} {g u L : ℕ} (hH : HasPHeights S g u) (hL : span S / g = L)
    (hug : u < g) {a : ℕ} (ha : a < g) {i₁ i₂ : ℕ} (h1 : 1 ≤ i₁) (h2 : i₁ ≤ i₂) (h3 : i₂ < L) :
    SkewGluing.height S (minContent S + ((i₂ * g + a : ℕ) : ℤ)) =
      SkewGluing.height S (minContent S + ((i₁ * g + a : ℕ) : ℤ)) := by
  obtain ⟨-, -, -, hper, -⟩ := hH
  rw [hL] at hper
  induction i₂, h2 using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [← ih (by omega)]
    have := hper (i * g + a) (by nlinarith) (by
      have : (i + 1) * g < L * g := Nat.mul_lt_mul_of_pos_right h3 (by omega)
      nlinarith)
    rw [show (i + 1) * g + a = i * g + a + g by ring]
    exact_mod_cast this

/-! ### Cells on neighboring diagonals of a skew diagram are joined -/

/-- Two cells of a skew diagram in northwest-southeast order are joined through their rectangle. -/
theorem reach_rect {X : Diagram} (hX : IsSkew X) :
    ∀ (n : ℕ) (x y : ℤ × ℤ), x ∈ X → y ∈ X → x.1 ≤ y.1 → x.2 ≤ y.2 →
      (y.1 - x.1) + (y.2 - x.2) = n → DiagReach X x y := by
  intro n
  induction n with
  | zero =>
    intro x y _ _ h1 h2 hn
    have : x = y := Prod.ext (by omega) (by omega)
    subst this; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro x y hx hy h1 h2 hn
    by_cases hr : x.1 < y.1
    · have hz : (x.1 + 1, x.2) ∈ X := hX.mem hx hy h1 h2 (by omega) (by omega) le_rfl h2
      have := ih (x.1 + 1, x.2) y hz hy (by simp; omega) (by simp; omega) (by simp; omega)
      refine Relation.ReflTransGen.head ⟨hx, hz, ?_⟩ this
      rw [cellAdj_iff]; right; exact ⟨rfl, Or.inr rfl⟩
    · have hz : (x.1, x.2 + 1) ∈ X := hX.mem hx hy h1 h2 le_rfl h1 (by omega) (by omega)
      have := ih (x.1, x.2 + 1) y hz hy (by simpa using h1) (by simp; omega) (by simp; omega)
      refine Relation.ReflTransGen.head ⟨hx, hz, ?_⟩ this
      rw [cellAdj_iff]; left; exact ⟨rfl, Or.inr rfl⟩

/-- Two cells of a skew diagram on one diagonal or on adjacent diagonals are joined. -/
theorem reach_adjacent {X : Diagram} (hX : IsSkew X) {x y : ℤ × ℤ} (hx : x ∈ X) (hy : y ∈ X)
    (hc : content y = content x ∨ content y = content x + 1) : DiagReach X x y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have hc' : y2 - y1 = x2 - x1 ∨ y2 - y1 = x2 - x1 + 1 := hc
  rcases le_or_gt x1 y1 with h | h
  · refine reach_rect hX ((y1 - x1) + (y2 - x2)).toNat _ _ hx hy h ?_ ?_
    · simp only; omega
    · simp only; omega
  · refine (reach_rect hX ((x1 - y1) + (x2 - y2)).toNat _ _ hy hx h.le ?_ ?_).symm
    · simp only; omega
    · simp only; omega

/-- **A skew diagram occupied on every content between two cells joins them.** -/
theorem reach_of_contents {X : Diagram} (hX : IsSkew X) {x : ℤ × ℤ} (hx : x ∈ X) {hi : ℤ}
    (hocc : ∀ c, content x ≤ c → c ≤ hi → ∃ z ∈ X, content z = c) :
    ∀ (n : ℕ) (y : ℤ × ℤ), y ∈ X → content y = content x + n → content y ≤ hi →
      DiagReach X x y := by
  intro n
  induction n with
  | zero => intro y hy he _; exact reach_adjacent hX hx hy (Or.inl (by simpa using he))
  | succ n ih =>
    intro y hy he hle
    obtain ⟨w, hw, hwc⟩ := hocc (content x + n) (by omega) (by push_cast at he; omega)
    exact (ih w hw hwc (by push_cast at he; omega)).trans
      (reach_adjacent hX hw hy (Or.inr (by push_cast at he; omega)))

/-! ### One component per band -/

/-- **Height two throughout every internal marked band.** -/
theorem band_height_two {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) (hH : HasPHeights S g u) {i a : ℕ} (hi1 : 1 ≤ i)
    (hiL : i < L) (hau : a < u) :
    2 ≤ SkewGluing.height S (minContent S + ((i * g + a : ℕ) : ℤ)) := by
  have hug := hfr.width_lt
  have hg : 0 < g := by omega
  have hL : span S / g = L := by
    rw [hfr.span_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hug, zero_add]
  have hAL : A < L := by
    rw [hfr.L_eq]; have := hfr.outer_two; have := hfr.A_two; nlinarith
  have h0 := frame_height_two_at hfr hau
  have hA1 : 1 ≤ A := by have := hfr.A_two; omega
  rcases le_total i A with h | h
  · rw [band_height_eq hH hL hug (by omega) hi1 h hAL] at h0; exact h0
  · rw [band_height_eq hH hL hug (by omega) hA1 h hiL]; exact h0

/-- Any two components confined to one band window, where the interior occupies every content of
the window, coincide. -/
theorem band_component_unique {S : Diagram} (hS : IsSkew S) {lo hi : ℤ}
    (hocc : ∀ c, lo ≤ c → c ≤ hi → ∃ z ∈ interior S, content z = c)
    {C C' : Diagram} (hC : C ∈ edgeComponents (interior S)) (hC' : C' ∈ edgeComponents (interior S))
    (hCw : ∀ x ∈ C, lo ≤ content x ∧ content x ≤ hi)
    (hCw' : ∀ x ∈ C', lo ≤ content x ∧ content x ≤ hi) : C = C' := by
  have hI : IsSkew (interior S) := CornerGluing.IsSkew.interior hS
  obtain ⟨x, hx⟩ := component_nonempty hC
  obtain ⟨y, hy⟩ := component_nonempty hC'
  have hxI := component_subset hC hx
  have hyI := component_subset hC' hy
  have key : ∀ {x y : ℤ × ℤ}, x ∈ interior S → y ∈ interior S → lo ≤ content x →
      content x ≤ content y → content y ≤ hi → DiagReach (interior S) x y := by
    intro x y hx hy h1 h2 h3
    exact reach_of_contents hI hx (fun c hc1 hc2 => hocc c (by omega) hc2)
      (content y - content x).toNat y hy (by omega) h3
  have hr : DiagReach (interior S) x y := by
    rcases le_total (content x) (content y) with h | h
    · exact key hxI hyI (hCw x hx).1 h (hCw' y hy).2
    · exact (key hyI hxI (hCw' y hy).1 h (hCw x hx).2).symm
  rw [component_eq_of_mem hC hx, component_eq_of_mem hC' hy]
  ext z
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hr.symm.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hr.trans h2⟩⟩

/-- **`BandSingleComponent`**: every internal marked band of the coincident source is one
component. -/
theorem bandSingleComponent : BandSingleComponent := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS i hi1 hiL C hC C' hC'
  have hfr := hS.frame
  have hH := coincident_heights coincidentCoreChain c hnd hcase hS
  have hSc := hH.1
  have hsp := span_eq_of_isConnectedSkew hSc
  have hug := hfr.width_lt
  have hc : ∀ {k : ℤ}, k ∈ contents S ↔ minContent S ≤ k ∧ k ≤ maxContent S :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hSc).mem_contents_iff (k := k)
  have hspan := hfr.span_eq
  have hocc : ∀ c', minContent S + ((i * g : ℕ) : ℤ) ≤ c' →
      c' ≤ minContent S + ((i * g : ℕ) : ℤ) + u - 1 → ∃ z ∈ interior S, content z = c' := by
    intro c' h1 h2
    set a : ℕ := (c' - (minContent S + ((i * g : ℕ) : ℤ))).toNat with hadef
    have hau : a < u := by omega
    have e : c' = minContent S + ((i * g + a : ℕ) : ℤ) := by push_cast; omega
    have hmem : c' ∈ contents S := by
      rw [hc]
      have : i * g + a < span S := by
        rw [hspan]
        have : i * g < L * g := Nat.mul_lt_mul_of_pos_right hiL (by omega)
        omega
      constructor
      · rw [e]; push_cast; omega
      · rw [e]; zify at this; push_cast at this ⊢; omega
    rw [e] at hmem ⊢
    exact exists_interior_of_height hSc.1 hmem (band_height_two hfr hH hi1 hiL hau)
  obtain ⟨hCm, -, hCw⟩ := Finset.mem_filter.mp hC
  obtain ⟨hCm', -, hCw'⟩ := Finset.mem_filter.mp hC'
  exact band_component_unique hSc.1 hocc hCm hCm' hCw hCw'

/-- **`thm:reduction`**, with the band class reduced to the whole indicator and aligned
reconstruction to the noncell core lift. -/
theorem reduction_of_lift_indicator (hLift : NoncellCoreLift) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hW : IndicatorWhole)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_lift_band_parts hLift hRC hEmp hZ1 hZ2 hF hT bandSingleComponent hW hR hSync c

end SkewRibbonPeriod
