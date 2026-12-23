-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ClassPorts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ClassPorts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ClassPorts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.IndicatorCuts
import SkewRibbonPeriod.Reduction.PortClass
import SkewRibbonPeriod.Reduction.RibbonSeam
import SkewRibbonPeriod.Reduction.BandSingle
import SkewRibbonPeriod.Reduction.CounterpartCorner
import SkewRibbonPeriod.Faithful.TopVariable

/-!
# The class seam equality from the weighted seam identity of the two parents

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `eq:weighted-seam-ribbon`, `lem:one-coincident-entry`): "The two parents have
the same `W_L(x; q)` ... Fix any connected span-`u` component prime `f = c_f h_u + d_f` ... Exactly
the cut sets contained in the class-`f` positions survive.  The result is the entire canonical
polynomial of their actual indicator ribbon."

* `source_band_single`: every internal band of the coincident source carries exactly one
  component, of span `u` (`app:coincident`, "Each such band is consequently one connected actual
  proper component `B_i` of span `u`").
* `CounterpartBandSingle`: the same on the counterpart, a named input.
* `ClassSeamPorts`: the weighted seam identity of the two parents, with the port of band `i` the
  ratio `∂_{h_u} s_{B_i} / s_{B_i}` read in the fraction field of `Λ`, a named input.
* `ribQ_classCuts_eq_of_ports`: equal weighted seam polynomials give equal canonical polynomials
  of the class positions.  The span-`u` component function `f` is prime, does not divide its
  `h_u`-coefficient `∂_{h_u} f` (`not_dvd_pderiv_span`), and divides no other band function, since
  Schur functions of connected diagrams that are associates are equal; `class_seam_localize` then
  reads the indicator seam sums, and `seamSum_indicator_eq_ribQ` identifies them.
* `classSeamEquality_of_ports`: **`ClassSeamEquality`** from the two named inputs.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial Finset

attribute [local instance 10] Classical.propDecidable

/-! ### Span-`u` component functions -/

/-- The `h_d`-coefficient of a connected function of span `d` is not divisible by it. -/
theorem not_dvd_pderiv_span {C : Diagram} (hC : IsConnectedSkew C) (d : ℕ+)
    (hd : (d : ℕ) = span C) : ¬ cellSchur C ∣ pderiv d (cellSchur C) := by
  obtain ⟨c, r, hc, hr, hc0, hs⟩ := cellSchur_top_decomp hC d hd
  have hcv : d ∉ c.vars := SkewGluing.notMem_vars_of_mem_supported hc
  have hrv : d ∉ r.vars := SkewGluing.notMem_vars_of_mem_supported hr
  have hp : pderiv d (cellSchur C) = c := by
    rw [hs, map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hcv,
      pderiv_eq_zero_of_notMem_vars hrv]
    simp
  rw [hp]
  rintro ⟨h, rfl⟩
  have hh : h ≠ 0 := by rintro rfl; exact hc0 (mul_zero _)
  have hf0 : cellSchur C ≠ 0 := by rintro h0; exact hc0 (by rw [h0, zero_mul])
  have e := degreeOf_mul_eq hf0 hh (n := d)
  rw [degreeOf_cellSchur_span hC d hd] at e
  have : degreeOf d (cellSchur C * h) = 0 := by
    by_contra hne
    exact hcv (by rw [mem_vars_iff_degreeOf_ne_zero]; exact hne)
  omega

/-- Of two connected diagrams, a function dividing the other is equal to it. -/
theorem cellSchur_eq_of_dvd {C C' : Diagram} (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (hd : cellSchur C ∣ cellSchur C') : cellSchur C = cellSchur C' := by
  have hi : Irreducible (cellSchur C) := irreducible_cellSchur_connected hC
  have hi' : Irreducible (cellSchur C') := irreducible_cellSchur_connected hC'
  have hass := hi.associated_of_dvd hi' hd
  rw [cellSchur_eq_corner hC, cellSchur_eq_corner hC'] at hass ⊢
  exact CornerGluing.cellSchur_eq_of_associated _ _ hass

/-! ### The two named inputs -/

/-- The field the ports live in: the fraction field of `Λ`. -/
abbrev PortField : Type := FractionRing Lambda

/-- **One component per band on the counterpart** (`lem:one-coincident-entry`, "Each marked band
is one actual connected span-`u` component on both sides"). -/
def CounterpartBandSingle : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g →
      ∀ i, 0 < i → i < L → ∃ C, bandComponents T g u i = {C} ∧ span C = u

/-- **The weighted seam identity of the two parents** (`eq:marked-floor`,
`eq:weighted-seam-ribbon`, "Its actual signed inverse ratio is
`q_i = (M(B_i)^{-1})_{0,u} = ∂_{h_u} s_{B_i} / s_{B_i}` ... The two endpoint factors cancel in the
full proper normalization ... The two parents have the same" `W_L(x; q)`): with the port of each
internal band the ratio `∂_{h_u} s_{B_i} / s_{B_i}` of its component, the source and its
counterpart have one weighted seam polynomial in independent variables `x_j`. -/
def ClassSeamPorts : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g →
      ∃ q q' : ℕ → PortField,
        (∀ i, 0 < i → i < L → ∀ C ∈ bandComponents S g u i,
          algebraMap Lambda PortField (cellSchur C) * q i =
            algebraMap Lambda PortField (pderiv (Nat.toPNat' u) (cellSchur C))) ∧
        (∀ i, 0 < i → i < L → ∀ C ∈ bandComponents T g u i,
          algebraMap Lambda PortField (cellSchur C) * q' i =
            algebraMap Lambda PortField (pderiv (Nat.toPNat' u) (cellSchur C))) ∧
        seamSum (fun j => (X j : MvPolynomial ℕ PortField)) (fun i => MvPolynomial.C (q i)) 0 L =
          seamSum (fun j => (X j : MvPolynomial ℕ PortField)) (fun i => MvPolynomial.C (q' i)) 0 L

/-! ### Equal weighted seam polynomials give equal class indicators -/

/-- The indicator seam sum over `ℤ`, read in the complete ring, is the canonical polynomial. -/
theorem ribQ_of_indic_seam {P P' : Finset ℕ} {L : ℕ}
    (h : seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic P) 0 L =
      seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic P') 0 L) :
    ribQ P L = ribQ P' L := by
  set π : MvPolynomial ℕ ℤ →+* SkewJacobiNegative.CompleteRing := (aeval hx).toRingHom
  have e := congrArg π h
  rw [map_seamSum, map_seamSum] at e
  have hX : π ∘ (fun j => (X j : MvPolynomial ℕ ℤ)) = hx := by
    funext j; simp [π]
  have hI : ∀ Q : Finset ℕ, π ∘ indic Q = fun i => if i ∈ Q then 1 else 0 := by
    intro Q; funext i
    simp only [Function.comp_apply, indic]
    split_ifs <;> simp
  rw [hX, hI, hI, seamSum_indicator_eq_ribQ, seamSum_indicator_eq_ribQ] at e
  exact e

/-- **Equal weighted seam polynomials give equal canonical polynomials of the class
positions.** -/
theorem ribQ_classCuts_eq_of_ports {S T : Diagram} (hS : IsSkew S) (hT : IsSkew T) {g u L : ℕ}
    (hu : 2 ≤ u)
    (h1 : ∀ i, 0 < i → i < L → ∃ C, bandComponents S g u i = {C} ∧ span C = u)
    (h1' : ∀ i, 0 < i → i < L → ∃ C, bandComponents T g u i = {C} ∧ span C = u)
    (q q' : ℕ → PortField)
    (hq : ∀ i, 0 < i → i < L → ∀ C ∈ bandComponents S g u i,
      algebraMap Lambda PortField (cellSchur C) * q i =
        algebraMap Lambda PortField (pderiv (Nat.toPNat' u) (cellSchur C)))
    (hq' : ∀ i, 0 < i → i < L → ∀ C ∈ bandComponents T g u i,
      algebraMap Lambda PortField (cellSchur C) * q' i =
        algebraMap Lambda PortField (pderiv (Nat.toPNat' u) (cellSchur C)))
    (heq : seamSum (fun j => (X j : MvPolynomial ℕ PortField)) (fun i => MvPolynomial.C (q i)) 0 L =
      seamSum (fun j => (X j : MvPolynomial ℕ PortField)) (fun i => MvPolynomial.C (q' i)) 0 L)
    (φ : Lambda) :
    ribQ (classCuts S g u L φ) L = ribQ (classCuts T g u L φ) L := by
  set d : ℕ+ := Nat.toPNat' u with hd
  have hdu : (d : ℕ) = u := by rw [hd, Nat.toPNat'_coe]; split_ifs <;> omega
  -- band components are connected
  have hconn : ∀ {X : Diagram}, IsSkew X → ∀ {i : ℕ} {C : Diagram},
      C ∈ bandComponents X g u i → IsConnectedSkew C := fun hX _ _ hC =>
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hX) (mem_filter.mp hC).1
  -- the class does not occur: both class sets are empty
  by_cases hocc : ∃ C, IsConnectedSkew C ∧ span C = u ∧ cellSchur C = φ
  swap
  · have he : ∀ {X : Diagram}, IsSkew X →
        (∀ i, 0 < i → i < L → ∃ C, bandComponents X g u i = {C} ∧ span C = u) →
        classCuts X g u L φ = ∅ := by
      intro X hX hX1
      refine filter_eq_empty_iff.mpr fun i hi => ?_
      rintro ⟨C, hC, hφ⟩
      obtain ⟨hi0, hiL⟩ := mem_Ioo.mp hi
      obtain ⟨C₁, hC₁, hsp⟩ := hX1 i hi0 hiL
      rw [hC₁, mem_singleton] at hC
      subst hC
      exact hocc ⟨C, hconn hX (by rw [hC₁]; exact mem_singleton_self _), hsp, hφ⟩
    rw [he hS h1, he hT h1']
  obtain ⟨C₀, hC₀, hsp₀, rfl⟩ := hocc
  set f := cellSchur C₀
  have hf : Prime f := (irreducible_cellSchur_connected hC₀).prime
  have hc : ¬ f ∣ pderiv d f := not_dvd_pderiv_span hC₀ d (by rw [hdu, hsp₀])
  have hinj : Function.Injective (algebraMap Lambda PortField) := IsFractionRing.injective _ _
  -- the band function of each side
  have hband : ∀ {X : Diagram} (Q : ℕ → PortField), IsSkew X →
      (∀ i, 0 < i → i < L → ∃ C, bandComponents X g u i = {C} ∧ span C = u) →
      (∀ i, 0 < i → i < L → ∀ C ∈ bandComponents X g u i,
        algebraMap Lambda PortField (cellSchur C) * Q i =
          algebraMap Lambda PortField (pderiv d (cellSchur C))) →
      (∀ i ∈ classCuts X g u L f, algebraMap Lambda PortField f * Q i =
          algebraMap Lambda PortField (pderiv d f)) ∧
      ∃ s : ℕ → Lambda, ∀ i, 0 < i → i < L → i ∉ classCuts X g u L f →
        ¬ f ∣ s i ∧
          ∃ a, algebraMap Lambda PortField (s i) * Q i = algebraMap Lambda PortField a := by
    intro X Q hX hX1 hXq
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨hi', C, hC, hφ⟩ := mem_filter.mp hi
      obtain ⟨hi0, hiL⟩ := mem_Ioo.mp hi'
      rw [← hφ]
      exact hXq i hi0 hiL C hC
    · refine ⟨fun i => if h : 0 < i ∧ i < L then cellSchur (hX1 i h.1 h.2).choose else 1,
        fun i hi0 hiL hni => ?_⟩
      obtain ⟨hC₁, -⟩ := (hX1 i hi0 hiL).choose_spec
      set C₁ := (hX1 i hi0 hiL).choose
      have hmem : C₁ ∈ bandComponents X g u i := by rw [hC₁]; exact mem_singleton_self _
      simp only [hi0, hiL, and_self, ↓reduceDIte]
      refine ⟨fun hdv => hni (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hi0, hiL⟩, C₁, hmem, ?_⟩), _,
        hXq i hi0 hiL C₁ hmem⟩
      exact (cellSchur_eq_of_dvd hC₀ (hconn hX hmem) hdv).symm
  obtain ⟨hSq, s, hO⟩ := hband q hS h1 hq
  obtain ⟨hS'q, s', hO'⟩ := hband q' hT h1' hq'
  exact ribQ_of_indic_seam (class_seam_localize hinj hf hc s s' q q' _ _ hSq hS'q hO hO' heq)

/-! ### The source side -/

/-- **Every internal band of the coincident source is one component of span `u`.** -/
theorem source_band_single {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'}
    {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ} (hnd : ¬ c.q ∣ c.p)
    (hcase : CoincidentCase c) (hS : CoincidentSource c S χS A B g u m j k L r) {i : ℕ}
    (hi0 : 0 < i) (hiL : i < L) : ∃ C, bandComponents S g u i = {C} ∧ span C = u := by
  have hfr := hS.frame
  have hH := coincident_heights coincidentCoreChain c hnd hcase hS
  have hSc := hH.1
  have hug := hfr.width_lt
  have hg : 0 < g := by omega
  have hspan := hfr.span_eq
  have hL : span S / g = L := by
    rw [hspan, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hug, zero_add]
  obtain ⟨C, hC⟩ := coincident_bands_nonempty coincidentCoreChain c hnd hcase hS (i := i)
    (by omega) hiL
  have huniq := bandSingleComponent c S χS A B g u m j k L r hnd hcase hS i (by omega) hiL
  have hsingle : bandComponents S g u i = {C} := by
    ext C'
    rw [mem_singleton]
    exact ⟨fun h => huniq C' h C hC, fun h => h ▸ hC⟩
  refine ⟨C, hsingle, ?_⟩
  -- the window of band `i`, every content of which the interior occupies
  set lo := minContent S + ((i * g : ℕ) : ℤ) with hlo
  have hcS : ∀ {k : ℤ}, k ∈ contents S ↔ minContent S ≤ k ∧ k ≤ maxContent S :=
    fun {k} => (isConnectedSkew_iff_diagonal.mp hSc).mem_contents_iff (k := k)
  have hmax : maxContent S = minContent S + span S - 1 := by
    have := span_eq_of_isConnectedSkew hSc; omega
  have hH2 := hH
  obtain ⟨-, -, hN, -, hsing⟩ := hH2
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
  have hiu : i * g + u < span S := by
    rw [hspan]; have : i * g < L * g := Nat.mul_lt_mul_of_pos_right hiL hg; omega
  -- each content of the window carries a cell of `C`
  have hcover : ∀ a < u, ∃ z ∈ C, content z = lo + a := by
    intro a hau
    have hmem : lo + a ∈ contents S := by
      rw [hcS, hmax]; omega
    obtain ⟨z, hzI, hzc⟩ := exists_interior_of_height hSc.1 hmem (by
      have := band_height_two hfr hH (i := i) (a := a) (by omega) hiL hau
      rwa [hlo, show minContent S + ((i * g : ℕ) : ℤ) + (a : ℤ) =
        minContent S + ((i * g + a : ℕ) : ℤ) by push_cast; ring])
    obtain ⟨Cz, hCzm, hzCz⟩ : ∃ Cz ∈ edgeComponents (interior S), z ∈ Cz :=
      ⟨_, mem_edgeComponents.mpr ⟨z, hzI, rfl⟩,
        Finset.mem_filter.mpr ⟨hzI, Relation.ReflTransGen.refl⟩⟩
    have hav : ∀ y ∈ Cz, content y ≠ lo - 1 ∧ content y ≠ lo + u := by
      intro y hy
      have := height_ge_two_of_interior (component_subset hCzm hy)
      constructor
      · intro he; rw [he, hlo, show minContent S + ((i * g : ℕ) : ℤ) - 1 =
          minContent S + (((i * g : ℕ) : ℤ) - 1) by ring] at this; omega
      · intro he; rw [he, hlo, add_assoc] at this; omega
    have hbt := component_contents_between (isEdgeConnected_component hCzm) hzCz
      (lo := lo - 1) (hi := lo + u) (by rw [hzc]; omega) (by rw [hzc]; omega) hav
    have hCzb : Cz ∈ bandComponents S g u i :=
      Finset.mem_filter.mpr ⟨hCzm, ⟨z, hzCz⟩, fun y hy => by have := hbt y hy; omega⟩
    rw [hsingle, mem_singleton] at hCzb
    exact ⟨z, hCzb ▸ hzCz, hzc⟩
  have hCw := (Finset.mem_filter.mp hC).2.2
  have hcont : contents C = Finset.Ico lo (lo + u) := by
    ext k
    simp only [contents, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨z, hz, rfl⟩; have := hCw z hz; omega
    · rintro ⟨h1, h2⟩
      obtain ⟨z, hz, hzc⟩ := hcover (k - lo).toNat (by omega)
      exact ⟨z, hz, by rw [hzc]; omega⟩
  unfold span
  rw [hcont, Int.card_Ico]
  omega

/-! ### The class seam equality -/

/-- The counterpart is a connected skew diagram. -/
theorem counterpartOf_skew {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {S T : Diagram} {B g : ℕ} (hT : CounterpartOf c S T B g) : IsSkew T := by
  have hF := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hH := connected_of_isChartOf c.minH.1 c.minH.2.1
  obtain ⟨t, t', ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ := hT
  · exact (isConnectedSkew_translate _ hH).1
  · exact (isConnectedSkew_translate _ (isConnectedSkew_antitranspose hH)).1
  · exact (isConnectedSkew_translate _ hF).1
  · exact (isConnectedSkew_translate _ (isConnectedSkew_antitranspose hF)).1

/-- **`ClassSeamEquality`** from the weighted seam identity of the two parents and one component
per band on the counterpart. -/
theorem classSeamEquality_of_ports (hP : ClassSeamPorts) (h1 : CounterpartBandSingle) :
    ClassSeamEquality := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS T hT φ
  obtain ⟨q, q', hq, hq', heq⟩ := hP c S χS A B g u m j k L r hnd hcase hS T hT
  have hSk := (coincident_heights coincidentCoreChain c hnd hcase hS).1.1
  exact ribQ_classCuts_eq_of_ports hSk (counterpartOf_skew c hT) hS.frame.width_two
    (fun i hi0 hiL => source_band_single hnd hcase hS hi0 hiL)
    (h1 c S χS A B g u m j k L r hnd hcase hS T hT) q q' hq hq' heq φ

end SkewRibbonPeriod
