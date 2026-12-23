-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ReturnedAlphabet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ReturnedAlphabet.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ReturnedAlphabet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.FirstResponse
import SkewRibbonRecognition.Comparison.ReturnedChart
import SkewRibbonRecognition.Comparison.Defs
import SkewRibbonRecognition.Comparison.RationalField
import SkewGluing.FoldSupplied.MixedChart

/-!
# The returned alphabet and the chart-level first-response matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`, `ph:mixed-flags`, `ph:source-chart`,
`ph:finite-block`): the alphabet `H = P_full / G_full` of the source chart over the rational
coordinate field, the first responses `F_{P_i}`, `F_{G_j}` read from it, and the first matrix
`A_{ij} = ∂_j F_{1,i}` on the outside coordinates.

The outside coordinates are an arbitrary pair of finite index types `ιP`, `ιG` embedded in the
coordinate set `ι` of the rational chart by `pC`, `gC`, with positions `posP`, `posG`; the paper's
low coordinates `P'_i`, `G'_j` and its depth-`a` waves are both instances.  The derivations are the
partial derivations of the coordinate field, so the data are exactly the setting of
`Comparison.first_response_pure_PG`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable {ι : Type*}

/-- The alphabet `h_n = [z^n] (P / G)` of a numerator/denominator pair over the coordinate field,
with `h_n = 0` for `n < 0`. -/
noncomputable def chartAlphabet (P G : (CoordField ι)[X]) : ℤ → CoordField ι := fun n =>
  if n < 0 then 0 else
    PowerSeries.coeff n.toNat
      ((P : PowerSeries (CoordField ι)) * (G : PowerSeries (CoordField ι))⁻¹)

/-- The mixed responses: `F_{P_i} = ℓ_{i - δ}` (zero when `i - δ` is not a native row). -/
noncomputable def mixedFP {K : Type*} [Field K] {k : ℕ} (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (σ : Fin k) (δ i : ℤ) : PowerSeries K := by
  classical
  exact if hb : ∃ b, B₀ b = i - δ then mixedEll h r B₀ C₀ σ hb.choose else 0

/-- The mixed responses: `F_{G_j} = -Θ_{j - δ}`. -/
noncomputable def mixedFG {K : Type*} [Field K] {k : ℕ} (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (σ : Fin k) (δ j : ℤ) : PowerSeries K :=
  -mixedTheta h r B₀ C₀ σ (j - δ)

/-- The first response vector `F₁` on the outside coordinates `ιP ⊕ ιG`: the coefficient of `u¹` of
the response at each position. -/
noncomputable def firstResponse {K : Type*} [CommRing K] {ιP ιG : Type*}
    (FP FG : ℤ → PowerSeries K) (posP : ιP → ℤ) (posG : ιG → ℤ) : ιP ⊕ ιG → K :=
  Sum.elim (fun p => PowerSeries.coeff 1 (FP (posP p))) (fun g => PowerSeries.coeff 1 (FG (posG g)))

/-- The partial derivations of the coordinate field along the outside coordinates. -/
noncomputable def outsideDer {ιP ιG : Type*} (pC : ιP → ι) (gC : ιG → ι) :=
  Sum.elim (fun p => partialField (pC p)) (fun g => partialField (gC g))

/-- The outside coordinates as elements of the coordinate field. -/
noncomputable def outsideCoord {ιP ιG : Type*} (pC : ιP → ι) (gC : ιG → ι) :
    ιP ⊕ ιG → CoordField ι :=
  Sum.elim (fun p => coordElt (pC p)) (fun g => coordElt (gC g))

/-- The first matrix `A_{ij} = ∂_j F_{1,i}`. -/
noncomputable def firstMatrix {ιP ιG : Type*} (pC : ιP → ι) (gC : ιG → ι)
    (F₁ : ιP ⊕ ιG → CoordField ι) (i j : ιP ⊕ ιG) : CoordField ι :=
  outsideDer pC gC j (F₁ i)

/-- An active pair: a nonzero `PG` entry of the first matrix. -/
def ActivePG {ιP ιG : Type*} (pC : ιP → ι) (gC : ιG → ι) (F₁ : ιP ⊕ ιG → CoordField ι)
    (j : ιP) (k : ιG) : Prop :=
  firstMatrix pC gC F₁ (.inl j) (.inr k) ≠ 0

variable {ιP ιG : Type*} [Fintype ιP] [Fintype ιG] [DecidableEq ιP] [DecidableEq ιG]

/-- The outside coordinates are independent variables for the outside derivations: this is the
hypothesis that `pC`, `gC` jointly inject into `ι`. -/
theorem outsideDer_coord [DecidableEq ι] {pC : ιP → ι} {gC : ιG → ι}
    (hinj : Function.Injective (Sum.elim pC gC)) (i j : ιP ⊕ ιG) :
    outsideDer pC gC i (outsideCoord pC gC j) = if i = j then 1 else 0 := by
  have key : ∀ a b : ιP ⊕ ιG, partialField (Sum.elim pC gC a) (coordElt (Sum.elim pC gC b)) =
      if a = b then 1 else 0 := by
    intro a b
    rw [partialField_coordElt]
    by_cases hab : a = b
    · subst hab; simp
    · have : Sum.elim pC gC a ≠ Sum.elim pC gC b := fun h => hab (hinj h)
      rw [ite_eq_right this, ite_eq_right hab]
  rcases i with i | i <;> rcases j with j | j
  · exact key (.inl i) (.inl j)
  · exact key (.inl i) (.inr j)
  · exact key (.inr i) (.inl j)
  · exact key (.inr i) (.inr j)

theorem outsideDer_comm (i j : ιP ⊕ ιG) {pC : ιP → ι} {gC : ιG → ι} (f : CoordField ι) :
    outsideDer pC gC i (outsideDer pC gC j f) = outsideDer pC gC j (outsideDer pC gC i f) := by
  rcases i with i | i <;> rcases j with j | j <;> exact partialField_comm _ _ f

/-- **`ph:first-response`, ordinary half, at the chart-level objects.**  The first response vector
of any chart satisfying the Killing equation and the curl equations is a constant pure `PG` skew
matrix. -/
theorem first_response_chart [DecidableEq ι] {pC : ιP → ι} {gC : ιG → ι}
    (hinj : Function.Injective (Sum.elim pC gC)) (F₁ : ιP ⊕ ιG → CoordField ι)
    (hkill : ∀ i j, outsideDer pC gC j (F₁ i) = -outsideDer pC gC i (F₁ j))
    (H J : CoordField ι) (hH : H ≠ 0) (hJ : J ≠ 0)
    (hPP : ∀ p p' : ιP, H * outsideDer pC gC (.inl p') (F₁ (.inl p)) = 0)
    (hGG : ∀ g g' : ιG, J * outsideDer pC gC (.inr g') (F₁ (.inr g)) = 0) :
    (∀ p p' : ιP, firstMatrix pC gC F₁ (.inl p) (.inl p') = 0) ∧
      (∀ g g' : ιG, firstMatrix pC gC F₁ (.inr g) (.inr g') = 0) ∧
      (∀ i j, firstMatrix pC gC F₁ i j = -firstMatrix pC gC F₁ j i) :=
  by
    letI : Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra
    have h := first_response_pure_PG (K := CoordField ι) (outsideDer pC gC) (outsideCoord pC gC)
      (outsideDer_coord hinj) (fun i j f => outsideDer_comm i j f) F₁ hkill H J hH hJ hPP hGG
    exact ⟨h.2.2.1, h.2.2.2.1, fun i j => hkill i j⟩

/-! ### The outside index set of the paper (`ph:ordinary-flags`)

The outside coordinates are the available `P'_i` and `G'_j` with `v < i, j < N_J`: a numerator
coordinate at a missing row and a denominator coordinate at a present column.  The depth-`a` waves
`α_{a,i}`, `β_{a,j}` of `ph:source-chart` are chart coordinates indexed separately by
`Fin M × ι`. -/

/-- The available numerator positions: the missing rows `i` of `J` with `v < i < N_J`. -/
noncomputable def availableRows (J : Diagram) (v : ℤ) : Finset ℤ :=
  (Finset.Ioo v (span J : ℤ)).filter fun i => i ∉ betaX J

/-- The available denominator positions: the present columns `j` of `J` with `v < j < N_J`. -/
noncomputable def availableCols (J : Diagram) (v : ℤ) : Finset ℤ :=
  (Finset.Ioo v (span J : ℤ)).filter fun j => j ∈ betaY J

/-- The numerator outside index type. -/
abbrev OutsideP (J : Diagram) (v : ℤ) := ↥(availableRows J v)

/-- The denominator outside index type. -/
abbrev OutsideG (J : Diagram) (v : ℤ) := ↥(availableCols J v)

/-- The positions of the outside coordinates are the positions themselves. -/
def outsidePosP (J : Diagram) (v : ℤ) : OutsideP J v → ℤ := Subtype.val

def outsidePosG (J : Diagram) (v : ℤ) : OutsideG J v → ℤ := Subtype.val

/-- The coordinate set of the rational chart: outside coordinates, depth-`a` waves, and the
remaining (returned and neutral) coordinates `ρ`. -/
abbrev ChartCoords (J : Diagram) (v : ℤ) (M : ℕ) (ρ : Type*) : Type _ :=
  (OutsideP J v ⊕ OutsideG J v) ⊕ (Fin M × (OutsideP J v ⊕ OutsideG J v)) ⊕ ρ

/-! ### The landing-level activity predicate

The actual chart of a landing `L` with finer `J = L.μ.E` of period `r`, width `v`, phases `(s, t)`
and horizon `M = span V`, over the rational coordinate field of `ChartCoords J v M ρ`,
`ρ = (ℕ ⊕ ℕ) ⊕ ℕ`: the low numerator coefficients at the missing positions `k ≤ v`, the low
denominator coefficients at the present positions `k ≤ v` other than `t` (the denominator is
normalized at the returned column, `G'_t = 1`), the returned coefficients `R_m`, the outside
coefficients `P'_i`, `G'_j`, and the outside waves of depth `1 ≤ a < M` at `(M - a) r + i`.  The
returned shift enters the numerator in the ordinary and empty cases and the denominator, with a
minus sign, in the mixed case.  The wave-free part is `landingBaseP`, `landingBaseG`, with alphabet
`landingBaseAlphabet`; the responses are read from it (the waves at `0`), and they are
`ordinaryFP`/`ordinaryFG` on the native lists `B₀ = X_J ∩ (0, r)`, `C₀ = (Y_J ∩ [0, r)) \ {t}`,
or `mixedFP`/`mixedFG` on `B₀` and `C₀ ∪ {s}` with `σ` the column of `s`, and `F₁` is their first
coefficient at the outside positions.  A landing is active when the relevant first matrix has a
nonzero entry: a `PG` entry for an ordinary or empty finer, a `GG` entry for a mixed one
(`ph:first-response`). -/

section Landing

open Polynomial

/-- The remaining chart coordinates: low numerator, low denominator, returned. -/
abbrev LandingRest : Type := (ℕ ⊕ ℕ) ⊕ ℕ

/-- The coordinate set of the actual chart of a landing. -/
abbrev LandingCoords (L : LandingData) : Type :=
  ChartCoords L.μ.E L.μ.width L.M LandingRest

variable (L : LandingData)

/-- The embedding of the numerator outside coordinates. -/
def landingPC : OutsideP L.μ.E L.μ.width → LandingCoords L := fun p => .inl (.inl p)

/-- The embedding of the denominator outside coordinates. -/
def landingGC : OutsideG L.μ.E L.μ.width → LandingCoords L := fun g => .inl (.inr g)

/-- A coordinate as an element of the coordinate field. -/
noncomputable def landingX (c : LandingCoords L) : CoordField (LandingCoords L) := coordElt c

/-- The low numerator positions: missing rows `k ≤ v` of `J`. -/
noncomputable def lowPPositions : Finset ℕ :=
  (Finset.range (L.μ.width + 1)).filter fun k => (k : ℤ) ∉ betaX L.μ.E

/-- The low denominator positions: present columns `k ≤ v` of `J` other than the returned column
`t`, where the denominator is normalized to `1`. -/
noncomputable def lowGPositions (t : ℕ) : Finset ℕ :=
  (Finset.range (L.μ.width + 1)).filter fun k => k ≠ t ∧ (k : ℤ) ∈ betaY L.μ.E

/-- The outside waves of one kind: `∑_{1 ≤ a < M} ∑_i c_{a,i} z^{(M - a) r + i}`. -/
noncomputable def landingWaves {ιO : Type} [Fintype ιO] (pos : ιO → ℤ)
    (emb : ιO → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    (CoordField (LandingCoords L))[X] :=
  ∑ a : Fin L.M, ∑ o : ιO, if 1 ≤ a.val then
    C (landingX L (.inr (.inl (a, emb o)))) * X ^ ((L.M - a.val) * L.μ.period.toNat + (pos o).toNat)
  else 0

/-- The returned coefficients `R_m`, `1 ≤ m ≤ M`. -/
noncomputable def landingR : ℕ → CoordField (LandingCoords L) :=
  fun m => landingX L (.inr (.inr (.inr m)))

/-- The wave-free numerator of the actual chart at the returned phase `s`: low, outside and
returned coefficients. -/
noncomputable def landingBaseP (s : ℕ) : (CoordField (LandingCoords L))[X] :=
  ∑ k ∈ lowPPositions L, C (landingX L (.inr (.inr (.inl (.inl k))))) * X ^ k +
    ∑ p : OutsideP L.μ.E L.μ.width, C (landingX L (landingPC L p)) * X ^ p.val.toNat +
    (if L.μ.case.IsMixed then 0 else returnedShift L.M L.μ.period.toNat s (landingR L))

/-- The wave-free denominator of the actual chart at the phases `(s, t)`, normalized at the
returned column: `G'_t = 1`. -/
noncomputable def landingBaseG (s t : ℕ) : (CoordField (LandingCoords L))[X] :=
  X ^ t + ∑ k ∈ lowGPositions L t, C (landingX L (.inr (.inr (.inl (.inr k))))) * X ^ k +
    ∑ g : OutsideG L.μ.E L.μ.width, C (landingX L (landingGC L g)) * X ^ g.val.toNat -
    (if L.μ.case.IsMixed then returnedShift L.M L.μ.period.toNat s (landingR L) else 0)

/-- The numerator of the actual chart at the returned phase `s`. -/
noncomputable def landingP (s : ℕ) : (CoordField (LandingCoords L))[X] :=
  landingBaseP L s + landingWaves L (outsidePosP L.μ.E L.μ.width) Sum.inl

/-- The denominator of the actual chart at the phases `(s, t)`. -/
noncomputable def landingG (s t : ℕ) : (CoordField (LandingCoords L))[X] :=
  landingBaseG L s t + landingWaves L (outsidePosG L.μ.E L.μ.width) Sum.inr

/-- The alphabet of the actual chart. -/
noncomputable def landingAlphabet (s t : ℕ) : ℤ → CoordField (LandingCoords L) :=
  chartAlphabet (landingP L s) (landingG L s t)

/-- The alphabet of the wave-free chart: the fine alphabet `H = P'/G'` from which the responses
are read, with the outside waves at `0`. -/
noncomputable def landingBaseAlphabet (s t : ℕ) : ℤ → CoordField (LandingCoords L) :=
  chartAlphabet (landingBaseP L s) (landingBaseG L s t)

/-- The native row list `B₀ = X_J ∩ (0, r)`, increasing. -/
noncomputable def landingRows : Finset ℤ :=
  (SkewGluing.FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat).image Nat.cast

/-- A finite set of integers listed increasingly by `Fin k`, when it has `k` elements. -/
noncomputable def listOf (S : Finset ℤ) (k : ℕ) : Fin k → ℤ :=
  if h : S.card = k then fun i => S.orderEmbOfFin h i else fun _ => 0

/-- The ordinary native column set `C₀ = (Y_J ∩ [0, r)) \ {t}`. -/
noncomputable def landingColsOrd (t : ℕ) : Finset ℤ :=
  (SkewGluing.FoldSupplied.mixColSet L.μ.E L.μ.period.toNat t).image Nat.cast

/-- The mixed square baseline columns `C₀ ∪ {s}`. -/
noncomputable def landingColsMix (s t : ℕ) : Finset ℤ := insert (s : ℤ) (landingColsOrd L t)

/-- The first response vector of the actual chart at phases `(s, t)`. -/
noncomputable def landingF₁ (s t : ℕ) (σ : Fin (landingRows L).card) :
    OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width → CoordField (LandingCoords L) :=
  let h := landingBaseAlphabet L s t
  let k := (landingRows L).card
  let B₀ := listOf (landingRows L) k
  if L.μ.case.IsMixed then
    let C₀ := listOf (landingColsMix L s t) k
    firstResponse (mixedFP h L.μ.period.toNat B₀ C₀ σ L.δ) (mixedFG h L.μ.period.toNat B₀ C₀ σ L.δ)
      (outsidePosP L.μ.E L.μ.width) (outsidePosG L.μ.E L.μ.width)
  else
    let C₀ := listOf (landingColsOrd L t) k
    firstResponse (ordinaryFP h L.μ.period.toNat s L.δ B₀ C₀)
      (ordinaryFG h L.μ.period.toNat s L.δ B₀ C₀)
      (outsidePosP L.μ.E L.μ.width) (outsidePosG L.μ.E L.μ.width)

/-- **The first response matrix of a landing is nonzero** (`ph:finite-block`, `ph:first-response`):
for the phases `(s, t)` of the finer, a nonzero `PG` entry of the first matrix of the actual chart
for an ordinary or empty finer, and a nonzero `GG` entry for a mixed one, with `σ` the column of
the contact `s` in the mixed baseline. -/
def landingAct (L : LandingData) : Prop :=
  ∃ s t : ℤ, L.μ.HasPhases s t ∧
    if L.μ.case.IsMixed then
      ∃ σ : Fin (landingRows L).card,
        listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s ∧
        ∃ j k : OutsideG L.μ.E L.μ.width,
          firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inr j) (.inr k)
            ≠ 0
    else
      ∃ (σ : Fin (landingRows L).card) (j : OutsideP L.μ.E L.μ.width)
        (k : OutsideG L.μ.E L.μ.width),
        ActivePG (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) j k

end Landing

end SkewRibbonRecognition.Comparison
