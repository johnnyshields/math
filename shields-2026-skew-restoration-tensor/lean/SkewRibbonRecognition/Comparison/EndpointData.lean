-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/EndpointData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/EndpointData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/EndpointData.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Splice
import SkewCoframeRigidity.Coframe.Defs
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# Endpoint data: windows, pinches, coframes and splices

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:endpoints` (`ph:pinches`,
`ph:endpoint-splice`) and the coframes of `sec:comparison`.

The source `E` of the endpoint lemmas is the whole source `E = V ∘_μ J` of `LandingData`, whose
span is `S = M r + v`; the upper mark has width `w` and period `Q = S - w`, so its private
diagonals are `w` and `Q - 1`.  `W` is the lower copy of the finer mark `μ`, of span `v`, and
`δ = v - w`.  `endpointIncidence` is the pair of formulas for the first and last windows of `E`,
and `pinches` its four consequences.

A profile is read as a `BetaDiagram` (`betaDiagramOf`), so that the coframe definitions of
`SkewCoframeRigidity` apply: `rightCoframe h P` is `G`, `leftCoframe h P` is `C`, the right
coframe of the rotation, and `numeratorOfProfile` is `P = [HG]_{<M}`.  `spliceOfProfiles K B` is the
`00`-splice `K ◁ B`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe Polynomial

/-- The first and last window formulas of `ph:pinches` for the source `E` of a landing, with the
central contacts `s`, `t` of the finer: `h_E(w) = h_W(w) + [s ≤ w]` and
`h_E(Q - 1) = h_W(δ - 1) + [t ≥ δ]`. -/
def EndpointIncidence (L : LandingData) (s t : ℤ) : Prop :=
  heightAt L.E (L.w : ℤ) = heightAt L.μ.W (L.w : ℤ) + (if s ≤ (L.w : ℤ) then 1 else 0) ∧
    heightAt L.E (L.Q - 1) = heightAt L.μ.W (L.δ - 1) + (if L.δ ≤ t then 1 else 0)

/-- The four assertions of `ph:pinches`: `s > w`, `t < δ`, `h_W(w) = h_W(δ - 1) = 1`. -/
def Pinches (L : LandingData) (s t : ℤ) : Prop :=
  (L.w : ℤ) < s ∧ t < L.δ ∧ heightAt L.μ.W (L.w : ℤ) = 1 ∧ heightAt L.μ.W (L.δ - 1) = 1

variable {n : ℕ}

/-- The beta diagram of a profile: rows `ξ`, columns `ζ`. -/
def betaDiagramOf (P : Profile n) : BetaDiagram (n + 1) where
  row := P.xi
  col := P.zeta
  row_strictAnti := P.xi_strictAnti
  col_strictAnti := P.zeta_strictAnti
  row_nonempty := fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega

theorem betaDiagramOf_isNorm (P : Profile n) : IsNorm (betaDiagramOf P) :=
  P.zeta_last

/-- The right coframe `G` of a profile over letters `h`. -/
noncomputable def rightCoframe {L : Type*} [Field L] (h : ℕ → L) (P : Profile n) : L[X] :=
  coframeOf h (betaDiagramOf P)

/-- The left coframe `C`: the right coframe of the rotation, in the same alphabet. -/
noncomputable def leftCoframe {L : Type*} [Field L] (h : ℕ → L) (P : Profile n) : L[X] :=
  coframeOf h (betaDiagramOf P.rotate)

/-- The numerator `P = [HG]_{<M}` of a profile over letters `h`. -/
noncomputable def numeratorOfProfile {L : Type*} [Field L] (h : ℕ → L) (P : Profile n) : L[X] :=
  numeratorOf h (betaDiagramOf P)

/-- The `00`-splice `K ◁ B` of two profiles, as a beta diagram. -/
def spliceOfProfiles {k b : ℕ} (K : Profile k) (B : Profile b) : BetaDiagram (k + b + 1) :=
  splice (betaDiagramOf K) (betaDiagramOf B) (betaDiagramOf_isNorm K) (betaDiagramOf_isNorm B)

/-- The restriction `D|_{[lo, hi]}` of a diagram to the content window `[lo, hi]`, taken in the
southwest normalization of `D` and southwest normalized again. -/
def contentWindow (D : Diagram) (lo hi : ℤ) : Diagram :=
  normalize ((normalize D).filter fun x => lo ≤ content x ∧ content x ≤ hi)

/-- The `00`-splice of two profiles of arbitrary row count. -/
def profileSplice (X Y : AnyProfile) : BetaDiagram (X.1 + Y.1 + 1) :=
  spliceOfProfiles X.2 Y.2

/-- The letters `h_k` of `Λ`. -/
noncomputable def lambdaLetters : ℕ → Lambda := fun k => hPos k

/-- The caps of `ph:endpoint-splice`: `B = W|_{[0, δ-1]}` and `D = W|_{[w, v-1]}` for `w > 0`,
and `B = D = W` at `w = 0`. -/
noncomputable def capB (L : LandingData) : Diagram :=
  if L.w = 0 then L.μ.W else contentWindow L.μ.W 0 (L.δ - 1)

/-- The cap `D = W|_{[w, v-1]}` of `ph:endpoint-splice` (`D = W` at `w = 0`). -/
noncomputable def capD (L : LandingData) : Diagram :=
  if L.w = 0 then L.μ.W else contentWindow L.μ.W (L.w : ℤ) ((L.μ.width : ℤ) - 1)

/-- The splice `S = D ◁ J` of `ph:endpoint-splice`. -/
noncomputable def spliceS (L : LandingData) :
    BetaDiagram ((cellProfile (capD L)).1 + (cellProfile L.μ.E).1 + 1) :=
  profileSplice (cellProfile (capD L)) (cellProfile L.μ.E)

/-- The splice `T = J ◁ B` of `ph:endpoint-splice`. -/
noncomputable def spliceT (L : LandingData) :
    BetaDiagram ((cellProfile L.μ.E).1 + (cellProfile (capB L)).1 + 1) :=
  profileSplice (cellProfile L.μ.E) (cellProfile (capB L))

/-- The cell diagram of a beta diagram: row `i` occupies the columns `[ζ_i + i, ξ_i + i)`. -/
def betaCells {m : ℕ} (D : BetaDiagram m) : Diagram :=
  Finset.univ.biUnion fun i : Fin m =>
    (Finset.Ico (D.col i + i) (D.row i + i)).image fun j => ((i : ℤ), j)

/-- The boundary word of a beta diagram at position `x`: the pair `(A_x, B_x)` of the indicators of
`x` among the column and the row beta values. -/
noncomputable def betaWord {m : ℕ} (D : BetaDiagram m) (x : ℤ) : ℤ × ℤ := by
  classical
  exact ((if ∃ i, D.col i = x then 1 else 0), (if ∃ i, D.row i = x then 1 else 0))

/-- Part A of `ph:endpoint-splice`: the caps `B`, `D` are connected diagrams of span `δ`, the
splices `S`, `T` are connected, `s_S = s_T`, `κ_B = κ_D`, and `|S|, |T| < |E| < n`. -/
def EndpointSplicePartA (L : LandingData) (n : ℕ) : Prop :=
  IsConnectedSkew (capB L) ∧ IsConnectedSkew (capD L) ∧
    (span (capB L) : ℤ) = L.δ ∧ (span (capD L) : ℤ) = L.δ ∧
    (spliceS L).Connected ∧ (spliceT L).Connected ∧
    schurOf lambdaLetters (spliceS L) = schurOf lambdaLetters (spliceT L) ∧
    cornerOf lambdaLetters (betaDiagramOf (cellProfile (capB L)).2)
      = cornerOf lambdaLetters (betaDiagramOf (cellProfile (capD L)).2) ∧
    BetaDiagram.area (spliceS L) < (L.E.card : ℤ) ∧
    BetaDiagram.area (spliceT L) < (L.E.card : ℤ) ∧
    L.E.card < n

/-- Part B of `ph:endpoint-splice`: the complete shared word
`word_S(x) = word_T(x + δ) = word_J(x)` for `0 < x < N`, the literal end windows (the first `δ`
windows of both splices are `B`, the last `δ` are `D`), and the `00` seams `S(N) = T(δ) = (0,0)`.
Here `J = μ.E` has span `N = r + v`. -/
def EndpointSplicePartB (L : LandingData) : Prop :=
  let N : ℤ := (span L.μ.E : ℤ)
  (∀ x : ℤ, 0 < x → x < N →
    betaWord (spliceS L) x = betaWord (spliceT L) (x + L.δ) ∧
      betaWord (spliceT L) (x + L.δ) = betaWord (betaDiagramOf (cellProfile L.μ.E).2) x) ∧
    contentWindow (betaCells (spliceS L)) 0 (L.δ - 1) = normalize (capB L) ∧
    contentWindow (betaCells (spliceT L)) 0 (L.δ - 1) = normalize (capB L) ∧
    contentWindow (betaCells (spliceS L)) N (N + L.δ - 1) = normalize (capD L) ∧
    contentWindow (betaCells (spliceT L)) N (N + L.δ - 1) = normalize (capD L) ∧
    betaWord (spliceS L) N = (0, 0) ∧ betaWord (spliceT L) L.δ = (0, 0)

/-- The hypotheses of `ph:endpoint-splice`: the finer is ordinary `(a)` with central contacts
`s = v`, `t = 0`, and the actual upper is ordinary of width `0 ≤ w < v`. -/
structure EndpointHyp (L : LandingData) : Prop where
  finer_ordA : finerKind L.μ = FinerKind.ordA
  contacts : L.μ.IsPhases (L.μ.width : ℤ) 0
  upper : ∃ O : OriginalMark L, ¬ O.ω.case.IsMixed
  w_lt : L.w < L.μ.width

/-- The statement of `ph:endpoint-splice`: under `EndpointHyp`, the conjunction of its two parts, with
`n` the area horizon. -/
def EndpointSpliceStatement (L : LandingData) (n : ℕ) : Prop :=
  EndpointHyp L → EndpointSplicePartA L n ∧ EndpointSplicePartB L

/-- The row beta values of `D` as a set of natural numbers. -/
noncomputable def betaXNat (D : Diagram) : Finset ℕ := (betaX D).image Int.toNat

/-- The column beta values of `D` as a set of natural numbers. -/
noncomputable def betaYNat (D : Diagram) : Finset ℕ := (betaY D).image Int.toNat

theorem mem_betaXNat {D : Diagram} {n : ℕ} : n ∈ betaXNat D ↔ (n : ℤ) ∈ betaX D := by
  unfold betaXNat betaX
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, hx⟩
    refine ⟨a, ?_⟩
    have := (cellProfile D).2.xi_pos a
    omega
  · rintro ⟨i, hi⟩
    exact ⟨(cellProfile D).2.xi i, ⟨i, rfl⟩, by rw [hi]; simp⟩

theorem mem_betaYNat {D : Diagram} {n : ℕ} : n ∈ betaYNat D ↔ (n : ℤ) ∈ betaY D := by
  unfold betaYNat betaY
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, hx⟩
    refine ⟨a, ?_⟩
    have h0 : 0 ≤ (cellProfile D).2.zeta a := by
      rw [← (cellProfile D).2.zeta_last]
      exact (cellProfile D).2.zeta_strictAnti.antitone (Fin.le_last a)
    omega
  · rintro ⟨i, hi⟩
    exact ⟨(cellProfile D).2.zeta i, ⟨i, rfl⟩, by rw [hi]; simp⟩

theorem indX_natCast (D : Diagram) (n : ℕ) :
    indX D (n : ℤ) = if n ∈ betaXNat D then 1 else 0 := by
  unfold indX
  simp only [mem_betaXNat]

theorem indY_natCast (D : Diagram) (n : ℕ) :
    indY D (n : ℤ) = if n ∈ betaYNat D then 1 else 0 := by
  unfold indY
  simp only [mem_betaYNat]

end SkewRibbonRecognition.Comparison
