-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastPencil.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastPencil.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastPencil.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastWire

/-!
# The actual pencil for an arbitrary connected outer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the formula `rt:mixed-empty-pencil`, stated for a
legal type-(d) mark `μ` and a connected outer `V` of span at least three, so that it applies to
both `V` and `V'` of a landing.

* `shiftClosedG`: the row labels of `μ.compose V` are closed under subtracting `r` while positive.
* `mixedG_pencil`: `[ζ^{k+1}] P_E = (-1)^k ∑_b ℓ_{b+kr} Q_b`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonRecognition.Comparison

/-- On a type-(d) finer, the row labels of `E` are closed under subtracting `r` while positive. -/
theorem shiftClosedG {μ : MarkedInner} (hl0 : μ.IsLegal) {V : Diagram} (hV : IsConnectedSkew V)
    (hsp3 : 3 ≤ span V) (hd : μ.case = .d) {n : ℕ} {P : Profile n}
    (hP : cellProfile (μ.compose V) = ⟨n, P⟩) : ShiftClosed P μ.period.toNat := by
  have hl := legalNonempty_of_d hl0 hd
  have hE := hl0.isConnectedSkew_compose hV
  obtain ⟨hN, -, hper⟩ := mixed_bridge_d hl hV hd (by omega)
  change span (μ.compose V) = _ at hN
  change ∀ x, x + μ.period.toNat ≤ span (μ.compose V) →
    closedX (μ.compose V) (x + μ.period.toNat) = closedX (μ.compose V) x at hper
  have hG := period_toNat hl.1
  have hG0 := hl.1.period_pos
  intro i
  have hmem : P.xi i ∈ betaX (μ.compose V) := (mem_betaX_profile hP _).2 ⟨i, rfl⟩
  obtain ⟨h1, h2, -⟩ := (mem_betaX_iff_Xw hE _).1 hmem
  by_cases hneg : P.xi i - μ.period.toNat < 0
  · exact Or.inl hneg
  right
  set k := P.xi i with hk
  set x : ℕ := (k - μ.period.toNat).toNat with hx
  have hxk : (x : ℤ) = k - μ.period.toNat := by rw [hx]; omega
  have hxN : x + μ.period.toNat ≤ span (μ.compose V) := by omega
  have hck : closedX (μ.compose V) (x + μ.period.toNat) = 1 := by
    have e : ((x + μ.period.toNat : ℕ) : ℤ) = k := by push_cast; omega
    by_cases hkN : x + μ.period.toNat = span (μ.compose V)
    · rw [hkN]; exact closedX_span (by omega)
    · rw [closedX_interior (by omega) (by omega),
        Endpoints.wordB_eq_betaX hE (by rw [e]; exact h1) (by omega), e, if_pos hmem]
  have hc := hper x hxN
  rw [hck] at hc
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, closedX_zero] at hc; omega
  have hcx : wordB (μ.compose V) x = 1 := by
    rw [closedX_interior (by omega) (by omega)] at hc; exact hc.symm
  rw [Endpoints.wordB_eq_betaX hE (by omega) (by omega)] at hcx
  split_ifs at hcx with hxm
  · obtain ⟨i', hi'⟩ := (mem_betaX_profile hP _).1 hxm
    exact ⟨i', by rw [hi', hxk]⟩
  · omega

/-- **`rt:mixed-empty-pencil`.**  On a type-(d) finer, with `ℓ_x` the cofactors at column zero and
`R_y` those at the top row of the Jacobi--Trudi matrix of `E`, the substitution
`h_j ↦ h_j + ζ h_{j-r}` sends the row-domino parent `P_E` to a polynomial whose coefficient of
`ζ^{L+1}` is `(-1)^L ∑_{b=1}^r ℓ_{b+Lr} Q_b`, `Q_b = Φ(N + b - r) = ∑_y R_y h_{N+b-r-ζ_y}`. -/
theorem mixedG_pencil {μ : MarkedInner} (hl0 : μ.IsLegal) {V : Diagram} (hV : IsConnectedSkew V)
    (hsp3 : 3 ≤ span V) (hd : μ.case = .d) {n : ℕ} {P : Profile n}
    (hP : cellProfile (μ.compose V) = ⟨n, P⟩) (k : ℕ) :
    (Comparison.shiftSub μ.period.toNat (cellSchur (emptyRow (μ.compose V)))).coeff (k + 1)
      = (-1) ^ k * ∑ b ∈ Finset.Icc (1 : ℤ) μ.period.toNat,
          Comparison.ellAt P (b + k * μ.period.toNat) *
            ∑ y, hh ((span (μ.compose V) : ℤ) + b - μ.period.toNat - P.zeta y) *
              Matrix.adjugate (Comparison.jtMatrix P 0) y 0 := by
  have hE := hl0.isConnectedSkew_compose hV
  have hendR : EndRows (emptyMarkH (μ.compose V)) := by
    intro k hk; rw [width_emptyMarkH] at hk; omega
  have h := coeff_cellSchur_twoCopy_shift (twoCopyFlags_of_endRows hendR)
    (emptyMarkH_isLegal hE) rfl hE hP (hl0.period_pos |> fun h0 => by omega)
    (shiftClosedG hl0 hV hsp3 hd hP) k
  rw [width_emptyMarkH, Nat.cast_zero, sub_zero] at h
  rw [emptyRow_eq_twoCopy]
  exact h

end SkewRibbonRecognition
