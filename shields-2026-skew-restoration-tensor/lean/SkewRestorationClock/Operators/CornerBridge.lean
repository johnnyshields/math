/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/CornerBridge.lean (prime occurrences)
import SkewGluing.CellSchur
import SkewGluing.CellProfile
import SkewGluing.Irreducibility
import SkewRestorationClock.Operators.WordLink
import SkewRestorationClock.Operators.Diagram
import SkewRestorationClock.Operators.ChiDet
import CornerGluing.CofactorAssembly
import CornerGluing.TransportCoefficient
import CornerGluing.CornerTransport
import SkewGluing.Composition

/-!
# Bridge between the two copies of the gluing library

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): the corner facts `[Shields2026SkewCornerDescent]` consumed there.

`SkewGluing` (copied from `skew-gluing`) and `CornerGluing` (copied from `skew-corner-descent`
and renamed) carry identical definitions of diagrams, profiles and the function of a profile.
`toCornerProfile` converts a profile; `cells_toCorner` and `schur_toCorner` hold by `rfl`.  For a
connected skew diagram the two diagram-level functions agree (`cellSchur_bridge`).  This transports
the corner theorem of `CornerGluing`: with `L = span D` (the largest generator index) the
function of a connected skew diagram `D` is
`s_D = (-1)^{rows - 1} h_L s_{D^-} + R` with `R` in the generators below `h_L` and `s_{D^-} ≠ 0`
for the interior `D^- = {x ∈ D : x + (1,1) ∈ D}` (`corner_decomposition`), and `∂_{h_L} s_D` is the
signed interior function (`pderiv_corner`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open MvPolynomial

/-- A profile of the shared library as a profile of the corner library. -/
def toCornerProfile {n : ℕ} (P : SkewGluing.Profile n) : CornerGluing.Profile n :=
  ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩

theorem cells_toCorner {n : ℕ} (P : SkewGluing.Profile n) :
    (toCornerProfile P).cells = P.cells := rfl

theorem schur_toCorner {n : ℕ} (P : SkewGluing.Profile n) :
    (toCornerProfile P).schur = P.schur := rfl

theorem isConnectedSkew_iff {D : SkewGluing.Diagram} :
    CornerGluing.IsConnectedSkew D ↔ SkewGluing.IsConnectedSkew D := Iff.rfl

/-- **The two diagram-level functions agree on connected skew diagrams.** -/
theorem cellSchur_bridge {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) :
    CornerGluing.cellSchur D (isConnectedSkew_iff.mpr hD).1 = SkewGluing.cellSchur D := by
  rw [SkewGluing.cellSchur_of_isConnectedSkew hD]
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  exact CornerGluing.cellSchur_eq_profile (isConnectedSkew_iff.mpr hD)
    (toCornerProfile (SkewGluing.cellProfile D).2) v hv

open MvPolynomial in
/-- **The corner determinant is `s_{B^-}`**: for the profile `P` of a diagram with at least two rows,
the determinant of the proper square, `det (h_{ξ_{i+1} - ζ_j})`, is the function of the interior
`B^- = {x ∈ B : x + (1,1) ∈ B}` of the cell diagram of `P`. -/
theorem corner_det_eq_interior {m : ℕ} (P : SkewGluing.Profile (m + 1)) :
    (SkewGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det =
      CornerGluing.cellSchur (CornerGluing.diagramInterior P.cells)
        (isConnectedSkew_iff.mpr P.isConnectedSkew_cells).1.interior := by
  have hξ := P.xi_strictAnti
  have hζ := P.zeta_strictAnti
  have hxpos := P.xi_pos 0
  have hz0 := P.zeta_last
  set L : ℕ+ := Nat.toPNat (P.xi 0).toNat (by omega) with hLdef
  have hL : ((L : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last (m + 1)) := by
    rw [hz0]
    have : ((L : ℕ) : ℤ) = ((P.xi 0).toNat : ℤ) := rfl
    omega
  obtain ⟨r, hr, hD⟩ := SkewGluing.det_jtMatrix_decomp (m := m) hξ hζ L hL
  set C := (SkewGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det with hC
  have hCmem : C ∈ supported ℚ {k : ℕ+ | k ≠ L} := by
    refine SkewGluing.det_mem_subalgebra _ _ fun i j => ?_
    exact SkewGluing.jtMatrix_entry_mem hξ hζ L hL i.succ j.castSucc (Or.inl (Fin.succ_ne_zero i))
  have hconn := isConnectedSkew_iff.mpr P.isConnectedSkew_cells
  have hspan : (L : ℕ) = CornerGluing.span P.cells := by
    rw [show CornerGluing.span P.cells = SkewGluing.span P.cells from rfl]
    rw [Prof.span_cells]
    rfl
  have hp := CornerGluing.pderiv_cellSchur_corner hconn L hspan
  have hrows : (P.cells.image Prod.fst).card = m + 1 + 1 :=
    (toCornerProfile P).rowCount_cells
  have hs : CornerGluing.cellSchur P.cells hconn.1 = SkewGluing.Profile.schur P :=
    CornerGluing.cellSchur_cells (toCornerProfile P)
  rw [hs, SkewGluing.schur_eq_det_jtMatrix, hD, hrows] at hp
  have hsmem : (-1 : SkewGluing.Lambda) ^ (m + 1) * C ∈ supported ℚ {k : ℕ+ | k ≠ L} :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
      hCmem
  rw [map_add, pderiv_mul, pderiv_X_self,
    pderiv_eq_zero_of_notMem_vars (SkewGluing.notMem_vars_of_mem_supported hr),
    pderiv_eq_zero_of_notMem_vars (SkewGluing.notMem_vars_of_mem_supported hsmem)] at hp
  have hne : ((-1 : SkewGluing.Lambda) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have : ((-1 : SkewGluing.Lambda) ^ (m + 1)) * C = ((-1 : SkewGluing.Lambda) ^ (m + 1)) *
      CornerGluing.cellSchur (CornerGluing.diagramInterior P.cells) hconn.1.interior := by
    simpa using hp
  exact mul_left_cancel₀ hne this

/-- **The signed coefficient of the largest generator**: `∂_{h_m} s_B = (-1)^{|X_B|-1} s_{B^-}`,
where `|X_B|` is the number of rows. -/
theorem pderiv_corner {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (M : ℕ+)
    (hM : (M : ℕ) = SkewGluing.span D) :
    pderiv M (SkewGluing.cellSchur D) =
      (-1) ^ ((D.image Prod.fst).card - 1) *
        CornerGluing.cellSchur (CornerGluing.diagramInterior D)
          (isConnectedSkew_iff.mpr hD).1.interior := by
  rw [← cellSchur_bridge hD]
  exact CornerGluing.pderiv_cellSchur_corner (isConnectedSkew_iff.mpr hD) M hM

/-- **The corner decomposition**: with `L = span D`,
`s_D = (-1)^{rows-1} h_L s_{D^-} + R`, `R` involving only generators below `h_L`, and `s_{D^-} ≠ 0`. -/
theorem corner_decomposition {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) :
    ∃ L : ℕ+, (L : ℕ) = SkewGluing.span D ∧
      CornerGluing.cellSchur (CornerGluing.diagramInterior D)
        (isConnectedSkew_iff.mpr hD).1.interior ≠ 0 ∧
      ∃ R ∈ supported ℤ {k : ℕ+ | k < L},
        SkewGluing.cellSchur D = (-1) ^ ((D.image Prod.fst).card - 1) * X L *
          CornerGluing.cellSchur (CornerGluing.diagramInterior D)
            (isConnectedSkew_iff.mpr hD).1.interior + map (Int.castRingHom ℚ) R := by
  rw [← cellSchur_bridge hD]
  exact CornerGluing.cellSchur_corner (isConnectedSkew_iff.mpr hD)

/-- **`χ_B = s_B / ∂_{h_m} s_B = h_m + γ_B`** in the fraction field of `Λ`, with `γ_B` a quotient
of polynomials in `h_1, …, h_{m-1}`: the quotient `R / ((-1)^{rows-1} s_{B^-})` of the lower part of
the decomposition by the signed corner coefficient. -/
theorem chi_decomposition {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) :
    ∃ (L : ℕ+) (R : MvPolynomial ℕ+ ℤ), (L : ℕ) = SkewGluing.span D ∧
      R ∈ supported ℤ {k : ℕ+ | k < L} ∧
      algebraMap SkewGluing.Lambda LambdaField (SkewGluing.cellSchur D) /
          algebraMap SkewGluing.Lambda LambdaField (pderiv L (SkewGluing.cellSchur D)) =
        algebraMap SkewGluing.Lambda LambdaField (X L) +
          algebraMap SkewGluing.Lambda LambdaField (map (Int.castRingHom ℚ) R) /
            algebraMap SkewGluing.Lambda LambdaField
              ((-1) ^ ((D.image Prod.fst).card - 1) *
                CornerGluing.cellSchur (CornerGluing.diagramInterior D)
                  (isConnectedSkew_iff.mpr hD).1.interior) := by
  obtain ⟨L, hL, hne, R, hR, hs⟩ := corner_decomposition hD
  refine ⟨L, R, hL, hR, ?_⟩
  rw [pderiv_corner hD L hL, hs]
  set S := CornerGluing.cellSchur (CornerGluing.diagramInterior D)
    (isConnectedSkew_iff.mpr hD).1.interior
  set ε : SkewGluing.Lambda := (-1) ^ ((D.image Prod.fst).card - 1)
  have hε : ε ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hεS : ε * S ≠ 0 := mul_ne_zero hε hne
  have hinj := IsFractionRing.injective SkewGluing.Lambda LambdaField
  have h0 : algebraMap SkewGluing.Lambda LambdaField (ε * S) ≠ 0 := fun h =>
    hεS (hinj (h.trans (map_zero _).symm))
  rw [map_add, map_mul, map_mul]
  field_simp
  simp only [map_mul]
  ring

/-- An attachment case of the shared library as one of the corner library. -/
def toCornerCase : SkewGluing.AttachCase → CornerGluing.AttachCase
  | .a => .a | .b => .b | .c => .c | .d => .d
def toCornerMarked (ω : SkewGluing.MarkedInner) : CornerGluing.MarkedInner :=
  ⟨ω.E, ω.W, ω.v, toCornerCase ω.case⟩
theorem isLegal_toCorner (ω : SkewGluing.MarkedInner) :
    (toCornerMarked ω).IsLegal ↔ ω.IsLegal := by
  rcases ω with ⟨E, W, v, k⟩
  have hm : ∀ k, (toCornerMarked ⟨E, W, v, k⟩).IsMaximal ↔ (SkewGluing.MarkedInner.mk E W v k).IsMaximal := by
    intro k; cases k <;> exact Iff.rfl
  have hn : ∀ k, (toCornerMarked ⟨E, W, v, k⟩).IsNarrow ↔ (SkewGluing.MarkedInner.mk E W v k).IsNarrow := by
    intro k; cases k <;> exact Iff.rfl
  have hr : ∀ k, (toCornerMarked ⟨E, W, v, k⟩).RemovalsConnected ↔ (SkewGluing.MarkedInner.mk E W v k).RemovalsConnected := by
    intro k; cases k <;> exact Iff.rfl
  have hh : ∀ k, (toCornerMarked ⟨E, W, v, k⟩).NoHatAdjacency ↔ (SkewGluing.MarkedInner.mk E W v k).NoHatAdjacency := by
    intro k; cases k <;> exact Iff.rfl
  have hnm : ∀ k, (toCornerMarked ⟨E, W, v, k⟩).IsNonemptyMark ↔
      (SkewGluing.MarkedInner.mk E W v k).IsNonemptyMark := by
    intro k
    have hAM : (toCornerMarked ⟨E, W, v, k⟩).AttachmentMatches ↔
        (SkewGluing.MarkedInner.mk E W v k).AttachmentMatches := by
      cases k <;> simp [CornerGluing.MarkedInner.AttachmentMatches,
        SkewGluing.MarkedInner.AttachmentMatches, toCornerMarked, toCornerCase] <;> exact Iff.rfl
    unfold CornerGluing.MarkedInner.IsNonemptyMark SkewGluing.MarkedInner.IsNonemptyMark
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl hAM)))))
  have hvH : CornerGluing.vH E = SkewGluing.vH E := rfl
  have he : (toCornerMarked ⟨E, W, v, k⟩).IsEmptyMark ↔
      (SkewGluing.MarkedInner.mk E W v k).IsEmptyMark := by
    cases k <;> simp [CornerGluing.MarkedInner.IsEmptyMark, SkewGluing.MarkedInner.IsEmptyMark,
      toCornerMarked, toCornerCase, hvH]
  have hw : (toCornerMarked ⟨E, W, v, k⟩).IsWellFormed ↔
      (SkewGluing.MarkedInner.mk E W v k).IsWellFormed :=
    and_congr Iff.rfl (or_congr he (hnm k))
  exact and_congr hw (and_congr (hm k) (and_congr (hn k) (and_congr (hr k) (hh k))))

/-- **Corner transport for the diagrams of this paper.**  For a legal marked inner `ω` and a connected
skew diagram `D` with at least two cells, the function of the interior of `ω ∘ D` is the
normalization `transportScalar` times the product, over the components `C` of the interior of `D`,
of the functions of `ω ∘ C`: each large factor of the corner is the function of `D_i ∘_ω E`, once
per occurrence. -/
theorem corner_transport {ω : SkewGluing.MarkedInner} (h : ω.IsLegal) {D : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card) :
    CornerGluing.cellSchur
        (CornerGluing.diagramInterior ((toCornerMarked ω).compose D))
        (((isLegal_toCorner ω).mpr h).connected_compose (isConnectedSkew_iff.mpr hD)).1.interior =
      CornerGluing.MarkedInner.transportScalar (toCornerMarked ω) ((isLegal_toCorner ω).mpr h) D *
        CornerGluing.MarkedInner.childProduct (toCornerMarked ω) ((isLegal_toCorner ω).mpr h) D
          (isConnectedSkew_iff.mpr hD).1 :=
  CornerGluing.MarkedInner.IsLegal.corner_transport ((isLegal_toCorner ω).mpr h)
    (isConnectedSkew_iff.mpr hD) hcard

/-- **The span of a large factor**: `span (D_i ∘_ω E) = span D_i · p + w`. -/
theorem span_compose_bridge {ω : SkewGluing.MarkedInner} (h : ω.IsLegal) {D : SkewGluing.Diagram}
    (hD : SkewGluing.IsConnectedSkew D) :
    (CornerGluing.span ((toCornerMarked ω).compose D) : ℤ) =
      (CornerGluing.span D : ℤ) * (toCornerMarked ω).period + (toCornerMarked ω).width :=
  CornerGluing.MarkedInner.span_compose (isConnectedSkew_iff.mpr hD) ((isLegal_toCorner ω).mpr h)

/-- **`[z^m] V_B = χ_B = s_B / ∂_{h_m} s_B`**: the Schur complement of the proper square of the
profile `P` (at least two rows) is the quotient of the function by the signed corner coefficient. -/
theorem chi_eq_schur_div_pderiv {m : ℕ} (P : SkewGluing.Profile (m + 1)) (L : ℕ+)
    (hL : (L : ℕ) = SkewGluing.span P.cells) :
    PowerSeries.coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap SkewGluing.Lambda LambdaField P.schur /
        algebraMap SkewGluing.Lambda LambdaField (pderiv L P.schur) := by
  have hD := P.isConnectedSkew_cells
  have h1 := pderiv_corner hD L hL
  rw [SkewGluing.cellSchur_cells] at h1
  have hrows : (P.cells.image Prod.fst).card = m + 1 + 1 := (toCornerProfile P).rowCount_cells
  rw [hrows, ← corner_det_eq_interior P] at h1
  have h2 := Prof.det_full_eq P
  simp only [Nat.add_sub_cancel] at h1
  rw [h1, map_mul]
  have hC : (algebraMap SkewGluing.Lambda LambdaField)
      (SkewGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ≠ 0 := fun h =>
    (Prof.det_properSquare_ne_zero P) (by rw [Prof.det_properSquare]; exact h)
  have hs : ((algebraMap SkewGluing.Lambda LambdaField) ((-1 : SkewGluing.Lambda) ^ (m + 1))) ≠ 0 := by
    simp
  rw [h2]
  simp only [map_pow, map_neg, map_one]
  field_simp

end SkewRestorationClock.Operators
