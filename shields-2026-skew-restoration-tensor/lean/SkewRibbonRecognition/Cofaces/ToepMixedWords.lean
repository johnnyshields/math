-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedWords.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedChildren
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewRibbonRecognition.Cofaces.ToepHeadBound
import SkewRibbonRecognition.Cofaces.ToepZHeight

/-!
# The children of a coface equation as closed-word cuts, on a general connected diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` ("For head `h < r`,
`L = N_J - h`, the full flags are `X_S = X_Z ∩ (0, r+h]`, `Y_S = (Y_Z ∩ [0, r+h]) \ {r+k}`,
`X_T = (X_Z ∩ [L, S_2]) - L`, `Y_T = ((Y_Z ∩ [L, S_2)) ∪ {j-δ}) - L`"): the argument of
`mixed_children` for a general connected diagram `D` with a profile `P`, from the cleared equation
of `cleared_children`.

* `children_words`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {n : ℕ}

theorem children_words {D : Diagram} (hD : IsConnectedSkew D) {P : Profile n}
    (hP : cellProfile D = ⟨n, P⟩) (jk : Fin n) (a : ℤ) {NW DW : Diagram} (hNW : IsSkew NW)
    (hDW : IsSkew DW) {v : ℤ} (hv0 : 0 ≤ v) (hNWs : ∀ C ∈ edgeComponents NW, (span C : ℤ) < v)
    (hDWs : ∀ C ∈ edgeComponents DW, (span C : ℤ) < v) (hk : v < properCols P jk)
    (ha : v < a) (haN : a < P.xi 0) (hb : ∀ j, P.zeta j ≠ P.xi 0 - a) {ξ c : ℚ} (hξ : ξ ≠ 0)
    (h : cofaceP P.rotate a * ((ξ : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur DW)) =
      (c : FractionRing Lambda) * cofaceG P jk) {j0 : ℤ} (hcj : properCols P jk ≤ j0)
    (hhj : SkewRibbonPeriod.height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) j0 = 1) :
    ∃ (S T : Diagram) (H L bN kN : ℕ), (bN : ℤ) = P.xi 0 - a ∧ (kN : ℤ) = properCols P jk ∧
      (L : ℤ) + H = P.xi 0 ∧ v < H ∧ (H : ℤ) < P.xi 0 ∧ L ≤ bN ∧ kN ≤ H ∧
      IsConnectedSkew S ∧ IsConnectedSkew T ∧ span S = H ∧ span T = H ∧
      (∀ x ≤ H, closedX S x = closedX D x) ∧
      (∀ x ≤ H, closedY S x = closedY D x - if x = kN then 1 else 0) ∧
      (∀ x ≤ H, closedX T x = closedX D (x + L)) ∧
      (∀ x ≤ H, closedY T x = closedY D (x + L) + if x + L = bN then 1 else 0) ∧
      cellSchur S = cellSchur T ∧ S.card < D.card ∧ T.card < D.card ∧ (H : ℤ) ≤ j0 := by
  classical
  have hsp : (span D : ℤ) = P.xi 0 := by
    have key : ∀ Q : AnyProfile, Q = ⟨n, P⟩ → (span D : ℤ) = Q.2.xi 0 → (span D : ℤ) = P.xi 0 := by
      rintro Q rfl h; exact h
    exact key _ hP (span_eq_xi_zero hD)
  have hcardD : D.card = P.cells.card := by
    obtain ⟨u, hu⟩ := hD.exists_translate_cells
    have key : ∀ Q : AnyProfile, Q = ⟨n, P⟩ → D = Q.2.cells.image (· + u) → D.card = P.cells.card := by
      rintro Q rfl h
      conv_lhs => rw [h]
      exact Finset.card_image_of_injective _ (add_left_injective u)
    exact key _ hP hu
  have hXJ : ∀ x : ℕ, x ≤ span D →
      closedX D x = if ∃ i, P.xi i = x then 1 else 0 := fun x hx => by
    rw [closedX_of_betaX hD hx]; simp only [mem_betaX_profile hP]
  have hYJ : ∀ x : ℕ, x ≤ span D →
      closedY D x = if ∃ j, P.zeta j = x then 1 else 0 := fun x hx => by
    rw [closedY_of_betaY hD hx]; simp only [mem_betaY_profile hP]
  obtain ⟨mS, mT, cG, cQ, S, T, hHST, hHN, hkH, haH, hSx, hSz, hTx, hTz, hS, hT, hST, hScard,
    hTcard, hPiG, hPiQ, hprod, hsign⟩ := cleared_children P jk a (by omega) haN hb hNW hDW hNWs
    hDWs hk ha hξ h
  set N := P.xi 0 with hNdef
  set H := S.xi 0 with hHdef
  have hH0 : 0 < H := S.xi_pos 0
  have hspS := Profile.span_cells S
  have hspT := Profile.span_cells T
  have hTH : T.xi 0 = H := hHST.symm
  have hxP : ∀ i, 0 < P.xi i := P.xi_pos
  have hzN : ∀ j, P.zeta j < N := zeta_lt_head P
  set kk := properCols P jk with hkk
  have hjk0 : 0 < kk := properCols_pos P jk
  refine ⟨S.cells, T.cells, H.toNat, (N - H).toNat, (N - a).toNat, kk.toNat, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, hS, hT, by omega, by omega,
    ?_, ?_, ?_, ?_, hST, ?_, ?_, ?_⟩
  · intro x hx
    rw [closedX_cells S (by omega), hXJ x (by omega)]
    have e : (∃ i, S.xi i = (x : ℤ)) ↔ ∃ i, P.xi i = x := by
      rw [hSx]
      constructor
      · exact fun h => h.2.2
      · rintro ⟨i, hi⟩
        exact ⟨by rw [← hi]; exact hxP i, by omega, i, hi⟩
    simp only [e]
  · intro x hx
    rw [closedY_cells S (by omega), hYJ x (by omega)]
    have e : (∃ j, S.zeta j = (x : ℤ)) ↔ (x : ℤ) ≠ kk ∧ ∃ j, P.zeta j = x := by
      rw [hSz]
      constructor
      · exact fun h => ⟨h.2.2.1, h.2.2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by positivity, by omega, h1, h2⟩
    simp only [e]
    by_cases hxk : x = kk.toNat
    · have hxe : (x : ℤ) = kk := by omega
      have hex' : ∃ j, P.zeta j = (x : ℤ) := ⟨jk.castSucc, by rw [hxe]; rfl⟩
      have hnot : ¬ ((x : ℤ) ≠ kk ∧ ∃ j, P.zeta j = (x : ℤ)) := fun h => h.1 hxe
      rw [ite_eq_right hnot, ite_eq_left hex', ite_eq_left hxk]
      ring
    · have : (x : ℤ) ≠ kk := by omega
      simp [this, hxk]
  · intro x hx
    rw [closedX_cells T (by omega), hXJ (x + (N - H).toNat) (by omega)]
    have e : (∃ i, T.xi i = (x : ℤ)) ↔ ∃ i, P.xi i = ((x + (N - H).toNat : ℕ) : ℤ) := by
      rw [hTx, hTH]
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      constructor
      · exact fun h => h.2.2
      · exact fun h => ⟨by positivity, by omega, h⟩
    simp only [e]
  · intro x hx
    rw [closedY_cells T (by omega), hYJ (x + (N - H).toNat) (by omega)]
    have e : (∃ j, T.zeta j = (x : ℤ)) ↔ (x : ℤ) < H ∧ ((x : ℤ) + (N - H) = N - a ∨
        ∃ j, P.zeta j = (x : ℤ) + (N - H)) := by
      rw [hTz, hTH]
      constructor
      · exact fun h => ⟨h.2.1, h.2.2⟩
      · exact fun h => ⟨by positivity, h⟩
    simp only [e]
    have cast1 : ((x + (N - H).toNat : ℕ) : ℤ) = (x : ℤ) + (N - H) := by
      push_cast; rw [Int.toNat_of_nonneg (by omega)]
    have cast2 : (x + (N - H).toNat = (N - a).toNat) ↔ (x : ℤ) + (N - H) = N - a := by omega
    rw [cast1]
    by_cases hxH : (x : ℤ) < H
    · by_cases hA : (x : ℤ) + (N - H) = N - a
      · have hB' : ∀ j, ¬ P.zeta j = N - a := fun j hj => hb j (by omega)
        simp [hxH, hA, hB', cast2.mpr hA]
      · have : ¬ (x + (N - H).toNat = (N - a).toNat) := fun h => hA (cast2.mp h)
        simp [hxH, hA, this]
    · have hA : ¬ (x : ℤ) + (N - H) = N - a := by omega
      have : ¬ (x + (N - H).toNat = (N - a).toNat) := fun h => hA (cast2.mp h)
      have hB : ¬ ∃ j, P.zeta j = (x : ℤ) + (N - H) := fun ⟨j, hj⟩ => by
        have := hzN j; omega
      simp [hxH, this, hB]
  · rw [hcardD]; exact hScard
  · rw [hcardD]; exact hTcard
  · have := head_le_of_height_one (c := kk) hSx hSz ⟨jk.castSucc, rfl⟩ hcj hhj
    rwa [Int.toNat_of_nonneg hH0.le]

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- **The children of the active equation on `Z`, in the shape of `MixedPrivateChildrenA`**, except
for the head bound `h < r` and the area bound `S.card < n`, which the cleared equation does not
give: the head `h = S.xi 0 - r` only satisfies `h < r + v`, and `S.card < |Z|`. -/
theorem children_Z_target {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
    (hph : μ.HasPhases s t) (hZ : IsConnectedSkew (μ.compose row2))
    (r : ℕ) {n : ℕ} {P : Profile n} (hP : cellProfile (μ.compose row2) = ⟨n, P⟩)
    (hN0 : P.xi 0 = 2 * r + μ.width) (hr : 1 ≤ r)
    (hrp : (r : ℤ) = μ.period) (jk : Fin n) (gk dd : ℤ)
    (hgv : (μ.width : ℤ) < gk) (hgr : gk < r)
    (hdv : (μ.width : ℤ) < dd) (hdr : dd < r)
    (hjk : properCols P jk = (r : ℤ) + gk)
    {NW DW : Diagram} (hNW : IsSkew NW) (hDW : IsSkew DW)
    (hNWs : ∀ C ∈ edgeComponents NW, (span C : ℤ) < μ.width)
    (hDWs : ∀ C ∈ edgeComponents DW, (span C : ℤ) < μ.width)
    (hb : ∀ j, P.zeta j ≠ P.xi 0 - (2 * r + μ.width - dd)) {ξ c : ℚ} (hξ : ξ ≠ 0)
    (h : cofaceP P.rotate (2 * r + μ.width - dd) *
        ((ξ : FractionRing Lambda) * algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur DW)) =
      (c : FractionRing Lambda) * cofaceG P jk) :
    ∃ (h' k' b : ℕ) (S T : Diagram), μ.width < h' ∧ h' < r ∧
      r + μ.width - h' ≤ b ∧ (b : ℤ) = dd ∧ μ.width < k' ∧ (k' : ℤ) = gk ∧ k' ≤ h' ∧
      IsConnectedSkew S ∧ IsConnectedSkew T ∧ span S = r + h' ∧
      span T = r + h' ∧
      (∀ x ≤ r + h', closedX S x = closedX (μ.compose row2) x) ∧
      (∀ x ≤ r + h', closedY S x =
        closedY (μ.compose row2) x - if x = r + k' then 1 else 0) ∧
      (∀ x ≤ r + h', closedX T x =
        closedX (μ.compose row2) (x + (r + μ.width - h'))) ∧
      (∀ x ≤ r + h', closedY T x =
        closedY (μ.compose row2) (x + (r + μ.width - h')) +
          if x + (r + μ.width - h') = b then 1 else 0) ∧
      cellSchur S = cellSchur T ∧ S.card < (μ.compose row2).card := by
  have hXi : Finset.univ.image P.xi = betaX (μ.compose row2) := by
    ext k; rw [mem_betaX_profile hP]; simp
  have hZi : Finset.univ.image P.zeta = betaY (μ.compose row2) := by
    ext k; rw [mem_betaY_profile hP]; simp
  have hh1 : SkewRibbonPeriod.height (Finset.univ.image P.xi) (Finset.univ.image P.zeta)
      (2 * (r : ℤ) - 1) = 1 := by
    rw [hXi, hZi, hrp]
    exact height_twoCopy_d_pred hl hc hph
  obtain ⟨S, T, H, L, bN, kN, hbN, hkN, hLH, hvH, hHN, hLb, hkH, hS, hT, hsS, hsT, hXS, hYS, hXT,
    hYT, hST, hScard, hTcard, hHle⟩ := children_words hZ hP jk (2 * r + μ.width - dd) hNW hDW
    (v := μ.width) (by omega) hNWs hDWs (by omega) (by omega) (by omega) hb hξ h
    (j0 := 2 * (r : ℤ) - 1) (by omega) hh1
  rw [hN0] at hbN hLH hHN
  refine ⟨H - r, gk.toNat, bN, S, T, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, hS, hT, by omega, by omega, ?_, ?_, ?_, ?_, hST, hScard⟩
  · intro x hx
    exact hXS x (by omega)
  · intro x hx
    have : kN = r + gk.toNat := by omega
    have := hYS x (by omega)
    rwa [‹kN = r + gk.toNat›] at this
  · intro x hx
    have e : L = r + μ.width - (H - r) := by omega
    have := hXT x (by omega)
    rwa [e] at this
  · intro x hx
    have e : L = r + μ.width - (H - r) := by omega
    have := hYT x (by omega)
    rwa [e] at this

end SkewRibbonRecognition
