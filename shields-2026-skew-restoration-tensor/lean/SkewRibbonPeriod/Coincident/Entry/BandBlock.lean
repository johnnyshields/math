-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/BandBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/BandBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/BandBlock.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CellOnlyProfile
import SkewRibbonPeriod.Aligned.CornerBridge
import SkewRibbonPeriod.CellCut.BoardMatrix
import SkewRibbonPeriod.Coincident.Entry.Defs
import CornerGluing.BetaTableau
import CornerGluing.PolynomialSupport
import SkewRibbonPeriod.Coincident.Entry.CornerHat
import SkewRibbonPeriod.Coincident.Chart.BetaWindow

/-!
# A band block is the Jacobi–Trudi matrix of its band components

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "All component slots `B_1, …, B_{L-1}` have the class
`φ`", where the slot `B_i` is the marked block of band `i` of `eq:marked-floor`.

Let `S` be a translate of the cell diagram of a profile `P` with beta lists `ξ` (rows) and `ζ`
(columns), and let `[w, w + u - 1]` be a window of contents, relative to the least content of `S`,
whose two neighboring diagonals `w - 1` and `w + u` are singletons, with `1 ≤ w` and
`w + u < ξ₀`.  The betas of `P` in `[w, w + u]` are consecutive: the rows `ξ_{p+t}` and the
columns `ζ_{p-1+t}`, `t < q + 1 - p` (`xi_window_iff`, `zeta_window_iff`).  The interior cells
of `S` in the window are the rows `[ζ_{p-1+t}, ξ_{p+t})` of the minor shape (`mem_window_iff`),
so the window is a translate of the beta diagram of the two shifted lists (`winSet_eq`), and the
Jacobi–Trudi identity for beta lists with empty rows (`CornerGluing.betaDet_eq_cellSchur`) gives:

* `window_block_schur`: the Jacobi–Trudi determinant of the shifted lists `winXi`, `winZeta` is the
  product of the Schur functions of the components of `S⁻` confined to the window;
* `band_block_schur`: for a source with `𝒫(g, u)` heights, span `L g + u` and `u < g`, the band
  block of an internal band `1 ≤ i < L`, with its labels in `[0, u]`, has as many rows as columns
  and determinant `∏_{C ∈ bandComponents S g u i} s_C`.

The two cap bands `0` and `L` are not covered: their windows meet the extreme diagonals, and their
blocks are the bordered windows of the end column `τ` and the end row `L g + τ`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

namespace BandBlock

variable {n : ℕ}

/-- The row betas, extended by `0` past the last row. -/
def xiN (P : Profile n) (j : ℕ) : ℤ := if h : j < n + 1 then P.xi ⟨j, h⟩ else 0

/-- The column betas, extended by `0` past the last row. -/
def zetaN (P : Profile n) (j : ℕ) : ℤ := if h : j < n + 1 then P.zeta ⟨j, h⟩ else 0

theorem xiN_fin (P : Profile n) (j : Fin (n + 1)) : xiN P j = P.xi j := by
  simp [xiN, j.2]

theorem zetaN_fin (P : Profile n) (j : Fin (n + 1)) : zetaN P j = P.zeta j := by
  simp [zetaN, j.2]

theorem xiN_anti (P : Profile n) {i j : ℕ} (hij : i < j) (hj : j < n + 1) :
    xiN P j < xiN P i := by
  simp only [xiN, hj, show i < n + 1 by omega, ↓reduceDIte]
  exact P.xi_strictAnti (Fin.mk_lt_mk.mpr hij)

theorem zetaN_anti (P : Profile n) {i j : ℕ} (hij : i < j) (hj : j < n + 1) :
    zetaN P j < zetaN P i := by
  simp only [zetaN, hj, show i < n + 1 by omega, ↓reduceDIte]
  exact P.zeta_strictAnti (Fin.mk_lt_mk.mpr hij)

theorem zetaN_le_xiN_succ (P : Profile n) {i : ℕ} (hi : i < n) :
    zetaN P i ≤ xiN P (i + 1) := by
  have := P.zeta_le_xi_succ ⟨i, hi⟩
  simp only [zetaN, xiN, show i < n + 1 by omega, show i + 1 < n + 1 by omega, ↓reduceDIte]
  exact this

theorem zetaN_last (P : Profile n) : zetaN P n = 0 := by
  have := P.zeta_last
  simp only [zetaN, show n < n + 1 by omega, ↓reduceDIte]
  exact this

/-- The interior cells of the profile: row `i < n` over the contents `[ζ_i, ξ_{i+1})`. -/
theorem mem_interior_iff (P : Profile n) (a b : ℤ) :
    (a, b) ∈ interior P.cells ↔ ∃ i : ℕ, i < n ∧ (i : ℤ) = a ∧
      zetaN P i + i ≤ b ∧ b < xiN P (i + 1) + i := by
  unfold interior
  rw [mem_interior_profileCells]
  constructor
  · rintro ⟨i, rfl, h1, h2⟩
    refine ⟨i, i.2, rfl, ?_, ?_⟩
    · rw [show (i : ℕ) = ((Fin.castSucc i : Fin (n + 1)) : ℕ) from rfl, zetaN_fin]; exact h1
    · rw [show (i : ℕ) + 1 = ((Fin.succ i : Fin (n + 1)) : ℕ) from rfl, xiN_fin]
      simpa using h2
  · rintro ⟨i, hi, rfl, h1, h2⟩
    refine ⟨⟨i, hi⟩, rfl, ?_, ?_⟩
    · have := zetaN_fin P (Fin.castSucc ⟨i, hi⟩); simp only [Fin.val_castSucc] at this
      rw [← this]; exact h1
    · have := xiN_fin P (Fin.succ ⟨i, hi⟩); simp only [Fin.val_succ] at this
      rw [← this]; simpa using h2

/-! ### The cut conditions -/

variable (P : Profile n) (w u : ℤ)

/-- No interior cell of the profile on the content `c`. -/
def NoInterior (c : ℤ) : Prop := ∀ x ∈ interior P.cells, content x ≠ c

variable {P w u}

/-- An interior row starting below `w` ends before `w - 1`... i.e. at most at `w - 1`. -/
theorem low_cut (h : NoInterior P (w - 1)) {i : ℕ} (hi : i < n) (hz : zetaN P i < w) :
    xiN P (i + 1) ≤ w - 1 := by
  by_contra hc
  have hm : ((i : ℤ), (i : ℤ) + (w - 1)) ∈ interior P.cells :=
    (mem_interior_iff P _ _).mpr ⟨i, hi, rfl, by omega, by omega⟩
  exact h _ hm (by simp [content])

theorem high_cut (h : NoInterior P (w + u)) {i : ℕ} (hi : i < n) (hx : w + u < xiN P (i + 1)) :
    w + u < zetaN P i := by
  by_contra hc
  have hm : ((i : ℤ), (i : ℤ) + (w + u)) ∈ interior P.cells :=
    (mem_interior_iff P _ _).mpr ⟨i, hi, rfl, by omega, by omega⟩
  exact h _ hm (by simp [content])

/-! ### The window indices -/

section Indices

variable (P w u)

theorem exists_q (hw : 1 ≤ w) : ∃ j : ℕ, j < n + 1 → zetaN P j < w :=
  ⟨n, fun _ => by rw [zetaN_last]; omega⟩

theorem exists_p : ∃ j : ℕ, j < n + 1 → xiN P j ≤ w + u := ⟨n + 1, fun h => by omega⟩

open Classical in
/-- The first row whose column beta is below `w`. -/
noncomputable def qIdx (hw : 1 ≤ w) : ℕ := Nat.find (exists_q P w hw)

open Classical in
/-- The first row whose row beta is at most `w + u`. -/
noncomputable def pIdx : ℕ := Nat.find (exists_p P w u)

variable {P w u}

theorem qIdx_le (hw : 1 ≤ w) : qIdx P w hw ≤ n := by
  classical
  exact Nat.find_min' _ fun _ => by rw [zetaN_last]; omega

theorem zeta_ge_iff (hw : 1 ≤ w) {j : ℕ} (hj : j < n + 1) : w ≤ zetaN P j ↔ j < qIdx P w hw := by
  classical
  have hq := qIdx_le (P := P) hw
  constructor
  · intro h
    by_contra hc
    have hs := Nat.find_spec (exists_q P w hw) (by unfold qIdx at hq; omega)
    rcases Nat.eq_or_lt_of_le (not_lt.mp hc) with he | hlt
    · unfold qIdx at he; rw [he] at hs; omega
    · have := zetaN_anti P (show Nat.find (exists_q P w hw) < j by unfold qIdx at hlt; exact hlt) hj
      omega
  · intro h
    have := Nat.find_min (exists_q P w hw) (show j < Nat.find (exists_q P w hw) from h)
    simp only [not_imp, not_lt] at this
    exact this.2

theorem xi_le_iff {j : ℕ} (hj : j < n + 1) : xiN P j ≤ w + u ↔ pIdx P w u ≤ j := by
  classical
  constructor
  · intro h
    by_contra hc
    have := Nat.find_min (exists_p P w u) (show j < Nat.find (exists_p P w u) by
      unfold pIdx at hc; omega)
    simp only [not_imp, not_le] at this
    obtain ⟨_, h2⟩ := this
    omega
  · intro h
    have hp : Nat.find (exists_p P w u) < n + 1 := by unfold pIdx at h; omega
    have hs := Nat.find_spec (exists_p P w u) hp
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · unfold pIdx at he; rw [← he]; exact hs
    · have := xiN_anti P (show Nat.find (exists_p P w u) < j by unfold pIdx at hlt; exact hlt) hj
      omega

theorem one_le_pIdx (hξ0 : w + u < P.xi 0) : 1 ≤ pIdx P w u := by
  by_contra h
  have h0 : pIdx P w u = 0 := by omega
  have := (xi_le_iff (P := P) (w := w) (u := u) (j := 0) (by omega)).mpr (by omega)
  rw [show xiN P 0 = P.xi 0 from xiN_fin P 0] at this
  omega

/-- The column betas in the window are the rows `p - 1 ≤ j < q`. -/
theorem zeta_window_iff (hw : 1 ≤ w) (hhi : NoInterior P (w + u)) {j : ℕ} (hj : j < n + 1) :
    (w ≤ zetaN P j ∧ zetaN P j ≤ w + u) ↔ (j < qIdx P w hw ∧ pIdx P w u ≤ j + 1) := by
  rw [zeta_ge_iff hw hj]
  refine and_congr_right fun hq => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have hjn : j < n := by have := qIdx_le (P := P) hw; omega
    have hx : w + u < xiN P (j + 1) := by
      by_contra hx
      exact hc ((xi_le_iff (show j + 1 < n + 1 by omega)).mp (by omega))
    have := high_cut hhi hjn hx
    omega
  · by_cases hjn : j < n
    · have := zetaN_le_xiN_succ P hjn
      have := (xi_le_iff (P := P) (w := w) (u := u) (show j + 1 < n + 1 by omega)).mpr h
      omega
    · have : j = n := by omega
      have := qIdx_le (P := P) hw; omega

/-- The row betas in the window are the rows `p ≤ j ≤ q`. -/
theorem xi_window_iff (hw : 1 ≤ w) (hu : 0 ≤ u) (hlo : NoInterior P (w - 1))
    (hξ0 : w + u < P.xi 0) {j : ℕ}
    (hj : j < n + 1) :
    (w ≤ xiN P j ∧ xiN P j ≤ w + u) ↔ (pIdx P w u ≤ j ∧ j ≤ qIdx P w hw) := by
  rw [and_comm, xi_le_iff hj]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have h2 : ¬ w ≤ zetaN P (j - 1) := fun h' =>
      (by have := (zeta_ge_iff (P := P) hw (show j - 1 < n + 1 by omega)).mp h'; omega)
    have := low_cut hlo (show j - 1 < n by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    omega
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [show xiN P 0 = P.xi 0 from xiN_fin P 0]; omega
    · have h1 := (zeta_ge_iff (P := P) hw (show j - 1 < n + 1 by omega)).mpr (by omega)
      have h2 := zetaN_le_xiN_succ P (show j - 1 < n by have := qIdx_le (P := P) hw; omega)
      rw [show j - 1 + 1 = j by omega] at h2
      omega

theorem pIdx_le (hw : 1 ≤ w) (hu : 0 ≤ u) (hlo : NoInterior P (w - 1)) :
    pIdx P w u ≤ qIdx P w hw + 1 := by
  classical
  by_cases hq : qIdx P w hw < n
  · have h : ¬ w ≤ zetaN P (qIdx P w hw) := fun h' =>
      lt_irrefl _ ((zeta_ge_iff (P := P) hw (show qIdx P w hw < n + 1 by omega)).mp h')
    have := low_cut hlo hq (by omega)
    exact (xi_le_iff (show qIdx P w hw + 1 < n + 1 by omega)).mp (by omega)
  · have := qIdx_le (P := P) hw
    exact Nat.find_min' (exists_p P w u) fun h => absurd h (by omega)

/-- **The interior cells in the window** are the rows `p - 1 + t`, `t < q + 1 - p`, over the
contents `[ζ_{p-1+t}, ξ_{p+t})`. -/
theorem mem_window_iff (hw : 1 ≤ w) (hlo : NoInterior P (w - 1)) (hhi : NoInterior P (w + u))
    (hξ0 : w + u < P.xi 0) (a b : ℤ) :
    ((a, b) ∈ interior P.cells ∧ w ≤ b - a ∧ b - a ≤ w + u - 1) ↔
      ∃ t : ℕ, t < qIdx P w hw + 1 - pIdx P w u ∧ a = ((pIdx P w u - 1 + t : ℕ) : ℤ) ∧
        zetaN P (pIdx P w u - 1 + t) + a ≤ b ∧ b < xiN P (pIdx P w u + t) + a := by
  have hp1 := one_le_pIdx (P := P) hξ0
  have hqn := qIdx_le (P := P) hw
  constructor
  · rintro ⟨hm, h1, h2⟩
    obtain ⟨i, hi, rfl, hb1, hb2⟩ := (mem_interior_iff P a b).mp hm
    have hiq : i < qIdx P w hw := by
      by_contra hc
      have h3 : ¬ w ≤ zetaN P i := fun h' =>
        hc ((zeta_ge_iff (P := P) hw (show i < n + 1 by omega)).mp h')
      have := low_cut hlo hi (by omega)
      omega
    have hpi : pIdx P w u ≤ i + 1 := by
      by_contra hc
      have h3 : ¬ xiN P (i + 1) ≤ w + u := fun h' =>
        hc ((xi_le_iff (show i + 1 < n + 1 by omega)).mp h')
      have := high_cut hhi hi (by omega)
      omega
    refine ⟨i + 1 - pIdx P w u, by omega, by rw [show pIdx P w u - 1 + (i + 1 - pIdx P w u) = i by
      omega], ?_, ?_⟩
    · rw [show pIdx P w u - 1 + (i + 1 - pIdx P w u) = i by omega]; exact hb1
    · rw [show pIdx P w u + (i + 1 - pIdx P w u) = i + 1 by omega]; exact hb2
  · rintro ⟨t, ht, rfl, hb1, hb2⟩
    set i := pIdx P w u - 1 + t with hi
    have hiq : i < qIdx P w hw := by omega
    have hin : i < n := by omega
    have hpi : pIdx P w u + t = i + 1 := by omega
    rw [hpi] at hb2
    refine ⟨(mem_interior_iff P _ _).mpr ⟨i, hin, rfl, hb1, hb2⟩, ?_, ?_⟩
    · have := (zeta_ge_iff (P := P) hw (show i < n + 1 by omega)).mpr hiq
      omega
    · have := (xi_le_iff (P := P) (w := w) (u := u) (show i + 1 < n + 1 by omega)).mpr (by omega)
      omega

end Indices

/-! ### The window as a beta diagram -/

/-- The cells of the interior of `D` with contents in `[lo, hi]`. -/
def winSet (D : Diagram) (lo hi : ℤ) : Diagram :=
  (interior D).filter fun x => lo ≤ content x ∧ content x ≤ hi

/-- The shifted row betas `ξ_{p+t} - w` of the window. -/
noncomputable def winXi (P : Profile n) (w u : ℤ) (k : ℕ) (t : Fin k) : ℤ :=
  xiN P (pIdx P w u + t) - w

/-- The shifted column betas `ζ_{p-1+t} - w` of the window. -/
noncomputable def winZeta (P : Profile n) (w u : ℤ) (k : ℕ) (t : Fin k) : ℤ :=
  zetaN P (pIdx P w u - 1 + t) - w

/-- **The window is a translate of the beta diagram of its two shifted lists.** -/
theorem winSet_eq (hw : 1 ≤ w) (hlo : NoInterior P (w - 1))
    (hhi : NoInterior P (w + u)) (hξ0 : w + u < P.xi 0) {m : ℕ}
    (hm : m + 1 = qIdx P w hw + 1 - pIdx P w u) :
    winSet P.cells w (w + u - 1) =
      translate (((pIdx P w u - 1 : ℕ) : ℤ), ((pIdx P w u - 1 : ℕ) : ℤ) + w)
        (CornerGluing.betaCells (winXi P w u (m + 1)) (winZeta P w u (m + 1))) := by
  have hp1 := one_le_pIdx (P := P) hξ0
  ext ⟨a, b⟩
  rw [mem_translate]
  unfold winSet
  rw [Finset.mem_filter]
  have e1 : content (a, b) = b - a := rfl
  rw [e1, mem_window_iff hw hlo hhi hξ0]
  simp only [CornerGluing.betaCells, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Ico, Prod.mk_sub_mk, Prod.mk.injEq, winXi, winZeta]
  constructor
  · rintro ⟨t, ht, rfl, h1, h2⟩
    refine ⟨⟨t, by omega⟩, b - ((pIdx P w u - 1 + t : ℕ) : ℤ) - w + t, ⟨?_, ?_⟩, ?_, ?_⟩
    · push_cast at h1 ⊢; omega
    · have : pIdx P w u - 1 + t + 1 = pIdx P w u + t := by omega
      push_cast at h2 ⊢; omega
    · push_cast; omega
    · push_cast; omega
  · rintro ⟨⟨t, ht⟩, j, ⟨h1, h2⟩, e1, e2⟩
    simp only at e1 e2
    refine ⟨t, by omega, ?_, ?_, ?_⟩
    · push_cast at e1 ⊢; omega
    · have ha : a = ((pIdx P w u - 1 + t : ℕ) : ℤ) := by push_cast at e1 ⊢; omega
      rw [ha]; push_cast at h1 e2 ⊢; omega
    · have ha : a = ((pIdx P w u - 1 + t : ℕ) : ℤ) := by push_cast at e1 ⊢; omega
      rw [ha]; push_cast at h2 e2 ⊢; omega

theorem winXi_anti (hw : 1 ≤ w) {m : ℕ}
    (hm : m + 1 = qIdx P w hw + 1 - pIdx P w u) : StrictAnti (winXi P w u (m + 1)) := by
  intro s t hst
  have hq := qIdx_le (P := P) hw
  unfold winXi
  have := xiN_anti P (show pIdx P w u + s < pIdx P w u + t from by
    have := Fin.lt_def.mp hst; omega) (show pIdx P w u + t < n + 1 by have := t.2; omega)
  omega

theorem winZeta_anti (hξ0 : w + u < P.xi 0) (hw : 1 ≤ w) {m : ℕ}
    (hm : m + 1 = qIdx P w hw + 1 - pIdx P w u) : StrictAnti (winZeta P w u (m + 1)) := by
  have hp1 := one_le_pIdx (P := P) hξ0
  intro s t hst
  have hq := qIdx_le (P := P) hw
  unfold winZeta
  have := zetaN_anti P (show pIdx P w u - 1 + s < pIdx P w u - 1 + t from by
    have := Fin.lt_def.mp hst; omega) (show pIdx P w u - 1 + t < n + 1 by have := t.2; omega)
  omega

theorem winZeta_nonneg (hξ0 : w + u < P.xi 0) (hw : 1 ≤ w) {m : ℕ}
    (hm : m + 1 = qIdx P w hw + 1 - pIdx P w u) (t : Fin (m + 1)) :
    0 ≤ winZeta P w u (m + 1) t := by
  have hp1 := one_le_pIdx (P := P) hξ0
  have hq := qIdx_le (P := P) hw
  have := (zeta_ge_iff (P := P) hw (show pIdx P w u - 1 + t < n + 1 by have := t.2; omega)).mpr
    (by have := t.2; omega)
  unfold winZeta; omega

theorem winZeta_le (hξ0 : w + u < P.xi 0) (hw : 1 ≤ w) {m : ℕ}
    (hm : m + 1 = qIdx P w hw + 1 - pIdx P w u) (t : Fin (m + 1)) :
    winZeta P w u (m + 1) t ≤ winXi P w u (m + 1) t := by
  have hp1 := one_le_pIdx (P := P) hξ0
  have hq := qIdx_le (P := P) hw
  have := zetaN_le_xiN_succ P (show pIdx P w u - 1 + t < n by have := t.2; omega)
  rw [show pIdx P w u - 1 + t + 1 = pIdx P w u + t by omega] at this
  unfold winZeta winXi; omega

end BandBlock

/-! ### Nonvanishing of an admissible beta determinant -/

/-- **An admissible beta determinant is nonzero**: for strictly decreasing lists `ξ`, `ζ` with
`0 ≤ ζ_i ≤ ξ_i`, the Jacobi–Trudi determinant `det (h_{ξ_i - ζ_j})` is a nonzero polynomial.  This
is the form in which the cap minors `det (X ∖ {u}, Y ∖ {τ})` and `det (X ∖ {τ}, Y ∖ {0})` of
`lem:coincident-reader` are nonzero once their sorted lists interlace. -/
theorem betaDet_ne_zero {m : ℕ} {ξ ζ : Fin (m + 1) → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hz : ∀ i, 0 ≤ ζ i) (hle : ∀ i, ζ i ≤ ξ i) : CornerGluing.betaDet ξ ζ ≠ 0 := by
  rw [CornerGluing.betaDet_eq_cellSchur hξ hζ hz hle]
  exact CornerGluing.cellSchur_ne_zero _ _

/-! ### The window determinant -/

namespace BandBlock

variable {n : ℕ} {P : Profile n} {w u : ℤ}

/-- **The window determinant on the profile.**  The Jacobi–Trudi determinant of the window lists
is the Schur function of the window of the interior. -/
theorem window_det (hw : 1 ≤ w) (hlo : NoInterior P (w - 1))
    (hhi : NoInterior P (w + u)) (hξ0 : w + u < P.xi 0) {m : ℕ}
    (hm : m + 1 = qIdx P w hw + 1 - pIdx P w u) :
    (Matrix.of fun i j : Fin (m + 1) =>
        SkewGluing.hh (winXi P w u (m + 1) i - winZeta P w u (m + 1) j)).det =
      cellSchur (winSet P.cells w (w + u - 1)) := by
  have hξ := winXi_anti (P := P) (u := u) hw hm
  have hζ := winZeta_anti (P := P) hξ0 hw hm
  have hz := winZeta_nonneg (P := P) hξ0 hw hm
  have hle := winZeta_le (P := P) hξ0 hw hm
  have hs : IsSkew (CornerGluing.betaCells (winXi P w u (m + 1)) (winZeta P w u (m + 1))) := by
    rw [CornerGluing.betaCells_eq_skewDiagram hξ hζ hz]
    exact CornerGluing.isSkew_skewDiagram _ _
  rw [winSet_eq hw hlo hhi hξ0 hm, cellSchur_translate, cellSchur_eq_corner_skew hs]
  have e2 : CornerGluing.cellSchur _ hs =
      CornerGluing.betaDet (winXi P w u (m + 1)) (winZeta P w u (m + 1)) :=
    (CornerGluing.betaDet_eq_cellSchur hξ hζ hz hle).symm
  rw [e2]
  rfl

/-- An empty window. -/
theorem winSet_empty (hw : 1 ≤ w) (hlo : NoInterior P (w - 1))
    (hhi : NoInterior P (w + u)) (hξ0 : w + u < P.xi 0)
    (h0 : qIdx P w hw + 1 - pIdx P w u = 0) : winSet P.cells w (w + u - 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hz
  have hz' := Finset.mem_filter.mp hz
  have hc : content (a, b) = b - a := rfl
  rw [hc] at hz'
  obtain ⟨t, ht, -⟩ := (mem_window_iff hw hlo hhi hξ0 a b).mp ⟨hz'.1, hz'.2.1, hz'.2.2⟩
  omega

/-- No interior cell on a singleton diagonal. -/
theorem noInterior_of_singleton {S : Diagram} {k : ℤ} (h : IsSingletonAt S k) :
    ∀ x ∈ interior S, content x ≠ minContent S + k := by
  intro x hx hc
  have hx1 := (Finset.mem_filter.mp hx).1
  have hx2 := (Finset.mem_filter.mp hx).2
  have h1 := diagLo_le (k := minContent S + k) (i := x.1) (j := x.2) hx1 (by
    unfold content at hc; omega)
  have h2 := le_diagHi (k := minContent S + k) (i := x.1 + 1) (j := x.2 + 1)
    (by
      have e : x + eCell = (x.1 + 1, x.2 + 1) := by ext <;> simp [eCell]
      rw [← e]; exact hx2) (by unfold content at hc; omega)
  unfold IsSingletonAt at h
  omega

theorem winSet_translate (D : Diagram) (v : ℤ × ℤ) (lo hi : ℤ) :
    winSet (translate v D) (lo + content v) (hi + content v) = translate v (winSet D lo hi) := by
  unfold winSet interior
  rw [filter_interior_translate]
  ext x
  simp only [Finset.mem_filter, mem_translate]
  have : content x = content (x - v) + content v := by
    unfold content; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  rw [this]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, by omega, by omega⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, by omega, by omega⟩

/-- The components of the interior in a window cut by two empty diagonals are the components of
the window. -/
theorem window_components {S : Diagram} {lo hi : ℤ}
    (hlo : ∀ x ∈ interior S, content x ≠ lo - 1) (hhi : ∀ x ∈ interior S, content x ≠ hi + 1) :
    (edgeComponents (interior S)).filter
        (fun C => C.Nonempty ∧ ∀ x ∈ C, lo ≤ content x ∧ content x ≤ hi) =
      edgeComponents (winSet S lo hi) := by
  classical
  set W := winSet S lo hi
  set R := (interior S).filter fun x => ¬ (lo ≤ content x ∧ content x ≤ hi)
  have hWR : interior S = W ∪ R := by
    ext x; simp only [W, R, winSet, Finset.mem_union, Finset.mem_filter]; tauto
  have hadj : ∀ a ∈ W, ∀ b ∈ R, ¬ CellAdj a b := by
    intro a ha b hb hab
    simp only [W, R, winSet, Finset.mem_filter] at ha hb
    have hc : content b = content a + 1 ∨ content b = content a - 1 := by
      unfold CellAdj at hab; simp only [content]
      rcases abs_cases (a.1 - b.1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (a.2 - b.2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
    rcases hc with hc | hc
    · exact hhi b hb.1 (by omega)
    · exact hlo b hb.1 (by omega)
  rw [hWR, edgeComponents_union hadj, Finset.filter_union]
  have h1 : (edgeComponents W).filter
      (fun C => C.Nonempty ∧ ∀ x ∈ C, lo ≤ content x ∧ content x ≤ hi) = edgeComponents W := by
    refine Finset.filter_true_of_mem fun C hC => ⟨component_nonempty hC, fun x hx => ?_⟩
    have := component_subset hC hx
    simp only [W, winSet, Finset.mem_filter] at this
    exact this.2
  have h2 : (edgeComponents R).filter
      (fun C => C.Nonempty ∧ ∀ x ∈ C, lo ≤ content x ∧ content x ≤ hi) = ∅ := by
    refine Finset.filter_false_of_mem fun C hC h => ?_
    obtain ⟨x, hx⟩ := component_nonempty hC
    have := component_subset hC hx
    simp only [R, Finset.mem_filter] at this
    exact this.2 (h.2 x hx)
  rw [h1, h2, Finset.union_empty]

/-- On a skew diagram the Schur function of a window is the product over its components. -/
theorem cellSchur_eq_prod_components (D : Diagram) (hD : IsSkew D) :
    cellSchur D = ∏ C ∈ edgeComponents D, cellSchur C := by
  unfold cellSchur
  refine Finset.prod_congr rfl fun C hC => ?_
  rw [edgeComponents_eq_singleton (isConnectedSkew_component hD hC).2, Finset.prod_singleton]

end BandBlock

open BandBlock in
/-- **A window block is the Jacobi–Trudi matrix of the interior components it carries.**  For
`S` a translate of the cell diagram of `P`, a window `[w, w + u - 1]` of relative contents whose two
neighboring diagonals are singletons, `1 ≤ w`, `w + u < ξ₀`, the Jacobi–Trudi determinant of the
row betas `ξ_{p+t}` and the column betas `ζ_{p-1+t}` of `P` in `[w, w + u]` is the product of
the Schur functions of the components of `S⁻` confined to the window. -/
theorem window_block_schur {n : ℕ} (P : Profile n) (v : ℤ × ℤ) {S : Diagram}
    (hS : S = translate v P.cells) {w u : ℤ} (hw : 1 ≤ w)
    (h1 : IsSingletonAt S (w - 1)) (h2 : IsSingletonAt S (w + u)) (hξ0 : w + u < P.xi 0) {m : ℕ}
    (hm : m + 1 = qIdx P w hw + 1 - pIdx P w u) :
    (Matrix.of fun i j : Fin (m + 1) =>
        SkewGluing.hh (winXi P w u (m + 1) i - winZeta P w u (m + 1) j)).det =
      ∏ C ∈ (edgeComponents (interior S)).filter (fun C => C.Nonempty ∧
          ∀ x ∈ C, minContent S + w ≤ content x ∧ content x ≤ minContent S + w + u - 1),
        cellSchur C := by
  subst hS
  have hmin : minContent (translate v P.cells) = content v := by
    rw [minContent_translate P.cells_nonempty, minContent_profile_cells]; ring
  have hcut : ∀ {k : ℤ}, IsSingletonAt (translate v P.cells) k → NoInterior P k := by
    intro k hk x hx hc
    have hx' : x + v ∈ interior (translate v P.cells) := by
      unfold interior; rw [filter_interior_translate]
      exact mem_translate.mpr (by rw [add_sub_cancel_right]; exact hx)
    refine noInterior_of_singleton hk _ hx' ?_
    rw [content_add, hc, hmin]; ring
  rw [window_components (fun x hx => by
      have := noInterior_of_singleton h1 x hx; rw [hmin] at this ⊢; intro e; apply this; omega)
    (fun x hx => by
      have := noInterior_of_singleton h2 x hx; rw [hmin] at this ⊢; intro e; apply this; omega)]
  rw [← cellSchur_eq_prod_components]
  · rw [window_det hw (hcut h1) (hcut h2) hξ0 hm, hmin,
      show content v + w + u - 1 = (w + u - 1) + content v by ring, add_comm (content v) w,
      winSet_translate, cellSchur_translate]
  · rw [hmin, show content v + w + u - 1 = (w + u - 1) + content v by ring,
      add_comm (content v) w, winSet_translate]
    refine isSkew_translate _ ?_
    rw [winSet_eq hw (hcut h1) (hcut h2) hξ0 hm]
    refine isSkew_translate _ ?_
    rw [CornerGluing.betaCells_eq_skewDiagram (winXi_anti hw hm) (winZeta_anti hξ0 hw hm)
      (winZeta_nonneg hξ0 hw hm)]
    exact CornerGluing.isSkew_skewDiagram _ _

/-! ### The internal bands of a source with `𝒫(g, u)` heights -/

open BandBlock in
/-- **Each internal band block is the Jacobi–Trudi matrix of its band components.**  For a source
`S = v + cells(P)` with `𝒫(g, u)` heights, span `L g + u`, `0 < u < g`, and an internal band
`1 ≤ i < L`, the marked rows `ξ_{p+t} - i g` and columns `ζ_{p-1+t} - i g` of band `i` (labels in
`[0, u]`) are equinumerous, and the Jacobi–Trudi determinant of the two label lists is the
product of the Schur functions of the band components of `S`. -/
theorem band_block_schur {n : ℕ} (P : Profile n) (v : ℤ × ℤ) {S : Diagram}
    (hS : S = translate v P.cells) {g u L : ℕ} (hH : HasPHeights S g u) (hL : span S / g = L)
    (hug : u < g) {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < L) :
    ∃ (hw : 1 ≤ ((i * g : ℕ) : ℤ)) (k : ℕ), k = qIdx P ((i * g : ℕ) : ℤ) hw + 1 -
        pIdx P ((i * g : ℕ) : ℤ) u ∧
      (Matrix.of fun s t : Fin k =>
          SkewGluing.hh (winXi P ((i * g : ℕ) : ℤ) u k s -
            winZeta P ((i * g : ℕ) : ℤ) u k t)).det =
        ∏ C ∈ bandComponents S g u i, cellSchur C := by
  obtain ⟨-, -, hN, -, hsing⟩ := hH
  rw [hL] at hN hsing
  have hg : 0 < g := by omega
  have hw : 1 ≤ ((i * g : ℕ) : ℤ) := by
    have : 1 ≤ i * g := Nat.mul_pos (by omega) hg; exact_mod_cast this
  have hsp : P.xi 0 = span S := by
    rw [hS, span_translate, Profile.span_cells]
  have hξ0 : ((i * g : ℕ) : ℤ) + u < P.xi 0 := by
    rw [hsp, hN]
    have : i * g < L * g := Nat.mul_lt_mul_of_pos_right hiL hg
    push_cast at this ⊢; omega
  have hs1 : IsSingletonAt S (((i * g : ℕ) : ℤ) - 1) := by
    have h := (hsing (i - 1) (by omega)).2
    have e1 : (((((i - 1) + 1) * g - 1 : ℕ)) : ℤ) = ((i * g : ℕ) : ℤ) - 1 := by
      have : 1 ≤ i * g := Nat.mul_pos (by omega) hg
      rw [show i - 1 + 1 = i by omega]; push_cast [Nat.cast_sub this]; ring
    rwa [e1] at h
  have hs2 : IsSingletonAt S (((i * g : ℕ) : ℤ) + u) := by
    have h := (hsing i hiL).1
    rwa [show (((u + i * g : ℕ)) : ℤ) = ((i * g : ℕ) : ℤ) + u by push_cast; ring] at h
  have hmin : minContent S = content v := by
    rw [hS, minContent_translate P.cells_nonempty, minContent_profile_cells]; ring
  have hcut : ∀ {c : ℤ}, IsSingletonAt S c → NoInterior P c := by
    intro c hc x hx e
    have hx' : x + v ∈ interior S := by
      rw [hS]; unfold interior; rw [filter_interior_translate]
      exact mem_translate.mpr (by rw [add_sub_cancel_right]; exact hx)
    exact noInterior_of_singleton hc _ hx' (by rw [content_add, e, hmin]; ring)
  have hband : bandComponents S g u i = (edgeComponents (interior S)).filter (fun C => C.Nonempty ∧
      ∀ x ∈ C, minContent S + ((i * g : ℕ) : ℤ) ≤ content x ∧
        content x ≤ minContent S + ((i * g : ℕ) : ℤ) + u - 1) := by
    unfold bandComponents; exact Finset.filter_congr fun C _ => Iff.rfl
  rcases Nat.eq_zero_or_pos (qIdx P ((i * g : ℕ) : ℤ) hw + 1 - pIdx P ((i * g : ℕ) : ℤ) u)
    with h0 | hpos
  · refine ⟨hw, 0, h0.symm, ?_⟩
    rw [Matrix.det_isEmpty, hband, window_components (lo := minContent S + ((i * g : ℕ) : ℤ))
      (hi := minContent S + ((i * g : ℕ) : ℤ) + u - 1)
      (fun x hx => by have := noInterior_of_singleton hs1 x hx; intro e; apply this; omega)
      (fun x hx => by have := noInterior_of_singleton hs2 x hx; intro e; apply this; omega)]
    have he : winSet S (minContent S + ((i * g : ℕ) : ℤ))
        (minContent S + ((i * g : ℕ) : ℤ) + u - 1) = ∅ := by
      rw [hmin, show content v + ((i * g : ℕ) : ℤ) + u - 1 =
          (((i * g : ℕ) : ℤ) + u - 1) + content v by ring,
        add_comm (content v) ((i * g : ℕ) : ℤ), hS, winSet_translate]
      rw [winSet_empty hw (hcut hs1) (hcut hs2) hξ0 h0]; rfl
    rw [he]
    rfl
  · obtain ⟨m, hm⟩ : ∃ m, m + 1 = qIdx P ((i * g : ℕ) : ℤ) hw + 1 - pIdx P ((i * g : ℕ) : ℤ) u :=
      ⟨_, Nat.succ_pred_eq_of_pos hpos⟩
    refine ⟨hw, m + 1, hm, ?_⟩
    rw [window_block_schur P v hS hw hs1 hs2 hξ0 hm, hband]

end SkewRibbonPeriod
