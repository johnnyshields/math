-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/BandPorts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/BandPorts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/BandPorts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.BandBlock
import SkewRibbonPeriod.BetaHeights

/-!
# The port labels of an internal band

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `eq:marked-floor`): "Across different bands the only remaining port has row
residue `u` and column residue `0`", for the band blocks `B_i` of `lem:coincident-reader`.

Let `P` be a profile and `[w, w + u]` a window, `1 ≤ w`, `1 ≤ u`, whose two neighboring
diagonals `w - 1` and `w + u` have height one, and on which the beta height
`#{y ≤ c} - #{x ≤ c}` is at least two at every `w ≤ c ≤ w + u - 1` (the band height of
`band_height_two`).  Then, with `p`, `q` the window indices of `BandBlock`:

* `window_rows_pos`: no interior row of the window is empty, `ζ_i < ξ_{i+1}` for
  `p ≤ i + 1`, `i < q`.  An empty interior row `ζ_i = ξ_{i+1} = c` makes the height one at `c`
  and at `c - 1` (`height_empty_row`), and one of the two lies in the band.
* `window_top`: `ξ_p = w + u`, so the shifted row list starts at the port label `u`; the height
  drops from at least two to one at `w + u`, which is a row beta and not a column beta.
* `window_bottom`: `ζ_{q-1} = w`, so the shifted column list ends at the port label `0`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

namespace BandPorts

open BandBlock Finset

variable {n : ℕ}

/-- The values of a strictly decreasing list at most a given entry are the later entries. -/
theorem card_le_entry {f : Fin (n + 1) → ℤ} (hf : StrictAnti f) (i : Fin (n + 1)) :
    ((univ.image f).filter (· ≤ f i)).card = n + 1 - i := by
  rw [filter_image, card_image_of_injective _ hf.injective]
  have : (univ.filter fun j => f j ≤ f i) = Ici i := by
    ext j; simp [hf.le_iff_ge]
  rw [this, Fin.card_Ici]

/-- The values of a strictly decreasing list below a given entry are the strictly later
entries. -/
theorem card_lt_entry {f : Fin (n + 1) → ℤ} (hf : StrictAnti f) (i : Fin (n + 1)) :
    ((univ.image f).filter (· ≤ f i - 1)).card = n - i := by
  rw [filter_image, card_image_of_injective _ hf.injective]
  have : (univ.filter fun j => f j ≤ f i - 1) = Ioi i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Ioi]
    rw [← hf.lt_iff_gt]; omega
  rw [this, Fin.card_Ioi]; omega

/-- **An empty interior row has height one on both sides.**  If `ζ_i = ξ_{i+1} = c`, the beta
height is one at `c` and at `c - 1`. -/
theorem height_empty_row (P : Profile n) {i : ℕ} (hi : i < n)
    (he : P.zeta ⟨i, by omega⟩ = P.xi ⟨i + 1, by omega⟩) :
    height (univ.image P.xi) (univ.image P.zeta) (P.zeta ⟨i, by omega⟩) = 1 ∧
      height (univ.image P.xi) (univ.image P.zeta) (P.zeta ⟨i, by omega⟩ - 1) = 1 := by
  unfold height
  have z1 := card_le_entry P.zeta_strictAnti ⟨i, by omega⟩
  have z2 := card_lt_entry P.zeta_strictAnti ⟨i, by omega⟩
  have x1 := card_le_entry P.xi_strictAnti ⟨i + 1, by omega⟩
  have x2 := card_lt_entry P.xi_strictAnti ⟨i + 1, by omega⟩
  rw [he] at z1 z2 ⊢
  simp only at z1 z2 x1 x2
  rw [z1, x1, z2, x2]
  constructor <;> push_cast [show i ≤ n + 1 by omega, show i + 1 ≤ n + 1 by omega,
    show i ≤ n by omega, show i + 1 ≤ n by omega] <;> omega

section Window

variable {P : Profile n} {w u : ℤ} (hw : 1 ≤ w) (hu : 1 ≤ u) (hlo : NoInterior P (w - 1))
  (hhi : NoInterior P (w + u)) (hξ0 : w + u < P.xi 0)
  (hH : ∀ c, w ≤ c → c ≤ w + u - 1 → 2 ≤ height (univ.image P.xi) (univ.image P.zeta) c)
  (h1lo : height (univ.image P.xi) (univ.image P.zeta) (w - 1) = 1)
  (h1hi : height (univ.image P.xi) (univ.image P.zeta) (w + u) = 1)

include hw hu hhi hH in
/-- **No interior row of the band is empty.** -/
theorem window_rows_pos {i : ℕ} (hp : pIdx P w u ≤ i + 1) (hq : i < qIdx P w hw) :
    zetaN P i < xiN P (i + 1) := by
  have hin : i < n := by have := qIdx_le (P := P) hw; omega
  have hle := zetaN_le_xiN_succ P hin
  rcases lt_or_eq_of_le hle with h | he
  · exact h
  exfalso
  have hz := (zeta_window_iff hw hhi (show i < n + 1 by omega)).mpr ⟨hq, hp⟩
  have he' : P.zeta ⟨i, by omega⟩ = P.xi ⟨i + 1, by omega⟩ := by
    have a := zetaN_fin P ⟨i, by omega⟩
    have b := xiN_fin P ⟨i + 1, by omega⟩
    simp only at a b
    rw [← a, ← b]; exact he
  obtain ⟨e1, e2⟩ := height_empty_row P hin he'
  have hzi : zetaN P i = P.zeta ⟨i, by omega⟩ := zetaN_fin P ⟨i, by omega⟩
  rw [← hzi] at e1 e2
  by_cases hc : zetaN P i ≤ w + u - 1
  · have := hH _ hz.1 hc; omega
  · have := hH (zetaN P i - 1) (by omega) (by omega); omega

include hw hu hlo hξ0 hH h1hi in
/-- **The band row list starts at the port label `u`.** -/
theorem window_top : pIdx P w u ≤ qIdx P w hw ∧ xiN P (pIdx P w u) = w + u := by
  have hs := height_step (univ.image P.xi) (univ.image P.zeta) (w + u)
  have h2 := hH (w + u - 1) (by omega) le_rfl
  rw [show w + u - 1 = w + u - 1 from rfl] at h2
  unfold indicator at hs
  have hmem : w + u ∈ univ.image P.xi := by
    by_contra hc
    rw [ite_eq_right hc] at hs
    split_ifs at hs <;> omega
  obtain ⟨j, -, hj⟩ := mem_image.mp hmem
  have hjx : xiN P j = w + u := by rw [xiN_fin]; exact hj
  have hwin := (xi_window_iff hw (by omega) hlo hξ0 j.2).mp ⟨by omega, by omega⟩
  have hpj : pIdx P w u = j := by
    have h1 := (xi_le_iff (P := P) (w := w) (u := u) j.2).mp (by omega)
    rcases lt_or_eq_of_le h1 with h | h
    · exfalso
      have := xiN_anti P h j.2
      have h3 := (xi_le_iff (P := P) (w := w) (u := u) (show pIdx P w u < n + 1 by omega)).mpr
        le_rfl
      omega
    · exact h
  exact ⟨by rw [hpj]; exact hwin.2, by rw [hpj]; exact hjx⟩

include hw hu hH h1lo in
/-- **The band column list ends at the port label `0`.** -/
theorem window_bottom : 1 ≤ qIdx P w hw ∧ zetaN P (qIdx P w hw - 1) = w := by
  have hs := height_step (univ.image P.xi) (univ.image P.zeta) w
  have h2 := hH w le_rfl (by omega)
  unfold indicator at hs
  have hmem : w ∈ univ.image P.zeta := by
    by_contra hc
    rw [ite_eq_right hc] at hs
    split_ifs at hs <;> omega
  obtain ⟨j, -, hj⟩ := mem_image.mp hmem
  have hjz : zetaN P j = w := by rw [zetaN_fin]; exact hj
  have hjq := (zeta_ge_iff (P := P) hw j.2).mp (by omega)
  have hqj : qIdx P w hw = j + 1 := by
    by_contra hne
    have hlt : (j : ℕ) + 1 < qIdx P w hw := by omega
    have h3 := (zeta_ge_iff (P := P) hw (show (j : ℕ) + 1 < n + 1 by
      have := qIdx_le (P := P) hw; omega)).mpr hlt
    have := zetaN_anti P (show (j : ℕ) < j + 1 by omega) (show (j : ℕ) + 1 < n + 1 by
      have := qIdx_le (P := P) hw; omega)
    omega
  exact ⟨by omega, by rw [hqj, Nat.add_sub_cancel]; exact hjz⟩

end Window

end BandPorts

end SkewRibbonPeriod
