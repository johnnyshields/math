-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamBeta.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamBeta.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamBeta.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamJT
import SkewRibbonPeriod.Coincident.Chart.SourceCards
import SkewRibbonPeriod.CoreClass.HeightProfile
import SkewRibbonPeriod.Main.ScalarProfile
import SkewRibbonPeriod.Coincident.Entry.BandBlock

/-!
# The beta heights of a source with `𝒫(g, u)` heights

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): "An original coincident
ribbon seam has whole height `Ω_r + 1` on its marked band ... Each such band is consequently one
connected actual proper component `B_i` of span `u`", read on the two beta lists.

For natural beta lists `ρ` (rows) and `κ` (columns) the height at `t` is
`hgtN ρ κ t = #{κ ≤ t} - #{ρ ≤ t}`.

* `win_card`: the two lists differ on a window `(lo, hi]` by the drop of the height across it;
  `win_dom`: from a height-one floor, the rows of a window never outnumber its columns below any
  level, which is the domination of `jtMat_det_ne_zero`.
* `source_hgt`: on a translate of the cell diagram of a profile, the beta height at `t` is the
  height of the diagram at the content `t` above its least content.
* `topDegreeL_eq`: on a source of span `L g + u` whose diagonals `(a + 1) g - 1` are singletons,
  the top degree is `L`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset

variable {m : ℕ}

/-- The beta height `#{κ ≤ t} - #{ρ ≤ t}`. -/
def hgtN (ρ κ : Fin m → ℕ) (t : ℕ) : ℤ :=
  ((univ.filter fun j => κ j ≤ t).card : ℤ) - (univ.filter fun i => ρ i ≤ t).card

theorem card_le_split (f : Fin m → ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    (univ.filter fun i => f i ≤ hi).card =
      (univ.filter fun i => f i ≤ lo).card + (univ.filter fun i => lo < f i ∧ f i ≤ hi).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega

/-- **The window counts differ by the height drop.** -/
theorem win_card (ρ κ : Fin m → ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    ((univ.filter fun i => lo < ρ i ∧ ρ i ≤ hi).card : ℤ) -
        (univ.filter fun j => lo < κ j ∧ κ j ≤ hi).card = hgtN ρ κ lo - hgtN ρ κ hi := by
  unfold hgtN
  rw [card_le_split ρ h, card_le_split κ h]
  push_cast; ring

/-- **A window over a height-one floor is dominated.** -/
theorem win_dom (ρ κ : Fin m → ℕ) {lo hi : ℕ} (h1 : hgtN ρ κ lo = 1)
    (hpos : ∀ t, lo ≤ t → t ≤ hi → 1 ≤ hgtN ρ κ t) (t : ℕ) :
    (univ.filter fun i => (lo < ρ i ∧ ρ i ≤ hi) ∧ ρ i ≤ t).card ≤
      (univ.filter fun j => (lo < κ j ∧ κ j ≤ hi) ∧ κ j ≤ t).card := by
  set t' := min t hi
  have e : ∀ f : Fin m → ℕ, (univ.filter fun i => (lo < f i ∧ f i ≤ hi) ∧ f i ≤ t) =
      univ.filter fun i => lo < f i ∧ f i ≤ t' := fun f => by
    ext i; simp only [mem_filter, mem_univ, true_and, t']; omega
  rw [e, e]
  by_cases hlt : lo ≤ t'
  · have := win_card ρ κ hlt
    have := hpos t' hlt (min_le_right _ _)
    omega
  · have : (univ.filter fun i => lo < ρ i ∧ ρ i ≤ t') = ∅ := by
      ext i; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    rw [this]; exact Nat.zero_le _

/-- A window `(t - 1, t]` holds `t` exactly when its count is positive. -/
theorem exists_of_win (f : Fin m → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (h : 0 < (univ.filter fun i => t - 1 < f i ∧ f i ≤ t).card) : ∃ i, f i = t := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  simp only [mem_filter, mem_univ, true_and] at hi
  exact ⟨i, by omega⟩

theorem card_win_le_one (f : Fin m → ℕ) (hf : Function.Injective f) (t : ℕ) (ht : 1 ≤ t) :
    (univ.filter fun i => t - 1 < f i ∧ f i ≤ t).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact hf (by omega)

/-- **A height drop by one at `t` puts `t` among the rows.** -/
theorem row_of_drop (ρ κ : Fin m → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (h : hgtN ρ κ t < hgtN ρ κ (t - 1)) : ∃ i, ρ i = t :=
  exists_of_win ρ ht (by
    have := win_card ρ κ (show t - 1 ≤ t by omega)
    omega)

/-- **A height rise at `t` puts `t` among the columns.** -/
theorem col_of_rise (ρ κ : Fin m → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (h : hgtN ρ κ (t - 1) < hgtN ρ κ t) : ∃ j, κ j = t :=
  exists_of_win κ ht (by
    have := win_card ρ κ (show t - 1 ≤ t by omega)
    omega)

/-! ### The top degree -/

theorem div_eq_card (g M x : ℕ) (hg : 0 < g) (hx : x / g ≤ M) :
    x / g = ((Finset.Icc 1 M).filter fun a => a * g ≤ x).card := by
  have e : (Finset.Icc 1 M).filter (fun a => a * g ≤ x) = Finset.Icc 1 (x / g) := by
    ext a
    simp only [mem_filter, mem_Icc]
    rw [← Nat.le_div_iff_mul_le hg]
    omega
  rw [e, Nat.card_Icc, Nat.add_sub_cancel]

/-- **The top degree from the singleton cuts.** -/
theorem topDegreeL_eq {g L : ℕ} (hg : 0 < g) (ρ κ : Fin m → ℕ) (hρ : ∀ i, ρ i / g ≤ L)
    (hκ : ∀ j, κ j / g ≤ L) (h1 : ∀ a, 1 ≤ a → a ≤ L → hgtN ρ κ (a * g - 1) = 1) :
    topDegreeL g ρ κ = L := by
  unfold topDegreeL
  have e : ∀ f : Fin m → ℕ, (∀ i, f i / g ≤ L) →
      ∑ i, ((f i : ℤ) / g) =
        ∑ a ∈ Finset.Icc 1 L, ((univ.filter fun i => a * g ≤ f i).card : ℤ) := by
    intro f hf
    have : ∀ i, ((f i : ℤ) / g) = (((Finset.Icc 1 L).filter fun a => a * g ≤ f i).card : ℤ) := by
      intro i
      rw [← div_eq_card g L (f i) hg (hf i)]; push_cast; rfl
    simp only [this]
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [e ρ hρ, e κ hκ, ← Finset.sum_sub_distrib]
  have : ∀ a ∈ Finset.Icc 1 L, ((univ.filter fun i => a * g ≤ ρ i).card : ℤ) -
      (univ.filter fun i => a * g ≤ κ i).card = 1 := by
    intro a ha
    have ha' := mem_Icc.mp ha
    have hag : 1 ≤ a * g := Nat.mul_pos (by omega) hg
    have c1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun i => a * g ≤ ρ i)
    have c2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun i => a * g ≤ κ i)
    have f1 : (univ.filter fun i => ¬ a * g ≤ ρ i) = univ.filter fun i => ρ i ≤ a * g - 1 := by
      ext i; simp only [mem_filter, mem_univ, true_and]; omega
    have f2 : (univ.filter fun i => ¬ a * g ≤ κ i) = univ.filter fun i => κ i ≤ a * g - 1 := by
      ext i; simp only [mem_filter, mem_univ, true_and]; omega
    rw [f1] at c1
    rw [f2] at c2
    have := h1 a ha'.1 ha'.2
    unfold hgtN at this
    omega
  rw [Finset.sum_congr rfl this]
  simp

/-! ### The heights of a profile source -/

/-- The beta height of the natural beta lists of a profile is the height of its cell diagram. -/
theorem hgtN_profile {n : ℕ} (P : Profile n) (ρ κ : Fin (n + 1) → ℕ)
    (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ i, P.zeta i = κ i) {t : ℕ} (ht : (t : ℤ) < P.xi 0) :
    hgtN ρ κ t = SkewGluing.height P.cells t := by
  rw [height_cells P (by positivity) ht]
  unfold hgtN height
  rw [card_beta P.zeta P.zeta_strictAnti.injective, card_beta P.xi P.xi_strictAnti.injective]
  simp only [hρ, hκ, Nat.cast_le]

/-- On a translate, the height at a content above the least content. -/
theorem height_translate_profile {n : ℕ} (P : Profile n) (v : ℤ × ℤ) {t : ℕ}
    (ht : (t : ℤ) < P.xi 0) :
    SkewGluing.height (translate v P.cells) (minContent (translate v P.cells) + t) =
      SkewGluing.height P.cells t := by
  have hmin : minContent (translate v P.cells) = content v := by
    rw [minContent_translate P.cells_nonempty, minContent_profile_cells]; ring
  rw [hmin, add_comm, height_translate_eq P.cells v]
  rw [Profile.contents_cells, Finset.mem_Icc]; omega

/-- **The beta height of a profile source is its height.** -/
theorem source_hgt {n : ℕ} (P : Profile n) (v : ℤ × ℤ) (ρ κ : Fin (n + 1) → ℕ)
    (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ i, P.zeta i = κ i) {t : ℕ} (ht : (t : ℤ) < P.xi 0) :
    hgtN ρ κ t =
      SkewGluing.height (translate v P.cells) (minContent (translate v P.cells) + t) := by
  rw [height_translate_profile P v ht, hgtN_profile P ρ κ hρ hκ ht]

/-- An interior cell gives height at least two. -/
theorem two_le_height_of_interior {S : Diagram} {x : ℤ × ℤ} (hx : x ∈ interior S) :
    2 ≤ SkewGluing.height S (content x) := by
  have hx1 := (Finset.mem_filter.mp hx).1
  have hx2 := (Finset.mem_filter.mp hx).2
  have h1 := diagLo_le (k := content x) (i := x.1) (j := x.2) hx1 (by unfold content; ring)
  have h2 := le_diagHi (k := content x) (i := x.1 + 1) (j := x.2 + 1)
    (by
      have e : x + eCell = (x.1 + 1, x.2 + 1) := by ext <;> simp [eCell]
      rw [← e]; exact hx2) (by unfold content; ring)
  unfold SkewGluing.height
  omega

end SkewRibbonPeriod
