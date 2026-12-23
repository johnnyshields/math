-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopFrame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopFrame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopFrame.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.TopCut

/-!
# The sign of the least monomial of a live cut

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:central-slot-loss` and `eq:all-cut-sign`: the sign
of the least squared-cost monomial of the top part of a live cut is the same for every live cut.

Let `G` be the set of lower betas of the gap-one edges.  The retained-label matching of
`eq:cell-mask-matching` makes `G` invariant under `u ↦ u + L` on `0 < u < d`, so the number of
points of `G` in a window `[t, L + t - 1]` of length `L` does not depend on the live cut `t`
(`gCount_window`).  On a window-free board the coefficient `(-1)^{q-p} (1 - U - V)` of
`topCut_dom` is `(-1)` to exactly that number: the edges inside the marked block `[p, q]` are the
points of `G` in `[t, L + t - 2]`, the left tie `U` holds exactly when `L + t - 1 ∈ G`, and the
two ties hold together (`cofC_eq_window`).

**Differs from the paper's route.**  The paper subtracts the central slot loss from a factor count
of the corrected vertex and the spectators; here the sign is a window count of `G`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

open Classical in
/-- The number of points of `G` in `[a, b]`. -/
noncomputable def gCount (G : ℤ → Prop) (a b : ℤ) : ℕ := ((Icc a b).filter G).card

open Classical in
theorem gCount_right (G : ℤ → Prop) {a b : ℤ} (h : a ≤ b + 1) :
    gCount G a (b + 1) = gCount G a b + (if G (b + 1) then 1 else 0) := by
  classical
  unfold gCount
  have e : Icc a (b + 1) = insert (b + 1) (Icc a b) := by
    ext v; simp only [mem_Icc, mem_insert]; omega
  rw [e, filter_insert]
  split_ifs with hG
  · rw [card_insert_of_notMem (by simp)]
  · rfl

open Classical in
theorem gCount_left (G : ℤ → Prop) {a b : ℤ} (h : a ≤ b) :
    gCount G a b = (if G a then 1 else 0) + gCount G (a + 1) b := by
  classical
  unfold gCount
  have e : Icc a b = insert a (Icc (a + 1) b) := by
    ext v; simp only [mem_Icc, mem_insert]; omega
  rw [e, filter_insert]
  split_ifs with hG
  · rw [card_insert_of_notMem (by simp), add_comm]
  · simp

section Frame

variable {G : ℤ → Prop} {L d : ℕ} {t : ℤ}
  (hL : 2 ≤ L) (hper : ∀ u : ℤ, 0 < u → u < d → (G u ↔ G (u + L)))
  (h0 : ¬ G 0) (htop : ¬ G ((L : ℤ) + d))
  (hf : G L → 2 ≤ t) (hg : t = d + 1 → ¬ G d) (ht1 : 1 ≤ t) (ht2 : t ≤ d + 1)

include hper htop hf ht1 ht2 in
theorem frame_down (h : G ((L : ℤ) + t - 1)) : G (t - 1) := by
  rcases (show t - 1 = 0 ∨ (0 < t - 1 ∧ t - 1 < d) ∨ t - 1 = d by omega) with e | e | e
  · exfalso; have := hf (by rwa [show (L : ℤ) + t - 1 = L by omega] at h); omega
  · exact (hper _ e.1 e.2).mpr (by rwa [show t - 1 + L = (L : ℤ) + t - 1 by ring])
  · exfalso; exact htop (by rwa [show (L : ℤ) + t - 1 = L + d by omega] at h)

include hper h0 hg ht1 ht2 in
theorem frame_up (h : G (t - 1)) : G ((L : ℤ) + t - 1) := by
  rcases (show t - 1 = 0 ∨ (0 < t - 1 ∧ t - 1 < d) ∨ t - 1 = d by omega) with e | e | e
  · exact absurd (e ▸ h) h0
  · rw [show (L : ℤ) + t - 1 = t - 1 + L by ring]; exact (hper _ e.1 e.2).mp h
  · exact absurd (e ▸ h) (hg (by omega))

include hL hper htop hg ht1 ht2 in
/-- **The window count is the same at every live cut.** -/
theorem gCount_window : gCount G t ((L : ℤ) + t - 1) = gCount G d ((L : ℤ) + d - 1) := by
  have slide : ∀ u : ℤ, 0 < u → u < d →
      gCount G u ((L : ℤ) + u - 1) = gCount G (u + 1) ((L : ℤ) + (u + 1) - 1) := by
    intro u hu1 hu2
    rw [gCount_left G (by omega), show (L : ℤ) + (u + 1) - 1 = (L + u - 1) + 1 by ring,
      gCount_right G (by omega), show (L : ℤ) + u - 1 + 1 = u + L by ring]
    have := hper u hu1 hu2
    by_cases hG : G u
    · rw [if_pos hG, if_pos (this.mp hG)]; ring
    · rw [if_neg hG, if_neg (fun h => hG (this.mpr h))]; ring
  have main : ∀ k : ℕ, ∀ u : ℤ, 1 ≤ u → u + k = d →
      gCount G u ((L : ℤ) + u - 1) = gCount G d ((L : ℤ) + d - 1) := by
    intro k
    induction k with
    | zero => intro u _ hu; rw [show u = d by omega]
    | succ k ih =>
      intro u hu1 hu2
      rw [slide u (by omega) (by omega)]
      exact ih (u + 1) (by omega) (by omega)
  rcases (show t ≤ d ∨ t = d + 1 by omega) with h | h
  · exact main (d - t).toNat t ht1 (by omega)
  · subst h
    have hd : ¬ G d := hg rfl
    rw [gCount_left G (show (d : ℤ) ≤ L + d - 1 by omega), if_neg hd, zero_add,
      show (L : ℤ) + (d + 1) - 1 = (L + d - 1) + 1 by ring,
      gCount_right G (by omega), show (L : ℤ) + d - 1 + 1 = L + d by ring, if_neg htop,
      add_zero]

end Frame

section Board

variable {L : ℕ} {t : ℤ} {x y : ℕ → ℤ} {N p q : ℕ}

/-- The lower beta `v` of a gap-one edge of a board with `N` rows. -/
def GOne (x y : ℕ → ℤ) (N : ℕ) (v : ℤ) : Prop :=
  ∃ k, k + 1 < N ∧ x (k + 1) - y k = 1 ∧ y k = v

variable (hxa : ∀ i j, i < j → j < N → x j < x i) (hya : ∀ i j, i < j → j < N → y j < y i)
  (hg : ∀ k, k + 1 < N → x (k + 1) - y k = 0 ∨ x (k + 1) - y k = 1)
  (hpq : p ≤ q) (hqN : q < N)
  (hxp : (L : ℤ) + t ≤ x p) (hxp' : ∀ i, p < i → i < N → x i < L + t)
  (hyq : y q < t) (hyq' : ∀ j, j < q → t ≤ y j)
  (hz : ∀ k, k + 1 < N → x (k + 1) = y k → ¬ (t ≤ y k ∧ y k < L + t))

include hxa hya hg hpq hqN hxp hxp' hyq hyq' hz in
/-- The edges inside the marked block are the points of `G` in `[t, L + t - 2]`. -/
theorem sub_pq_eq_gCount : q - p = gCount (GOne x y N) t ((L : ℤ) + t - 2) := by
  classical
  have hone := gap_one_pq hg hqN hxp' hyq' hz
  unfold gCount
  have himg : (Ico p q).image y = (Icc t ((L : ℤ) + t - 2)).filter (GOne x y N) := by
    ext v
    simp only [mem_image, mem_Ico, mem_filter, mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h1 := hone k (by simp [hk.1, hk.2])
      have h2 := hyq' k hk.2
      have h3 := hxp' (k + 1) (by omega) (by omega)
      exact ⟨⟨h2, by omega⟩, k, by omega, h1, rfl⟩
    · rintro ⟨⟨hv1, hv2⟩, k, hk, h1, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hc
        have : x p ≤ x (k + 1) := by
          rcases Nat.eq_or_lt_of_le (show k + 1 ≤ p by omega) with h | h
          · rw [h]
          · exact (hxa _ _ h (by omega)).le
        omega
      · by_contra hc
        have : y k ≤ y q := by
          rcases Nat.eq_or_lt_of_le (show q ≤ k by omega) with h | h
          · rw [h]
          · exact (hya _ _ h (by omega)).le
        omega
  rw [← himg, card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [coe_Ico, Set.mem_Ico] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hya a b h (by omega); omega
    · have := hya b a h (by omega); omega

include hxp hyq in
/-- Under `λ_0 = 1` the two ends of the marked block are pinned: `x_p = L + t`, `y_q = t - 1`. -/
theorem ends_of_unit (h : x p - y q - L = 1) : x p = L + t ∧ y q = t - 1 := by
  omega

include hxa hya hpq hqN hxp hxp' hyq hyq' in
theorem tieU_iff_mem (hdown : GOne x y N ((L : ℤ) + t - 1) → GOne x y N (t - 1)) :
    (x p - y q - L = 1 ∧ 1 ≤ p ∧ x p - y (p - 1) = 1) ↔ GOne x y N ((L : ℤ) + t - 1) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hx, -⟩ := ends_of_unit hxp hyq h1
    exact ⟨p - 1, by omega, by rw [show p - 1 + 1 = p by omega]; exact h3, by omega⟩
  · intro hG
    obtain ⟨k, hk, h1, hv⟩ := hG
    have hkp : k + 1 = p := by
      by_contra hc
      rcases Nat.lt_or_gt_of_ne hc with h | h
      · have := hxa (k + 1) p h (by omega); omega
      · have := hxp' (k + 1) h hk; omega
    obtain ⟨k', hk', h1', hv'⟩ := hdown ⟨k, hk, h1, hv⟩
    have hqk : q ≤ k' := by
      by_contra hc; have := hyq' k' (by omega); omega
    have hyq2 : y k' ≤ y q := by
      rcases Nat.eq_or_lt_of_le hqk with h | h
      · rw [h]
      · exact (hya _ _ h (by omega)).le
    refine ⟨?_, by omega, ?_⟩
    · rw [← hkp]; omega
    · rw [← hkp, show k + 1 - 1 = k by omega]; exact h1

include hxa hya hpq hqN hxp hxp' hyq hyq' in
theorem tieV_iff_mem (hunit : x p - y q - L = 1) :
    (q + 2 ≤ N ∧ x p - y q - L = 1 ∧ x (q + 1) - y q = 1) ↔ GOne x y N (t - 1) := by
  obtain ⟨-, hy⟩ := ends_of_unit hxp hyq hunit
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨q, by omega, h3, hy⟩
  · rintro ⟨k, hk, h1, hv⟩
    have hkq : k = q := by
      by_contra hc
      rcases Nat.lt_or_gt_of_ne hc with h | h
      · have := hya k q h hqN; omega
      · have := hya q k h (by omega); omega
    subst hkq
    exact ⟨by omega, hunit, h1⟩

include hxa hya hg hpq hqN hxp hxp' hyq hyq' hz in
/-- **The coefficient of the least monomial is `(-1)` to the window count.** -/
theorem cofC_eq_window (hdown : GOne x y N ((L : ℤ) + t - 1) → GOne x y N (t - 1))
    (hup : GOne x y N (t - 1) → GOne x y N ((L : ℤ) + t - 1)) (hL : 1 ≤ L) :
    cofC L x y p q N = (-1 : ℚ) ^ gCount (GOne x y N) t ((L : ℤ) + t - 1) := by
  classical
  have hsub := sub_pq_eq_gCount hxa hya hg hpq hqN hxp hxp' hyq hyq' hz
  have hU := tieU_iff_mem hxa hya hpq hqN hxp hxp' hyq hyq' hdown
  rw [show (L : ℤ) + t - 1 = (L + t - 2) + 1 by ring, gCount_right _ (by omega),
    show (L : ℤ) + t - 2 + 1 = L + t - 1 by ring, ← hsub]
  unfold cofC tieU tieV
  by_cases hG : GOne x y N ((L : ℤ) + t - 1)
  · have hc := hU.mpr hG
    have hV := (tieV_iff_mem hxa hya hpq hqN hxp hxp' hyq hyq' hc.1).mpr (hdown hG)
    rw [if_pos hc, if_pos hV, if_pos hG, pow_succ]
    ring
  · rw [if_neg (fun h => hG (hU.mp h)), if_neg hG]
    rw [if_neg]
    · ring
    · intro hV
      exact hG (hup ((tieV_iff_mem hxa hya hpq hqN hxp hxp' hyq hyq' hV.2.1).mp hV))

end Board

end SkewRibbonPeriod
