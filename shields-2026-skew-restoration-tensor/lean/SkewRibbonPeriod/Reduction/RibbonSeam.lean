-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonSeam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonSeam.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.SeamRecursion
import SkewRibbonPeriod.Aligned.RibbonImage.Cuts

/-!
# The class specialization of the weighted seam polynomial is a ribbon function

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "Localize `c_f ≠ 0` and set `f = ε` ... A port of
class `f` is `c_f / ε`; other ports are regular units in `ε`.  In the entire identity
`eq:weighted-seam-ribbon`, put `x_j = (ε / c_f) y_j` for all `j`, multiply by `c_f / ε`, and take
the constant coefficient.  Exactly the cut sets contained in the class-`f` positions survive.  The
result is the entire canonical polynomial of their actual indicator ribbon"; and `lem:mark-pair`,
"Setting those symbols to `1, 0` gives the entire canonical polynomial of the actual `L`-cell
ribbon cut precisely at class-`A` positions".

* `seamSum_last_cut`: the last-cut recursion `W(p, L) = x_{L-p} - ∑_m q_m W(p, m) x_{L-m}`,
  the mirror of `seamSum_first_cut`.
* `seamSum_scale_ports`: if `ε q_i = 1` at every position `i ∈ S`, then
  `W(ε y; q) = ε · W(y; q')` with `q'_i = 1` on `S` and `q'_i = ε q_i` off `S`.  Read modulo `ε`,
  `ε⁻¹ W(ε y; q)` is the seam sum at the indicator of `S`: only the cut sets inside `S` survive.
* `seamSum_indicator_eq_ribQ`: the seam sum at the indicator of `C`, with `x_j = h_j`, is the
  ribbon coarsening polynomial `ribQ C L`.
* `seam_class_specialize`: if two port families give one weighted seam value at `x = ε y`, with
  the class-`f` ports `ε⁻¹` and the others integral, the indicator seam sums of the two class sets
  agree modulo `ε`.
* `cellSchur_ribbon_seam`: the Schur function of a ribbon `T` is `(-1)^(rows - 1)` times the seam
  sum at the indicator of its cuts, so the class specialization of the seam polynomial is the
  canonical polynomial of the actual indicator ribbon.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

section Ring

variable {A : Type*} [CommRing A]

/-- **Last-cut recursion**: `W(p, p + d) = x_d - ∑_{m ∈ (p, p + d)} q_m W(p, m) x_{p + d - m}`. -/
theorem seamSum_last_cut (x q : ℕ → A) (d : ℕ) : ∀ p : ℕ,
    seamSum x q p (p + d) =
      x d - ∑ m ∈ Ioo p (p + d), q m * seamSum x q p m * x (p + d - m) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p
    rw [seamSum_first_cut x q p (p + d), Nat.add_sub_cancel_left]
    have hin : ∀ m ∈ Ioo p (p + d), q m * x (m - p) * seamSum x q m (p + d) =
        q m * x (m - p) * x (p + d - m) -
          ∑ k ∈ Ioo m (p + d), q m * x (m - p) * (q k * seamSum x q m k * x (p + d - k)) := by
      intro m hm
      have hm' := Finset.mem_Ioo.mp hm
      have e : p + d = m + (p + d - m) := by omega
      have := ih (p + d - m) (by omega) m
      rw [← e] at this
      rw [this, mul_sub, Finset.mul_sum]
    have hout : ∀ k ∈ Ioo p (p + d), q k * seamSum x q p k * x (p + d - k) =
        q k * x (k - p) * x (p + d - k) -
          ∑ m ∈ Ioo p k, q m * x (m - p) * (q k * seamSum x q m k * x (p + d - k)) := by
      intro k _
      rw [seamSum_first_cut x q p k, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      have : ∑ i ∈ Ioo p k, q k * (q i * x (i - p) * seamSum x q i k) * x (p + d - k) =
          ∑ m ∈ Ioo p k, q m * x (m - p) * (q k * seamSum x q m k * x (p + d - k)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
    rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    have hswap : ∑ m ∈ Ioo p (p + d), ∑ k ∈ Ioo m (p + d),
        q m * x (m - p) * (q k * seamSum x q m k * x (p + d - k)) =
        ∑ k ∈ Ioo p (p + d), ∑ m ∈ Ioo p k,
          q m * x (m - p) * (q k * seamSum x q m k * x (p + d - k)) := by
      refine Finset.sum_comm' fun m k => ?_
      simp only [Finset.mem_Ioo]
      omega
    have hsame : ∑ m ∈ Ioo p (p + d), q m * x (m - p) * x (p + d - m) =
        ∑ k ∈ Ioo p (p + d), q k * x (k - p) * x (p + d - k) := rfl
    rw [hswap, hsame]

/-- **Scaling the ports of one class.**  If `ε q_i = 1` at every `i ∈ S`, then
`W(ε y; q) = ε · W(y; q')`, where `q'` is `1` on `S` and `ε q` off `S`. -/
theorem seamSum_scale_ports (y q : ℕ → A) (ε : A) (S : Finset ℕ) (hS : ∀ i ∈ S, ε * q i = 1)
    (d : ℕ) : ∀ p : ℕ,
    seamSum (fun j => ε * y j) q p (p + d) =
      ε * seamSum y (fun i => if i ∈ S then 1 else ε * q i) p (p + d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p
    rw [seamSum_first_cut _ q p (p + d), seamSum_first_cut y _ p (p + d), mul_sub,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ioo.mp hm
    have e : p + d = m + (p + d - m) := by omega
    have h := ih (p + d - m) (by omega) m
    rw [← e] at h
    rw [h]
    by_cases hmS : m ∈ S
    · simp only [hmS, ↓reduceIte]
      have := hS m hmS
      linear_combination (ε * y (m - p) * seamSum y (fun i => if i ∈ S then 1 else ε * q i) m
        (p + d)) * this
    · simp only [hmS, ↓reduceIte]
      ring

/-- The scaled seam sum at `ε = 0` keeps exactly the cut sets inside `S`. -/
theorem seamSum_scale_ports_zero (y : ℕ → A) (q : ℕ → A) (S : Finset ℕ) (p L : ℕ) :
    seamSum y (fun i => if i ∈ S then 1 else (0 : A) * q i) p L =
      seamSum y (fun i => if i ∈ S then 1 else 0) p L := by
  simp only [zero_mul]

end Ring

section Specialize

variable {O R : Type*} [CommRing O] [CommRing R]

/-- The seam sum is natural in ring homomorphisms. -/
theorem map_seamSum (π : O →+* R) (x q : ℕ → O) (p L : ℕ) :
    π (seamSum x q p L) = seamSum (π ∘ x) (π ∘ q) p L := by
  unfold seamSum
  simp [map_sum, map_mul, map_pow, map_prod, map_list_prod, List.map_map]

/-- The class specialization of one side: with `ε q_i = 1` on `S` and `q_i` integral off `S`,
`ε⁻¹ W(ε y; q)` is integral and reduces, modulo `ε`, to the seam sum at the indicator of `S`. -/
theorem seamSum_class_reduce {K : Type*} [Field K] [Algebra O K] (π : O →+* R) (ε : O)
    (hπ : π ε = 0) (y : ℕ → O) (q : ℕ → K) (S : Finset ℕ)
    (hS : ∀ i ∈ S, algebraMap O K ε * q i = 1) (qO : ℕ → O)
    (hO : ∀ i ∉ S, q i = algebraMap O K (qO i)) (L : ℕ) :
    ∃ w : O, seamSum (fun j => algebraMap O K ε * algebraMap O K (y j)) q 0 L =
        algebraMap O K ε * algebraMap O K w ∧
      π w = seamSum (π ∘ y) (fun i => if i ∈ S then 1 else 0) 0 L := by
  refine ⟨seamSum y (fun i => if i ∈ S then 1 else ε * qO i) 0 L, ?_, ?_⟩
  · have h := seamSum_scale_ports (fun j => algebraMap O K (y j)) q (algebraMap O K ε) S hS L 0
    rw [zero_add] at h
    rw [h, map_seamSum (algebraMap O K)]
    congr 2
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, hO i hi]
  · rw [map_seamSum π]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, hπ]

/-- **The class specialization of the weighted seam identity** (`lem:one-coincident-entry`,
"Exactly the cut sets contained in the class-`f` positions survive"; `lem:mark-pair`, "Setting
those symbols to `1, 0`").  If two port families give one weighted seam value at `x = ε y`, the
class-`f` ports being `ε⁻¹` and the others integral, then the indicator seam sums of the two class
sets agree modulo `ε`. -/
theorem seam_class_specialize {K : Type*} [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K)) (π : O →+* R) (ε : O) (hε : ε ≠ 0)
    (hπ : π ε = 0) (y : ℕ → O) (q q' : ℕ → K) (S S' : Finset ℕ)
    (hS : ∀ i ∈ S, algebraMap O K ε * q i = 1) (hS' : ∀ i ∈ S', algebraMap O K ε * q' i = 1)
    (qO qO' : ℕ → O) (hO : ∀ i ∉ S, q i = algebraMap O K (qO i))
    (hO' : ∀ i ∉ S', q' i = algebraMap O K (qO' i)) (L : ℕ)
    (heq : seamSum (fun j => algebraMap O K ε * algebraMap O K (y j)) q 0 L =
      seamSum (fun j => algebraMap O K ε * algebraMap O K (y j)) q' 0 L) :
    seamSum (π ∘ y) (fun i => if i ∈ S then 1 else 0) 0 L =
      seamSum (π ∘ y) (fun i => if i ∈ S' then 1 else 0) 0 L := by
  obtain ⟨w, hw, hπw⟩ := seamSum_class_reduce π ε hπ y q S hS qO hO L
  obtain ⟨w', hw', hπw'⟩ := seamSum_class_reduce π ε hπ y q' S' hS' qO' hO' L
  have hε' : algebraMap O K ε ≠ 0 := fun h => hε (hinj (by rw [h, map_zero]))
  rw [hw, hw'] at heq
  have := hinj (mul_left_cancel₀ hε' heq)
  rw [← hπw, ← hπw', this]

end Specialize

open SkewJacobiNegative SkewGluing

/-- The complete generators `h_j` as port variables. -/
noncomputable def hx (j : ℕ) : CompleteRing := complete (j : ℤ)

/-- **The seam sum at the indicator of `C` is the ribbon coarsening polynomial.** -/
theorem seamSum_indicator_eq_ribQ (C : Finset ℕ) (N : ℕ) :
    seamSum hx (fun i => if i ∈ C then 1 else 0) 0 N = ribQ C N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [ribQ_zero]; simp [seamSum, runsAux, hx, complete]
    · have h := seamSum_last_cut hx (fun i => if i ∈ C then 1 else 0) N 0
      rw [zero_add] at h
      rw [h, ribQ_succ C hN, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_Ioo.mp hm
      rw [ih m hm'.2]
      have e : hx (N - m) = complete ((N : ℤ) - m) := by
        unfold hx; congr 1; omega
      split_ifs <;> simp [e, mul_comm]

/-- **The Schur function of a ribbon is its signed indicator seam sum.** -/
theorem cellSchur_ribbon_seam {T : SkewGluing.Diagram} (hT : GaugeExample.IsRibbon T) :
    SkewGluing.cellSchur T = (-1 : CompleteRing) ^ (SkewGluing.numRows T - 1) *
      seamSum hx (fun i => if i ∈ ribbonCuts T then 1 else 0) 0 T.card := by
  rw [cellSchur_ribbon hT, seamSum_indicator_eq_ribQ]

end SkewRibbonPeriod
