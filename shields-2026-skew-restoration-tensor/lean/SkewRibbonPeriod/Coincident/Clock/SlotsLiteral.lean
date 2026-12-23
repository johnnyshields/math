-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SlotsLiteral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SlotsLiteral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SlotsLiteral.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.SlotLiteral

/-!
# The marked slots of the reader source are literal

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`; `eq:literal-mark-slots`).

The clock trace of the marked block (`reader_frame`), read at one specialization chosen with the
sorted minors nonzero, is a vanishing graph sum of the shifted residue currents of the band
blocks; the sign analysis (`graph_literal_scaled_ex`) makes every edge literal, and the
`A`-periodicity of the bands with `gcd (A, B) = 1` synchronizes the whole slot word
(`literal_mark_slots`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Matrix SkewGluing PoleOrder

variable {κ u g L τ : ℕ} {hr : ℤ → ℝ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ} {φ : Lambda}

theorem self_kernel_phys (S : BandSetup hr g u L τ κ Jv Kv φ) {a : ℕ} (ha : a ≤ L) :
    pairing (hsc hr) (bandRows Jv a) (bandCols Kv a) (bandL hr u Jv Kv a) (bandR hr u Jv Kv a) =
      hsc hr u - resAt (F := HF) (eps hr u Jv Kv) (hgen hr u u) := by
  have hε := eps_trans S
  exact self_kernel_eq (F := HF) (K := RF) (ε := eps hr u Jv Kv) hε (n := Fin (κ + 1))
    (h := hgen hr u) (j0 := 0) (k0 := Fin.last κ) (hJ_inj S a) (hK_inj S a)
    (fun j => hJ_le S a j) (fun k => hK_nn a k) (hJ_zero S a) (hK_last S a)
    (fun d => isRegAt_hgen S d) (hdet_phys S a ha) (fun i j => isRegAt_blockMat S a i j)
    (by rw [port_res_eps S a]; exact portC_ne S) (fun d hd => hh'_phys S d hd)


variable {S : Diagram} {χ : Chart} {A B m j k r : ℕ}

/-- **`eq:literal-mark-slots`.**  Under a clock equation, the profile data of the reader source
and its band lists have literal marked slots: `B_0 = B_1 = ⋯ = B_L`. -/
theorem marked_slots_literal (hR : ReaderData S χ A B g u m j k L r) (hc : ClockEquation S B g r) :
    ∃ (n : ℕ) (P : Profile n) (v : ℤ × ℤ) (ρ κ' : Fin (n + 1) → ℕ) (φ : Lambda) (τ κ : ℕ)
      (Jv Kv : ℕ → Fin (κ + 1) → ℕ),
      S = translate v P.cells ∧ (∀ i, P.xi i = ρ i) ∧ (∀ j, P.zeta j = κ' j) ∧
      phaseS χ.ω = τ ∧ MarkedLists A L g u P φ τ κ Jv Kv ∧
      (∀ i ≤ L, slot (Jv i) (Kv i) = slot (Jv 0) (Kv 0)) := by
  classical
  obtain ⟨n, P, v, ρ, κ', φ, τ, κ, Jv, Kv, hSv, hρ, hκ, hph, ML, lam, hlam, hfr⟩ :=
    reader_frame hR hc
  refine ⟨n, P, v, ρ, κ', φ, τ, κ, Jv, Kv, hSv, hρ, hκ, hph, ML, ?_⟩
  have hug := hR.width_lt
  have hu1 : 1 ≤ u := by have := hR.width_two; omega
  have hB1 : 1 ≤ B := by have := hR.B_two; omega
  have h2B := hR.two_B_le
  have h2A := hR.two_A_le
  have hr_eq : r = L - B := hR.range_eq
  obtain ⟨R, hRL⟩ : ∃ R, R + B = L := ⟨L - B, by omega⟩
  have hrR : r = R := by omega
  have hR1 : 1 ≤ R := by omega
  have hok : ∀ a, BandOK u (Jv a) (Kv a) := fun a =>
    ⟨ML.J_anti a, ML.K_anti a, ML.K_lt a, ML.overlap a, ML.J_le a, ML.J_zero a, ML.K_last a⟩
  have hd := reader_hd hR P v ρ κ' hSv hρ hκ ML
  have hdZ : ∀ a a' : ℕ, ∀ k ∈ Ico 1 (u : ℤ), ind (allCols (Kv a)) k - ind (allRows (Jv a)) k =
      ind (allCols (Kv a')) k - ind (allRows (Jv a')) k := by
    intro a a' k hk
    obtain ⟨k0, rfl⟩ : ∃ k0 : ℕ, k = k0 := ⟨k.toNat, by have := (mem_Ico.mp hk).1; omega⟩
    have := mem_Ico.mp hk
    exact hd a a' k0 (by omega) (by omega)
  -- the standing data of each band against the core of band zero
  set X := allRows (Jv 0) \ allCols (Kv 0) with hX
  set Y := allCols (Kv 0) \ allRows (Jv 0) with hY
  have hband : ∀ a b : ℕ, StandingF X Y (slot (Jv a) (Kv a)) (slot (Jv b) (Kv b)) u u 0 ∧
      (∀ z ∈ slot (Jv a) (Kv a) \ slot (Jv b) (Kv b) ∪ slot (Jv b) (Kv b) \ slot (Jv a) (Kv a),
        0 < z ∧ z < u) ∧
      X ∪ slot (Jv a) (Kv a) = allRows (Jv a) ∧ Y ∪ slot (Jv a) (Kv a) = allCols (Kv a) := by
    intro a b
    obtain ⟨-, -, e1, e2, -, -, -, -⟩ := band_standing (hok 0) (hok a) hu1 (hdZ 0 a)
    obtain ⟨s1, s2, -, -, s3, s4, -, -⟩ := band_standing (hok a) (hok b) hu1 (hdZ a b)
    rw [hX, hY, e1, e2]
    exact ⟨s1, s2, s3, s4⟩
  -- the family of edges
  have hstand : ∀ b : Fin (R + 1), StandingF X Y (slot (Jv b) (Kv b))
      (slot (Jv (b + B)) (Kv (b + B))) u u 0 := fun b => (hband b (b + B)).1
  have hint : ∀ b : Fin (R + 1), ∀ z ∈ slot (Jv b) (Kv b) \ slot (Jv (b + B)) (Kv (b + B)) ∪
      slot (Jv (b + B)) (Kv (b + B)) \ slot (Jv b) (Kv b), 0 < z ∧ z < u :=
    fun b => (hband b (b + B)).2.1
  obtain ⟨F, hFfeas, hF⟩ := top_unit_family hR P v ρ κ' hSv hρ hκ ML
  obtain ⟨hr, hneg, hExnz, H⟩ := graph_literal_scaled_ex (⟨0⟩ : Nonempty (Fin (R + 1)))
    hstand hint F hFfeas
  obtain ⟨BS, hU⟩ := hF hr hneg hExnz
  have htr := (hfr RF (loS hr u) xS hU).2
  have hslot_card : ∀ a b : ℕ, (slot (Jv a) (Kv a)).card = (slot (Jv b) (Kv b)).card := by
    have key : ∀ a : ℕ, (slot (Jv a) (Kv a)).card + X.card = κ + 1 := fun a => by
      obtain ⟨-, -, e1, -, -, -, -, -⟩ := band_standing (hok 0) (hok a) hu1 (hdZ 0 a)
      have c := Finset.card_sdiff_add_card_inter (allRows (Jv a)) (allCols (Kv a))
      have hc : (allRows (Jv a)).card = κ + 1 := by
        unfold allRows
        rw [Finset.card_image_of_injective _ (fun x y h => (hok a).J_anti.injective
          (by exact_mod_cast h))]
        simp
      rw [hX, e1]
      unfold slot
      omega
    intro a b
    have := key a
    have := key b
    omega
  have hrowsE : ∀ b : ℕ, X ∪ slot (Jv b) (Kv b) = bandRows Jv b := fun b => (hband b b).2.2.1
  have hcolsE : ∀ b : ℕ, Y ∪ slot (Jv b) (Kv b) = bandCols Kv b := fun b => (hband b b).2.2.2
  have hcontact : ∀ k : Fin (R + 1), ContactData (fun d => nu⁻¹ * hSeries hr d)
      (X ∪ slot (Jv k) (Kv k)) (X ∪ slot (Jv (k + B)) (Kv (k + B)))
      (Y ∪ slot (Jv k) (Kv k)) (Y ∪ slot (Jv (k + B)) (Kv (k + B))) u 0
      (bandR hr u Jv Kv k) (bandL hr u Jv Kv k) (bandR hr u Jv Kv (k + B))
      (bandL hr u Jv Kv (k + B)) := fun k => by
    rw [hrowsE, hrowsE, hcolsE, hcolsE]
    exact band_contactData BS (by omega) (by omega)
  have hlit : ∀ k : Fin (R + 1), slot (Jv k) (Kv k) = slot (Jv (k + B)) (Kv (k + B)) := by
    refine H nu⁻¹ (inv_ne_zero nu_ne_zero) (fun k => bandR hr u Jv Kv k)
      (fun k => bandL hr u Jv Kv k) (fun k => bandR hr u Jv Kv (k + B))
      (fun k => bandL hr u Jv Kv (k + B)) hcontact ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
    have hrg : u ≤ r * g := by
      have : g ≤ r * g := Nat.le_mul_of_pos_left g (by omega)
      omega
    rcases hlam with rfl | rfl | rfl
    · left
      have es : ∑ b ∈ range (R + 1), edgeCurrent hr u Jv Kv B b
          ((((r * g : ℕ) : ℚ) : HF) - ((u : ℤ) : HF)) = 0 :=
        edge_sum_of_trace BS hB1 hR1 hRL (some ((r * g : ℕ) : ℚ)) htr
      refine ⟨((r * g : ℕ) : ℤ) - u, by omega, ?_⟩
      rw [Finset.sum_range] at es
      simp only [hrowsE, hcolsE]
      convert es using 3 with k
      simp only [edgeCurrent]
      unfold hsc
      haveI : CharZero HF :=
        charZero_of_injective_algebraMap (R := ℝ) (A := HF) (algebraMap ℝ HF).injective
      push_cast
      ring
    · right; left
      have es : ∑ b ∈ range (R + 1), edgeCurrent hr u Jv Kv B b
          (((-((r * g : ℕ) : ℚ) : ℚ) : HF) - ((u : ℤ) : HF)) = 0 :=
        edge_sum_of_trace BS hB1 hR1 hRL (some (-((r * g : ℕ) : ℚ))) htr
      refine ⟨((r * g : ℕ) : ℤ), by omega, fun k => ?_, ?_⟩
      · simp only [hrowsE, hcolsE]
        exact (self_kernel_phys BS (a := k) (by omega)).trans
          (self_kernel_phys BS (a := k + B) (by omega)).symm
      · rw [Finset.sum_range] at es
        simp only [hrowsE, hcolsE]
        convert es using 3 with k
        simp only [edgeCurrent]
        unfold hsc
        haveI : CharZero HF :=
          charZero_of_injective_algebraMap (R := ℝ) (A := HF) (algebraMap ℝ HF).injective
        push_cast
        ring
    · right; right
      have es : ∑ b ∈ range (R + 1), edgeHall hr u Jv Kv B b = 0 :=
        edge_sum_of_trace BS hB1 hR1 hRL none htr
      refine ⟨fun k => hslot_card k (k + B), ?_⟩
      rw [Finset.sum_range] at es
      simp only [hrowsE, hcolsE]
      exact es
  have hedge : ∀ i, i + B ≤ L → slot (Jv (i + B)) (Kv (i + B)) = slot (Jv i) (Kv i) :=
    fun i hi => (hlit ⟨i, by omega⟩).symm
  have hper : ∀ i, i + A ≤ L → slot (Jv (i + A)) (Kv (i + A)) = slot (Jv i) (Kv i) := fun i hi => by
    obtain ⟨h1, h2⟩ := reader_band_per hR P v ρ κ' hSv hρ hκ ML i hi
    unfold slot; rw [h1, h2]
  intro i hi
  have hA0 : 0 < A := by have := hR.A_two; omega
  have hAB : A + B ≤ L + 1 := by omega
  exact literal_mark_slots (fun i => slot (Jv i) (Kv i)) hA0 hR.coprime hAB hper hedge i hi

end SkewRibbonPeriod
