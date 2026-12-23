-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Synchronization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Synchronization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Synchronization.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.SlotsLiteral

/-!
# The synchronization of the boundary words from the literal slots and the private records

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "All private records therefore have period `B` in band
indices; the original `A` period and its full finite range synchronize them as well."

`PrivateSync` is the statement of the unmasked-scalar step: with the marked slots literal
(`marked_slots_literal`), the private records of band `c` and band `c + B` agree for every
`c + B < L`.  `clockSynchronization_of_private` derives `ClockSynchronization` from it: marked
positions are periodic because all marked windows coincide, and private positions are periodic by
`PrivateSync`.

**Differs from the paper's route.**  The unmasked-scalar step (the splices, the contact currents
`K_c`, `B_c`, their coherent limits and the contact rigidity) is isolated as `PrivateSync`; it is
proved in `PrivateProof` (`privateSync`), which also gives `clockSynchronization`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts SkewGluing

/-- **The private records have period `B`.**  Under the reader data and a clock equation, with the
band lists of `marked_slots_literal` and literal marked slots, the private records of band `c`
and of band `c + B` agree. -/
def PrivateSync : Prop :=
  ∀ (S : Diagram) (χ : Chart) (A B g u m j k L r : ℕ), ReaderData S χ A B g u m j k L r →
    ClockEquation S B g r →
    ∀ (n : ℕ) (P : Profile n) (v : ℤ × ℤ) (ρ κ' : Fin (n + 1) → ℕ) (φ : Lambda) (τ κ : ℕ)
      (Jv Kv : ℕ → Fin (κ + 1) → ℕ), S = translate v P.cells → (∀ i, P.xi i = ρ i) →
      (∀ j, P.zeta j = κ' j) → MarkedLists A L g u P φ τ κ Jv Kv →
      (∀ i ≤ L, slot (Jv i) (Kv i) = slot (Jv 0) (Kv 0)) →
      ∀ c, c + B < L → ∀ d, u < d → d < g →
        ((∃ i, ρ i = c * g + d) ↔ ∃ i, ρ i = (c + B) * g + d) ∧
        ((∃ j, κ' j = c * g + d) ↔ ∃ j, κ' j = (c + B) * g + d)

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

/-- Literal marked slots make all the marked windows coincide. -/
theorem windows_eq_of_slots (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (ρ κ' : Fin (n + 1) → ℕ) (hSv : S = translate v P.cells)
    (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ j, P.zeta j = κ' j) {φ : Lambda} {τ κ : ℕ}
    {Jv Kv : ℕ → Fin (κ + 1) → ℕ} (ML : MarkedLists A L g u P φ τ κ Jv Kv)
    (hlit : ∀ i ≤ L, slot (Jv i) (Kv i) = slot (Jv 0) (Kv 0)) {a a' : ℕ} (ha : a ≤ L)
    (ha' : a' ≤ L) :
    allRows (Jv a) = allRows (Jv a') ∧ allCols (Kv a) = allCols (Kv a') := by
  have hu1 : 1 ≤ u := by have := hR.width_two; omega
  have hok : ∀ a, BandOK u (Jv a) (Kv a) := fun a =>
    ⟨ML.J_anti a, ML.K_anti a, ML.K_lt a, ML.overlap a, ML.J_le a, ML.J_zero a, ML.K_last a⟩
  have hd := reader_hd hR P v ρ κ' hSv hρ hκ ML
  have hdZ : ∀ a a' : ℕ, ∀ k ∈ Ico 1 (u : ℤ), ind (allCols (Kv a)) k - ind (allRows (Jv a)) k =
      ind (allCols (Kv a')) k - ind (allRows (Jv a')) k := by
    intro a a' k hk
    obtain ⟨k0, rfl⟩ : ∃ k0 : ℕ, k = k0 := ⟨k.toNat, by have := (mem_Ico.mp hk).1; omega⟩
    have := mem_Ico.mp hk
    exact hd a a' k0 (by omega) (by omega)
  obtain ⟨-, -, e1, e2, s3, s4, s5, s6⟩ := band_standing (hok a) (hok a') hu1 (hdZ a a')
  have hs : slot (Jv a) (Kv a) = slot (Jv a') (Kv a') := (hlit a ha).trans (hlit a' ha').symm
  refine ⟨?_, ?_⟩
  · rw [← s3, ← s5, hs, e1]
  · rw [← s4, ← s6, hs, e2]

/-- **`ClockSynchronization` from the private records.** -/
theorem clockSynchronization_of_private (hP : PrivateSync) : ClockSynchronization := by
  intro S χ A B g u m j k L r hR hc
  obtain ⟨n, P, v, ρ, κ', φ, τ, κ, Jv, Kv, hSv, hρ, hκ, hph, ML, hlit⟩ := marked_slots_literal hR hc
  have hpriv := hP S χ A B g u m j k L r hR hc n P v ρ κ' φ τ κ Jv Kv hSv hρ hκ ML hlit
  have hug := hR.width_lt
  have hg : 0 < g := by omega
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    rw [← hR.span_eq, hSv, span_translate, Profile.span_cells]
  have hKle : ∀ a t, Kv a t ≤ u := fun a t => by
    have := ML.K_lt a t; have := ML.J_le a t; omega
  -- the common statement for the words
  have key : ∀ (k : ℕ), u < k → k + B * g < L * g →
      ((∃ i, ρ i = k) ↔ ∃ i, ρ i = k + B * g) ∧ ((∃ j, κ' j = k) ↔ ∃ j, κ' j = k + B * g) := by
    intro k hk1 hk2
    obtain ⟨c, d, hk, hm⟩ : ∃ c d, k = c * g + d ∧ d < g := by
      refine ⟨k / g, k % g, ?_, Nat.mod_lt k hg⟩
      have := Nat.div_add_mod k g; rw [mul_comm] at this; exact this.symm
    have e1 : k + B * g = (c + B) * g + d := by rw [hk]; ring
    have hcB : c + B < L := by
      by_contra hcon
      have h1 : L * g ≤ (c + B) * g := Nat.mul_le_mul_right g (by omega)
      have h2 := Nat.add_mul c B g
      omega
    rw [e1, hk]
    by_cases hdu : d ≤ u
    · have hc1 : 1 ≤ c := by
        by_contra h0
        have : c = 0 := by omega
        subst this
        omega
      have hcL : c < L := by omega
      obtain ⟨hr1, hc1'⟩ := windows_eq_of_slots hR P v ρ κ' hSv hρ hκ ML hlit (a := c)
        (a' := c + B) (by omega) (by omega)
      have mJ := (ML.mem_mid c hc1 hcL d hdu).1
      have mJ' := (ML.mem_mid (c + B) (by omega) hcB d hdu).1
      have mK := (ML.mem_mid c hc1 hcL d hdu).2
      have mK' := (ML.mem_mid (c + B) (by omega) hcB d hdu).2
      rw [mem_image_xi_iff P ρ hρ] at mJ mJ'
      rw [mem_image_zeta_iff P κ' hκ] at mK mK'
      have rJ : (∃ t, Jv c t = d) ↔ ∃ t, Jv (c + B) t = d := by
        have := congrArg (fun T => (d : ℤ) ∈ T) hr1
        simp only [mem_allRows, eq_iff_iff] at this
        constructor <;> rintro ⟨t, ht⟩
        · obtain ⟨t', ht'⟩ := this.mp ⟨t, by exact_mod_cast ht⟩
          exact ⟨t', by exact_mod_cast ht'⟩
        · obtain ⟨t', ht'⟩ := this.mpr ⟨t, by exact_mod_cast ht⟩
          exact ⟨t', by exact_mod_cast ht'⟩
      have rK : (∃ t, Kv c t = d) ↔ ∃ t, Kv (c + B) t = d := by
        have := congrArg (fun T => (d : ℤ) ∈ T) hc1'
        simp only [mem_allCols, eq_iff_iff] at this
        constructor <;> rintro ⟨t, ht⟩
        · obtain ⟨t', ht'⟩ := this.mp ⟨t, by exact_mod_cast ht⟩
          exact ⟨t', by exact_mod_cast ht'⟩
        · obtain ⟨t', ht'⟩ := this.mpr ⟨t, by exact_mod_cast ht⟩
          exact ⟨t', by exact_mod_cast ht'⟩
      exact ⟨mJ.trans (rJ.trans mJ'.symm), mK.trans (rK.trans mK'.symm)⟩
    · exact hpriv c hcB d (by omega) hm
  have hL1 : ∀ k : ℕ, u < k → k + B * g < L * g → (k : ℤ) < P.xi 0 := fun k h1 h2 => by
    rw [hsp]; exact_mod_cast (by
      have : B * g ≥ 0 := Nat.zero_le _
      omega)
  refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
  · rw [hSv]
    have hlt := hL1 k hk1 hk2
    have hlt' : ((k + B * g : ℕ) : ℤ) < P.xi 0 := by
      rw [hsp]; exact_mod_cast (by omega)
    rw [word_iff_zeta P v κ' hκ (by omega) hlt', word_iff_zeta P v κ' hκ (by omega) hlt]
    have := (key k hk1 hk2).2
    by_cases h : ∃ j, κ' j = k + B * g <;> by_cases h' : ∃ j, κ' j = k <;> simp_all
  · rw [hSv]
    have hlt := hL1 k hk1 hk2
    have hlt' : ((k + B * g : ℕ) : ℤ) < P.xi 0 := by
      rw [hsp]; exact_mod_cast (by omega)
    rw [word_iff_xi P v ρ hρ (by omega) hlt', word_iff_xi P v ρ hρ (by omega) hlt]
    have := (key k hk1 hk2).1
    by_cases h : ∃ j, ρ j = k + B * g <;> by_cases h' : ∃ j, ρ j = k <;> simp_all

end SkewRibbonPeriod
