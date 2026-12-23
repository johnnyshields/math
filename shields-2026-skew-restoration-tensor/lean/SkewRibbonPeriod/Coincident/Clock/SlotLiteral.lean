-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SlotLiteral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SlotLiteral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SlotLiteral.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Literal

/-!
# The reader source: indicator differences and periodic slots of the bands

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "per-side height periodicity gives a common literal
zero-free core", "The original row chart gives the full `A`-periodicity of this slot word".

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Matrix SkewGluing PoleOrder

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

theorem mem_image_xi_iff {n : ℕ} (P : Profile n) (ρ : Fin (n + 1) → ℕ) (hρ : ∀ i, P.xi i = ρ i)
    (x : ℕ) : ((x : ℤ) ∈ Finset.univ.image P.xi) ↔ ∃ i, ρ i = x := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, hρ]
  constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by exact_mod_cast hi⟩

theorem mem_image_zeta_iff {n : ℕ} (P : Profile n) (κ' : Fin (n + 1) → ℕ)
    (hκ : ∀ i, P.zeta i = κ' i) (x : ℕ) : ((x : ℤ) ∈ Finset.univ.image P.zeta) ↔ ∃ i, κ' i = x := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, hκ]
  constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by exact_mod_cast hi⟩

/-- The heights of the beta lists of a reader source are periodic in the interior. -/
theorem reader_hper (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n) (v : ℤ × ℤ)
    (ρ κ' : Fin (n + 1) → ℕ) (hSv : S = translate v P.cells) (hρ : ∀ i, P.xi i = ρ i)
    (hκ : ∀ j, P.zeta j = κ' j) :
    ∀ t, u < t → t + g < L * g → hgtN ρ κ' (t + g) = hgtN ρ κ' t := by
  have hρN : ρ = natXi P := funext fun i => by
    have := natXi_eq P i; rw [hρ] at this; exact_mod_cast this
  have hκN : κ' = natZeta P := funext fun i => by
    have := natZeta_eq P i; rw [hκ] at this; exact_mod_cast this
  obtain ⟨-, -, -, hper, -⟩ := hR.heights
  intro t h1 h2
  have hsp : span S = L * g + u := hR.span_eq
  rw [hρN, hκN, source_hgt' hSv (t := t + g) (by omega), source_hgt' hSv (t := t) (by omega)]
  have := hper t h1 (by rw [hR.span_div]; exact h2)
  rw [← this]


/-- **The indicator differences of all bands agree.** -/
theorem reader_hd (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n) (v : ℤ × ℤ)
    (ρ κ' : Fin (n + 1) → ℕ) (hSv : S = translate v P.cells) (hρ : ∀ i, P.xi i = ρ i)
    (hκ : ∀ j, P.zeta j = κ' j) {φ : Lambda} {τ κ : ℕ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ}
    (ML : MarkedLists A L g u P φ τ κ Jv Kv) :
    ∀ a a' : ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ u →
      ind (allCols (Kv a)) (k : ℤ) - ind (allRows (Jv a)) (k : ℤ) =
        ind (allCols (Kv a')) (k : ℤ) - ind (allRows (Jv a')) (k : ℤ) := by
  have hA1 : 1 ≤ A := by have := hR.A_two; omega
  have hAL : A < L := by rw [hR.L_eq]; have := hR.outer_two; have := hR.A_two; nlinarith
  have hρinj : Function.Injective ρ := fun i i' h =>
    P.xi_strictAnti.injective (by rw [hρ, hρ, h])
  have hκinj : Function.Injective κ' := fun i i' h =>
    P.zeta_strictAnti.injective (by rw [hκ, hκ, h])
  have key := ind_diff_internal (Jv := Jv) (Kv := Kv) (g := g) (L := L) (u := u) ρ κ' hρinj hκinj
    hR.width_lt (reader_hper hR P v ρ κ' hSv hρ hκ)
    (fun c h1 h2 d hd => by
      rw [← mem_image_xi_iff P ρ hρ]; exact (ML.mem_mid c h1 h2 d hd).1)
    (fun c h1 h2 d hd => by
      rw [← mem_image_zeta_iff P κ' hκ]; exact (ML.mem_mid c h1 h2 d hd).2)
  have hint := BandLists.capBand_internal hA1 hAL
  intro a a' k hk hku
  rw [(ML.cap a).1, (ML.cap a).2, (ML.cap a').1, (ML.cap a').2]
  rcases le_total (BandLists.capBand A L a) (BandLists.capBand A L a') with h | h
  · exact key _ _ (hint a).1 h (hint a').2 k hk hku
  · exact (key _ _ (hint a').1 h (hint a).2 k hk hku).symm


theorem allRows_eq_of_iff {κ u : ℕ} {J J' : Fin (κ + 1) → ℕ} (hJ : ∀ t, J t ≤ u)
    (hJ' : ∀ t, J' t ≤ u) (h : ∀ d, d ≤ u → ((∃ t, J t = d) ↔ ∃ t, J' t = d)) :
    allRows J = allRows J' := by
  ext x
  rw [mem_allRows, mem_allRows]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := (h (J t) (hJ t)).mp ⟨t, rfl⟩
    exact ⟨t', by rw [ht']⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := (h (J' t) (hJ' t)).mpr ⟨t, rfl⟩
    exact ⟨t', by rw [ht']⟩

theorem ite_one_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then (1 : ℤ) else 0) = if q then 1 else 0) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem allCols_eq_of_iff' {κ u : ℕ} {K K' : Fin (κ + 1) → ℕ} (hK : ∀ t, K t ≤ u)
    (hK' : ∀ t, K' t ≤ u) (h : ∀ d, d ≤ u → ((∃ t, K t = d) ↔ ∃ t, K' t = d)) :
    allCols K = allCols K' := by
  ext x
  rw [mem_allCols, mem_allCols]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := (h (K t) (hK t)).mp ⟨t, rfl⟩
    exact ⟨t', by rw [ht']⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := (h (K' t) (hK' t)).mpr ⟨t, rfl⟩
    exact ⟨t', by rw [ht']⟩

theorem word_iff_zeta {n : ℕ} (P : Profile n) (v : ℤ × ℤ) (κ' : Fin (n + 1) → ℕ)
    (hκ : ∀ j, P.zeta j = κ' j) {k : ℕ} (h1 : 1 ≤ k) (h2 : (k : ℤ) < P.xi 0) :
    wordA (translate v P.cells) (k : ℤ) = if ∃ j, κ' j = k then 1 else 0 := by
  rw [wordA_translate P.isConnectedSkew_cells v (by exact_mod_cast h1)
    (by rw [Profile.span_cells]; exact h2), wordA_cells_eq P (by exact_mod_cast h1) h2]
  congr 1
  apply propext
  simp only [hκ]
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by exact_mod_cast hj⟩

theorem word_iff_xi {n : ℕ} (P : Profile n) (v : ℤ × ℤ) (ρ : Fin (n + 1) → ℕ)
    (hρ : ∀ j, P.xi j = ρ j) {k : ℕ} (h1 : 1 ≤ k) (h2 : (k : ℤ) < P.xi 0) :
    wordB (translate v P.cells) (k : ℤ) = if ∃ j, ρ j = k then 1 else 0 := by
  rw [wordB_translate P.isConnectedSkew_cells v (by exact_mod_cast h1)
    (by rw [Profile.span_cells]; exact h2), wordB_cells_eq P (by exact_mod_cast h1) h2]
  congr 1
  apply propext
  simp only [hρ]
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by exact_mod_cast hj⟩


/-- **The rows and columns of the bands are `A`-periodic.** -/
theorem reader_band_per (hR : ReaderData S χ A B g u m j k L r) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (ρ κ' : Fin (n + 1) → ℕ) (hSv : S = translate v P.cells)
    (hρ : ∀ i, P.xi i = ρ i) (hκ : ∀ j, P.zeta j = κ' j) {φ : Lambda} {τ κ : ℕ}
    {Jv Kv : ℕ → Fin (κ + 1) → ℕ} (ML : MarkedLists A L g u P φ τ κ Jv Kv) :
    ∀ i, i + A ≤ L → allRows (Jv (i + A)) = allRows (Jv i) ∧
      allCols (Kv (i + A)) = allCols (Kv i) := by
  have hA1 : 1 ≤ A := by have := hR.A_two; omega
  have hug := hR.width_lt
  have hg : 0 < g := by omega
  have hJle : ∀ a t, Jv a t ≤ u := ML.J_le
  have hKle : ∀ a t, Kv a t ≤ u := fun a t => by
    have := ML.K_lt a t; have := ML.J_le a t; omega
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    rw [← hR.span_eq, hSv, span_translate, Profile.span_cells]
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · have e1 := (ML.cap 0).1
    have e2 := (ML.cap 0).2
    have : BandLists.capBand A L 0 = A := by unfold BandLists.capBand; simp
    rw [this] at e1 e2
    rw [zero_add, e1, e2]; exact ⟨rfl, rfl⟩
  · rcases Nat.lt_or_ge (i + A) L with hlt | hge
    · -- an internal window
      have hper : ∀ d, d ≤ u → ((∃ j, κ' j = (i + A) * g + d) ↔ ∃ j, κ' j = i * g + d) ∧
          ((∃ j, ρ j = (i + A) * g + d) ↔ ∃ j, ρ j = i * g + d) := fun d hd => by
        have hk1 : u < i * g + d := by
          have : g ≤ i * g := Nat.le_mul_of_pos_left g hi1
          omega
        have hk2 : i * g + d + A * g < L * g := by
          have h1 : (i + A + 1) * g ≤ L * g := Nat.mul_le_mul_right g hlt
          rw [Nat.add_mul, Nat.add_mul, one_mul] at h1
          omega
        have hk3 : ((i * g + d : ℕ) : ℤ) < P.xi 0 := by
          rw [hsp]; exact_mod_cast (by omega : i * g + d < L * g + u)
        have hk4 : (((i + A) * g + d : ℕ) : ℤ) < P.xi 0 := by
          rw [hsp]; exact_mod_cast (by
            have h1 : (i + A + 1) * g ≤ L * g := Nat.mul_le_mul_right g hlt
            rw [Nat.add_mul, one_mul] at h1
            omega)
        have e : i * g + d + A * g = (i + A) * g + d := by ring
        have hA := hR.perA (i * g + d) hk1 hk2
        have hB := hR.perB (i * g + d) hk1 hk2
        rw [hSv, e] at hA hB
        rw [word_iff_zeta P v κ' hκ (by omega) hk4, word_iff_zeta P v κ' hκ (by omega) hk3]
          at hA
        rw [word_iff_xi P v ρ hρ (by omega) hk4, word_iff_xi P v ρ hρ (by omega) hk3] at hB
        exact ⟨ite_one_iff hA, ite_one_iff hB⟩
      constructor
      · refine allRows_eq_of_iff (hJle _) (hJle _) fun d hd => ?_
        have h1 := (ML.mem_mid (i + A) (by omega) hlt d hd).1
        have h2 := (ML.mem_mid i hi1 (by omega) d hd).1
        rw [mem_image_xi_iff P ρ hρ] at h1 h2
        rw [← h1, ← h2]
        exact (hper d hd).2
      · refine allCols_eq_of_iff' (hKle _) (hKle _) fun d hd => ?_
        have h1 := (ML.mem_mid (i + A) (by omega) hlt d hd).2
        have h2 := (ML.mem_mid i hi1 (by omega) d hd).2
        rw [mem_image_zeta_iff P κ' hκ] at h1 h2
        rw [← h1, ← h2]
        exact (hper d hd).1
    · have hiL : i + A = L := by omega
      have e1 := (ML.cap (i + A)).1
      have e2 := (ML.cap (i + A)).2
      have : BandLists.capBand A L (i + A) = i := by
        unfold BandLists.capBand
        rw [if_neg (by omega), if_pos (by omega)]; omega
      rw [this] at e1 e2
      rw [e1, e2]; exact ⟨rfl, rfl⟩

end SkewRibbonPeriod
