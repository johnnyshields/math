-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/Hybrid.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/Hybrid.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/Hybrid.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.ClockProps

/-!
# The antitranspose of a mixed template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Type and clock compatibility"
(`prop:clocks`: "on full flags this sends `(X, Y)` to `([0, N] ∖ Y, [0, N] ∖ X)`, and on a return
band `(I, C)` to `(K ∖ C, K ∖ I)`").

The cap lists of `AT S` are the complements in `K = [0, c]` of those of `S`, exchanged
(`Ucap_anti`, `Cplus_anti`, `Vcap_anti`, `Iminus_anti`).  For a mixed template of `S` the lists of
`AT S` are therefore a row frame above (`σ` a new cap row over the reference rows) and a column
frame below (`τ` removed from the lower cap rows): `hybrid_lists`.  Their cap heights are those of
the template (`hybrid_upper`, `hybrid_lower`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

section Anti

variable {S : Diagram} (hS : IsConnectedSkew S) {c : ℤ}

include hS

theorem Ucap_anti (hcN : c < (span S : ℤ)) (hc : 0 ≤ c) :
    Ucap (antitranspose S) c = Finset.Icc 0 c \ Cplus S c := by
  ext y
  rw [Ucap, Finset.mem_insert, mem_Iplus_anti hS hcN, Finset.mem_sdiff, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨⟨a, b⟩, d⟩)
    · exact ⟨⟨hc, le_rfl⟩, fun h => lt_irrefl _ (Cplus_range hcN.le h).2⟩
    · exact ⟨⟨a, b.le⟩, d⟩
  · rintro ⟨⟨a, b⟩, d⟩
    by_cases hy : y = c
    · exact Or.inl hy
    · exact Or.inr ⟨⟨a, lt_of_le_of_ne b hy⟩, d⟩

theorem Cplus_anti (hcN : c < (span S : ℤ)) (hc : 0 ≤ c) :
    Cplus (antitranspose S) c = Finset.Icc 0 c \ Ucap S c := by
  ext y
  rw [mem_Cplus_anti hS hcN, Ucap, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨a, b⟩, d⟩
    exact ⟨⟨a, b.le⟩, fun h => h.elim (fun e => by omega) d⟩
  · rintro ⟨⟨a, b⟩, d⟩
    exact ⟨⟨a, lt_of_le_of_ne b fun e => d (Or.inl e)⟩, fun h => d (Or.inr h)⟩

theorem Vcap_anti (hcN : c < (span S : ℤ)) (hc : 0 ≤ c) :
    Vcap (antitranspose S) c = Finset.Icc 0 c \ Iminus S c := by
  ext y
  rw [Vcap, Finset.mem_insert, mem_Cminus_anti hS hcN, Finset.mem_sdiff, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨⟨a, b⟩, d⟩)
    · exact ⟨⟨le_rfl, hc⟩, fun h => by have := Iminus_range h; omega⟩
    · exact ⟨⟨by omega, b⟩, d⟩
  · rintro ⟨⟨a, b⟩, d⟩
    by_cases hy : y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨⟨by omega, b⟩, d⟩

theorem Iminus_anti (hcN : c < (span S : ℤ)) (hc : 0 ≤ c) :
    Iminus (antitranspose S) c = Finset.Icc 0 c \ Vcap S c := by
  ext y
  rw [mem_Iminus_anti hS hcN, Vcap, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨a, b⟩, d⟩
    exact ⟨⟨by omega, b⟩, fun h => h.elim (fun e => by omega) d⟩
  · rintro ⟨⟨a, b⟩, d⟩
    exact ⟨⟨lt_of_le_of_ne a fun e => d (Or.inl e.symm), b⟩, fun h => d (Or.inr h)⟩

end Anti

section Counts

theorem card_filter_compl {c : ℤ} {B : Finset ℤ} (hB : ∀ x ∈ B, 0 ≤ x ∧ x ≤ c) (p : ℤ → Prop)
    [DecidablePred p] :
    ((Finset.Icc 0 c \ B).filter p).card + (B.filter p).card =
      ((Finset.Icc 0 c).filter p).card := by
  have e : (Finset.Icc 0 c \ B).filter p = (Finset.Icc 0 c).filter p \ B.filter p := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hsub : B.filter p ⊆ (Finset.Icc 0 c).filter p := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_Icc.mpr (hB x hx.1), hx.2⟩
  rw [e, Finset.card_sdiff_of_subset hsub, Nat.sub_add_cancel (Finset.card_le_card hsub)]

theorem card_gt_compl {c u : ℤ} {B : Finset ℤ} (hB : ∀ x ∈ B, 0 ≤ x ∧ x ≤ c) (hu0 : 0 ≤ u)
    (hu : u ≤ c) :
    (((Finset.Icc 0 c \ B).filter fun x => u < x).card : ℤ) =
      (c - u) - (B.filter fun x => u < x).card := by
  have h := card_filter_compl hB (fun x => u < x)
  have : (Finset.Icc 0 c).filter (fun x => u < x) = Finset.Ioc u c := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [this, Int.card_Ioc] at h
  have h' : (((Finset.Icc 0 c \ B).filter fun x => u < x).card : ℤ) +
      (B.filter fun x => u < x).card = (c - u).toNat := by exact_mod_cast h
  rw [Int.toNat_of_nonneg (by omega)] at h'
  omega

theorem card_le_compl {c u : ℤ} {B : Finset ℤ} (hB : ∀ x ∈ B, 0 ≤ x ∧ x ≤ c) (hu0 : 0 ≤ u)
    (hu : u ≤ c) :
    (((Finset.Icc 0 c \ B).filter fun x => x ≤ u).card : ℤ) =
      (u + 1) - (B.filter fun x => x ≤ u).card := by
  have h := card_filter_compl hB (fun x => x ≤ u)
  have : (Finset.Icc 0 c).filter (fun x => x ≤ u) = Finset.Icc 0 u := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [this, Int.card_Icc] at h
  have h' : (((Finset.Icc 0 c \ B).filter fun x => x ≤ u).card : ℤ) +
      (B.filter fun x => x ≤ u).card = (u + 1 - 0).toNat := by exact_mod_cast h
  rw [Int.toNat_of_nonneg (by omega)] at h'
  omega

end Counts


section HybridLists

open CapTemplate

variable {S : Diagram} (hS : IsConnectedSkew S) {r A g : ℕ} {σ τ : ℤ} {T : CapTemplate}

include hS

/-- **The antitranspose of a mixed template.**  If `T` is an actual mixed template of `S`, the cap
lists of `AT S` are a row frame above and a column frame below over the reference lists of `AT S`,
with the cap heights of `T`. -/
theorem hybrid_lists (d : ActualBase S r A g σ τ T) (hk : T.kind = .mixed) (hr0 : 0 < r)
    (hrN : (r : ℤ) < (span S : ℤ)) (hp : 1 ≤ ((A * g : ℕ) : ℤ))
    (hpc : 1 ≤ (span S : ℤ) - ((A * g : ℕ) : ℤ) - r) (hpc2 : ((A * g : ℕ) : ℤ) + r < (span S : ℤ)) :
    Ucap (antitranspose S) r = insert σ (refRowsOf (antitranspose S) ((A * g : ℕ) : ℤ) r) ∧
    Cplus (antitranspose S) r = refColsOf (antitranspose S) ((A * g : ℕ) : ℤ) r ∧
    Iminus (antitranspose S) r = (lowRowsOf (antitranspose S) ((A * g : ℕ) : ℤ) r).erase τ ∧
    Vcap (antitranspose S) r = lowColsOf (antitranspose S) ((A * g : ℕ) : ℤ) r ∧
    σ ∉ refRowsOf (antitranspose S) ((A * g : ℕ) : ℤ) r ∧
    τ ∈ lowRowsOf (antitranspose S) ((A * g : ℕ) : ℤ) r ∧ 0 ≤ σ ∧ σ ≤ r ∧ 0 ≤ τ ∧
    (∀ u : ℤ, 0 ≤ u → u < r →
      1 ≤ (((Ucap (antitranspose S) r).filter fun i => u < i).card : ℤ) -
        ((Cplus (antitranspose S) r).filter fun j => u < j).card) ∧
    (∀ u : ℤ, 0 ≤ u → u < r →
      1 ≤ (((Vcap (antitranspose S) r).filter fun j => j ≤ u).card : ℤ) -
        ((Iminus (antitranspose S) r).filter fun i => i ≤ u).card) := by
  have hcr : T.c = (r : ℤ) := d.hc
  have hr' : (0 : ℤ) ≤ r := by omega
  have hkr : T.kind ≠ .ordinaryRow := by rw [hk]; decide
  have hkc : T.kind ≠ .ordinaryColumn := by rw [hk]; decide
  have hUc : Ucap S r = refRowsOf S ((A * g : ℕ) : ℤ) r := by
    rw [← d.h1, capRows_of_ne hkr, d.e1]
  have hCc : Cplus S r = (refColsOf S ((A * g : ℕ) : ℤ) r).erase σ := by
    rw [← d.h2, capCols_of_ne hkr, d.e2, d.hσ]
  have hIc : Iminus S r = lowRowsOf S ((A * g : ℕ) : ℤ) r := by
    rw [← d.h3, lowCapRows_of_ne hkc, d.e3]
  have hVc : Vcap S r = insert τ (lowColsOf S ((A * g : ℕ) : ℤ) r) := by
    rw [← d.h4, lowCapCols_of_ne hkc, d.e4, d.hτ]
  have hσcol : σ ∈ refColsOf S ((A * g : ℕ) : ℤ) r := by
    have := d.hA.sigma_col hkr
    rw [d.e2, d.hσ] at this; exact this
  obtain ⟨hτlow, hτ0, hτc⟩ := d.hA.tau_row hkc
  rw [d.e4, d.hτ] at hτlow
  rw [d.hτ] at hτ0 hτc
  rw [d.hc] at hτc
  have hσr := refColsOf_range hσcol
  have hrefR : ∀ y, y ∈ refRowsOf (antitranspose S) ((A * g : ℕ) : ℤ) r ↔
      (0 ≤ y ∧ y ≤ r) ∧ y ∉ refColsOf S ((A * g : ℕ) : ℤ) r := fun y =>
    mem_refRowsOf_anti hS hp hpc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hσr.1, hσr.2, hτ0, ?_, ?_⟩
  · rw [Ucap_anti hS hrN hr', hCc]
    ext y
    rw [Finset.mem_insert, hrefR, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : y = σ
      · exact Or.inl hy
      · exact Or.inr ⟨h1, fun h => h2 ⟨hy, h⟩⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨⟨hσr.1, hσr.2⟩, fun h => h.1 rfl⟩
      · exact ⟨h1, fun h => h2 h.2⟩
  · rw [Cplus_anti hS hrN hr', hUc]
    ext y
    rw [Finset.mem_sdiff, Finset.mem_Icc, mem_refColsOf_anti hS hp hpc]
  · rw [Iminus_anti hS hrN hr', hVc]
    ext y
    rw [Finset.mem_erase, mem_lowRowsOf_anti hS hp hpc2, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (Or.inl h), h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, fun h => h.elim h1 h3⟩
  · rw [Vcap_anti hS hrN hr', hIc]
    ext y
    rw [mem_lowColsOf_anti hS hp hpc2, Finset.mem_sdiff, Finset.mem_Icc]
  · rw [hrefR]; exact fun h => h.2 hσcol
  · rw [mem_lowRowsOf_anti hS hp hpc2]
    exact ⟨⟨hτ0, hτc⟩, hτlow⟩
  · intro u hu0 hur
    have b1 : ∀ x ∈ Ucap S r, 0 ≤ x ∧ x ≤ (r : ℤ) := fun x hx => by
      have := capRows_range d.hA.up (d.h1.symm ▸ hx : x ∈ T.capRows)
      rw [hcr] at this; exact this
    have b2 : ∀ x ∈ Cplus S r, 0 ≤ x ∧ x ≤ (r : ℤ) := fun x hx => by
      have := capCols_range (d.h2.symm ▸ hx : x ∈ T.capCols)
      rw [hcr] at this; exact this
    rw [Ucap_anti hS hrN hr', Cplus_anti hS hrN hr', card_gt_compl b2 hu0 hur.le,
      card_gt_compl b1 hu0 hur.le]
    have := d.hU u hu0 (by rw [hcr]; exact hur)
    unfold CapTemplate.upperHeight at this
    rw [d.h1, d.h2] at this
    omega
  · intro u hu0 hur
    have b1 : ∀ x ∈ Iminus S r, 0 ≤ x ∧ x ≤ (r : ℤ) := fun x hx => by
      have := Iminus_range hx
      exact ⟨by omega, this.2⟩
    have b2 : ∀ x ∈ Vcap S r, 0 ≤ x ∧ x ≤ (r : ℤ) := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact ⟨le_rfl, hr'⟩
      · have := Cminus_range h
        exact ⟨by omega, this.2⟩
    rw [Vcap_anti hS hrN hr', Iminus_anti hS hrN hr', card_le_compl b1 hu0 hur.le,
      card_le_compl b2 hu0 hur.le]
    have := d.hL u hu0 (by rw [hcr]; exact hur)
    unfold CapTemplate.lowerHeight at this
    rw [d.h3, d.h4] at this
    omega

end HybridLists

end SkewRibbonPeriod
