/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsMarkPeriodic

/-!
# Head words at the grids of a high child

`PlacedPositiveComponent` describes a block of the mate's proper beta diagram with square cuts on
both sides; it does not mention the interior of the mate.  The head words at an occupied grid
follow once the mate's words on such a block are the carried inner's words.  That statement is
isolated as `CellsWindowWords`, and the occupied head words are derived from it.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction

/-- On a placed child of period-plus-width span, the mate's words at the interior positions are
the carried inner's words. -/
def CellsWindowWords (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → ∀ c : ℕ,
      PlacedPositiveComponent (chartBeta H) c (c + (ω.period.toNat + ω.width)) →
        ∀ k : ℕ, 0 < k → k < ω.period.toNat + ω.width →
          Xw H ((c + k : ℕ) : ℤ) = Xw ω.E (k : ℤ) ∧ Yw H ((c + k : ℕ) : ℤ) = Yw ω.E (k : ℤ)

/-- The same at the last position of the child. -/
def CellsWindowTop (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → ∀ c : ℕ,
      PlacedPositiveComponent (chartBeta H) c (c + (ω.period.toNat + ω.width)) →
        Xw H ((c + (ω.period.toNat + ω.width) : ℕ) : ℤ) = Xw ω.E ((ω.period.toNat + ω.width : ℕ) : ℤ) ∧
        Yw H ((c + (ω.period.toNat + ω.width) : ℕ) : ℤ) = Yw ω.E ((ω.period.toNat + ω.width : ℕ) : ℤ)

/-- The head words at the grids of a high child, from the words on the child's window and
the periodicity of the mark. -/
theorem cellsHeadsOccupied_of_window {n : ℕ} (hW : CellsWindowWords n) (hT : CellsWindowTop n) :
    CellsHeadsOccupied n := by
  intro F H χ hset ω hω hcen hw s t hph j hj1 hjM hocc r hr0 hrw
  have hωl := hω.1
  have hpZ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hωl.period_pos.le
  have hwZ : ω.widthZ = (ω.width : ℤ) := rfl
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
  have hrw' : r' ≤ ω.width := by omega
  have hwp : ω.width < ω.period.toNat := by
    have h1 : (ω.width : ℤ) < ω.period := hωl.2.2.1.2
    omega
  have hjp : ((j : ℤ) * ω.period + r') = ((j * ω.period.toNat + r' : ℕ) : ℤ) := by
    push_cast; rw [hpZ]
  show (_ ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period + (r' : ℤ)) = Xw ω.E (r' : ℤ)) ∧
    (_ ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period + (r' : ℤ)) = Yw ω.E (r' : ℤ))
  rw [hjp]
  obtain ⟨hχ, -, -, -, -⟩ := id hset
  have hq : 2 ≤ ω.period := by
    obtain ⟨hproper, -, -⟩ := id hχ
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by exact_mod_cast hproper.two_le_period
    rw [hproper.period_toNat] at hnat
    have : ω.period = χ.ω.period := hω.2.1
    rw [this]; exact hnat
  have hWne : ω.W.Nonempty := by
    by_contra hne
    have hW0 : ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
    omega
  obtain ⟨hphase⟩ : Nonempty (ω.IsPhases s t) := by
    rcases hph with ⟨hW0, -, -⟩ | ⟨-, hp⟩
    · exact absurd hW0 hWne.ne_empty
    · exact ⟨hp⟩
  have hper := fun {x : ℤ} (hx : 0 ≤ x) (hxw : x ≤ ω.widthZ) =>
    cells_mark_periodic ⟨hωl, hWne⟩ hphase hq hx hxw
  rcases hocc with hst | hst
  · -- a child starts at (j - 1) p: the head is at the end of its window
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hst
    have hjp' : (j' + 1) * ω.period.toNat + r' = j' * ω.period.toNat + (ω.period.toNat + r') := by
      ring
    rw [hjp']
    by_cases hlt : r' < ω.width
    · have hc := hW F H χ hset ω hω (j' * ω.period.toNat) hst (ω.period.toNat + r')
        (by omega) (by omega)
      have hx := hper (x := (r' : ℤ)) (by positivity) (by omega)
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · have := hx.1 hh
        rw [hc.1]; push_cast at this ⊢; rw [hpZ]; exact this
      · have := hx.2 hh
        rw [hc.2]; push_cast at this ⊢; rw [hpZ]; exact this
    · have hre : r' = ω.width := by omega
      have hc := hT F H χ hset ω hω (j' * ω.period.toNat) hst
      have hx := hper (x := (r' : ℤ)) (by positivity) (by omega)
      have e : j' * ω.period.toNat + (ω.period.toNat + r') =
          j' * ω.period.toNat + (ω.period.toNat + ω.width) := by rw [hre]
      rw [e]
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · have := hx.1 hh
        rw [hc.1]; push_cast at this ⊢; rw [hpZ, hre]; rw [← hre]; exact this
      · have := hx.2 hh
        rw [hc.2]; push_cast at this ⊢; rw [hpZ, hre]; rw [← hre]; exact this
  · have hc := hW F H χ hset ω hω (j * ω.period.toNat) hst r' (by exact_mod_cast hr0) (by omega)
    exact ⟨fun _ => hc.1, fun _ => hc.2⟩

/-- A block of the mate's proper beta diagram with square cuts on both sides, of span period
plus width, is an actual child: the mate's words on it are those of some actual interior
component carrying the source's whole.  `PlacedPositiveComponent` alone does not say this: it
describes any connected normalized block, and identifying the block with a child needs the
determinant factorization of the mate and primitive irreducibility. -/
def CellsPlacedIsChild (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → ∀ c : ℕ,
      PlacedPositiveComponent (chartBeta H) c (c + (ω.period.toNat + ω.width)) →
        ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur χ.ω.E ∧
          ∀ k : ℕ, 0 < k → k < ω.period.toNat + ω.width →
            Xw H ((c + k : ℕ) : ℤ) = Xw Y (k : ℤ) ∧ Yw H ((c + k : ℕ) : ℤ) = Yw Y (k : ℤ)

/-- The window words follow from the identification of placed blocks with actual children. -/
theorem cellsWindowWords_of_child {n : ℕ} (hC : CellsPlacedIsChild n) : CellsWindowWords n := by
  intro F H χ hset ω hω c hc k hk0 hkS
  obtain ⟨Y, hY, hYs, hw⟩ := hC F H χ hset ω hω c hc
  obtain ⟨hωl, hωp, hωw, Y', hY', hY's, hωE⟩ := id hω
  obtain ⟨hχ, hH, hs, hn, hk⟩ := id hset
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hq : 2 ≤ χ.ω.period := by
    have hpr : χ.IsProperLegal := ⟨hD, hD2, hE2, hω0⟩
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by exact_mod_cast hpr.two_le_period
    rw [hpr.period_toNat] at hnat
    exact hnat
  have hyy := hw k hk0 hkS
  have hspY : (span Y : ℤ) = χ.ω.period + χ.ω.widthZ := by
    have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
    rw [span_eq_of_cellSchur_eq hy hω0.1.1 hYs]
    exact hω0.1.span_eq
  have hpZ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hωl.period_pos.le
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hωw]
  have hceq := cells_child_words_eq hω0 hq hD hD2 hk.2 hk.1 hH hwhole hY hY' hYs hY's
    (k := (k : ℤ)) (by positivity) (by
      have : (span Y : ℤ) = ω.period + ω.widthZ := by rw [hspY, ← hωp, hwZ]
      have h3 : ((ω.period.toNat + ω.width : ℕ) : ℤ) = ω.period + ω.widthZ := by
        push_cast; rw [hpZ]; rfl
      omega)
  rw [hωE]
  exact ⟨hyy.1.trans hceq.1, hyy.2.trans hceq.2⟩

end SkewRestorationClock
