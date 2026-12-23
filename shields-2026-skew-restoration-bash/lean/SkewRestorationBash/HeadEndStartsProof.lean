/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.HeadEndR1
import SkewRestorationBash.CapHeadSuffixOfHeadEnd

/-!
# The head-end statements `R1` and `R2` for the first reading

For `F = ω.compose D` with the grid cuts before `p`, before `p + w + 1` and before `M p`, the starts
`L` of `F` satisfy `HeadEndStartsAt`: a head start whose block ends before the window end is an end
start (`head_start_to_end`), and an end start with no head partner lies above every head start.  For
the latter, a head start `y' ≥ y_e` either has its block before the window end, where equal heights
through its block force the partner (`head_start_delta_zero`, `end_start_to_head`), or is the top
start `y' = w - B`; there the end block either has no cut before the position `y'`, so the end
height is at least two against the head height one, or ends before it, where a negative height
difference at `y_e + B` persists.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

theorem head_end_starts_first {N : ℕ} {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D) (hF : IsConnectedSkew (ω.compose D))
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cH : HasPhysicalSquareCutBefore (ω.compose D) (ω.period.toNat + ω.width + 1))
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat))
    (hB0 : 0 < CornerGluing.span B) :
    HeadEndStartsAt (ω.period : ℤ) (ω.width : ℤ) (CornerGluing.span B : ℤ)
      ((span D * ω.period.toNat : ℕ) : ℤ)
      (selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hwpos := hω.width_pos
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp0
  have hMp2 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hwle : ω.width + 1 ≤ ω.period.toNat := by
    have : (ω.width : ℤ) + 1 ≤ ω.period := by unfold MarkedInner.widthZ at hwlt; omega
    omega
  have hcp := cut_height_one hF hp0 (by omega) cp
  have hcM := cut_height_one hF hMp (by omega) cM
  have hanti := end_head_height_antitone hω hp2 hph hD hMD hcp hcM
  let R : NoTailRead N := oneTailOriginalRead (ω.compose D) hF hNF false
  have hF' : IsConnectedSkew R.diagram := hF
  have hspN : span (ω.compose D) = N + 1 := hNF
  have hspR : span R.diagram = N + 1 := hNF
  -- integer-to-natural conversions
  have hint : ∀ a : ℤ, ω.period.toNat ≤ a → ∃ y : ℕ, a = ((ω.period.toNat + y : ℕ) : ℤ) :=
    fun a ha => ⟨(a - ω.period.toNat).toNat, by omega⟩
  have hint2 : ∀ a : ℤ, ((span D * ω.period.toNat : ℕ) : ℤ) ≤ a →
      ∃ y : ℕ, a = ((span D * ω.period.toNat + y : ℕ) : ℤ) :=
    fun a ha => ⟨(a - ((span D * ω.period.toNat : ℕ) : ℤ)).toNat, by omega⟩
  constructor
  · intro a ha hpa hab
    obtain ⟨y, rfl⟩ := hint a (by omega)
    have hyB : y + CornerGluing.span B + 1 ≤ ω.width := by
      push_cast at hab; omega
    have := head_start_to_end hω hp2 hph hD hMD hF hNF hN cp cM (hB := hB) (y := y) ha hyB
    have e : ((ω.period.toNat + y : ℕ) : ℤ) + (((span D * ω.period.toNat : ℕ) : ℤ) - ω.period) =
        ((span D * ω.period.toNat + y : ℕ) : ℤ) := by
      push_cast; rw [hpZ]; ring
    rw [e]; exact this
  · intro a ha hMa hnp a' ha' hpa' hhi'
    obtain ⟨ye, rfl⟩ := hint2 a hMa
    obtain ⟨y', rfl⟩ := hint a' (by omega)
    have hpe : ((ω.period.toNat + ye : ℕ) : ℤ) ∉ selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) := by
      intro hh
      apply hnp
      have e : ((span D * ω.period.toNat + ye : ℕ) : ℤ) - (((span D * ω.period.toNat : ℕ) : ℤ) -
          ω.period) = ((ω.period.toNat + ye : ℕ) : ℤ) := by push_cast; rw [hpZ]; ring
      rw [e]; exact hh
    -- the end block ends inside the window
    obtain ⟨i, j, hia, hi0, hja, -⟩ := selected_start_placed_span R hF' ha
    have hjN := j.isLt
    have hyeB : ye + CornerGluing.span B + 1 ≤ ω.width := by
      push_cast at hia hja; omega
    -- the head block ends inside the window
    have hbl := selected_start_cut_iff R hF' ha' cH
    have hy'B : y' + CornerGluing.span B ≤ ω.width := by
      push_cast at hbl hhi'
      have := hbl.mp (by omega); omega
    by_contra hge
    have hge' : ye ≤ y' := by push_cast at hge; omega
    rcases Nat.lt_or_ge (y' + CornerGluing.span B) ω.width with hlt | hge2
    · -- a block ending before the window end
      have hP2 := head_start_delta_zero hω hp2 hph hD hMD hF hNF hN cp cM (hB := hB) (y := y') ha'
        (by omega)
      exact hpe (end_start_to_head hω hp2 hph hD hMD hF hNF hN cp cM (hB := hB) (y := ye) ha hyeB
        (fun x hx => hP2 x (by omega)))
    · -- the top start
      have hytop : y' + CornerGluing.span B = ω.width := by omega
      obtain ⟨hcutq⟩ : Nonempty True := ⟨trivial⟩
      have hy'pos : 0 < y' := by omega
      -- the head cut before the top start
      obtain ⟨u, hu, -, hcu⟩ := start_cut_before R hF' ha'
      have hu' : u = ω.period.toNat + y' := by exact_mod_cast hu
      rw [hu'] at hcu
      have hhead1 := cut_height_one hF (L := ω.period.toNat + y') (by omega) (by omega) hcu
      have hw1 : y' - 1 < ω.width := by omega
      obtain ⟨hd0, hdm⟩ := hanti (y' - 1) (by unfold MarkedInner.widthZ; omega)
      have e1 : ω.period.toNat + (y' - 1) + 1 = ω.period.toNat + y' := by omega
      have hh1 : hwd (ω.compose D) ((ω.period.toNat + (y' - 1) : ℕ) : ℤ) = 1 := by
        have : ((ω.period.toNat + y' : ℕ) : ℤ) - 1 = ((ω.period.toNat + (y' - 1) : ℕ) : ℤ) := by
          push_cast; omega
        rw [← this]; exact hhead1
      have hpos := hwd_pos hF (k := ((span D * ω.period.toNat + (y' - 1) : ℕ) : ℤ))
        (by positivity) (by omega)
      by_cases hin : y' ≤ ye + CornerGluing.span B
      · -- no end cut before the position y'
        have hnocut : ¬ HasPhysicalSquareCutBefore R.diagram (span D * ω.period.toNat + y') := by
          intro hc
          have := selected_start_cut_iff R hF' ha hc
          push_cast at this; omega
        have hwh : hwd (ω.compose D) ((span D * ω.period.toNat + (y' - 1) : ℕ) : ℤ) ≠ 1 := by
          intro h1
          apply hnocut
          have e2 : span D * ω.period.toNat + y' = (span D * ω.period.toNat + (y' - 1)) + 1 := by omega
          rw [e2]
          exact (physical_square_cut_after_iff_word_height hF'
            (w := span D * ω.period.toNat + (y' - 1)) (by omega)).mpr h1
        omega
      · -- the end block ends before the position y'
        have hnp0 : ¬ (∀ y'' : ℕ, y'' ≤ ye + CornerGluing.span B →
            hwd (ω.compose D) ((span D * ω.period.toNat + y'' : ℕ) : ℤ) =
              hwd (ω.compose D) ((ω.period.toNat + y'' : ℕ) : ℤ)) := fun hh =>
          hpe (end_start_to_head hω hp2 hph hD hMD hF hNF hN cp cM (hB := hB) (y := ye) ha hyeB hh)
        push_neg at hnp0
        obtain ⟨z, hz, hzne⟩ := hnp0
        have hzw : (z : ℤ) < ω.widthZ := by unfold MarkedInner.widthZ; omega
        obtain ⟨hz0, -⟩ := hanti z hzw
        obtain ⟨hzy, hzm⟩ := hanti (ye + CornerGluing.span B) (by unfold MarkedInner.widthZ; omega)
        have h5 := hzm z hz
        have h6 := hdm (ye + CornerGluing.span B) (by omega)
        omega


/-- **`HeadEndStarts` for a legal nonempty mark and a connected outer.**  The second reading is the
first reading of the rotated mark composed with the rotated outer. -/
theorem ordinary_head_end_starts {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) : HeadEndStarts ω D := by
  intro N hF g P hP c hB0 hBw
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  have hwpos := hω.width_pos
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwle : ω.width < ω.period.toNat := g.hp
  have hp2 : 2 ≤ ω.period := by
    unfold MarkedInner.widthZ at hwpos; omega
  have hMD := g.hM
  have hMp : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hD0 : D.Nonempty := hD.2.1
  have hrc := SkewGluing.MarkedInner.rotate_compose hD0 ω
  have hpe : ∀ k, 0 < k → k ≤ span D → HasPhysicalSquareCutBefore (ω.compose D) (k * ω.period.toNat) :=
    fun k hk hk2 => g.cF.1 k hk hk2
  refine ⟨?_, ?_⟩
  · exact head_end_starts_first hω hp2 hph hD hMD hF g.hNF g.hN
      (by simpa using g.cF.1 1 one_pos (by omega))
      (by simpa [Nat.add_assoc] using g.cF.2 1 (by omega))
      (g.cF.1 (span D) (by omega) le_rfl) hB0
  · have hωr := hω.rotate
    have hphr := hω.isPhases_rotate hph
    have hDr : IsConnectedSkew (SkewGluing.rotate D) := isConnectedSkew_rotate hD
    have hspr : span (SkewGluing.rotate D) = span D := span_rotate
    have hFr : IsConnectedSkew (ω.rotate.compose (SkewGluing.rotate D)) := by
      rw [hrc]; exact isConnectedSkew_rotate hF
    have hNFr : span (ω.rotate.compose (SkewGluing.rotate D)) = N + 1 := by
      rw [hrc, span_rotate]; exact g.hNF
    have cFr : OrdinaryRibbonGridCuts (ω.rotate.compose (SkewGluing.rotate D)) (span D)
        ω.period.toNat ω.width := by rw [hrc]; exact g.cFr
    rw [← hrc]
    have hp2r : 2 ≤ ω.rotate.period := hp2
    have hpr : ω.rotate.period = ω.period := rfl
    have hwr : ω.rotate.width = ω.width := MarkedInner.width_rotate ω
    have cp1 : HasPhysicalSquareCutBefore (ω.rotate.compose (SkewGluing.rotate D))
        ω.rotate.period.toNat := by
      have := cFr.1 1 one_pos (by omega)
      rwa [one_mul] at this
    have cH1 : HasPhysicalSquareCutBefore (ω.rotate.compose (SkewGluing.rotate D))
        (ω.rotate.period.toNat + ω.rotate.width + 1) := by
      have := cFr.2 1 (by omega)
      rw [one_mul] at this
      rw [hwr]; exact this
    have cM1 : HasPhysicalSquareCutBefore (ω.rotate.compose (SkewGluing.rotate D))
        (span (SkewGluing.rotate D) * ω.rotate.period.toNat) := by
      rw [hspr]; exact cFr.1 (span D) (by omega) le_rfl
    have hN1 : N + 1 = span (SkewGluing.rotate D) * ω.rotate.period.toNat + ω.rotate.width := by
      rw [hspr, hwr]; exact g.hN
    have := head_end_starts_first (ω := ω.rotate) (D := SkewGluing.rotate D) (s := _) (t := _)
      hωr hp2r hphr hDr (by rw [hspr]; exact hMD) hFr (B := P) (hB := hP)
      hNFr hN1 cp1 cH1 cM1 hB0
    rw [hspr, hpr, hwr] at this
    exact this

/-- **The cap-head relation of the source for a legal nonempty mark and a connected outer.** -/
theorem ordinary_cap_head_suffix {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) : OrdinaryCapHeadSuffix ω D :=
  ordinary_cap_head_suffix_of_head_end (ordinary_head_end_starts hω hD)

end SkewRestorationBash
