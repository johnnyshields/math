-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/TwoSeamSame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/TwoSeamSame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/TwoSeamSame.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.TwoCoincidentSplit

/-!
# Seams of the same step direction carry equal classes

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, "At an original source seam, the horizontal step contributes class `B` and the
vertical step class `A`"): the source is the union of the copies `E + L(x)` of the inner over the
cells `x` of a ribbon outer, one per content, and the contents of the seam band `t A` meet the
copies of the cells `t - 1` and `t` alone.  The displacement between the two copies depends only
on the direction of the step `t`, so two seams of the same direction are translates of each other.

`coinFrame_seam_shift` is that translation on the contents of one seam band, and
`twoSeamStep_same` is the equality of the classes.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- **The window of a seam band is invariant under the displacement between two seams of the same
step direction.** -/
theorem coinFrame_seam_shift {S : Diagram} {χS : Chart} {A g u : ℕ}
    (hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) u (span χS.D)) (hug : u < g) {i1 i2 : ℕ}
    (hA : 0 < A) (hi1 : 1 ≤ i1) (hi1m : i1 < span χS.D) (hi2 : 1 ≤ i2) (hi2m : i2 < span χS.D)
    (hword : wordA χS.D (i1 : ℤ) = wordA χS.D (i2 : ℤ)) :
    ∃ v : ℤ × ℤ, content v = (((i2 * A) * g : ℕ) : ℤ) - (((i1 * A) * g : ℕ) : ℤ) ∧
      ∀ y : ℤ × ℤ, minContent S + (((i1 * A) * g : ℕ) : ℤ) - 1 ≤ content y →
      content y ≤ minContent S + (((i1 * A) * g : ℕ) : ℤ) + u → (y ∈ S ↔ y + v ∈ S) := by
  obtain ⟨⟨hD, -, hE2, hω⟩, ⟨t, hSt⟩, -⟩ := hcf.minimal
  have hord : ¬ χS.ω.case.IsMixed := by rw [hcf.case_a]; simp [AttachCase.IsMixed]
  have hDne : χS.D.Nonempty := hD.2.1
  have hDi : interior χS.D = ∅ := hcf.outer_ribbon
  have hp : χS.ω.period = ((A * g : ℕ) : ℤ) := hcf.period
  have hw : χS.ω.width = u := hcf.width
  have hg : 0 < g := by omega
  have hP0 : (0 : ℤ) ≤ ((A * g : ℕ) : ℤ) := by positivity
  -- the cells of the ribbon outer, one per content
  have hDc := isConnectedSkew_iff_diagonal.mp hD
  have hspan := span_eq_of_isConnectedSkew hD
  have hcell_mem : ∀ k, minContent χS.D ≤ k → k ≤ maxContent χS.D →
      (diagLo χS.D k, diagLo χS.D k + k) ∈ χS.D := fun k h1 h2 =>
    diagLo_mem (hDc.mem_contents_iff.mpr ⟨h1, h2⟩)
  have hcell_uniq : ∀ x ∈ χS.D, x = (diagLo χS.D (content x), diagLo χS.D (content x) + content x) := by
    rintro ⟨a, b⟩ hx
    have hk : content (a, b) ∈ contents χS.D := content_mem_contents hx
    have hs := diag_singleton_of_ribbon hD hDi hk
    have h1 := diagLo_le hx (k := content (a, b)) rfl
    have h2 := le_diagHi hx (k := content (a, b)) rfl
    have ha : a = diagLo χS.D (content (a, b)) := by omega
    have hb : b = a + content (a, b) := by simp [content]
    ext
    · exact ha
    · simp only; rw [← ha]; exact hb
  have hcont : ∀ k, content (diagLo χS.D k, diagLo χS.D k + k) = k := by
    intro k; simp [content]
  -- membership in the source
  have hmem : ∀ y, y ∈ S ↔ ∃ d ∈ χS.D, y - t - χS.ω.lat d ∈ χS.ω.E := by
    intro y
    rw [hSt, mem_translate]
    change y - t ∈ χS.ω.compose χS.D ↔ _
    rw [compose_of_ordinary hDne hord]
    simp only [origin_eq_lat hord, mem_translate]
  have hcz : ∀ (y : ℤ × ℤ) (d : ℤ × ℤ), content (y - t - χS.ω.lat d) =
      content y - content t - content d * χS.ω.period := by
    intro y d; rw [content_sub, content_sub, content_lat]
  set c0 := minContent χS.D with hc0
  set K := content t + c0 * χS.ω.period + minContent χS.ω.E with hK
  have hEne : χS.ω.E.Nonempty := Finset.card_pos.mp (by omega)
  have hp0 : (0 : ℤ) ≤ χS.ω.period := by rw [hp]; exact hP0
  have hc0max : c0 ≤ maxContent χS.D := by
    exact minContent_le (maxContent_mem hDne)
  have hmin : minContent S = K := by
    obtain ⟨i0, hi0⟩ := mem_contents_iff.mp (minContent_mem hEne)
    have heS : (i0, i0 + minContent χS.ω.E) + t + χS.ω.lat (diagLo χS.D c0, diagLo χS.D c0 + c0) ∈ S := by
      rw [hmem]
      refine ⟨_, hcell_mem c0 le_rfl hc0max, ?_⟩
      have e : (i0, i0 + minContent χS.ω.E) + t + χS.ω.lat (diagLo χS.D c0, diagLo χS.D c0 + c0) - t -
          χS.ω.lat (diagLo χS.D c0, diagLo χS.D c0 + c0) = (i0, i0 + minContent χS.ω.E) := by abel
      rw [e]; exact hi0
    apply minContent_eq_of
    · have := content_mem_contents heS
      rwa [content_add, content_add, content_lat, hcont,
        show content (i0, i0 + minContent χS.ω.E) = minContent χS.ω.E by simp [content],
        show minContent χS.ω.E + content t + c0 * χS.ω.period = K by rw [hK]; ring] at this
    · intro c hc
      obtain ⟨i', hi'⟩ := mem_contents_iff.mp hc
      obtain ⟨d, hd, hz⟩ := (hmem _).mp hi'
      have hb := (content_mem_E hω hz).1
      rw [hcz] at hb
      have hcd : c0 ≤ content d := minContent_le (content_mem_contents hd)
      have : c0 * χS.ω.period ≤ content d * χS.ω.period := mul_le_mul_of_nonneg_right hcd hp0
      have : content (i', i' + c) = c := by simp [content]
      linarith
  -- the source on the contents of two consecutive copies
  have hP : (0 : ℤ) < ((A * g : ℕ) : ℤ) := by positivity
  have hug' : (u : ℤ) + 1 ≤ g := by omega
  have hugP : (u : ℤ) < ((A * g : ℕ) : ℤ) := by
    have : (g : ℤ) ≤ (A : ℤ) * g := by nlinarith
    push_cast; linarith
  have hspanD : (span χS.D : ℤ) = maxContent χS.D - c0 + 1 := span_eq_of_isConnectedSkew hD
  have htwo : ∀ i : ℕ, 1 ≤ i → i < span χS.D → ∀ y : ℤ × ℤ,
      minContent S + (((i * A) * g : ℕ) : ℤ) - 1 ≤ content y →
      content y ≤ minContent S + (((i * A) * g : ℕ) : ℤ) + u →
      (y ∈ S ↔ y - t - χS.ω.lat (diagLo χS.D (c0 + (i : ℤ) - 1), diagLo χS.D (c0 + (i : ℤ) - 1) +
          (c0 + (i : ℤ) - 1)) ∈ χS.ω.E ∨
        y - t - χS.ω.lat (diagLo χS.D (c0 + (i : ℤ)), diagLo χS.D (c0 + (i : ℤ)) +
          (c0 + (i : ℤ))) ∈ χS.ω.E) := by
    intro i hi him y h1 h2
    rw [hmin] at h1 h2
    have hiP : (((i * A) * g : ℕ) : ℤ) = (i : ℤ) * ((A * g : ℕ) : ℤ) := by push_cast; ring
    have hK' : K = content t + c0 * ((A * g : ℕ) : ℤ) + minContent χS.ω.E := by rw [hK, hp]
    rw [hiP] at h1 h2
    constructor
    · intro hy
      obtain ⟨d, hd, hz⟩ := (hmem _).mp hy
      have hb := content_mem_E hω hz
      rw [hcz, hp, hw] at hb
      have hcd : c0 ≤ content d := minContent_le (content_mem_contents hd)
      have hlo : c0 + (i : ℤ) - 1 ≤ content d := by
        by_contra hcon
        have : content d + 1 ≤ c0 + (i : ℤ) - 1 := by omega
        have : (content d + 1 - c0 - i + 1) * ((A * g : ℕ) : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) hP.le
        nlinarith [hb.2, hugP, hK', h1]
      have hhi : content d ≤ c0 + (i : ℤ) := by
        by_contra hcon
        have : c0 + (i : ℤ) + 1 ≤ content d := by omega
        have : ((A * g : ℕ) : ℤ) ≤ (content d - c0 - i) * ((A * g : ℕ) : ℤ) :=
          le_mul_of_one_le_left hP.le (by omega)
        nlinarith [hb.1, hugP, hK', h2]
      have hdd := hcell_uniq d hd
      rcases (by omega : content d = c0 + (i : ℤ) - 1 ∨ content d = c0 + (i : ℤ)) with e | e
      · left; rw [e] at hdd; rw [← hdd]; exact hz
      · right; rw [e] at hdd; rw [← hdd]; exact hz
    · rintro (hz | hz)
      · exact (hmem _).mpr ⟨_, hcell_mem _ (by omega) (by omega), hz⟩
      · exact (hmem _).mpr ⟨_, hcell_mem _ (by omega) (by omega), hz⟩
  -- the lattice map on the cells of the outer
  have hord1 : χS.ω.ordSign = 1 := by
    unfold MarkedInner.ordSign; rw [if_neg (by rw [hcf.case_a]; decide)]
  have hlat : ∀ k : ℤ, χS.ω.lat (diagLo χS.D k, diagLo χS.D k + k) =
      k • χS.ω.v + (diagLo χS.D k) • eCell := by
    intro k
    unfold MarkedInner.lat
    rw [hcont, hord1]; simp
  have hwd : ∀ i : ℕ, wordA χS.D (i : ℤ) = diagLo χS.D (c0 + (i : ℤ) - 1) - diagLo χS.D (c0 + (i : ℤ)) := by
    intro i; unfold wordA bitA; rw [← hc0]
  have hwe := hword
  rw [hwd, hwd] at hwe
  refine ⟨χS.ω.lat (diagLo χS.D (c0 + (i2 : ℤ) - 1), diagLo χS.D (c0 + (i2 : ℤ) - 1) +
      (c0 + (i2 : ℤ) - 1)) -
    χS.ω.lat (diagLo χS.D (c0 + (i1 : ℤ) - 1), diagLo χS.D (c0 + (i1 : ℤ) - 1) +
      (c0 + (i1 : ℤ) - 1)), ?_, fun y h1 h2 => ?_⟩
  · rw [content_sub, content_lat, content_lat, hcont, hcont, hp]
    push_cast; ring
  · set V := χS.ω.lat (diagLo χS.D (c0 + (i2 : ℤ) - 1), diagLo χS.D (c0 + (i2 : ℤ) - 1) +
      (c0 + (i2 : ℤ) - 1)) -
      χS.ω.lat (diagLo χS.D (c0 + (i1 : ℤ) - 1), diagLo χS.D (c0 + (i1 : ℤ) - 1) +
      (c0 + (i1 : ℤ) - 1)) with hVdef
    have hVc : content V = (((i2 * A) * g : ℕ) : ℤ) - (((i1 * A) * g : ℕ) : ℤ) := by
      rw [hVdef, content_sub, content_lat, content_lat, hcont, hcont, hp]
      push_cast; ring
    have hV2 : χS.ω.lat (diagLo χS.D (c0 + (i2 : ℤ)), diagLo χS.D (c0 + (i2 : ℤ)) +
        (c0 + (i2 : ℤ))) - χS.ω.lat (diagLo χS.D (c0 + (i1 : ℤ)),
          diagLo χS.D (c0 + (i1 : ℤ)) + (c0 + (i1 : ℤ))) = V := by
      rw [hVdef, hlat, hlat, hlat, hlat]
      ext
      · simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, eCell]
        linear_combination (1 : ℤ) * hwe
      · simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, eCell]
        linear_combination (1 : ℤ) * hwe
    rw [htwo i1 hi1 hi1m y h1 h2, htwo i2 hi2 hi2m (y + V)
      (by rw [content_add, hVc]; linarith) (by rw [content_add, hVc]; linarith)]
    have e1 : y + V - t - χS.ω.lat (diagLo χS.D (c0 + (i2 : ℤ) - 1), diagLo χS.D (c0 + (i2 : ℤ) - 1) +
        (c0 + (i2 : ℤ) - 1)) = y - t - χS.ω.lat (diagLo χS.D (c0 + (i1 : ℤ) - 1),
          diagLo χS.D (c0 + (i1 : ℤ) - 1) + (c0 + (i1 : ℤ) - 1)) := by
      rw [hVdef]; abel
    have e2 : y + V - t - χS.ω.lat (diagLo χS.D (c0 + (i2 : ℤ)), diagLo χS.D (c0 + (i2 : ℤ)) +
        (c0 + (i2 : ℤ))) = y - t - χS.ω.lat (diagLo χS.D (c0 + (i1 : ℤ)),
          diagLo χS.D (c0 + (i1 : ℤ)) + (c0 + (i1 : ℤ))) := by
      rw [← hV2]; abel
    rw [e1, e2]

/-- **Two seams of the same step direction carry equal classes.** -/
theorem twoSeamStep_same {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {P Q S : Diagram} {κ ρ χS : Chart} {A B g : ℕ} (hyp : TwoBandHyp c P Q S κ ρ χS A B g)
    {t t' : ℕ} (ht : 1 ≤ t) (htm : t < span κ.D) (ht' : 1 ≤ t') (ht'm : t' < span κ.D)
    {C C' : Diagram} (hC : bandComponents S g κ.ω.width (t * A) = {C})
    (hC' : bandComponents S g κ.ω.width (t' * A) = {C'})
    (hw : wordA κ.D (t : ℤ) = wordA κ.D (t' : ℤ)) : cellSchur C = cellSchur C' := by
  obtain ⟨-, -, -, -, hSD, cf, hA, -, -, hug, -, -, -, -⟩ := hyp
  have hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) κ.ω.width (span χS.D) := by
    rw [hSD]; rw [← hA]; exact cf
  have hA0 : 0 < A := by
    have hp := cf.minimal.1.2.2.2.period_pos
    rw [cf.period] at hp
    change 0 < κ.period at hp
    rw [hA] at hp
    have : 0 < A * g := by exact_mod_cast hp
    exact Nat.pos_of_mul_pos_right this
  have hcf' := hcf
  obtain ⟨v, hv, h⟩ := coinFrame_seam_shift hcf' hug hA0 ht (by rw [hSD]; exact htm) ht'
    (by rw [hSD]; exact ht'm) (by rw [hSD]; exact hw)
  have hm : C ∈ bandComponents S g κ.ω.width (t * A) := by rw [hC]; exact mem_singleton_self _
  have := bandComponent_shift_local (i := t * A) (i' := t' * A) hv h hm
  rw [hC', mem_singleton] at this
  rw [← this, cellSchur_translate]

end SkewRibbonPeriod
