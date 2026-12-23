/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndOwner.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndSpanBoard
import SkewRestorationClock.Operators.ChartFamilies
import SkewRestorationClock.Ribbon.HeadStarts

/-!
# The owner of the terminal occurrence on the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "The paired initial last column fixes the same unique terminal
occurrence on the mate, since any earlier extreme would be uncanceled."

The paired start indicators at the local position `c = w - σ` of the initial head are the paired
start indicators at the local position `0` of the terminal head (`turn_indicator`), which
`start_sum_one_of_mate` compares with the source through the paired first rows at the window `M p`.
`mate_terminal_sum_one`: if the source pair has one start of the color at `c` in the initial head,
so has the mate pair.  `huniq_of_sum`: the reading owning `c` is the only one.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

/-- **One occurrence at `c` in the initial head of the mate pair.** -/
theorem mate_terminal_sum_one {m w p M σ c : ℕ}
    {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I} {eF : CF ≃ IF}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hmM : m = M * p + w) (hσ : σ + c = w) (hi1 : 1 ≤ M * p)
    (ca : IsCut L (M * p)) (ka : IsCut (antiT L) (M * p))
    (fa : IsCut LF (M * p)) (ga : IsCut (antiT LF) (M * p))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1)) (cF0 : IsCut LF (w + 1))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m →
      ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {bb' : ℕ+} (hbb : (bb' : ℕ) = σ) (hbw : σ ≤ w) {s a₀ R₀ : Lambda} (hs : LinForm bb' s a₀ R₀)
    (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom bb' (expPoint a₀ R₀) q)
    (hCS : ColorSpan s σ)
    (hrS : ∀ y : Fin (w + 1), σ < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF (by omega : M * p + (w + 1) ≤ m + 1) fa
        (by rw [show M * p + (w + 1) = m + 1 by omega]; exact isCut_top _)).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), σ < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 (by omega : M * p + (w + 1) ≤ m + 1) ga
        (by rw [show M * p + (w + 1) = m + 1 by omega]; exact isCut_top _)).L 0 y = 0)
    (hsrcc : startInd (startsColor eF s) p 0 c +
      startInd (startsColor (turnPair eF) s) p 0 c = 1) :
    startInd (startsColor e s) p 0 c + startInd (startsColor (turnPair e) s) p 0 c = 1 := by
  classical
  have hws : M * p + (w + 1) ≤ m + 1 := by omega
  have htop : M * p + (w + 1) = m + 1 := by omega
  have caw : IsCut L (M * p + (w + 1)) := by rw [htop]; exact isCut_top _
  have kaw : IsCut (antiT L) (M * p + (w + 1)) := by rw [htop]; exact isCut_top _
  have faw : IsCut LF (M * p + (w + 1)) := by rw [htop]; exact isCut_top _
  have gaw : IsCut (antiT LF) (M * p + (w + 1)) := by rw [htop]; exact isCut_top _
  obtain ⟨hrP, hrM⟩ := mate_row0_vanish (d := σ) he hweak hL h0 hlast heF hwF hF h0F hlastF hχ hws hi1
    ca caw ka kaw fa faw ga gaw cH0 cK0 cF0 cG0 hvar hrS hrT
  have hs0 : Prime s := hirr.prime
  have no0 : ∀ {C' I' : Finset (Fin (m + 1))} (e' : C' ≃ I'),
      (∀ c' : C', ((c' : Fin (m + 1)) : ℕ) < 0 * p → ((e' c' : Fin (m + 1)) : ℕ) < 0 * p) :=
    fun e' c' hc' => by simp at hc'
  -- reflection of the indicators at `c` of the initial head into those at `0` of the terminal head
  have refl : ∀ {C' I' : Finset (Fin (m + 1))} {L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
      (e' : C' ≃ I')
      (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
        ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
      (hw' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ))
      (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I') (cut : IsCut L' (M * p)),
      startInd (startsColor e' s) p 0 c + startInd (startsColor (turnPair e') s) p 0 c =
        startInd (startsColor e' s) p M 0 + startInd (startsColor (turnPair e') s) p M 0 := by
    intro C' I' L' e' he' hw' hL' cut
    have t1 := turn_indicator he' hw' hs0 hCS (i := 0) (j := M) (p := p) (w := w)
      (by omega) (by omega) (balanced_of_isCut he' hw' hL' cut) (l := c) (by omega)
    have t2 := turn_indicator he' hw' hs0 hCS (i := M) (j := 0) (p := p) (w := w)
      (by omega) (by omega) (no0 e') (l := 0) (by omega)
    simp only [zero_mul, zero_add, add_zero] at t1 t2
    have e1 : w - σ = c := by omega
    rw [e1] at t1 t2
    have x1 : c ∈ startsColor (turnPair e') s ↔ M * p ∈ startsColor e' s := by
      rw [t1]; simp
    unfold startInd
    simp only [zero_mul, zero_add]
    by_cases a : c ∈ startsColor e' s <;> by_cases b : M * p ∈ startsColor e' s <;>
      simp [a, b, x1, t2]
  have hsrcM : startInd (startsColor eF s) p M 0 +
      startInd (startsColor (turnPair eF) s) p M 0 = 1 := by
    rw [← refl eF heF hwF hF fa]; exact hsrcc
  have key := start_sum_one_of_mate (i := M) (bb := σ) he hweak hL h0 hlast heF hwF hF h0F hlastF hχ
    hws hi1 ca caw ka kaw fa faw ga gaw cH0 cK0 cF0 cG0 hvar hbb hbw hs hirr ι hι hrP hrM hrS hrT hsrcM
  rw [refl e he hweak hL ca]; exact key

/-- **The owner is unique.**  If the pair has one start at `c`, the reading that has it is the only
one. -/
theorem huniq_of_sum {SC SC' : Finset ℕ} {p c : ℕ}
    (h : startInd SC p 0 c + startInd SC' p 0 c = 1) (hown : c ∈ SC) : c ∉ SC' := by
  intro h'
  simp [startInd, hown, h'] at h

/-- **One reading owns `c`.** -/
theorem owner_of_sum {SC SC' : Finset ℕ} {p c : ℕ}
    (h : startInd SC p 0 c + startInd SC' p 0 c = 1) : c ∈ SC ∨ c ∈ SC' := by
  by_contra hn
  push Not at hn
  simp [startInd, hn.1, hn.2] at h


/-- **One occurrence at `c` in the source pair, from the shape of the source lists.**  The plus list
has `x_{m₀+1} = c`; the minus starts before the head end are `c - x_j < c` (no start at `0`), and the
rest lie beyond `c`. -/
theorem srcSum_of_shape {S S' : Finset ℕ} {qf qf' m₀ p c : ℕ} {x x' : ℕ → ℕ}
    (hx : Enum S qf x) (hx' : Enum S' qf' x') (h0 : 0 ∉ S)
    (hq : m₀ + 1 ≤ qf) (hxc : x (m₀ + 1) = c)
    (hshape : ∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c)
    (hbeyond : ∀ j, m₀ < j → j ≤ qf' → c < x' j) :
    startInd S p 0 c + startInd S' p 0 c = 1 := by
  have hc : c ∈ S := hxc ▸ hx.mem (by omega) hq
  have hc' : c ∉ S' := by
    intro h
    rw [hx'.2] at h
    obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Icc] at hj
    by_cases hjm : j ≤ m₀
    · have h1 := hshape j hj.1 hjm
      have h2 : x (m₀ + 1 - j) ∈ S := hx.mem (by omega) (by omega)
      have h3 : x (m₀ + 1 - j) ≠ 0 := fun h => h0 (h ▸ h2)
      omega
    · have := hbeyond j (by omega) hj.2
      omega
  simp [startInd, hc, hc']

end SkewRestorationClock.Operators
