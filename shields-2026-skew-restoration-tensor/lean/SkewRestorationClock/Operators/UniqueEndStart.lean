/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndStart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndSign
import SkewRestorationClock.Operators.HeadsLowerEntry

/-!
# The start indicators at the local position `0` of a head of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "the two moving constants have residues `u_1`, `1 - u_1`".

`start_sum_one_of_mate`: at a cut window `a` of the mate, with the paired first rows common to mate
and source (`enter_observed_first`), the bare first rows of the four heads vanishing above `b`, and
the source heads having `1` start of the color at the local position `0` in total (`hsrc0`, the
hypothesis "the top signature occurs once"), the two readings of the mate have `1` start in total.
From it: `hcomp` (head `1`), `hcompl` (internal heads) and `hopp0` (the paired sum at `0` is the same
at two internal heads).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem dDiag_sum_of_first {m w a : ℕ} {b : ℕ} (hbw : b ≤ w)
    {PH PK PF PG : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hf : ∀ u x : LambdaField⟦X⟧,
      fapp (blk PH a a (w + 1) 0) (u * x) + fapp (blk PK a a (w + 1) 0) (u * x) =
        fapp (blk PF a a (w + 1) 0) (u * x) + fapp (blk PG a a (w + 1) 0) (u * x)) :
    dDiag (blk PH a a (w + 1)) b 0 + dDiag (blk PK a a (w + 1)) b 0 =
      dDiag (blk PF a a (w + 1)) b 0 + dDiag (blk PG a a (w + 1)) b 0 := by
  have h := hf 1 ((X : LambdaField⟦X⟧) ^ b)
  rw [one_mul, fapp_eq_sum, fapp_eq_sum, fapp_eq_sum, fapp_eq_sum] at h
  simp only [coeff_X_pow] at h
  have hb : b < w + 1 := by omega
  have s1 : ∀ f : Fin (w + 1) → LambdaField,
      ∑ x : Fin (w + 1), f x * (if (x : ℕ) = b then 1 else 0) = f ⟨b, hb⟩ := by
    intro f
    rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp
    · intro y _ hy
      have : (y : ℕ) ≠ b := fun h => hy (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [s1, s1, s1, s1] at h
  have e : ∀ P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
      dDiag (blk P a a (w + 1)) b 0 = blk P a a (w + 1) 0 ⟨b, hb⟩ := by
    intro P
    unfold dDiag
    rw [dif_pos (by omega)]
    simp [Fin.ext_iff]
  rw [e, e, e, e]
  exact h

/-- **One start in total at the local position `0` of the head `i` of the mate.** -/
theorem start_sum_one_of_mate {m w p i bb : ℕ}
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
    (hws : i * p + (w + 1) ≤ m + 1) (hi1 : 1 ≤ i * p)
    (ca : IsCut L (i * p)) (caw : IsCut L (i * p + (w + 1)))
    (ka : IsCut (antiT L) (i * p)) (kaw : IsCut (antiT L) (i * p + (w + 1)))
    (fa : IsCut LF (i * p)) (faw : IsCut LF (i * p + (w + 1)))
    (ga : IsCut (antiT LF) (i * p)) (gaw : IsCut (antiT LF) (i * p + (w + 1)))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1)) (cF0 : IsCut LF (w + 1))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {bb' : ℕ+} (hbb : (bb' : ℕ) = bb) (hbw : bb ≤ w) {s a₀ R₀ : Lambda} (hs : LinForm bb' s a₀ R₀)
    (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom bb' (expPoint a₀ R₀) q)
    (hrP : ∀ y : Fin (w + 1), bb < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws ca caw).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), bb < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws ka kaw).L 0 y = 0)
    (hrS : ∀ y : Fin (w + 1), bb < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hws fa faw).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), bb < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws ga gaw).L 0 y = 0)
    (hsrc0 : startInd (startsColor eF s) p i 0 + startInd (startsColor (turnPair eF) s) p i 0 = 1) :
    startInd (startsColor e s) p i 0 + startInd (startsColor (turnPair e) s) p i 0 = 1 := by
  classical
  subst hbb
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hf, -⟩ := enter_observed_first hF hL h0F h0 hlastF hlast hχ hws fa faw cF0 ga gaw cG0 ca
    caw cH0 ka kaw cK0 hi1 hvar
  have hsum := dDiag_sum_of_first (a := i * p) hbw hf
  have key := start_sum_blocks hws ι hs hirr hι he hweak hL h0 ca caw hrP
    (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' ka kaw hrM heF hwF hF h0F fa faw hrS
    (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' h0F' ga gaw hrT hsum
  have st : ∀ {m' : ℕ} {C' I' : Finset (Fin (m' + 1))} (e' : C' ≃ I') (H : HeadBoard w) (a : ℕ),
      (∀ x, H.start s x = 1 ↔ (a + x ∈ startsColor e' s ∧ x < w + 1)) →
      H.start s 0 = startInd (startsColor e' s) p i 0 ∨ a ≠ i * p := by
    intro m' C' I' e' H a h
    by_cases ha : a = i * p
    · left
      subst ha
      rw [H.start_eq_ite s h (Nat.zero_le w)]
      simp [startInd]
    · right; exact ha
  have a1 := (st e _ (i * p) (fun x => ofWindow_start he hweak hL hws ca caw hirr x)).resolve_right
    (by simp)
  have a2 := (st (turnPair e) _ (i * p)
    (fun x => ofWindow_start (turnPair_mono e he) (turnPair_weak e hweak) hL' hws ka kaw hirr x)).resolve_right
    (by simp)
  have a3 := (st eF _ (i * p) (fun x => ofWindow_start heF hwF hF hws fa faw hirr x)).resolve_right
    (by simp)
  have a4 := (st (turnPair eF) _ (i * p)
    (fun x => ofWindow_start (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' hws ga gaw hirr x)).resolve_right
    (by simp)
  rw [← a1, ← a2]
  rw [← a3, ← a4] at hsrc0
  rw [key]; exact hsrc0

section FromSum

variable {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) (s : Lambda) (p : ℕ)

theorem hcomp_of_sum
    (h : startInd (startsColor e s) p 1 0 + startInd (startsColor (turnPair e) s) p 1 0 = 1) :
    startInd (startsColor (turnPair e) s) p 1 0 = 1 - startInd (startsColor e s) p 1 0 := by
  omega

theorem hcompl_of_sum {M : ℕ}
    (h : ∀ i, 1 ≤ i → i < M →
      startInd (startsColor e s) p i 0 + startInd (startsColor (turnPair e) s) p i 0 = 1) :
    ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e s → i * p ∈ startsColor (turnPair e) s := by
  classical
  intro i hi1 hiM hn
  have := h i hi1 hiM
  unfold startInd at this
  rw [if_neg (by simpa using hn)] at this
  by_contra hc
  rw [if_neg (by simpa using hc)] at this
  omega

theorem hopp0_of_sum {i : ℕ}
    (h1 : startInd (startsColor e s) p i 0 + startInd (startsColor (turnPair e) s) p i 0 = 1)
    (h2 : startInd (startsColor e s) p (i + 1) 0 +
      startInd (startsColor (turnPair e) s) p (i + 1) 0 = 1) :
    startInd (startsColor (turnPair e) s) p (i + 1) 0 - startInd (startsColor (turnPair e) s) p i 0 =
      -(startInd (startsColor e s) p (i + 1) 0 - startInd (startsColor e s) p i 0) := by
  omega

end FromSum

end SkewRestorationClock.Operators
