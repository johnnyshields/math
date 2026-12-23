/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPadded
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerProps

/-!
# Reflection of the top corners of the marked bands

The top corner of a band window of the actual normalized inverse is the corner of the embedded
negative inverse of the whole proper matrix; that matrix reflects, on the padded space, to the
one of the rotated profile.  So the corner of the turned reading at the pin `k` is that of the
forward reading at `M - k`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The embedded negative inverse of the whole proper matrix of the rotated diagram, as a function
of its profile. -/
theorem wholeW_rotate_diagram {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hNr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    embeddedNegativeInverse (wholeProperRows (cellProfile (rotate H)).2 hNr)
        (wholeProperCols (cellProfile (rotate H)).2 hNr)
        (wholeProperInverse (cellProfile (rotate H)).2) =
      embeddedNegativeInverse
        (wholeProperRows (cellProfile H).2.rotate ((profile_rotate_top _).trans hN))
        (wholeProperCols (cellProfile H).2.rotate ((profile_rotate_top _).trans hN))
        (wholeProperInverse (cellProfile H).2.rotate) := by
  have key : ∀ (σ : (k : ℕ) × Profile k)
      (hσ : σ = ⟨(cellProfile H).1, (cellProfile H).2.rotate⟩) (h : σ.2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      embeddedNegativeInverse (wholeProperRows σ.2 h) (wholeProperCols σ.2 h)
        (wholeProperInverse σ.2) =
      embeddedNegativeInverse
        (wholeProperRows (cellProfile H).2.rotate ((profile_rotate_top _).trans hN))
        (wholeProperCols (cellProfile H).2.rotate ((profile_rotate_top _).trans hN))
        (wholeProperInverse (cellProfile H).2.rotate) := by
    intro σ hσ
    subst hσ
    intro h
    rfl
  exact key (cellProfile (rotate H)) (cellProfile_rotate hH) hNr

/-- The top corner of the band of the turned original reading at the pin `k` is that of the forward
reading at the reflected pin `M - k`. -/
theorem ordinaryCornerReflection_of_grid {H : Diagram} {N M p w : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w) :
    OrdinaryCornerReflection (oneTailOriginalRead H hH hNH) p w M := by
  intro k hk hkM
  have hkp : k * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hmp : (M - k) * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show M - k + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hsub : (M - k) * p = M * p - k * p := Nat.sub_mul M k p
  have hkpos : 0 < k * p := Nat.mul_pos hk (by omega)
  have hle : k * p ≤ M * p := Nat.mul_le_mul_right p hkM.le
  have hq : ∀ (D : NoTailRead N) (j : ℕ) (hb : j * p + (w + 1) ≤ N + 1),
      oneTailBand D p w j 0 (Fin.last w) = D.Q (strideWindow hb 0) (strideWindow hb (Fin.last w)) := by
    intro D j hb
    unfold oneTailBand noTailWindow
    rw [dif_pos hb]
    rfl
  rw [hq _ k hkp, hq _ (M - k) hmp]
  have e1 : (oneTailOriginalRead H hH hNH true).diagram = rotate H := by
    simp [oneTailOriginalRead]
  have e0 : (oneTailOriginalRead H hH hNH false).diagram = H := by
    simp [oneTailOriginalRead]
  have hN0 : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) := by
    have h := (oneTailOriginalRead H hH hNH false).top
    rwa [e0] at h
  have c1 : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram (k * p) := by
    rw [e1]; exact cHr.1 k hk hkM.le
  have c2 : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
      (k * p + (w + 1)) := by
    rw [e1]
    have h := cHr.2 k hkM
    have e : k * p + w + 1 = k * p + (w + 1) := by omega
    rwa [e] at h
  have d1 : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
      ((M - k) * p) := by
    rw [e0]; exact cH.1 (M - k) (by omega) (by omega)
  have d2 : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
      ((M - k) * p + (w + 1)) := by
    rw [e0]
    have h := cH.2 (M - k) (by omega)
    have e : (M - k) * p + w + 1 = (M - k) * p + (w + 1) := by omega
    rwa [e] at h
  have hA := emptyQ_window_corner (oneTailOriginalRead H hH hNH true).diagram
    (oneTailOriginalRead H hH hNH true).top hkp c1 c2
  have hB := emptyQ_window_corner (oneTailOriginalRead H hH hNH false).diagram
    (oneTailOriginalRead H hH hNH false).top hmp d1 d2
  change emptyRibbonPhysicalQ _ (oneTailOriginalRead H hH hNH true).top _ _ =
    emptyRibbonPhysicalQ _ (oneTailOriginalRead H hH hNH false).top _ _
  rw [hA, hB]
  have key1 : ∀ (S : Diagram) (hS : S = rotate H)
      (h : (cellProfile S).2.xi 0 = ((N + 1 : ℕ) : ℤ))
      (hr : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ)),
      embeddedNegativeInverse (wholeProperRows (cellProfile S).2 h)
        (wholeProperCols (cellProfile S).2 h) (wholeProperInverse (cellProfile S).2) =
      embeddedNegativeInverse (wholeProperRows (cellProfile (rotate H)).2 hr)
        (wholeProperCols (cellProfile (rotate H)).2 hr)
        (wholeProperInverse (cellProfile (rotate H)).2) := by
    intro S hS; subst hS; intro h hr; rfl
  have key0 : ∀ (S : Diagram) (hS : S = H)
      (h : (cellProfile S).2.xi 0 = ((N + 1 : ℕ) : ℤ)),
      embeddedNegativeInverse (wholeProperRows (cellProfile S).2 h)
        (wholeProperCols (cellProfile S).2 h) (wholeProperInverse (cellProfile S).2) =
      embeddedNegativeInverse (wholeProperRows (cellProfile H).2 hN0)
        (wholeProperCols (cellProfile H).2 hN0) (wholeProperInverse (cellProfile H).2) := by
    intro S hS; subst hS; intro h; rfl
  have hNr : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) := by
    have h := (oneTailOriginalRead H hH hNH true).top
    rwa [e1] at h
  rw [key1 _ e1 _ hNr, key0 _ e0 _, wholeW_rotate_diagram hH hN0 hNr,
    wholeW_rotate_entry (cellProfile H).2 hN0 _ _ (by change 1 ≤ k * p + 0; omega)
      (by change 1 ≤ k * p + w; omega)]
  congr 1
  · apply Fin.ext
    change N + 1 - (k * p + w) = (M - k) * p + 0
    omega
  · apply Fin.ext
    change N + 1 - (k * p + 0) = (M - k) * p + w
    omega

end SkewRestorationBash
