/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedBridge1.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SignedMiddle
import SkewRestorationClock.Domino.SmallerChain
import SkewRestorationClock.Domino.HorizonTripleOf

/-!
# `lem:signed`, signed levels as lists on `ℤ`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`).

* `sZ P v i`: the signed level `P_v(i)` for an integer input (the input is read modulo `p`).
* `regList_of_regular`: a regular signed level of a matrix with the level skew is a `RegList`.
* `midSum_shift`: a sum of `𝒴(f_m, g_m)` over a finite family of regular lists is unchanged under
  `(i, j, l) ↦ (i + k₁ q, j + k₂ q, l - (k₁ + k₂) q)` unless the three residues are all `w`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

/-- The signed level `P_v(i)` at an integer input, read modulo `p`. -/
noncomputable def sZ (p : ℕ) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (i : ℤ) :
    LambdaField :=
  sLevel P v (i % (p : ℤ)).toNat

theorem sZ_nat (hp : 0 < p) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (n : ℕ) :
    sZ p P v (n : ℤ) = sLevel P v n := by
  unfold sZ
  have : ((n : ℤ) % (p : ℤ)).toNat = n % p := by
    rw [← Int.natCast_mod, Int.toNat_natCast]
  rw [this]
  unfold sLevel
  rw [Nat.mod_mod]

theorem sZ_congr (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) {a b : ℤ}
    (h : a ≡ b [ZMOD p]) : sZ p P v a = sZ p P v b := by
  unfold sZ
  have : a % (p : ℤ) = b % (p : ℤ) := h
  rw [this]

theorem sZ_add_p (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (a : ℤ) :
    sZ p P v (a + p) = sZ p P v a :=
  sZ_congr P v (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)

theorem regList_of_regular (hp : 0 < p) {q : ℕ} (hqp : q ∣ p) {w v : ℤ}
    (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {w' : ℕ} (hw : (w' : ℤ) = w)
    (hreg : RegularLevel q w' P v) (hskew : LevelSkew p w' P) (hv : v ≤ p) :
    RegList LambdaField q p w v (sZ p P v) := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hqp' : (q : ℤ) ∣ p := by exact_mod_cast hqp
  refine ⟨fun y hy => ?_, fun c c' hcc => ?_⟩
  · set n : ℕ := (y % (p : ℤ)).toNat with hn
    have hnn : (n : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hyn : y ≡ n [ZMOD p] := by rw [hnn]; exact (Int.mod_modEq y p).symm
    have hyq : (y + q) ≡ (n + q : ℕ) [ZMOD p] := by
      push_cast; exact hyn.add_right _
    have h1 : sZ p P v y = sLevel P v n := by
      rw [sZ_congr P v hyn, sZ_nat hp]
    have h2 : sZ p P v (y + q) = sLevel P v (n + q) := by
      rw [sZ_congr P v hyq, sZ_nat hp]
    rw [h1, h2]
    apply hreg n
    intro hsim
    apply hy
    have hmq : (n : ℤ) ≡ y [ZMOD q] := (hyn.of_dvd hqp').symm
    unfold Simultaneous at hsim
    rw [hw] at hsim
    exact ⟨hmq.symm.trans hsim.1, (hmq.symm.add (Int.ModEq.refl v)).trans hsim.2⟩
  · have hc : (c % (p : ℤ)).toNat = (c % p).toNat := rfl
    have hnnc : (((c % (p : ℤ)).toNat : ℕ) : ℤ) = c % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hnnc' : (((c' % (p : ℤ)).toNat : ℕ) : ℤ) = c' % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have := hskew v (c % (p : ℤ)).toNat (c' % (p : ℤ)).toNat hv (by
      rw [hnnc, hnnc', ← hw] at *
      have h1 : c % p + c' % p ≡ c + c' [ZMOD p] := (Int.mod_modEq c p).add (Int.mod_modEq c' p)
      exact h1.trans (by rw [hw]; exact hcc))
    unfold sZ
    exact this

theorem ysymZ_swap {K : Type*} [Field K] (f g : ℤ → K) (i j l : ℤ) :
    ysymZ f g i j l = ysymZ f g j i l := by
  unfold ysymZ; ring

theorem midSum_shift {K : Type*} [Field K] [CharZero K] {ι : Type*} (M : Finset ι) {q p : ℕ}
    (hqp : q ∣ p) {w τ : ℤ} (v u : ι → ℤ) (f g : ι → ℤ → K)
    (hf : ∀ m ∈ M, RegList K q p w (v m) (f m)) (hg : ∀ m ∈ M, RegList K q p w (u m) (g m))
    (hvu : ∀ m ∈ M, v m + u m = τ) {i j l : ℤ} (hs : i + j + l ≡ w - τ [ZMOD q])
    (hn : ¬ (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ l ≡ w [ZMOD q])) (k₁ k₂ : ℤ) :
    ∑ m ∈ M, ysymZ (f m) (g m) (i + k₁ * q) (j + k₂ * q) (l - (k₁ + k₂) * q) =
      ∑ m ∈ M, ysymZ (f m) (g m) i j l := by
  have hmod : ∀ (a k : ℤ), a + k * q ≡ a [ZMOD q] := fun a k =>
    Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  have hmodm : ∀ (a k : ℤ), a - k * q ≡ a [ZMOD q] := fun a k =>
    Int.modEq_iff_dvd.mpr ⟨k, by ring⟩
  -- one step in the first coordinate, for every triple with the residue hypotheses
  have step1 : ∀ i j l : ℤ, i + j + l ≡ w - τ [ZMOD q] →
      ¬ (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ l ≡ w [ZMOD q]) →
      ∑ m ∈ M, ysymZ (f m) (g m) (i + q) j (l - q) = ∑ m ∈ M, ysymZ (f m) (g m) i j l := by
    intro i j l hs hn
    refine Finset.sum_congr rfl fun m hm => ?_
    apply ysymZ_shift hqp (hf m hm) (hg m hm)
    · have := hvu m hm
      rw [show w - v m - u m = w - τ by rw [← this]; ring]; exact hs
    · exact hn
  have step2 : ∀ i j l : ℤ, i + j + l ≡ w - τ [ZMOD q] →
      ¬ (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ l ≡ w [ZMOD q]) →
      ∑ m ∈ M, ysymZ (f m) (g m) i (j + q) (l - q) = ∑ m ∈ M, ysymZ (f m) (g m) i j l := by
    intro i j l hs hn
    have h1 := step1 j i l (by rw [show j + i + l = i + j + l by ring]; exact hs)
      (fun h => hn ⟨h.2.1, h.1, h.2.2⟩)
    rw [Finset.sum_congr rfl (fun m _ => ysymZ_swap (f m) (g m) i (j + q) (l - q)), h1]
    exact Finset.sum_congr rfl (fun m _ => ysymZ_swap (f m) (g m) j i l)
  -- invariance under integer multiples
  have inv1 : ∀ (k : ℤ) (i j l : ℤ), i + j + l ≡ w - τ [ZMOD q] →
      ¬ (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ l ≡ w [ZMOD q]) →
      ∑ m ∈ M, ysymZ (f m) (g m) (i + k * q) j (l - k * q) =
        ∑ m ∈ M, ysymZ (f m) (g m) i j l := by
    intro k
    induction k using Int.induction_on with
    | zero => intro i j l _ _; simp
    | succ n ih =>
      intro i j l hs hn
      have h1 := step1 (i + n * q) j (l - n * q) (by
        have : i + n * q + j + (l - n * q) = i + j + l := by ring
        rw [this]; exact hs) (fun h => hn ⟨(hmod i n).symm.trans h.1, h.2.1,
          ((hmodm l n).symm.trans h.2.2)⟩)
      rw [show i + ((n : ℤ) + 1) * q = i + n * q + q by ring,
        show l - ((n : ℤ) + 1) * q = l - n * q - q by ring, h1]
      exact ih i j l hs hn
    | pred n ih =>
      intro i j l hs hn
      have h1 := step1 (i + (-(n : ℤ) - 1) * q) j (l - (-(n : ℤ) - 1) * q) (by
        have : i + (-(n : ℤ) - 1) * q + j + (l - (-(n : ℤ) - 1) * q) = i + j + l := by ring
        rw [this]; exact hs) (fun h => hn ⟨(hmod i _).symm.trans h.1, h.2.1,
          ((hmodm l (-(n : ℤ) - 1)).symm.trans h.2.2)⟩)
      rw [show i + (-(n : ℤ) - 1) * q + q = i + (-(n : ℤ)) * q by ring,
        show l - (-(n : ℤ) - 1) * q - q = l - (-(n : ℤ)) * q by ring] at h1
      rw [← h1]
      exact (ih i j l hs hn).symm ▸ rfl
  have inv2 : ∀ (k : ℤ) (i j l : ℤ), i + j + l ≡ w - τ [ZMOD q] →
      ¬ (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ l ≡ w [ZMOD q]) →
      ∑ m ∈ M, ysymZ (f m) (g m) i (j + k * q) (l - k * q) =
        ∑ m ∈ M, ysymZ (f m) (g m) i j l := by
    intro k i j l hs hn
    rw [Finset.sum_congr rfl (fun m _ => ysymZ_swap (f m) (g m) i (j + k * q) (l - k * q))]
    rw [inv1 k j i l (by rw [show j + i + l = i + j + l by ring]; exact hs)
      (fun h => hn ⟨h.2.1, h.1, h.2.2⟩)]
    exact Finset.sum_congr rfl (fun m _ => ysymZ_swap (f m) (g m) j i l)
  have hs1 : i + k₁ * q + j + (l - k₁ * q) ≡ w - τ [ZMOD q] := by
    rw [show i + k₁ * q + j + (l - k₁ * q) = i + j + l by ring]; exact hs
  have hn1 : ¬ ((i + k₁ * q) ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ (l - k₁ * q) ≡ w [ZMOD q]) :=
    fun h => hn ⟨(hmod i k₁).symm.trans h.1, h.2.1, (hmodm l k₁).symm.trans h.2.2⟩
  have := inv2 k₂ (i + k₁ * q) j (l - k₁ * q) hs1 hn1
  rw [show l - (k₁ + k₂) * q = l - k₁ * q - k₂ * q by ring]
  rw [show j + k₂ * q = j + k₂ * q from rfl]
  have e : ∑ m ∈ M, ysymZ (f m) (g m) (i + k₁ * q) (j + k₂ * q) (l - k₁ * q - k₂ * q) =
      ∑ m ∈ M, ysymZ (f m) (g m) (i + k₁ * q) (j + k₂ * q) (l - k₁ * q - k₂ * q) := rfl
  rw [show l - k₁ * q - k₂ * q = (l - k₁ * q) - k₂ * q by ring, this]
  exact inv1 k₁ i j l hs hn

end SkewRestorationClock.Domino
