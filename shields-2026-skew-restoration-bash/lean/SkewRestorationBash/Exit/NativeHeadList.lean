/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.DecoderCore
import SkewRestorationBash.Exit.BlockCoeff

/-!
# The coefficient of a weak forest's lower coframe at a cut

A weak forest `(I, C)` of `n` entries with a cut after the first `kc` entries (every row from `kc`
on lies below every column before `kc`) and no row equal to the lowest column above the cut has,
at that column, the coefficient `-(-1)^m s_{K⋆B} / (κ_K s_B)` of the lower coframe, where `K` is the
connected completion of the entries below the cut and `B` is the lowest block above it
(`head_coeff_of_cut`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing SkewAreaInduction
  SkewCofactorIndependence SkewCoframeRigidity Bridge PeriodBand Hprod

/-- The block case of the cut theorem, with the list split already read off. -/
theorem head_coeff_aux {p m b : ℕ} {I C : Fin (p + (m + (b + 1))) → ℤ} (hI : StrictAnti I)
    (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hb : BlockAt I C p (p + (b + 1)))
    (hnu : ∀ i, I i ≠ C ⟨p + b, by omega⟩) :
    ∃ h : Split I C, (srcR I C).coeff (C ⟨p + b, by omega⟩).toNat =
      -((-1) ^ m * iota (splice h.B h.K h.B_norm h.K_norm).schur /
        (iota (rawMatrix hh (fun i : Fin m => rowSeq h.K i)
          (fun i : Fin m => colSeq h.K (i + 1))).det * iota h.B.schur)) := by
  rcases block_kind hI hC hle hpos hb with hs | ⟨hb0, hu⟩
  · exact ⟨hs, hs.coeff⟩
  · exfalso
    subst hb0
    exact hnu ⟨p, by omega⟩ (by simpa using hu)

/-- **The coefficient at the lowest column above a cut.**  A weak forest of `n` entries with a cut
after the first `kc` entries and no row equal to the lowest column `C_{kc-1}` above the cut splits
into `p` leading entries, a block of `b + 1` entries ending at the cut, and a lower part of `m`
entries, and the coefficient of its lower coframe at that column is the response `Ψ_K(B)` of the
block `B` against the connected completion `K` of the lower part. -/
theorem head_coeff_of_cut {n : ℕ} (I C : Fin n → ℤ) (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) {kc : ℕ} (hk : 0 < kc) (hkn : kc ≤ n)
    (hsep : SeparatedAt I C kc) (hnu : ∀ i, I i ≠ C ⟨kc - 1, by omega⟩) :
    ∃ (p m b : ℕ) (hn : p + (m + (b + 1)) = n) (hkc : kc = p + (b + 1))
      (h : Split (fun i => I (Fin.cast hn i)) (fun i => C (Fin.cast hn i))),
      (srcR I C).coeff (C ⟨kc - 1, by omega⟩).toNat =
        -((-1) ^ m * iota (splice h.B h.K h.B_norm h.K_norm).schur /
          (iota (rawMatrix hh (fun i : Fin m => rowSeq h.K i)
            (fun i : Fin m => colSeq h.K (i + 1))).det * iota h.B.schur)) := by
  obtain ⟨p, hb⟩ := exists_block hI hC hk hkn hsep
  have hpk := hb.lt
  obtain ⟨b, hbk⟩ : ∃ b, kc = p + (b + 1) := ⟨kc - p - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n = p + (m + (b + 1)) := ⟨n - kc, by omega⟩
  subst hm
  subst hbk
  have key := head_coeff_aux hI hC hle hpos hb (fun i => by
    have := hnu i
    simpa using this)
  obtain ⟨h, hcoef⟩ := key
  refine ⟨p, m, b, rfl, rfl, h, ?_⟩
  have e : (⟨p + (b + 1) - 1, by omega⟩ : Fin (p + (m + (b + 1)))) = ⟨p + b, by omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [e]
  exact hcoef

end SkewRestorationBash
