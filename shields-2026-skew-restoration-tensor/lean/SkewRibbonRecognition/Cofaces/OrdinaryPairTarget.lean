-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairTarget.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairTarget.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairTarget.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairLine
import SkewRibbonRecognition.Cofaces.OrdinaryPairIndex
import SkewRibbonRecognition.Cofaces.LandingF1OrdDerivative

/-!
# The private target of an active ordinary pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`, `ph:ordinary-pair`: the
first-response equation `F_{1,P_i} = -cf_{i-δ}/cf_{r+s}` has derivative zero along an outside
denominator coordinate unless `i - δ` is a native row, so a nonzero `PG` entry has its target
`i - δ` in `X_J`; the half-turn then carries it to the column `N_J - (i - δ) = j + ε` of `J*`.

* `ordinary_active_target_mem`: a nonzero `PG` entry at a private row has `p - δ ∈ X_J`.
* `exists_properCol_rotate`: for `x ∈ X_J` with `x < N_J`, `N_J - x` is a proper column of `J*`.
* `ordinary_active_rotated_column`: the column `jk'` of `J*` with
  `properCols jk' = g + (width - s - t)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem exists_properCol_rotate {n : ℕ} (P : Profile n) {x : ℤ} (hx : ∃ m, P.xi m = x)
    (hxN : x < P.xi 0) : ∃ jk : Fin n, properCols P.rotate jk = P.xi 0 - x := by
  obtain ⟨m, rfl⟩ := hx
  have hm : m ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ hxN
  have hr : m.rev ≠ Fin.last n := by
    intro h
    apply hm
    have := congrArg Fin.rev h
    simpa using this
  obtain ⟨jk, hjk⟩ := Fin.exists_castSucc_eq.mpr hr
  refine ⟨jk, ?_⟩
  unfold properCols
  rw [hjk, Profile.zeta_rotate, Fin.rev_rev]

variable {L : LandingData} {s t : ℕ}

theorem ordinary_active_target_mem (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hmix : ¬ L.μ.case.IsMixed)
    (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0) :
    p.val - L.δ ∈ betaX L.μ.E := by
  by_contra hn
  apply hne
  have h := landingF₁_inl_ordinary_derivative' (s := (s : ℤ)) (t := (t : ℤ)) hc hW hph hmix g σ p
    hb1 hb2
  rw [if_neg hn] at h
  exact h

/-- **The column of `J*` of an active ordinary pair.**  From the target `p - δ ∈ X_J` and the
weight line `p + g = s + r + δ + t`, the half-turn has a proper column at `g + (v - s - t)`. -/
theorem ordinary_active_rotated_column (hW : L.μ.W.Nonempty)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb2 : p.val - L.δ < L.μ.period)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t)
    (hX : p.val - L.δ ∈ betaX L.μ.E) :
    ∃ jk' : Fin (cellProfile L.μ.rotate.E).1,
      properCols (cellProfile L.μ.rotate.E).2 jk' = g.val + ((L.μ.width : ℤ) - s - t) := by
  have hJ : IsConnectedSkew L.μ.E := (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).isConnectedSkew_E
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hN : (span L.μ.E : ℤ) = (cellProfile L.μ.E).2.xi 0 := span_eq_xi_zero hJ
  have hp0 : 0 < p.val := (ordinary_active_index L hW p g).1
  have hg0 : 0 < g.val := by
    have := (ordinary_active_index L hW p g).2.2.2.2
    obtain ⟨jk, -, hv⟩ := this
    have : (0 : ℤ) ≤ L.μ.width := by positivity
    omega
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  obtain ⟨jk, hjk⟩ := exists_properCol_rotate (cellProfile L.μ.E).2
    (Finset.mem_image.mp hX |>.imp fun m hm => hm.2) (by
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega)
  have hrot : cellProfile (SkewGluing.rotate L.μ.E) = ⟨(cellProfile L.μ.E).1,
      (cellProfile L.μ.E).2.rotate⟩ := cellProfile_rotate hJ
  have key : ∀ Q : AnyProfile, Q = ⟨(cellProfile L.μ.E).1, (cellProfile L.μ.E).2.rotate⟩ →
      ∃ jk' : Fin Q.1, properCols Q.2 jk' = g.val + ((L.μ.width : ℤ) - s - t) := by
    rintro _ rfl
    refine ⟨jk, ?_⟩
    rw [hjk]
    omega
  exact key _ hrot

end SkewRibbonRecognition
