/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.PeriodRestriction
import SkewRibbonTensor.PinnedSelection
import SkewRibbonTensor.PinnedTensor

/-!
# Pin and target masks on reflection orbits

An active pin has zero input mask. A nonconstant neutral pin is a target mask or its reversal,
and this relation survives restriction to a prefix of whole period blocks (`lem:rigidity`,
`subsec:shortening`).
-/

namespace SkewRibbonTensor.FirstColumn

/-- The input mask used by the prefix identity: zero for an active pin. -/
def orbitPinMask (d m : ℕ) (F : Finset ℕ) (γ : ZMod d → ℤ) (t : ℕ × ℕ × ℕ) :
    Fin m → ℤ :=
  if γ (t.1 : ZMod d) = 0 then fun i => colBit d F t.1 i.val else 0

/-- The column mask of the chosen target. -/
def orbitTargetMask (d m : ℕ) (F : Finset ℕ) (t : ℕ × ℕ × ℕ) : Fin m → ℤ :=
  fun i => colBit d F t.2.2 i.val

/-- The target mask in grid coefficients is the target column of the pinned tensor. -/
theorem intMask_orbitTargetMask (d m : ℕ) (F : Finset ℕ) (t : ℕ × ℕ × ℕ) :
    intMask (orbitTargetMask d m F t) = colMask d m F t.2.2 := by
  funext i
  simp only [intMask, orbitTargetMask, colMask, colBit, cutBit]
  split_ifs <;> simp

/-- The input mask in grid coefficients is the neutral pin column, or zero for an active pin. -/
theorem intMask_orbitPinMask (d m : ℕ) (F : Finset ℕ) (γ : ZMod d → ℤ) (t : ℕ × ℕ × ℕ) :
    intMask (orbitPinMask d m F γ t) = if γ (t.1 : ZMod d) = 0 then colMask d m F t.1 else 0 := by
  by_cases h : γ (t.1 : ZMod d) = 0
  · rw [orbitPinMask, ite_eq_left h, ite_eq_left h]
    exact intMask_orbitTargetMask d m F (0, 0, t.1)
  · funext i
    simp [orbitPinMask, h, intMask]

private theorem nonconstant_column_neutral {N d m p r : ℕ} {F G' : Finset ℕ}
    {γ : ZMod d → ℤ} (hprof : ProfileData N d m p F G' γ) (hr0 : 0 < r) (hrd : r < d)
    (hnc : ¬ IsColConst d m F r) : γ (r : ZMod d) = 0 := by
  rcases hprof.γ_vals (r : ZMod d) with hneg | hzero | hpos
  · exact (hnc fun i hi j hj =>
      ((hprof.active_colBit hr0 hrd hi).2 hneg).trans
        ((hprof.active_colBit hr0 hrd hj).2 hneg).symm).elim
  · exact hzero
  · exact (hnc fun i hi j hj =>
      ((hprof.active_colBit hr0 hrd hi).1 hpos).trans
        ((hprof.active_colBit hr0 hrd hj).1 hpos).symm).elim

/-- Every nonconstant pin mask is one of the chosen target masks, possibly reversed. -/
theorem orbitPinMask_relation {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ)
    (t : {t // t ∈ oc.triples})
    (hne : ∃ i j, orbitPinMask d m F γ t.val i ≠ orbitPinMask d m F γ t.val j) :
    ∃ t' : {t // t ∈ oc.triples}, orbitPinMask d m F γ t.val = orbitTargetMask d m F t'.val ∨
      orbitPinMask d m F γ t.val =
        fun i => orbitTargetMask d m F t'.val ⟨m - 1 - i.val, by have := i.isLt; omega⟩ := by
  obtain ⟨i, j, hij⟩ := hne
  have hγ : γ (t.val.1 : ZMod d) = 0 := by
    by_contra h
    simp [orbitPinMask, h] at hij
  have hnc : ¬ IsColConst d m F t.val.1 := by
    intro hc
    exact hij (by simpa only [orbitPinMask, ite_eq_left hγ] using hc i.val i.isLt j.val j.isLt)
  have hchoice := (oc.valid t.val t.property).2.2.2.2
  have hud : t.val.1 < d := by have := hchoice.2.2.1; have := hchoice.2.2.2.1; omega
  obtain ⟨t', ht', hr | hr⟩ := oc.covers t.val.1 hchoice.1 hud hnc
  · refine ⟨⟨t', ht'⟩, Or.inl ?_⟩
    funext k
    simp only [orbitPinMask, ite_eq_left hγ, orbitTargetMask, hr]
  · refine ⟨⟨t', ht'⟩, Or.inr ?_⟩
    funext k
    have h := hprof.colBit_rev hchoice.1 hud k.isLt
    rw [hγ, ← hr] at h
    simpa only [orbitPinMask, ite_eq_left hγ, orbitTargetMask] using sub_eq_zero.mp h

/-- After truncation to whole blocks, a nonconstant input is still a target or its reverse. -/
theorem orbitPinMask_truncate_relation {N d m n p h : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ) (hnm : n ≤ m)
    (hh : 0 < h) (hhm : h ∣ m) (hhn : h ∣ n)
    (hB : ∀ t : {t // t ∈ oc.triples}, HasCyclicPeriod m (orbitTargetMask d m F t.val) h)
    (t : {t // t ∈ oc.triples})
    (hne : ∃ i j : Fin n, orbitPinMask d m F γ t.val (i.castLE hnm) ≠
      orbitPinMask d m F γ t.val (j.castLE hnm)) :
    ∃ t' : {t // t ∈ oc.triples},
      (fun i : Fin n => orbitPinMask d m F γ t.val (i.castLE hnm)) =
        (fun i : Fin n => orbitTargetMask d m F t'.val (i.castLE hnm)) ∨
      (fun i : Fin n => orbitPinMask d m F γ t.val (i.castLE hnm)) =
        fun i : Fin n => orbitTargetMask d m F t'.val
          ((⟨n - 1 - i.val, by have := i.isLt; omega⟩ : Fin n).castLE hnm) := by
  obtain ⟨i, j, hij⟩ := hne
  obtain ⟨t', h | h⟩ := orbitPinMask_relation hprof oc t ⟨i.castLE hnm, j.castLE hnm, hij⟩
  · exact ⟨t', Or.inl (funext fun k => congrFun h (k.castLE hnm))⟩
  · refine ⟨t', Or.inr (funext fun k => ?_)⟩
    exact (congrFun h (k.castLE hnm)).trans ((hB t').truncate_reverse_eq hh hnm hhm hhn k)

/-- A period of every chosen target is a simultaneous period of all off-grid columns. -/
theorem isColPeriod_of_periodic_targets {N d m p g : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (oc : OrbitChoice d m F γ) (hg : 0 < g)
    (hB : ∀ t : {t // t ∈ oc.triples}, HasCyclicPeriod m (orbitTargetMask d m F t.val) g) :
    IsColPeriod d m F g := by
  classical
  refine ⟨hg, fun r hr0 hrd j hj => ?_⟩
  have hm := Nat.zero_lt_of_lt hj
  by_cases hc : IsColConst d m F r
  · exact hc _ (Nat.mod_lt _ hm) j hj
  have hγ := nonconstant_column_neutral hprof hr0 hrd hc
  obtain ⟨t, ht, hr | hr⟩ := oc.covers r hr0 hrd hc
  · have h := hB ⟨t, ht⟩ hm ⟨j, hj⟩
    simpa only [orbitTargetMask, hr] using h
  · have h := (hB ⟨t, ht⟩).reverse hm ⟨j, hj⟩
    have hrev (k : ℕ) (hk : k < m) : colBit d F r k = colBit d F t.2.2 (m - 1 - k) :=
      sub_eq_zero.mp (by simpa only [hγ, ← hr] using hprof.colBit_rev hr0 hrd hk)
    rw [hrev _ (Nat.mod_lt _ hm), hrev j hj]
    exact h

end SkewRibbonTensor.FirstColumn
