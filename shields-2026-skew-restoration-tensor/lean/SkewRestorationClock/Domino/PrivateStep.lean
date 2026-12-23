/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateStep.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.DominoMinimum
import SkewRestorationClock.Domino.LiftHorizonS4
import SkewRestorationClock.Domino.OrderedBridge1

/-!
# The replacement step of `prop:domino-minimum` from the one-sided period criterion

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `prop:domino-minimum` in
«Changing the grid» (`sec:proper-subgroup`), the paragraph beginning "Apply `prop:private-period`
to the two pairs separately", and the statement of `prop:private-period` (`sec:private-period`).

`LemPrivateStep` (`DominoMinimum`) is derived from one named input, `LemPrivatePeriod`: the part of
`prop:private-period` the replacement step consumes, for each of the four individual lists
`C, C̃, C̃', C'` in cyclic vocabulary.  `PrivCrit M` reads:

* hypothesis: the signed levels `v ≤ D - 2` of `M` have period `D` on the rows off the `g`-grid
  (item (1) of the proposition, for `2 ≤ g ∣ D ∣ p`);
* conclusion: some `d` with `g ∣ d ∣ D` (a template at `d`, item (3)) at which `M` has period `d` on
  all rows off the `d`-grid (the last sentence of the proposition), and `d` is the least joint period
  among the multiples of `g` at these levels (the least template is `e(D - 2)`).

Only the levels `v ≤ p + w + 1` of the last clause are consumed; the proposition gives every level.

* `lemPrivateStep_of`: `LemPrivateStep` from `ThmPitch`, `LemFixedCost` and `LemPrivatePeriod`.  The
  two members of each pair have the same least period (their difference is regular at `g`, resp.
  `C' - C̃' = Z` through signed degree `p + w + 1` by the common sum); a pair returning `d > g` gives
  `Z` period `d` on rows off the `d`-grid, and the reflection `eq:level-skew` carries it to the rows
  with output on the `d`-grid and input off the class `w`, hence regularity at `d`; both pairs
  returning `g` give `RowPeriodic g` for the two source readings.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- Period `d` of the levels `v ≤ N` of `M` on the rows off the `d`-grid. -/
def OffGridPeriodic (N : ℤ) (d : ℕ) {p : ℕ} (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ (v : ℤ) (i : ℕ), v ≤ N → ¬ (d : ℤ) ∣ ((i : ℤ) + v) → sLevel M v (i + d) = sLevel M v i

/-- Joint period `c` of the levels `v ≤ n` of `M` on the rows off the `g`-grid. -/
def PrivJoint (g c : ℕ) {p : ℕ} (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (n : ℤ) : Prop :=
  ∀ (v : ℤ) (i : ℕ), v ≤ n → ¬ (g : ℤ) ∣ ((i : ℤ) + v) → sLevel M v (i + c) = sLevel M v i

/-- **What the replacement step consumes of `prop:private-period`** for one list `M`. -/
def PrivCrit (N : ℤ) (p : ℕ) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ g D : ℕ, 2 ≤ g → g ∣ D → D ∣ p → PrivJoint g D M ((D : ℤ) - 2) →
    ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ OffGridPeriodic N d M ∧
      ∀ c : ℕ, 0 < c → g ∣ c → PrivJoint g c M ((D : ℤ) - 2) → d ≤ c

/-- **`prop:private-period` for the four individual lists of a `SubgroupContext`.** -/
def LemPrivatePeriod : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ M ∈ fourOps S₁ S₂ S₃ S₄, PrivCrit ((p : ℤ) + w + 1) p M

section aux

variable {p : ℕ}

theorem simult_add_mul {g w : ℕ} {v : ℤ} (i k : ℕ) :
    Simultaneous g w v (i + g * k) ↔ Simultaneous g w v i := by
  have h1 : ((i + g * k : ℕ) : ℤ) ≡ (i : ℤ) [ZMOD g] :=
    (Int.modEq_iff_dvd.mpr ⟨(k : ℤ), by push_cast; ring⟩).symm
  unfold Simultaneous
  constructor
  · rintro ⟨a, b⟩
    exact ⟨h1.symm.trans a, (h1.symm.add_right v).trans b⟩
  · rintro ⟨a, b⟩
    exact ⟨h1.trans a, (h1.add_right v).trans b⟩

theorem diff_mul {X Y : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g w : ℕ} {v : ℤ}
    (hΔ : ∀ i : ℕ, ¬ Simultaneous g w v i →
      sLevel Y v (i + g) - sLevel X v (i + g) = sLevel Y v i - sLevel X v i)
    {i : ℕ} (hi : ¬ Simultaneous g w v i) (k : ℕ) :
    sLevel Y v (i + g * k) - sLevel X v (i + g * k) = sLevel Y v i - sLevel X v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ¬ Simultaneous g w v (i + g * k) := fun h' => hi ((simult_add_mul i k).mp h')
    have := hΔ _ hs
    rw [show i + g * (k + 1) = i + g * k + g by ring, this, ih]

/-- A difference of two lists that is `g`-periodic off the simultaneous ends transfers a joint
period that is a multiple of `g`. -/
theorem privJoint_of_diff {X Y : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g c w : ℕ} {n : ℤ}
    (hgc : g ∣ c)
    (hΔ : ∀ v : ℤ, v ≤ n → ∀ i : ℕ, ¬ Simultaneous g w v i →
      sLevel Y v (i + g) - sLevel X v (i + g) = sLevel Y v i - sLevel X v i)
    (hX : PrivJoint g c X n) : PrivJoint g c Y n := by
  intro v i hv hpriv
  obtain ⟨k, rfl⟩ := hgc
  have hns : ¬ Simultaneous g w v i := fun h' => hpriv (Int.modEq_zero_iff_dvd.mp h'.2)
  have h1 := diff_mul (hΔ v hv) hns k
  have h2 := hX v i hv hpriv
  linear_combination h1 + h2

theorem privJoint_of_offGrid {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g d : ℕ} {n N : ℤ}
    (hg : g ∣ d) (hnN : n ≤ N) (hof : OffGridPeriodic N d M) : PrivJoint g d M n := by
  intro v i hv hpriv
  apply hof v i (le_trans hv hnN)
  intro hd
  exact hpriv (dvd_trans (Int.natCast_dvd_natCast.2 hg) hd)

/-- The two members of a pair have the same least period. -/
theorem least_eq {X Y : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g w d₁ d₂ : ℕ} {n N : ℤ}
    (hnN : n ≤ N) (hg₁ : g ∣ d₁) (hg₂ : g ∣ d₂) (hp₁ : 0 < d₁) (hp₂ : 0 < d₂)
    (hof₁ : OffGridPeriodic N d₁ X) (hof₂ : OffGridPeriodic N d₂ Y)
    (hmin₁ : ∀ c : ℕ, 0 < c → g ∣ c → PrivJoint g c X n → d₁ ≤ c)
    (hmin₂ : ∀ c : ℕ, 0 < c → g ∣ c → PrivJoint g c Y n → d₂ ≤ c)
    (hΔ : ∀ v : ℤ, v ≤ n → ∀ i : ℕ, ¬ Simultaneous g w v i →
      sLevel Y v (i + g) - sLevel X v (i + g) = sLevel Y v i - sLevel X v i) : d₁ = d₂ := by
  have h1 : PrivJoint g d₁ Y n :=
    privJoint_of_diff hg₁ hΔ (privJoint_of_offGrid hg₁ hnN hof₁)
  have h2 : PrivJoint g d₂ X n :=
    privJoint_of_diff hg₂ (fun v hv i hi => by linear_combination -(hΔ v hv i hi))
      (privJoint_of_offGrid hg₂ hnN hof₂)
  exact le_antisymm (hmin₁ d₂ hp₂ hg₂ h2) (hmin₂ d₁ hp₁ hg₁ h1)

/-- **Regularity at `d` from period `d` off the `d`-grid and the reflection.** -/
theorem regular_of_offGrid_skew {Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {d w : ℕ} {N v : ℤ}
    (hp : 0 < p) (hdp : d ∣ p) (hsk : LevelSkewTo N p w Z) (hof : OffGridPeriodic N d Z)
    (hv : v ≤ N) : RegularLevel d w Z v := by
  intro i hns
  by_cases ho : (d : ℤ) ∣ ((i : ℤ) + v)
  · have hiw : ¬ (i : ℤ) ≡ w [ZMOD d] := fun h' => hns ⟨h', Int.modEq_zero_iff_dvd.mpr ho⟩
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
    have hdpZ : (d : ℤ) ∣ (p : ℤ) := Int.natCast_dvd_natCast.2 hdp
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ, (c' : ℤ) = ((w : ℤ) - v - i) % p :=
      ⟨(((w : ℤ) - v - i) % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')⟩
    obtain ⟨c'', hc''⟩ : ∃ c'' : ℕ, (c'' : ℤ) = ((w : ℤ) - v - (i + d : ℕ)) % p :=
      ⟨(((w : ℤ) - v - (i + d : ℕ)) % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')⟩
    have m1 : (c' : ℤ) ≡ (w : ℤ) - v - i [ZMOD p] := by rw [hc']; exact Int.mod_modEq _ _
    have m2 : (c'' : ℤ) ≡ (w : ℤ) - v - (i + d : ℕ) [ZMOD p] := by
      rw [hc'']; exact Int.mod_modEq _ _
    have s1 : sLevel Z v i = - sLevel Z v c' := hsk v i c' hv (by
      have := (Int.ModEq.refl (i : ℤ)).add m1
      simpa using this)
    have s2 : sLevel Z v (i + d) = - sLevel Z v c'' := hsk v (i + d) c'' hv (by
      have := (Int.ModEq.refl ((i + d : ℕ) : ℤ)).add m2
      simpa using this)
    have hcc : (c' : ℤ) ≡ ((c'' + d : ℕ) : ℤ) [ZMOD p] := by
      have := m2.add_right (d : ℤ)
      rw [show (w : ℤ) - v - ((i + d : ℕ) : ℤ) + d = w - v - i by push_cast; ring] at this
      push_cast at this ⊢
      exact m1.trans this.symm
    have hnd : ¬ (d : ℤ) ∣ ((c'' : ℤ) + v) := by
      intro hdv
      apply hiw
      have h3 : (c'' : ℤ) + v ≡ (w : ℤ) - (i + d : ℕ) [ZMOD p] := by
        have := m2.add_right v
        rw [show (w : ℤ) - v - ((i + d : ℕ) : ℤ) + v = w - ((i + d : ℕ) : ℤ) by ring] at this
        exact this
      have h4 := Int.ModEq.of_dvd hdpZ h3
      have h5 : (0 : ℤ) ≡ (c'' : ℤ) + v [ZMOD d] := (Int.modEq_zero_iff_dvd.mpr hdv).symm
      have h6 : (0 : ℤ) ≡ (w : ℤ) - (i + d : ℕ) [ZMOD d] := h5.trans h4
      have h7 : (i : ℤ) ≡ w [ZMOD d] := by
        have := Int.modEq_zero_iff_dvd.mp h6.symm
        apply Int.modEq_iff_dvd.mpr
        push_cast at this
        have e : (w : ℤ) - i = ((w : ℤ) - (i + d)) + d := by ring
        rw [e]
        exact dvd_add this dvd_rfl
      exact h7
    have key := hof v c'' hv hnd
    rw [s1, s2, ← key, ← sLevel_congr Z v hcc]
  · exact hof v i hv ho

end aux

/-- **`LemPrivateStep` from `ThmPitch`, `LemFixedCost` and `LemPrivatePeriod`.** -/
theorem lemPrivateStep_of (hThm : ThmPitch) (hFC : LemFixedCost) (hP : LemPrivatePeriod) :
    LemPrivateStep := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx g hgrid hgD hper
  have hs := ctx.setting
  have hsh := hs.shift
  obtain ⟨hqg, hgDd, hreg⟩ := hgrid
  have hp2 := hsh.hp
  have hp : 0 < p := by omega
  have hq3 := hsh.hq
  set Z := redMat S₁ S₂ S₃ with hZ
  set D := dStar Z h q with hD
  have hDp : D ∣ p := dStar_dvd_p
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDp hp
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgDd hDpos
  have hqle : q ≤ g := Nat.le_of_dvd hgpos hqg
  have hg2 : 2 ≤ g := by omega
  have hDle : D ≤ p := Nat.le_of_dvd hp hDp
  obtain ⟨hxact, -⟩ := hs.least
  obtain ⟨hqx, -⟩ := hsh.shiftMult x hxact.1 hxact.2.1 hxact.2.2
  have hqx' : q ≤ x := Nat.le_of_dvd hxact.1 hqx
  have hbq := hsh.hbq
  have hL := hFC p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  unfold L0 at hL
  set N : ℤ := (p : ℤ) + w + 1 with hN
  have hDN : (D : ℤ) - 2 ≤ N := by omega
  -- the four individual lists have joint period `D` at the levels `v ≤ D - 2`
  have hjoint : ∀ M ∈ fourOps S₁ S₂ S₃ S₄, PrivJoint g D M ((D : ℤ) - 2) := by
    intro M hM v i hv hpriv
    have := hper (-v) (by omega) M hM
    rw [neg_neg] at this
    exact this i (fun h' => hpriv (Int.modEq_zero_iff_dvd.mp h'.2))
  have m1 : indOp S₁ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  have m2 : indOp S₂ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  have m3 : indOp S₃ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  have m4 : indOp S₄ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  have crit := fun M hM => hP p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx M hM g D hg2 hgDd hDp
    (hjoint M hM)
  obtain ⟨d₁, hgd₁, hd₁D, hof₁, hmin₁⟩ := crit _ m1
  obtain ⟨d₂, hgd₂, hd₂D, hof₂, hmin₂⟩ := crit _ m2
  obtain ⟨d₃, hgd₃, hd₃D, hof₃, hmin₃⟩ := crit _ m3
  obtain ⟨d₄, hgd₄, hd₄D, hof₄, hmin₄⟩ := crit _ m4
  have pos : ∀ d, g ∣ d → d ∣ D → 0 < d := fun d _ h' => Nat.pos_of_dvd_of_pos h' hDpos
  -- the red level is zero below `-h` and regular at `g` through `D - 2`
  have hZ0 : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel Z v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← hsh.hh]; exact ha) ha'
  have hZreg : ∀ v : ℤ, v ≤ (D : ℤ) - 2 → RegularLevel g w Z v := by
    intro v hv
    by_cases hv' : v < -(h : ℤ)
    · intro i _
      rw [hZ0 v hv', hZ0 v hv']
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = v + h := ⟨(v + h).toNat, by omega⟩
      have hle : (a : ℤ) ≤ Lstar (indU S₁ S₂ S₃ S₄) (h + x) D := by
        unfold Lstar
        have := le_max_right (indU S₁ S₂ S₃ S₄) (h + x)
        push_cast
        have h2 : ((h + x : ℕ) : ℤ) ≤ ((max (indU S₁ S₂ S₃ S₄) (h + x) : ℕ) : ℤ) := by
          exact_mod_cast this
        push_cast at h2
        omega
      have := hreg a hle
      rwa [show (a : ℤ) - h = v by omega] at this
  have hZsub : ∀ v i, sLevel Z v i = sLevel (indOp S₁ S₁ S₂) v i - sLevel (indOp S₃ S₁ S₂) v i := by
    intro v i
    rw [hZ, redMat_eq, sLevel_sub]
  have hcs : ∀ v : ℤ, v ≤ N → ∀ c, sLevel (compSum S₁ S₂ S₃ S₄) v c = 0 :=
    fun v hv c => (liftHorizonS_basic hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx.toShift).2.2.2 v c
      (by omega)
  have hcsub : ∀ v i, sLevel (compSum S₁ S₂ S₃ S₄) v i =
      sLevel (indOp S₁ S₁ S₂) v i + sLevel (indOp S₂ S₁ S₂) v i - sLevel (indOp S₃ S₁ S₂) v i -
        sLevel (indOp S₄ S₁ S₂) v i := by
    intro v i
    unfold compSum
    rw [sLevel_sub, sLevel_sub, sLevel_add]
  -- pair A: `C̃ - C = -Z`
  have hΔA : ∀ v : ℤ, v ≤ (D : ℤ) - 2 → ∀ i : ℕ, ¬ Simultaneous g w v i →
      sLevel (indOp S₃ S₁ S₂) v (i + g) - sLevel (indOp S₁ S₁ S₂) v (i + g) =
        sLevel (indOp S₃ S₁ S₂) v i - sLevel (indOp S₁ S₁ S₂) v i := by
    intro v hv i hi
    have := hZreg v hv i hi
    rw [hZsub, hZsub] at this
    linear_combination -this
  -- pair B: `C̃' - C' = Z` through signed degree `p + w + 1`
  have hBZ : ∀ v : ℤ, v ≤ N → ∀ i : ℕ, sLevel (indOp S₄ S₁ S₂) v i - sLevel (indOp S₂ S₁ S₂) v i =
      sLevel Z v i := by
    intro v hv i
    have := hcs v hv i
    rw [hcsub] at this
    rw [hZsub]
    linear_combination -this
  have hΔB : ∀ v : ℤ, v ≤ (D : ℤ) - 2 → ∀ i : ℕ, ¬ Simultaneous g w v i →
      sLevel (indOp S₄ S₁ S₂) v (i + g) - sLevel (indOp S₂ S₁ S₂) v (i + g) =
        sLevel (indOp S₄ S₁ S₂) v i - sLevel (indOp S₂ S₁ S₂) v i := by
    intro v hv i hi
    rw [hBZ v (by omega), hBZ v (by omega)]
    exact hZreg v hv i hi
  have e13 : d₁ = d₃ :=
    least_eq (g := g) (w := w) hDN hgd₁ hgd₃ (pos _ hgd₁ hd₁D) (pos _ hgd₃ hd₃D) hof₁ hof₃ hmin₁
      hmin₃ hΔA
  have e24 : d₂ = d₄ :=
    least_eq (g := g) (w := w) hDN hgd₂ hgd₄ (pos _ hgd₂ hd₂D) (pos _ hgd₄ hd₄D) hof₂ hof₄ hmin₂
      hmin₄ hΔB
  -- the level bound of the reflection
  have hLN : ∀ a : ℕ, (a : ℤ) ≤ Lstar (indU S₁ S₂ S₃ S₄) (h + x) D → (a : ℤ) - h ≤ N := by
    intro a ha
    have := le_trans ha hL
    omega
  have hsk := (ctx.levelSkew hThm).1
  have hgrid' : ∀ d : ℕ, g ∣ d → d ∣ D → OffGridPeriodic N d Z → GridInv Z h q w d
      (Lstar (indU S₁ S₂ S₃ S₄) (h + x) D) := by
    intro d hgd hdD hofZ
    refine ⟨dvd_trans hqg hgd, hdD, fun a ha => ?_⟩
    exact regular_of_offGrid_skew hp (dvd_trans hdD hDp) hsk hofZ (hLN a ha)
  subst e13
  subst e24
  have hdP : ∀ d : ℕ, g ∣ d → d ∣ D → ¬ g < d → d = g := fun d hgd hdD hlt =>
    le_antisymm (not_lt.1 hlt) (Nat.le_of_dvd (pos d hgd hdD) hgd)
  by_cases hA : g < d₁
  · right
    refine ⟨d₁, hA, hgrid' d₁ hgd₁ hd₁D ?_⟩
    intro v i hv hi
    have h1 := hof₁ v i hv hi
    have h3 := hof₃ v i hv hi
    rw [hZsub, hZsub]
    linear_combination h1 - h3
  · by_cases hB : g < d₂
    · right
      refine ⟨d₂, hB, hgrid' d₂ hgd₂ hd₂D ?_⟩
      intro v i hv hi
      have h2 := hof₂ v i hv hi
      have h4 := hof₄ v i hv hi
      rw [← hBZ v hv, ← hBZ v hv]
      linear_combination h4 - h2
    · left
      have e1 := hdP d₁ hgd₁ hd₁D hA
      have e2 := hdP d₂ hgd₂ hd₂D hB
      subst e1
      subst e2
      constructor
      · intro a ha i hi
        exact hof₁ (-(a : ℤ)) i (by omega) (fun h' => hi (by simpa [sub_eq_add_neg] using h'))
      · intro a ha i hi
        exact hof₂ (-(a : ℤ)) i (by omega) (fun h' => hi (by simpa [sub_eq_add_neg] using h'))

end SkewRestorationClock.Domino
