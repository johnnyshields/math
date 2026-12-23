/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PrivateBands.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Grid.BandBounds
import SkewRestorationClock.Grid.PrivateReturn
import SkewRestorationClock.Ribbon.CompInv
import SkewRestorationClock.Ribbon.Paired

/-!
# Private rows and columns of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "In particular every private interval has its `P`-rows zero on later
bands and its `𝒦`-columns zero on earlier bands, including when inside a large interval."

`StripBounds` records the restrictions of `lem:strip` on the trial `T_K`: a nongrid row of `P`
(and of `𝒦`) below `M p` has no entry in a later band, and a column of `𝒦` of phase `≠ w` whose
reflected row lies below `M p` has no entry in an earlier band.

* `private_rows_columns_inside`: a private interval inside a large interval.  The two formulas of
  `lem:private-return` and the restrictions of `lem:strip` give the vanishing (`rowBand_zero`,
  `colBand_zero`), the ratios being gridded through `t p`.
* `privateRowsColumnsZero_of_strip`: every private interval, `PrivateRowsColumnsZero`.  A private
  interval not inside a large interval is bounded on each side by a free head or by the end of a
  large interval, and the cut there (`FreeHeadCuts`, the end cuts of the whole component) gives
  the vanishing.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ### Cuts of `L` are cuts of its projections -/

theorem ext_eq_zero_of_cutAt {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {d : ℕ}
    (h : CutAt P d) {k l : ℕ} (hk : k < d) (hl : d ≤ l) : Operators.ext P k l = 0 := by
  unfold Operators.ext
  by_cases hkl : k < m + 1 ∧ l < m + 1
  · simp only [hkl, and_self, ↓reduceDIte]
    exact h ⟨k, hkl.1⟩ ⟨l, hkl.2⟩ hk hl
  · simp only [hkl, ↓reduceDIte]

theorem cutAt_mulMat_mul_mulMat (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (f g : K⟦X⟧) {d : ℕ}
    (h : IsCut L d) : CutAt (mulMat m f * L * mulMat m g) d := by
  intro a b ha hb
  by_contra hne
  obtain ⟨x, y, hx, hy, hL⟩ := proj_entry_exists (mulMat m f) L (mulMat m g)
    (fun a x hax => by simp [mulMat_apply, not_le.2 hax])
    (fun y b hyb => by simp [mulMat_apply, not_le.2 hyb]) a b hne
  apply hL
  have := h x y (by have := Fin.le_def.mp hx; omega) (by have := Fin.le_def.mp hy; omega)
  rwa [Operators.ext_fin] at this

/-- A cut of `L` is a cut of `P = M_{1/U} L M_{H U}`. -/
theorem cutAt_projOpOf {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (H U : K⟦X⟧) {d : ℕ}
    (h : IsCut L d) : CutAt (projOpOf L H U) d :=
  cutAt_mulMat_mul_mulMat L _ _ h

/-- A cut of `L` is a cut of `𝒦 = M_{1/U} L M_{1/U'}`. -/
theorem cutAt_kOp {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (U U' : K⟦X⟧) {d : ℕ}
    (h : IsCut L d) : CutAt (kOp L U U') d :=
  cutAt_mulMat_mul_mulMat L _ _ h

/-! ### The restrictions of `lem:strip` on the trial -/

/-- **The row and column restrictions of `lem:strip`** for the trial projection `P` and exterior
multiplier `𝒦`, of span `m = M p + w`: a nongrid row below `M p` of either has no entry in a later
band, and a column of `𝒦` of phase `≠ w` whose reflected row `m - l` lies below `M p` has no entry
in an earlier band. -/
structure StripBounds (P Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p w M : ℕ) : Prop where
  rowP : ∀ k l, k < M * p → ¬ p ∣ k → (k / p + 1) * p ≤ l → Operators.ext P k l = 0
  rowK : ∀ k l, k < M * p → ¬ p ∣ k → (k / p + 1) * p ≤ l → Operators.ext Kmat k l = 0
  colK : ∀ k l, m - l < M * p → l % p ≠ w → k < l / p * p → Operators.ext Kmat k l = 0

/-! ### The restrictions on a window opening on the grid -/

section Local

variable {P Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {p w M : ℕ}

/-- The block entry is the entry of the matrix. -/
theorem blk_entry (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (A ℓ : ℕ) (i j : Fin ℓ) :
    blk X A A ℓ i j = Operators.ext X (A + i) (A + j) := rfl

theorem local_rowP (hp : p ≠ 0) (hS : StripBounds P Kmat p w M) (a s N : ℕ)
    (hN : a * p + N ≤ M * p) :
    ∀ k l : Fin (s + 1), (k : ℕ) < N → ¬ p ∣ (k : ℕ) → ((k : ℕ) / p + 1) * p ≤ (l : ℕ) →
      blk P (a * p) (a * p) (s + 1) k l = 0 := by
  intro k l hk hkp hband
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  rw [blk_entry]
  have hnd : ¬ p ∣ a * p + (k : ℕ) := fun h => hkp ((Nat.dvd_add_right (dvd_mul_left p a)).1 h)
  have hdiv : (a * p + (k : ℕ)) / p = a + (k : ℕ) / p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  refine hS.rowP (a * p + (k : ℕ)) (a * p + (l : ℕ)) (by omega) hnd ?_
  rw [hdiv]
  simp only [Nat.add_mul, one_mul] at hband ⊢
  omega

theorem local_rowK (hp : p ≠ 0) (hS : StripBounds P Kmat p w M) (a s N : ℕ)
    (hN : a * p + N ≤ M * p) :
    ∀ k l : Fin (s + 1), (k : ℕ) < N → ¬ p ∣ (k : ℕ) → ((k : ℕ) / p + 1) * p ≤ (l : ℕ) →
      blk Kmat (a * p) (a * p) (s + 1) k l = 0 := by
  intro k l hk hkp hband
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  rw [blk_entry]
  have hnd : ¬ p ∣ a * p + (k : ℕ) := fun h => hkp ((Nat.dvd_add_right (dvd_mul_left p a)).1 h)
  have hdiv : (a * p + (k : ℕ)) / p = a + (k : ℕ) / p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  refine hS.rowK (a * p + (k : ℕ)) (a * p + (l : ℕ)) (by omega) hnd ?_
  rw [hdiv]
  simp only [Nat.add_mul, one_mul] at hband ⊢
  omega

theorem local_colK (hp : p ≠ 0) (hm : m = M * p + w) (hS : StripBounds P Kmat p w M)
    (a s : ℕ) (hwin : a * p + s ≤ m) :
    ∀ k l : Fin (s + 1), w < (l : ℕ) → (l : ℕ) % p ≠ w → (k : ℕ) < (l : ℕ) / p * p →
      blk Kmat (a * p) (a * p) (s + 1) k l = 0 := by
  intro k l hw hlw hk
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  rw [blk_entry]
  have hdiv : (a * p + (l : ℕ)) / p = a + (l : ℕ) / p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  have hmod : (a * p + (l : ℕ)) % p = (l : ℕ) % p := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  refine hS.colK (a * p + (k : ℕ)) (a * p + (l : ℕ)) (by omega) (by rw [hmod]; exact hlw) ?_
  rw [hdiv]
  simp only [Nat.add_mul]
  omega

end Local

/-! ### A private interval inside a large interval -/

section Inside

variable {H UH UT UH' UT' R R' : K⟦X⟧} {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {p w M : ℕ} {large : ℕ → ℕ → Prop}

/-- **Private rows and columns inside a large interval.**  For a private interval `I_i`,
`a ≤ i < a + l`, of a large interval, the rows of `P` vanish on later bands and the columns of `𝒦`
on earlier bands, from the two formulas, the restrictions of `lem:strip` on the trial and the
ratios gridded below `l p` (`hgR`, `hgR'` for the inverses of the two ratios). -/
theorem private_rows_columns_inside (hm : m = M * p + w) (hp : p ≠ 0)
    (hPR : PrivateReturn H UH UT UH' UT' R R' LH LT p w large)
    (hS : StripBounds (projOpOf LT H UT) (kOp LT UT UT') p w M)
    (hcutH : ∀ a l, large a l → IsCut LH (a * p) ∧ IsCut LH (a * p + (l * p + w + 1)))
    {a l : ℕ} (hl : large a l) (haM : a + l ≤ M)
    (hgR : GriddedBelow p (l * p) R⁻¹) (hgR' : GriddedBelow p (l * p) R'⁻¹)
    {i r : ℕ} (hai : a ≤ i) (hil : i < a + l) (hr1 : w < r) (hr2 : r < p) :
    (∀ l', (i + 1) * p ≤ l' → Operators.ext (projOpOf LH H UH) (i * p + r) l' = 0) ∧
      ∀ k, k < i * p → Operators.ext (kOp LH UH UH') k (i * p + r) = 0 := by
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  obtain ⟨c1, c2⟩ := hcutH a l hl
  have hMp : (a + l) * p ≤ M * p := Nat.mul_le_mul_right p haM
  rw [Nat.add_mul] at hMp
  have hwin : a * p + (l * p + w + 1) ≤ m + 1 := by omega
  have hproj := hPR.projection a l hl hwin
  have hkern := hPR.kernel a l hl hwin
  obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
  have hjl : j < l := by omega
  have hjp : (j + 1) * p ≤ l * p := Nat.mul_le_mul_right p hjl
  rw [Nat.add_mul, one_mul] at hjp
  have hrow : (a + j) * p + r = a * p + (j * p + r) := by ring
  have hdiv2 : (j * p + r) / p = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr2, zero_add]
  have hmod2 : (j * p + r) % p = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
  have hjlp : j * p ≤ l * p := Nat.mul_le_mul_right p hjl.le
  constructor
  · intro l' hl'
    rw [hrow]
    by_cases hbeyond : a * p + (l * p + w + 1) ≤ l'
    · exact ext_eq_zero_of_cutAt (cutAt_projOpOf H UH c2) (by omega) hbeyond
    · have hl'' : (a + j + 1) * p ≤ l' := hl'
      simp only [Nat.add_mul, one_mul] at hl''
      have hl'a : a * p ≤ l' := by omega
      have hlt : l' - a * p < l * p + w + 1 := by omega
      have e := congrFun (congrFun hproj ⟨j * p + r, by omega⟩) ⟨l' - a * p, hlt⟩
      rw [blk_entry] at e
      have h0 : (mulMat (l * p + w) R⁻¹ *
          blk (projOpOf LT H UT) (a * p) (a * p) (l * p + w + 1) * mulMat (l * p + w) R)
            ⟨j * p + r, by omega⟩ ⟨l' - a * p, hlt⟩ = 0 := by
        refine rowBand_zero (N := l * p) hgR _
          (local_rowP hp hS a (l * p + w) (l * p) (by omega)) _ _
          (show j * p + r < l * p by omega) ?_ ?_
        · show ¬ p ∣ j * p + r
          intro h
          have := (Nat.dvd_add_right (dvd_mul_left p j)).1 h
          exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
        · show ((j * p + r) / p + 1) * p ≤ l' - a * p
          rw [hdiv2, Nat.add_mul, one_mul]
          omega
      rw [h0] at e
      simpa [show a * p + (l' - a * p) = l' by omega] using e
  · intro k hk
    rw [hrow]
    by_cases hbefore : k < a * p
    · exact ext_eq_zero_of_cutAt (cutAt_kOp UH UH' c1) hbefore (by omega)
    · have hk' : k < (a + j) * p := hk
      simp only [Nat.add_mul] at hk'
      have hlt : k - a * p < l * p + w + 1 := by omega
      have hcol : j * p + r < l * p + w + 1 := by omega
      have e := congrFun (congrFun hkern ⟨k - a * p, hlt⟩) ⟨j * p + r, hcol⟩
      rw [blk_entry] at e
      have h0 : (mulMat (l * p + w) R⁻¹ *
          blk (kOp LT UT UT') (a * p) (a * p) (l * p + w + 1) * mulMat (l * p + w) R'⁻¹)
            ⟨k - a * p, hlt⟩ ⟨j * p + r, hcol⟩ = 0 := by
        refine colBand_zero (N := l * p) (w := w) hgR' _
          (fun k' l'' _ => local_colK hp hm hS a (l * p + w) (by omega) k' l'') _ _
          (show w < j * p + r by omega) ?_ (show l * p + w - (j * p + r) < l * p by omega) ?_
        · show (j * p + r) % p ≠ w
          rw [hmod2]; omega
        · show k - a * p < (j * p + r) / p * p
          rw [hdiv2]; omega
      rw [h0] at e
      simpa [show a * p + (k - a * p) = k by omega] using e

end Inside

/-! ### Every private interval -/

section Layout

variable {H UH UT UH' UT' R R' : K⟦X⟧} {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {p w M t : ℕ} {large : ℕ → ℕ → Prop}

/-- **`PrivateRowsColumnsZero`, from the restrictions of `lem:strip`.**  Every private interval
`I_i`, `i < M`, of the mate has its `P`-rows zero on later bands and its `𝒦`-columns zero on
earlier bands.  Inside a large interval this is `private_rows_columns_inside`; otherwise the
interval is bounded by a free head or by the end of a large interval, and the cut there gives the
vanishing. -/
theorem privateRowsColumnsZero_of_strip (hm : m = M * p + w) (hp : p ≠ 0)
    (hPR : PrivateReturn H UH UT UH' UT' R R' LH LT p w large)
    (hS : StripBounds (projOpOf LT H UT) (kOp LT UT UT') p w M)
    (hcutH : ∀ a l, large a l → IsCut LH (a * p) ∧ IsCut LH (a * p + (l * p + w + 1)))
    (hfree : FreeHeadCuts LH p w M (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l))
    (hlarge : ∀ a l, large a l → a + l ≤ M ∧ l ≤ t)
    (hgR : GriddedBelow p (t * p) R⁻¹) (hgR' : GriddedBelow p (t * p) R'⁻¹) :
    PrivateRowsColumnsZero (projOpOf LH H UH) (kOp LH UH UH') p w M := by
  intro i hi r hr1 hr2
  by_cases hin : ∃ a l, large a l ∧ a ≤ i ∧ i < a + l
  · obtain ⟨a, l, hl, hai, hil⟩ := hin
    have hlt : l * p ≤ t * p := Nat.mul_le_mul_right p (hlarge a l hl).2
    exact private_rows_columns_inside hm hp hPR hS hcutH hl (hlarge a l hl).1
      (hgR.mono hlt) (hgR'.mono hlt) hai hil hr1 hr2
  · constructor
    · intro l' hl'
      by_cases hcov : ∃ a l, large a l ∧ a ≤ i + 1 ∧ i + 1 ≤ a + l
      · obtain ⟨a, l, hl, ha1, ha2⟩ := hcov
        have hai : a = i + 1 := by
          by_contra hne
          exact hin ⟨a, l, hl, by omega, by omega⟩
        subst hai
        exact ext_eq_zero_of_cutAt (cutAt_projOpOf H UH (hcutH _ _ hl).1)
          (by rw [Nat.add_mul]; omega) hl'
      · exact ext_eq_zero_of_cutAt (cutAt_projOpOf H UH (hfree (i + 1) (by omega) hcov).1)
          (by rw [Nat.add_mul]; omega) hl'
    · intro k hk
      by_cases hcov : ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l
      · obtain ⟨a, l, hl, ha1, ha2⟩ := hcov
        have hai : i = a + l := by
          by_contra hne
          exact hin ⟨a, l, hl, ha1, by omega⟩
        subst hai
        have : (a + l) * p = a * p + l * p := Nat.add_mul a l p
        exact ext_eq_zero_of_cutAt (cutAt_kOp UH UH' (hcutH _ _ hl).2) (by omega) (by omega)
      · exact ext_eq_zero_of_cutAt (cutAt_kOp UH UH' (hfree i (by omega) hcov).1) hk (by omega)

end Layout

/-! ### The first head -/

section FirstHead

variable {H UH UT UH' UT' R R' : K⟦X⟧} {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {p w M : ℕ} {large : ℕ → ℕ → Prop}

/-- A series equal to `1` below `p` has an inverse equal to `1` below `p`. -/
theorem inv_agree_one {R : K⟦X⟧} (h : AgreeBelow p R 1) (hp : 0 < p) :
    constantCoeff R⁻¹ = 1 ∧ ∀ d, 0 < d → d < p → coeff d R⁻¹ = 0 := by
  have h0 : constantCoeff R ≠ 0 := by
    have := h 0 hp
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    simp [this]
  have h1 : AgreeBelow p R⁻¹ (1 : K⟦X⟧)⁻¹ := h.inv h0 (by simp)
  rw [inv_one] at h1
  refine ⟨?_, fun d hd hdp => ?_⟩
  · have := h1 0 hp
    simpa [coeff_zero_eq_constantCoeff_apply] using this
  · rw [h1 d hdp, coeff_one, if_neg (by omega)]

/-- **`LocalRowsAgree`, from the restrictions of `lem:strip`.**  At the start `a p` of a large
interval, the positive local rows of the first principal head block of `P` and of `𝒦` on the mate
equal those of the trial, for ratios equal to `1` below `p` (`lem:windows`): a nongrid row of the
trial sees no input beyond its band, so no late right shift reaches it. -/
theorem localRowsAgree_of_strip (hm : m = M * p + w) (hp : p ≠ 0) (hw : w < p)
    (hPR : PrivateReturn H UH UT UH' UT' R R' LH LT p w large)
    (hS : StripBounds (projOpOf LT H UT) (kOp LT UT UT') p w M) {a l : ℕ} (hl : large a l)
    (haM : a < M) (hwin : a * p + (l * p + w + 1) ≤ m + 1) (hR : AgreeBelow p R 1)
    (hR' : AgreeBelow p R' 1) :
    LocalRowsAgree (projOpOf LH H UH) (projOpOf LT H UT) (kOp LH UH UH') (kOp LT UT UT')
      (a * p) w := by
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  obtain ⟨hi0, hid⟩ := inv_agree_one hR hpos
  obtain ⟨hr0, hrd⟩ := inv_agree_one hR' hpos
  have hR0 : constantCoeff R = 1 := by
    have := hR 0 hpos
    rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_one] at this
  have hR'0 : constantCoeff R' = 1 := by
    have := hR' 0 hpos
    rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_one] at this
  have hRd : ∀ d, 0 < d → d < p → coeff d R = 0 := fun d hd hdp => by
    rw [hR d hdp, coeff_one, if_neg (by omega)]
  have hR'd : ∀ d, 0 < d → d < p → coeff d R' = 0 := fun d hd hdp => by
    rw [hR' d hdp, coeff_one, if_neg (by omega)]
  have hproj := hPR.projection a l hl hwin
  have hkern := hPR.kernel a l hl hwin
  have hws : w < l * p + w + 1 := by omega
  intro i j hi
  have hi2 := i.2
  have hj2 := j.2
  have hiw : (i : ℕ) < p := by omega
  constructor
  · have e := congrFun (congrFun hproj ⟨i, by omega⟩ ) ⟨j, by omega⟩
    have h1 := entry_eq_of_firstBand (s := l * p + w) hi0 hR0 hid hRd
      (blk (projOpOf LT H UT) (a * p) (a * p) (l * p + w + 1)) ⟨i, by omega⟩ ⟨j, by omega⟩
      hiw (fun j' hj' => local_rowP hp hS a _ p (by nlinarith) ⟨i, by omega⟩ j' hiw
        (fun h => by
          have h' : p ∣ (i : ℕ) := h
          have := Nat.le_of_dvd (by omega) h'
          omega)
        (by rw [Nat.div_eq_of_lt hiw]; simpa using hj'))
    rw [← e] at h1
    exact h1
  · have e := congrFun (congrFun hkern ⟨i, by omega⟩ ) ⟨j, by omega⟩
    have h1 := entry_eq_of_firstBand (s := l * p + w) hi0 hr0 hid hrd
      (blk (kOp LT UT UT') (a * p) (a * p) (l * p + w + 1)) ⟨i, by omega⟩ ⟨j, by omega⟩
      hiw (fun j' hj' => local_rowK hp hS a _ p (by nlinarith) ⟨i, by omega⟩ j' hiw
        (fun h => by
          have h' : p ∣ (i : ℕ) := h
          have := Nat.le_of_dvd (by omega) h'
          omega)
        (by rw [Nat.div_eq_of_lt hiw]; simpa using hj'))
    rw [← e] at h1
    exact h1

end FirstHead

end SkewRestorationClock.Grid
