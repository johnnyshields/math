/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Prepared

/-!
# The aligned and overhang ranges at `P = l`: their cases

`shields-2026-skew-existence-ayb.tex`, `subsec:unreduced-lower`, `subsec:short-first`,
`subsec:lower-overhang`.  Neither range is proved here.

* `gridStep`: the period `gcd (p, I, J : X_{IJ} ≠ 0, I + J < s)` of the normalized array below a
  total `s`, with `l ∣ gridStep ∣ p`.
* `alignedPrepared_of`: `AlignedPreparedStatement` from the equal heads (`G ∣ n - m`) and the long
  history (`G ∤ n - m`, hence `p ∤ n`).
* `overhangPrepared_of`: `OverhangPreparedStatement` from the extra visible degree (`l = p`) and
  the overhang proper (`l < p`), with the parameters `0 < n - m < p`, `p - (n - m) ≤ N - n < l`.
-/

namespace SkewExistenceAyb.Induction

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes

/-- The period of the entries of `X` of total below `s`, together with `p`. -/
noncomputable def gridStep (N p s : ℕ) (X : ℕ → ℕ → HField) : ℕ := by
  classical
  exact Nat.gcd p
    (((range (N + 1) ×ˢ range (N + 1)).filter fun q => q.1 + q.2 < s ∧ X q.1 q.2 ≠ 0).gcd
      fun q => Nat.gcd q.1 q.2)

theorem gridStep_dvd (N p s : ℕ) (X : ℕ → ℕ → HField) : gridStep N p s X ∣ p :=
  Nat.gcd_dvd_left _ _

/-- The entries below the total lie on the period. -/
theorem grid_gridStep (N p s : ℕ) (X : ℕ → ℕ → HField) : Grid N (gridStep N p s X) s X := by
  classical
  intro u v hu hv huv ne
  have mem : (u, v) ∈ (range (N + 1) ×ˢ range (N + 1)).filter
      fun q => q.1 + q.2 < s ∧ X q.1 q.2 ≠ 0 :=
    mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, huv, ne⟩
  have d : gridStep N p s X ∣ Nat.gcd u v :=
    (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd mem)
  exact ⟨d.trans (Nat.gcd_dvd_left _ _), d.trans (Nat.gcd_dvd_right _ _)⟩

/-- A grid through the span bounds the period from below. -/
theorem dvd_gridStep {N p s l : ℕ} {X : ℕ → ℕ → HField} (G : Grid N l (N + 1) X) (lp : l ∣ p)
    (sN : s ≤ N + 1) : l ∣ gridStep N p s X := by
  classical
  refine Nat.dvd_gcd lp (Finset.dvd_gcd fun q hq => ?_)
  rw [mem_filter, mem_product, mem_range, mem_range] at hq
  have := G q.1 q.2 (by omega) (by omega) (by omega) hq.2.2
  exact Nat.dvd_gcd this.1 this.2

/-- The period grows as the total falls. -/
theorem gridStep_mono {N p s s' : ℕ} {X : ℕ → ℕ → HField} (h : s ≤ s') :
    gridStep N p s' X ∣ gridStep N p s X := by
  classical
  refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Finset.dvd_gcd fun q hq => ?_)
  rw [mem_filter] at hq
  exact (Nat.gcd_dvd_right _ _).trans
    (Finset.gcd_dvd (mem_filter.2 ⟨hq.1, hq.2.1.trans_le h, hq.2.2⟩))

/-- A case of the aligned or overhang range, with the normalized arrays and the condition `C` on
`(N, m, n, p, l, X)`. -/
def GridRangeCase (C : (N m n p l : ℕ) → (ℕ → ℕ → HField) → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      n < N → m < n → q₀ ≤ D → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W → N - n < l →
      ∀ (φ : PowerSeries HField), Gridded h m n l D q₀ l φ →
      ∀ (X Y : ℕ → ℕ → HField), Prepared h m Q p X Y → Grid N l (N + 1) X → C N m n p l X →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **Equal shifted heads** (`subsec:shifted-axis`): `p ≤ n - m` and the period below `n` divides
`n - m`.  Not proved here. -/
def AlignedEqualHeadStatement : Prop :=
  GridRangeCase fun N m n p l X =>
    p ≤ n - m ∧ l ∣ gridStep N p n X ∧ gridStep N p n X ∣ p ∧ gridStep N p n X ∣ n - m

/-- **The long history** (`subsec:shifted-axis`, last part): `p ≤ n - m` and the period below `n`
does not divide `n - m`; the periods below `n` and below `m + p` satisfy `l ∣ G ∣ E ∣ p`.  Not
proved here. -/
def AlignedLongHistoryStatement : Prop :=
  GridRangeCase fun N m n p l X =>
    p ≤ n - m ∧ l ∣ gridStep N p n X ∧ gridStep N p n X ∣ gridStep N p (m + p) X ∧
      gridStep N p (m + p) X ∣ p ∧ ¬gridStep N p n X ∣ n - m ∧ ¬p ∣ n

theorem alignedPrepared_of (equal : AlignedEqualHeadStatement)
    (long : AlignedLongHistoryStatement) : AlignedPreparedStatement := by
  intro N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre grid range
  have lG : l ∣ gridStep N p n X := dvd_gridStep grid LD.l_dvd (by omega)
  have Gp := gridStep_dvd N p n X
  by_cases c : gridStep N p n X ∣ n - m
  · exact equal N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre
      grid ⟨range, lG, Gp, c⟩
  refine long N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre grid
    ⟨range, lG, gridStep_mono (by omega), gridStep_dvd _ _ _ _, c, fun pn => c ?_⟩
  exact Gp.trans (Nat.dvd_sub pn LD.p_dvd)

/-- **One extra visible degree** (`eq:short-extra`): the overhang with `l = p`.  Not proved
here. -/
def ExtraDegreeStatement : Prop :=
  GridRangeCase fun N m n p l _ =>
    l = p ∧ 0 < n - m ∧ n - m < p ∧ p - (n - m) ≤ N - n ∧ N - n < p ∧ ¬p ∣ n

/-- **The overhang of the true interval** (`subsec:lower-overhang`): `l < p`.  Not proved here. -/
def OverhangProperStatement : Prop :=
  GridRangeCase fun N m n p l _ =>
    l < p ∧ l ∣ p ∧ 0 < n - m ∧ n - m < p ∧ p - (n - m) ≤ N - n ∧ N - n < l ∧ ¬p ∣ n

theorem overhangPrepared_of (extra : ExtraDegreeStatement) (proper : OverhangProperStatement) :
    OverhangPreparedStatement := by
  intro N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre grid range
  obtain ⟨past, within⟩ := range
  have H0 : 0 < n - m := by omega
  have pn : ¬p ∣ n := fun c => by
    have := Nat.le_of_dvd H0 (Nat.dvd_sub c LD.p_dvd)
    omega
  have lp : l ≤ p := Nat.le_of_dvd (by omega) LD.l_dvd
  rcases eq_or_lt_of_le lp with e | c
  · exact extra N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre
      grid ⟨e, H0, by omega, by omega, by omega, pn⟩
  exact proper N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre grid
    ⟨c, LD.l_dvd, H0, by omega, by omega, small, pn⟩

end SkewExistenceAyb.Induction
