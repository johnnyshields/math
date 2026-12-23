/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedMiddle.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedAbs3

/-!
# `lem:signed`, the earlier levels depend on residues only

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "Unless all three residues are zero, the last sum depends only on the
residues.  Indeed split each earlier level into its periodic and simultaneous parts.  A
simultaneous value times the sum of the two opposite periodic values vanishes by reflection: the
other two arguments sum to the other center.  Two simultaneous factors require two zero residues
and both centers zero, hence three zero residues."

For a pair of regular lists `f` (level `v`) and `g` (level `u`) with their skew symmetries,
`ysym_shift`: `𝒴(f, g)` at `(i + q, j, l - q)` equals `𝒴(f, g)` at `(i, j, l)` when
`i + j + l ≡ w - v - u (mod q)` and the three residues are not all `w`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K] [CharZero K]

/-- A list regular at level `v`: periodic under `q` off the simultaneous class, skew about `w - v`. -/
structure RegList (K : Type*) [Field K] (q p : ℕ) (w v : ℤ) (f : ℤ → K) : Prop where
  per : ∀ y : ℤ, ¬ (y ≡ w [ZMOD q] ∧ y + v ≡ 0 [ZMOD q]) → f (y + q) = f y
  skew : ∀ c c' : ℤ, c + c' ≡ w - v [ZMOD p] → f c = - f c'

theorem RegList.class_eq {f : ℤ → K} {q p : ℕ} {w v : ℤ} (hf : RegList K q p w v f) {c : ℤ}
    (hc : ¬ (c ≡ w [ZMOD q] ∧ c + v ≡ 0 [ZMOD q])) {y : ℤ} (hy : y ≡ c [ZMOD q]) : f y = f c := by
  have hcl : ∀ k : ℤ, c + k * q ≡ c [ZMOD q] := fun k => Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  have h := fun k : ℤ => hf.per (c + k * q) (fun h => hc ⟨(hcl k).symm.trans h.1,
    ((hcl k).symm.add (Int.ModEq.refl v)).trans h.2⟩)
  have := class_const (F := f) (q := q) (y₀ := c) (fun k => h k) hy
  exact this

theorem RegList.skew_q {f : ℤ → K} {q p : ℕ} (hqp : q ∣ p) {w v : ℤ} (hf : RegList K q p w v f)
    {c c' : ℤ} (hc : ¬ (c ≡ w [ZMOD q] ∧ c + v ≡ 0 [ZMOD q]))
    (hc' : ¬ (c' ≡ w [ZMOD q] ∧ c' + v ≡ 0 [ZMOD q])) (hcc : c + c' ≡ w - v [ZMOD q]) :
    f c = - f c' := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hcc.symm
  have hcl : c' + (-m) * q ≡ c' [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨m, by ring⟩
  have h1 := hf.class_eq hc' hcl
  rw [← h1]
  exact hf.skew c (c' + (-m) * q) (by
    have : c + (c' + (-m) * q) = w - v := by linear_combination hm
    rw [this])

/-- The simultaneous class of `g` is `w` itself only if `u ≡ -w`. -/
theorem RegList.per_of_ne {f : ℤ → K} {q p : ℕ} {w v : ℤ} (hf : RegList K q p w v f)
    (hv : ¬ v ≡ -w [ZMOD q]) (y : ℤ) : f (y + q) = f y := by
  refine hf.per y (fun h => hv ?_)
  have := h.2.sub h.1
  rw [show y + v - y = v by ring, show (0 : ℤ) - w = -w by ring] at this
  exact (by simpa using this : v ≡ -w [ZMOD q]) |>.trans (Int.ModEq.refl _)

/-- `𝒴` on lists indexed by `ℤ`. -/
def ysymZ (f g : ℤ → K) (i j l : ℤ) : K :=
  f i * (g j + g l) + f j * (g i + g l) + f l * (g i + g j)

theorem RegList.vanish {g : ℤ → K} {q p : ℕ} (hqp : q ∣ p) {w u : ℤ} (hg : RegList K q p w u g)
    {j l : ℤ} (hj : ¬ (j ≡ w [ZMOD q] ∧ j + u ≡ 0 [ZMOD q]))
    (hjl : j + l ≡ w - u [ZMOD q]) : g j + g l = 0 := by
  have hl : ¬ (l ≡ w [ZMOD q] ∧ l + u ≡ 0 [ZMOD q]) := by
    rintro ⟨h1, h2⟩
    apply hj
    have hu : u ≡ -w [ZMOD q] := by
      have := h2.sub h1
      rw [show l + u - l = u by ring] at this
      simpa using this
    have hj1 : j ≡ w - u - l [ZMOD q] := by
      have := hjl.sub_right l
      rw [show j + l - l = j by ring] at this
      exact this
    have hj2 : w - u - l ≡ w - (-w) - w [ZMOD q] := ((Int.ModEq.refl w).sub hu).sub h1
    have hjw : j ≡ w [ZMOD q] := by
      have := hj1.trans hj2
      rw [show w - -w - w = w by ring] at this
      exact this
    refine ⟨hjw, ?_⟩
    have := (hjw.add hu)
    simpa using this
  have := hg.skew_q hqp hj hl hjl
  linear_combination this

theorem sum_minus_grid {q : ℤ} {w v u S y : ℤ} (hs : S ≡ w - v - u [ZMOD q]) (hy : y ≡ w [ZMOD q])
    (hv : v ≡ -w [ZMOD q]) : S - y ≡ w - u [ZMOD q] := by
  have h1 := hs.sub hy
  have h4 : w - v - u - w ≡ w - -w - u - w [ZMOD q] :=
    (((Int.ModEq.refl w).sub hv).sub (Int.ModEq.refl u)).sub (Int.ModEq.refl w)
  rw [show w - -w - u - w = w - u by ring] at h4
  exact h1.trans h4

theorem sum_minus_grid' {q : ℤ} {w v u S y : ℤ} (hs : S ≡ w - v - u [ZMOD q]) (hy : y ≡ w [ZMOD q])
    (hu : u ≡ -w [ZMOD q]) : S - y ≡ w - v [ZMOD q] := by
  have h1 := hs.sub hy
  have h4 : w - v - u - w ≡ w - v - -w - w [ZMOD q] :=
    (((Int.ModEq.refl w).sub (Int.ModEq.refl v)).sub hu).sub (Int.ModEq.refl w)
  rw [show w - v - -w - w = w - v by ring] at h4
  exact h1.trans h4

theorem ysymZ_shift [CharZero K] {q p : ℕ} (hqp : q ∣ p) {w v u : ℤ} {f g : ℤ → K}
    (hf : RegList K q p w v f) (hg : RegList K q p w u g) {i j l : ℤ}
    (hs : i + j + l ≡ w - v - u [ZMOD q])
    (hn : ¬ (i ≡ w [ZMOD q] ∧ j ≡ w [ZMOD q] ∧ l ≡ w [ZMOD q])) :
    ysymZ f g (i + q) j (l - q) = ysymZ f g i j l := by
  have hmq : ∀ a : ℤ, a - q ≡ a [ZMOD q] := fun a => Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  have hpq : ∀ a : ℤ, a + q ≡ a [ZMOD q] := fun a => Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  -- nonsimultaneity
  have nsf : ∀ y, ¬ y ≡ w [ZMOD q] → ¬ (y ≡ w [ZMOD q] ∧ y + v ≡ 0 [ZMOD q]) := fun y h h' => h h'.1
  have nsg : ∀ y, ¬ y ≡ w [ZMOD q] → ¬ (y ≡ w [ZMOD q] ∧ y + u ≡ 0 [ZMOD q]) := fun y h h' => h h'.1
  have nsf' : ∀ y, ¬ v ≡ -w [ZMOD q] → ¬ (y ≡ w [ZMOD q] ∧ y + v ≡ 0 [ZMOD q]) := by
    intro y hv ⟨h1, h2⟩; apply hv
    have := h2.sub h1
    rw [show y + v - y = v by ring] at this; simpa using this
  have nsg' : ∀ y, ¬ u ≡ -w [ZMOD q] → ¬ (y ≡ w [ZMOD q] ∧ y + u ≡ 0 [ZMOD q]) := by
    intro y hv ⟨h1, h2⟩; apply hv
    have := h2.sub h1
    rw [show y + u - y = u by ring] at this; simpa using this
  have fi : ∀ y, (¬ y ≡ w [ZMOD q] ∨ ¬ v ≡ -w [ZMOD q]) → f (y + q) = f y := by
    intro y h; rcases h with h | h
    · exact hf.per y (nsf y h)
    · exact hf.per y (nsf' y h)
  have gi : ∀ y, (¬ y ≡ w [ZMOD q] ∨ ¬ u ≡ -w [ZMOD q]) → g (y + q) = g y := by
    intro y h; rcases h with h | h
    · exact hg.per y (nsg y h)
    · exact hg.per y (nsg' y h)
  have fl : ∀ y, (¬ y ≡ w [ZMOD q] ∨ ¬ v ≡ -w [ZMOD q]) → f (y - q) = f y := by
    intro y h
    have := fi (y - q) (by rcases h with h | h; exacts [Or.inl fun h' => h ((hmq y).symm.trans h'), Or.inr h])
    rw [sub_add_cancel] at this; exact this.symm
  have gl : ∀ y, (¬ y ≡ w [ZMOD q] ∨ ¬ u ≡ -w [ZMOD q]) → g (y - q) = g y := by
    intro y h
    have := gi (y - q) (by rcases h with h | h; exacts [Or.inl fun h' => h ((hmq y).symm.trans h'), Or.inr h])
    rw [sub_add_cancel] at this; exact this.symm
  have hi' : i + q ≡ i [ZMOD q] := hpq i
  -- sums of pairs
  have hjl : ∀ y, y ≡ w [ZMOD q] → j + l ≡ w - v - u - w [ZMOD q] ∨ True := fun _ _ => Or.inr trivial
  unfold ysymZ
  by_cases hFv : v ≡ -w [ZMOD q] <;> by_cases hGu : u ≡ -w [ZMOD q]
  · -- both simultaneous classes exist
    have hsum : i + j + l ≡ 3 * w [ZMOD q] := by
      have h1 : w - v - u ≡ w - (-w) - (-w) [ZMOD q] := ((Int.ModEq.refl w).sub hFv).sub hGu
      rw [show w - -w - -w = 3 * w by ring] at h1
      exact hs.trans h1
    by_cases hi : i ≡ w [ZMOD q]
    · have hl : ¬ l ≡ w [ZMOD q] := fun hl => hn ⟨hi, by
        have : j ≡ 3 * w - i - l [ZMOD q] := by
          have := (hsum.sub_right i).sub_right l
          rw [show i + j + l - i - l = j by ring] at this; exact this
        refine this.trans ?_
        have := ((Int.ModEq.refl (3 * w)).sub hi).sub hl
        rw [show 3 * w - w - w = w by ring] at this; exact this, hl⟩
      have hj : ¬ j ≡ w [ZMOD q] := fun hj => hl (by
        have : l ≡ 3 * w - i - j [ZMOD q] := by
          have := (hsum.sub_right i).sub_right j
          rw [show i + j + l - i - j = l by ring] at this; exact this
        refine this.trans ?_
        have := ((Int.ModEq.refl (3 * w)).sub hi).sub hj
        rw [show 3 * w - w - w = w by ring] at this; exact this)
      have hjl2 : j + l ≡ w - u [ZMOD q] := by
        have : j + l ≡ 3 * w - i [ZMOD q] := by
          have := hsum.sub_right i
          rw [show i + j + l - i = j + l by ring] at this; exact this
        refine this.trans ?_
        have h2 := (Int.ModEq.refl (3 * w)).sub hi
        have h3 : w - u ≡ w - -w [ZMOD q] := (Int.ModEq.refl w).sub hGu
        rw [show 3 * w - w = 2 * w by ring] at h2
        rw [show w - -w = 2 * w by ring] at h3
        exact h2.trans h3.symm
      have hjl3 : j + l ≡ w - v [ZMOD q] := by
        have : j + l ≡ 3 * w - i [ZMOD q] := by
          have := hsum.sub_right i
          rw [show i + j + l - i = j + l by ring] at this; exact this
        refine this.trans ?_
        have h2 := (Int.ModEq.refl (3 * w)).sub hi
        have h3 : w - v ≡ w - -w [ZMOD q] := (Int.ModEq.refl w).sub hFv
        rw [show 3 * w - w = 2 * w by ring] at h2
        rw [show w - -w = 2 * w by ring] at h3
        exact h2.trans h3.symm
      have e1 := hg.vanish hqp (nsg j hj) hjl2
      have e2 := hf.vanish hqp (nsf j hj) hjl3
      have hfl' := fl l (Or.inl hl)
      have hgl' := gl l (Or.inl hl)
      rw [hfl', hgl']
      -- f(i+q) = f i + a, g(i+q) = g i + c
      linear_combination (f (i + q) - f i) * e1 + (g (i + q) - g i) * e2
    · by_cases hl : l ≡ w [ZMOD q]
      · have hj : ¬ j ≡ w [ZMOD q] := fun hj => hi (by
          have : i ≡ 3 * w - j - l [ZMOD q] := by
            have := (hsum.sub_right j).sub_right l
            rw [show i + j + l - j - l = i by ring] at this; exact this
          have h2 := ((Int.ModEq.refl (3 * w)).sub hj).sub hl
          rw [show 3 * w - w - w = w by ring] at h2
          exact this.trans h2)
        have hjl2 : i + j ≡ w - u [ZMOD q] := by
          have : i + j ≡ 3 * w - l [ZMOD q] := by
            have := hsum.sub_right l
            rw [show i + j + l - l = i + j by ring] at this; exact this
          refine this.trans ?_
          have h2 := (Int.ModEq.refl (3 * w)).sub hl
          have h3 : w - u ≡ w - -w [ZMOD q] := (Int.ModEq.refl w).sub hGu
          rw [show 3 * w - w = 2 * w by ring] at h2
          rw [show w - -w = 2 * w by ring] at h3
          exact h2.trans h3.symm
        have hjl3 : i + j ≡ w - v [ZMOD q] := by
          have : i + j ≡ 3 * w - l [ZMOD q] := by
            have := hsum.sub_right l
            rw [show i + j + l - l = i + j by ring] at this; exact this
          refine this.trans ?_
          have h2 := (Int.ModEq.refl (3 * w)).sub hl
          have h3 : w - v ≡ w - -w [ZMOD q] := (Int.ModEq.refl w).sub hFv
          rw [show 3 * w - w = 2 * w by ring] at h2
          rw [show w - -w = 2 * w by ring] at h3
          exact h2.trans h3.symm
        have e1 := hg.vanish hqp (nsg i hi) hjl2
        have e2 := hf.vanish hqp (nsf i hi) hjl3
        have hfi' := fi i (Or.inl hi)
        have hgi' := gi i (Or.inl hi)
        rw [hfi', hgi']
        linear_combination (-(f l - f (l - q))) * e1 + (-(g l - g (l - q))) * e2
      · rw [fi i (Or.inl hi), gi i (Or.inl hi), fl l (Or.inl hl), gl l (Or.inl hl)]
  · -- only `f` has a simultaneous class
    rw [gi i (Or.inr hGu), gl l (Or.inr hGu)]
    have ha : (f (i + q) - f i) * (g j + g l) = 0 := by
      by_cases hi : i ≡ w [ZMOD q]
      · have hjl : j + l ≡ w - u [ZMOD q] := by
          have := sum_minus_grid hs hi hFv
          rw [show i + j + l - i = j + l by ring] at this; exact this
        rw [hg.vanish hqp (nsg' j hGu) hjl, mul_zero]
      · rw [fi i (Or.inl hi), sub_self, zero_mul]
    have ha' : (f l - f (l - q)) * (g i + g j) = 0 := by
      by_cases hl : l ≡ w [ZMOD q]
      · have hjl : i + j ≡ w - u [ZMOD q] := by
          have := sum_minus_grid hs hl hFv
          rw [show i + j + l - l = i + j by ring] at this; exact this
        rw [hg.vanish hqp (nsg' i hGu) hjl, mul_zero]
      · rw [fl l (Or.inl hl), sub_self, zero_mul]
    linear_combination ha - ha'
  · -- only `g` has a simultaneous class
    rw [fi i (Or.inr hFv), fl l (Or.inr hFv)]
    have ha : (g (i + q) - g i) * (f j + f l) = 0 := by
      by_cases hi : i ≡ w [ZMOD q]
      · have hjl : j + l ≡ w - v [ZMOD q] := by
          have := sum_minus_grid' hs hi hGu
          rw [show i + j + l - i = j + l by ring] at this; exact this
        rw [hf.vanish hqp (nsf' j hFv) hjl, mul_zero]
      · rw [gi i (Or.inl hi), sub_self, zero_mul]
    have ha' : (g l - g (l - q)) * (f i + f j) = 0 := by
      by_cases hl : l ≡ w [ZMOD q]
      · have hjl : i + j ≡ w - v [ZMOD q] := by
          have := sum_minus_grid' hs hl hGu
          rw [show i + j + l - l = i + j by ring] at this; exact this
        rw [hf.vanish hqp (nsf' i hFv) hjl, mul_zero]
      · rw [gl l (Or.inl hl), sub_self, zero_mul]
    linear_combination ha - ha'
  · rw [fi i (Or.inr hFv), gi i (Or.inr hGu), fl l (Or.inr hFv), gl l (Or.inr hGu)]

end SkewRestorationClock.Domino
