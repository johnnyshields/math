/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.PrivatePeriods
import SkewExistenceAyb.Grids.LaterCase
import SkewRestorationClock.Compensation.Comp2LemPrivatePeriod

/-!
# From the private periods to a template: the one-sided period criterion

The private lists of a neutral strip are the signed levels of its cyclic projection.  The private
periods of `private_joint_period` are hypothesis (1) of the one-sided period criterion of the
companion paper (`stripLeast_all`), so two strips with the same private lists have a template at one
and the same `d`, a multiple of `p`.

With this, the earlier case of `lem:smaller-grid` is reduced to `ProjectionData`: the strips of the
two marked words, the difference of their projections with its commutator identity, and the passage
from templates on the two strips back to a common template of the words.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewRestorationClock.Operators SkewRestorationClock.Domino SkewRestorationClock.Compensation
open SkewExistenceAyb.Induction Finset

variable {f : ℕ}

/-- The private list of a strip in the coordinates of the paper: `P_t (x)` is the entry at output
`x` and input `x + t`, that is, the signed level `-t` at the input. -/
noncomputable def stripList (S : AnyStrip LambdaField f jtSeries) (t x : ℤ) : HField :=
  sLevel (cycProj S.L jtSeries S.û) (-t) ((x + t) % (f : ℤ)).toNat

theorem stripList_periodic (S : AnyStrip LambdaField f jtSeries) (t x : ℤ) :
    stripList S t (x + f) = stripList S t x := by
  unfold stripList
  rw [show x + (f : ℤ) + t = (x + t) + f by ring, Int.add_emod_right]

theorem stripList_top (S : AnyStrip LambdaField f jtSeries) (f0 : 0 < f) {t : ℤ} (x : ℤ)
    (ht : (f : ℤ) ≤ t) : stripList S t x = 0 := by
  unfold stripList sLevel
  rw [ite_eq_right]
  have h1 := Int.emod_lt_of_pos (x + t) (show (0 : ℤ) < f by exact_mod_cast f0)
  have h2 := Int.emod_nonneg (x + t) (show (f : ℤ) ≠ 0 by omega)
  have h3 : ((x + t) % (f : ℤ)).toNat % f ≤ ((x + t) % (f : ℤ)).toNat := Nat.mod_le _ _
  omega

/-- A signed level is the list at the corresponding output. -/
theorem sLevel_eq_stripList (S : AnyStrip LambdaField f jtSeries) (v : ℤ) (i : ℕ) :
    sLevel (cycProj S.L jtSeries S.û) v i = stripList S (-v) ((i : ℤ) + v) := by
  unfold stripList
  rw [neg_neg, show (i : ℤ) + v + -v = i by ring, ← Int.natCast_mod, Int.toNat_natCast]
  unfold sLevel
  rw [Nat.mod_mod]

/-- A period of the private lists at the reaches `t ≥ -n` is a joint period of the levels `≤ n`. -/
theorem privJoint_of_list {S : AnyStrip LambdaField f jtSeries} {g c : ℕ} {n : ℤ}
    (h : ∀ t x : ℤ, ¬(g : ℤ) ∣ x → -n ≤ t → stripList S t (x + c) = stripList S t x) :
    PrivJoint g c (cycProj S.L jtSeries S.û) n := by
  intro v i hv hi
  rw [sLevel_eq_stripList, sLevel_eq_stripList,
    show ((i + c : ℕ) : ℤ) + v = (i : ℤ) + v + c by push_cast; ring]
  exact h _ _ hi (by omega)

theorem list_of_privJoint {S : AnyStrip LambdaField f jtSeries} {g c : ℕ} {n : ℤ} (f0 : 0 < f)
    (gf : g ∣ f) (h : PrivJoint g c (cycProj S.L jtSeries S.û) n) (t x : ℤ) (hx : ¬(g : ℤ) ∣ x)
    (ht : -n ≤ t) : stripList S t (x + c) = stripList S t x := by
  -- an input representing the row
  set i := ((x + t) % (f : ℤ)).toNat with hi
  have i0 : (i : ℤ) = (x + t) % f :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have dv : (f : ℤ) ∣ (i : ℤ) - (x + t) := by
    rw [i0]
    exact ⟨-((x + t) / f), by
      have := Int.emod_add_mul_ediv (x + t) f
      linear_combination this⟩
  have key : ∀ e : ℕ, stripList S t (x + e) = sLevel (cycProj S.L jtSeries S.û) (-t) (i + e) := by
    intro e
    unfold stripList
    have : (x + (e : ℤ) + t) % (f : ℤ) = (((i + e : ℕ)) : ℤ) % f := by
      refine Int.ModEq.symm (Int.modEq_iff_dvd.2 ?_)
      have := dvd_neg.2 dv
      rwa [show -((i : ℤ) - (x + t)) = x + e + t - ((i + e : ℕ) : ℤ) by push_cast; ring] at this
    rw [this, ← Int.natCast_mod, Int.toNat_natCast]
    unfold sLevel
    rw [Nat.mod_mod]
  have k0 := key 0
  rw [Nat.cast_zero, add_zero, add_zero] at k0
  rw [key c, k0]
  refine h _ _ (by omega) fun c' => hx ?_
  have h1 : (g : ℤ) ∣ (i : ℤ) - (x + t) := (Int.natCast_dvd_natCast.2 gf).trans dv
  have h2 := dvd_sub c' h1
  rwa [show (i : ℤ) + -t - ((i : ℤ) - (x + t)) = x by ring] at h2

/-- **The common template of two strips.**  Two strips of period `f` with the same private lists,
which have the joint period `D` through the reaches `t ≥ 2 - D`, have templates at one `d` with
`p ∣ d ∣ D`. -/
theorem exists_common_stripTmpl (f0 : 0 < f) (S S' : AnyStrip LambdaField f jtSeries) {p D : ℕ}
    (hp : 2 ≤ p) (pD : p ∣ D) (Df : D ∣ f)
    (agree : ∀ t x : ℤ, ¬(p : ℤ) ∣ x → 2 - (f : ℤ) ≤ t → stripList S' t x = stripList S t x)
    (per : ∀ t x : ℤ, ¬(p : ℤ) ∣ x → 2 - (D : ℤ) ≤ t → stripList S t (x + D) = stripList S t x) :
    ∃ d : ℕ, p ∣ d ∧ d ∣ D ∧ StripTmpl S d ∧ StripTmpl S' d := by
  have pf : p ∣ f := pD.trans Df
  have J : PrivJoint p D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) :=
    privJoint_of_list fun t x hx ht => per t x hx (by omega)
  have shift : ∀ x : ℤ, ¬(p : ℤ) ∣ x → ¬(p : ℤ) ∣ x + D := fun x hx c =>
    hx ((dvd_add_left (Int.natCast_dvd_natCast.2 pD)).1 c)
  have J' : PrivJoint p D (cycProj S'.L jtSeries S'.û) ((D : ℤ) - 2) :=
    privJoint_of_list fun t x hx ht => by
      have : (D : ℤ) ≤ f := by exact_mod_cast Nat.le_of_dvd f0 Df
      rw [agree t _ (shift x hx) (by omega), agree t x hx (by omega)]
      exact per t x hx (by omega)
  obtain ⟨d, pd, dD, hT, least⟩ := stripLeast_all f0 S p D hp pD Df J
  obtain ⟨d', pd', dD', hT', least'⟩ := stripLeast_all f0 S' p D hp pD Df J'
  have D0 : 0 < D := Nat.pos_of_dvd_of_pos Df f0
  have d0 : 0 < d := Nat.pos_of_dvd_of_pos dD D0
  have d0' : 0 < d' := Nat.pos_of_dvd_of_pos dD' D0
  -- a template on one strip is a joint period of the other
  have cross : ∀ (A B : AnyStrip LambdaField f jtSeries) (e : ℕ), p ∣ e → e ∣ D → StripTmpl A e →
      (∀ t x : ℤ, ¬(p : ℤ) ∣ x → 2 - (f : ℤ) ≤ t → stripList B t x = stripList A t x) →
      PrivJoint p e (cycProj B.L jtSeries B.û) ((D : ℤ) - 2) := by
    intro A B e pe eD hA hAB
    have off := offGrid_of_stripTmpl f0 A (eD.trans Df) hA ((D : ℤ) - 2)
    have hA' : PrivJoint p e (cycProj A.L jtSeries A.û) ((D : ℤ) - 2) := fun v i hv hi =>
      off v i hv fun c => hi ((Int.natCast_dvd_natCast.2 pe).trans c)
    refine privJoint_of_list fun t x hx ht => ?_
    have s : ¬(p : ℤ) ∣ x + e := fun c => hx ((dvd_add_left (Int.natCast_dvd_natCast.2 pe)).1 c)
    have : (D : ℤ) ≤ f := by exact_mod_cast Nat.le_of_dvd f0 Df
    rw [hAB t _ s (by omega), hAB t x hx (by omega)]
    exact list_of_privJoint f0 pf hA' t x hx ht
  have le1 : d ≤ d' := least d' d0' pd'
    (cross S' S d' pd' dD' hT' fun t x hx ht => (agree t x hx ht).symm)
  have le2 : d' ≤ d := least' d d0 pd (cross S S' d pd dD hT agree)
  have : d = d' := le_antisymm le1 le2
  exact ⟨d, pd, dD, hT, this ▸ hT'⟩

/-- **The data of the earlier case which are not constructed.**  For the arrow `A → B` of divisor
`p` and a pitch `f` of the common template of `A`, `B*`: strips `S`, `S'` of period `f = p n` with
the same private lists (the projections of the two words), a difference array `Λ` on the grid of
`p` satisfying the private commutator identity `eq:priv-comm` with the list of `S` and responding
on a row `0 < k < f`, and the restoration of the upper masks, which turns a template on both strips
at a `d` dividing `f` and every responding row into a common template of the two words. -/
def ProjectionData (A B : Diagram) (p f : ℕ) : Prop :=
  ∃ (n M : ℕ) (_ : NeZero n) (_ : f = p * n) (Λ : ℤ → ℤ → HField)
    (S S' : AnyStrip LambdaField f jtSeries),
    (∀ j : ℤ, 0 ≤ j → j < f → ∀ k : ℤ, Λ k j ≠ 0 → (p : ℤ) ∣ k ∧ 0 ≤ k ∧ k < M) ∧
    (∀ t x : ℤ, ¬(p : ℤ) ∣ x → 2 - (f : ℤ) ≤ t → stripList S' t x = stripList S t x) ∧
    (∀ j l C : ℤ, 0 ≤ j → j < f → 0 ≤ l → l < f → C ≤ f - 1 → ¬(p : ℤ) ∣ j + l + C →
      (∑ k ∈ range M, Λ k j * (stripList S (k - j - C) (l - (k - j - C))
          - stripList S (k - j - C) (l - (k - j - C) + k)))
        + ∑ k ∈ range M, Λ k l * (stripList S (k - l - C) (j - (k - l - C))
          - stripList S (k - l - C) (j - (k - l - C) + k)) = 0) ∧
    (∃ k : ℕ, 0 < k ∧ k < f ∧ ∃ j : ℤ, 0 ≤ j ∧ j < f ∧ Λ k j ≠ 0) ∧
    ∀ d, p ∣ d → d ∣ f → (∀ k : ℕ, k < f → (∃ j : ℤ, 0 ≤ j ∧ j < f ∧ Λ k j ≠ 0) → d ∣ k) →
      StripTmpl S d → StripTmpl S' d → CommonTemplate d A B

/-- **The earlier case from the projection data.**  The private tensor comparison and the one-sided
period criterion give templates on the two strips at one `d` with `p ∣ d`, the data restore the
masks, and `lem:port-quotient` forces `d = p`.  Conditional on three statements of the companion
paper and on `ProjectionData`. -/
theorem earlierCase_of_projectionData (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ}
    (data : ∀ (A B : Diagram) (h : IsNonrotationPair A B), span A < N →
      1 < gridDivisor h.left h.right → ∀ f, gridDivisor h.left h.right < f → f ≤ span A / 2 →
      CommonTemplate f A (rotate B) → LagLt h.left h.right f →
      ProjectionData A B (gridDivisor h.left h.right) f) :
    EarlierCaseStatement N := by
  intro _ A B h hsp hp f hpf hfA ht hlag
  obtain ⟨n, M, _, hf, Λ, S, S', hgrid, agree, hcomm, ⟨k0, kpos, k0f, j0, hj0, hj0f, hne⟩,
    restore⟩ :=
    data A B h hsp hp f hpf hfA ht hlag
  set p := gridDivisor h.left h.right with hpdef
  have f0 : 0 < f := by omega
  have p0 : 0 < p := by omega
  classical
  set R := (range f).filter fun k : ℕ => ∃ j : ℤ, 0 ≤ j ∧ j < f ∧ Λ k j ≠ 0 with hR
  have Rspec : ∀ k ∈ R, k < f ∧ ∃ j : ℤ, 0 ≤ j ∧ j < f ∧ Λ k j ≠ 0 := fun k hk =>
    ⟨mem_range.1 (mem_filter.1 hk).1, (mem_filter.1 hk).2⟩
  obtain ⟨pD, Df, per⟩ := private_joint_period p0 hf Λ (stripList S) hgrid (stripList_periodic S)
    (fun t x h => stripList_top S f0 x h) hcomm R Rspec
  set D := (insert f R).gcd id with hD
  obtain ⟨d, pd, dD, hT, hT'⟩ := exists_common_stripTmpl f0 S S' (p := p) (D := D) (by omega) pD Df
    agree fun t x hx ht => per t x hx (by omega)
  -- the responding row bounds the joint period below the pitch
  have kR : k0 ∈ R := mem_filter.2 ⟨mem_range.2 k0f, j0, hj0, hj0f, hne⟩
  have Dk : D ∣ k0 := gcd_dvd (f := id) (mem_insert_of_mem kR)
  have Dlt : D < f := lt_of_le_of_lt (Nat.le_of_dvd kpos Dk) k0f
  have D0 : 0 < D := Nat.pos_of_dvd_of_pos Df f0
  have d0 : 0 < d := Nat.pos_of_dvd_of_pos dD D0
  have dlt : d < f := (Nat.le_of_dvd D0 dD).trans_lt Dlt
  refine commonTemplate_gridDivisor_of_multiple hP hfix hfaith h.left h.right h.coequal hp pd d0
    (by omega) (restore d pd (dD.trans Df) (fun k kf hk => ?_) hT hT')
  exact dD.trans (gcd_dvd (f := id) (mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 kf, hk⟩)))

end SkewExistenceAyb.Grids
