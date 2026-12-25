/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowHighInduction

/-!
# `subsec:lag-row`: the high protected choice with no acting distance below `L`

If `J` does not act at any distance `0 < j < L`, its repetition and skewness make it vanish at
every high protected argument.  The high active shifts generate `ℤ / L`, by the reference pivot at
`D = s` and by the larger end of each off-`L` pair when `L ∣ R`.  So a nonreference level of the
actual mixed table is impossible, and `U` is constant on `[1, R]`.  With the acting case this
closes the high protected choice.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- The zero row of the normalized opposite array. -/
theorem prepared_Y_row (pre : Prepared h m Q p X Y) (j : ℕ) : Y 0 j = 0 := by
  have step : ∀ {X' Y' : ℕ → ℕ → HField},
      Layers.Changed (ent h.xM) (ent h.turn.xM) X' Y' → ∀ j, Y' 0 j = 0 := by
    intro X' Y' ch
    induction ch with
    | refl =>
      intro j
      unfold ent
      split_ifs
      · exact h.turn.xM_zero_row _
      · rfl
    | step θ r _ _ ih => exact Layers.substXY_row_zero _ _ ih
  exact step pre.1 j

/-- **`J` vanishes on the high protected arguments** when it does not act below `L`. -/
theorem J_absent (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (quiet : ∀ j, 0 < j → j < earlierGcd X R s (p / s) → gridJ Y R s (R - j) = 0) :
    ∀ y, 0 < y → y ≤ R →
      (¬earlierGcd X R s (p / s) ∣ y ∨ R - earlierGcd X R s (p / s) < y) →
      earlierGcd X R s (p / s) < y → gridJ Y R s y = 0 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  have ps : p / s * s = p := Nat.div_mul_cancel sp
  set L := earlierGcd X R s (p / s) with hL
  have LP : L ∣ p / s := Nat.gcd_dvd_right _ _
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos LP P0
  have Rm : R * s < m + p := by
    have := Nat.mul_lt_mul_of_pos_right (show R < m / s + p / s by omega) s0
    rwa [add_mul, as, ps] at this
  intro y y0 yR py Ly
  rcases eq_or_lt_of_le yR with rfl | ylt
  · unfold gridJ
    rw [Nat.sub_self, zero_mul, H.Y_skew, prepared_Y_row pre, neg_zero]
  by_cases nR : n ≤ R * s
  swap
  · unfold gridJ
    refine H.Y_below _ _ ?_
    have : y * s + (R - y) * s = R * s := by
      rw [← add_mul, Nat.add_sub_cancel' ylt.le]
    omega
  have rep : ∀ i, 0 < i → i + L < R → (L ∣ R → ¬L ∣ i) →
      gridJ Y R s (R - (i + L)) = gridJ Y R s (R - i) := by
    intro i i0 iR off
    have key := SkewExistenceAyb.Wrapped.J_rep data LD pQ lowm mN pre mn (s := s) (R := R)
      (γ := γ) (e := e) (L := L) s0 sp NR γs nN es nR Rm
      (fun u u' lt => grid u u' (by omega)) L0 LP
      (fun y z lt ne => earlierGcd_dvd X (y + z) lt y (Nat.le_add_right _ _)
        (by rwa [Nat.add_sub_cancel_left]))
      (fun g gP all => by
        refine Nat.dvd_gcd (Finset.dvd_gcd fun y hy => ?_) gP
        obtain ⟨_, c, cR, yc, ne⟩ := mem_filter.1 hy
        exact all y (c - y) (by omega) ne)
      i i0 iR off
    unfold gridJ
    rwa [show R - (R - (i + L)) = i + L by omega, show R - (R - i) = i by omega]
  -- zero at every distance off `L`
  have off : ∀ i, 0 < i → i < R → ¬L ∣ i → gridJ Y R s (R - i) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro i0 iR ni
      rcases lt_trichotomy i L with lt | eq | gt
      · exact quiet i i0 lt
      · exact absurd (eq ▸ dvd_refl L) ni
      have nj : ¬L ∣ i - L := fun d => ni (by
        have := dvd_add d (dvd_refl L)
        rwa [Nat.sub_add_cancel gt.le] at this)
      have step := rep (i - L) (by omega) (by omega) (fun _ => nj)
      rw [Nat.sub_add_cancel gt.le] at step
      rw [step]
      exact ih (i - L) (by omega) (by omega) (by omega) nj
  by_cases di : L ∣ R - y
  swap
  · have := off (R - y) (by omega) (by omega) di
    rwa [Nat.sub_sub_self ylt.le] at this
  have ny : ¬L ∣ y := by
    rcases py with p' | p'
    · exact p'
    · have := Nat.le_of_dvd (by omega) di
      omega
  -- skewness sends a multiple of `L` to the distance `y`, which is off `L`
  have skew : gridJ Y R s y = -gridJ Y R s (R - y) := by
    unfold gridJ
    rw [H.Y_skew, Nat.sub_sub_self ylt.le]
  rw [skew, off y y0 ylt ny, neg_zero]

/-- **The high active shifts generate `ℤ / L`**: by the reference pivot at `D = s`, or, when
`L ∣ R`, because all the scores together generate one. -/
theorem high_generate (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {R s γ P : ℕ} [NeZero s] (γs : γ < s) (NR : N = R * s + γ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (L0 : 0 < earlierGcd X R s P) (large : 3 * earlierGcd X R s P + 1 ≤ R)
    (high : D = s ∨ (earlierGcd X R s P ∣ R ∧
      ∀ g, g ∣ earlierGcd X R s P →
        (∀ y, 0 < y → y < R → gridA X R s y ≠ 0 → g ∣ y) → g = 1)) :
    AddSubgroup.closure {d : ZMod (earlierGcd X R s P) | ∃ y, earlierGcd X R s P < y ∧ y < R ∧
      (¬earlierGcd X R s P ∣ y ∨ R - earlierGcd X R s P < y) ∧ gridA X R s y ≠ 0 ∧
      d = ((R - y : ℕ) : ZMod (earlierGcd X R s P))} = ⊤ := by
  have H := arrayFacts data pre
  set L := earlierGcd X R s P with hL
  set S := AddSubgroup.closure {d : ZMod L | ∃ y, L < y ∧ y < R ∧ (¬L ∣ y ∨ R - L < y) ∧
    gridA X R s y ≠ 0 ∧ d = ((R - y : ℕ) : ZMod L)} with hS
  have : NeZero L := ⟨L0.ne'⟩
  have of_one : (1 : ZMod L) ∈ S → S = ⊤ := by
    intro mem
    refine top_le_iff.1 fun z _ => ?_
    have := AddSubgroup.nsmul_mem _ mem z.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at this
  rcases high with Ds | ⟨LR, unit⟩
  · rcases eq_or_ne L 1 with one | ne1
    · have : Subsingleton (ZMod L) := by rw [one]; infer_instance
      exact Subsingleton.elim _ _
    refine of_one (AddSubgroup.subset_closure ⟨R - 1, by omega, by omega, Or.inr (by omega),
      reference_pivot pair data pre γs NR Ds grid (by rwa [← hL]), ?_⟩)
    rw [show R - (R - 1) = 1 by omega, Nat.cast_one]
  have mem : ∀ y, 0 < y → y < R → gridA X R s y ≠ 0 → ((y : ℕ) : ZMod L) ∈ S := by
    intro y y0 yR ne
    by_cases dy : L ∣ y
    · rw [(ZMod.natCast_eq_zero_iff y L).2 dy]
      exact S.zero_mem
    have dRy : ¬L ∣ R - y := fun d => dy (by
      have := Nat.dvd_sub LR d
      rwa [Nat.sub_sub_self yR.le] at this)
    have R0 : ((R : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff R L).2 LR
    by_cases big : R - y < y
    · have gen : (((R - y : ℕ)) : ZMod L) ∈ S :=
        AddSubgroup.subset_closure ⟨y, by omega, yR, Or.inl dy, ne, rfl⟩
      rw [Nat.cast_sub yR.le, R0, zero_sub] at gen
      simpa using S.neg_mem gen
    have mirror : gridA X R s (R - y) ≠ 0 := by
      have e : gridA X R s (R - y) = -gridA X R s y := by
        unfold gridA
        rw [H.X_skew, Nat.sub_sub_self yR.le]
      rw [e]
      exact neg_ne_zero.2 ne
    exact AddSubgroup.subset_closure ⟨R - y, by omega, by omega, Or.inl dRy, mirror, by
      rw [Nat.sub_sub_self yR.le]⟩
  -- the preimage in `ℤ` is cyclic
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic (S.comap (Int.castAddHom (ZMod L)))
  have inT : ∀ z : ℤ, ((z : ZMod L) ∈ S) ↔ g ∣ z := by
    intro z
    rw [show ((z : ZMod L) ∈ S) ↔ z ∈ S.comap (Int.castAddHom (ZMod L)) from Iff.rfl, hg,
      ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  have gL : g.natAbs ∣ L := by
    have : g ∣ (L : ℤ) := (inT L).1 (by
      rw [Int.cast_natCast, ZMod.natCast_self]
      exact S.zero_mem)
    exact Int.natAbs_dvd_natAbs.2 this
  have one := unit g.natAbs gL fun y y0 yR ne => by
    have : g ∣ (y : ℤ) := (inT y).1 (by
      rw [Int.cast_natCast]
      exact mem y y0 yR ne)
    exact Int.natAbs_dvd_natAbs.2 this
  refine of_one ?_
  have := (inT 1).2 (Int.natAbs_dvd_natAbs.1 (by rw [one]; exact one_dvd _))
  rwa [Int.cast_one] at this

/-- **The high protected case with no acting distance**, at a grade whose high protected and
private charges are paid. -/
theorem current_table_constant_quiet (pair : IsNonrotationPair F B)
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W') (pQ : p ∣ Q)
    (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (regular : ¬s ∣ n + v)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (high : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      ∀ g, g ∣ earlierGcd X R s (p / s) →
        (∀ y, 0 < y → y < R → gridA X R s y ≠ 0 → g ∣ y) → g = 1))
    (quiet : ∀ j, 0 < j → j < earlierGcd X R s (p / s) → gridJ Y R s (R - j) = 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (grid_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) :
    ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have L0 : 0 < earlierGcd X R s (p / s) := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  have large : 3 * earlierGcd X R s (p / s) + 1 ≤ R := by
    have h1 : earlierGcd X R s (p / s) ≤ p / s := Nat.le_of_dvd P0 (Nat.gcd_dvd_right _ _)
    have h2 : p / s ≤ Q / s := Nat.le_of_dvd q0 Pq
    omega
  have RN : R * s ≤ N := by omega
  refine high_choice_alone L0 large (A := gridA X R s) (J := gridJ Y R s)
    (U := fun y => cycleY Y n v ((y * s : ℕ) : ℤ))
    (W := fun y => cycleY X n v ((y * s : ℕ) : ℤ)) (fun x y z Lx xR Ly yR z0 zR sum px py => ?_)
    (J_absent data LD pQ lowm mN pre mn sp aR RP γs es NR nN grid quiet)
    (current_mixed_step data LD pQ lowm mN pre sp aR (by omega) es vs NR nN regular grid)
    (high_generate pair data pre γs NR grid L0 large high)
  have zs : z * s + s ≤ R * s := by
    have := Nat.mul_le_mul_right s (show z + 1 ≤ R by omega)
    rwa [Nat.succ_mul] at this
  have z1 : s ≤ z * s := Nat.le_mul_of_pos_left s z0
  have zk : z * s ≤ n + v := by omega
  have priv : ¬s ∣ n + v - z * s := fun d => regular (by
    have := dvd_add d (dvd_mul_left s z)
    rwa [Nat.sub_add_cancel zk] at this)
  have key := mixed_short (v := v) H γs es vs NR nN regular grid xR yR z0 zR sum
    (protected_clean H (earlierGcd_dvd X) px) (protected_clean H (earlierGcd_dvd X) py)
    f read zero (grid_paid x Lx xR px 0) (grid_paid y Ly yR py _)
    (private_paid _ priv (by omega) 0)
  dsimp only at key
  simpa only [gridA, gridJ] using key

/-- **The high protected choice, counted case** (`κ < s`): `U` is constant at every regular grade
of the window, with no hypothesis on the charges and none on whether `J` acts. -/
theorem high_choice_window (pair : IsNonrotationPair F B)
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W') (pQ : p ∣ Q)
    (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e κ v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (large : 5 ≤ R) (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ)
    (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κ).Nonempty)
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) → X I J = 0)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ - 1) f)
    (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u)
    (vg : v < κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) (regular : ¬s ∣ n + v)
    (high : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      (∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0) ∧
      ∀ g, g ∣ earlierGcd X R s (p / s) →
        (∀ y, 0 < y → y < R → gridA X R s y ≠ 0 → g ∣ y) → g = 1)) :
    ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  by_cases acting : ∃ j, 0 < j ∧ j < earlierGcd X R s (p / s) ∧ gridJ Y R s (R - j) ≠ 0
  · exact (current_table_constant_window pair data LD pQ lowm mN pre mn sp aR RP large γs es γκ κs
      NR nN grid first ne rows f read zero least vg regular (high.imp id fun k => ⟨k.1, k.2.1⟩)
      acting).2
  obtain ⟨_, _, _, sum_le, _⟩ := counted_gcd_facts (arrayFacts data pre) κs ne
  have all := window_high_all data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid first ne
    rows f read zero v vg
  exact current_table_constant_quiet pair data LD pQ lowm mN pre mn sp aR RP γs es (by omega) NR
    nN regular grid (high.imp id fun k => ⟨k.1, k.2.2⟩)
    (fun j j0 jL => by_contra fun c => acting ⟨j, j0, jL, c⟩) f (fun j jv => read j (by omega))
    zero all.1 all.2

/-- **The high protected choice, uncounted case** (`κ = s`). -/
theorem high_choice_uncounted (pair : IsNonrotationPair F B)
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W') (pQ : p ∣ Q)
    (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) s)
    (short : ∀ I J, ¬s ∣ I → I < s → R * s + γ < I + J → I + J < R * s + s → X I J = 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (max v (R * s - n)) f)
    (zero : ZeroCompleted n R f) (regular : ¬s ∣ n + v)
    (high : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      (∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0) ∧
      ∀ g, g ∣ earlierGcd X R s (p / s) →
        (∀ y, 0 < y → y < R → gridA X R s y ≠ 0 → g ∣ y) → g = 1)) :
    ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  by_cases acting : ∃ j, 0 < j ∧ j < earlierGcd X R s (p / s) ∧ gridJ Y R s (R - j) ≠ 0
  · exact (current_table_constant_uncounted pair data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN
      grid first short f read zero regular (high.imp id fun k => ⟨k.1, k.2.1⟩) acting).2
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have P0 := (leadScore_facts data LD pQ lowm mN s0 sp).1
  have L0 : 0 < earlierGcd X R s (p / s) := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  have all := charges_zero_below γs le_rfl NR L0 first short f vs
  exact current_table_constant_quiet pair data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN
    regular grid (high.imp id fun k => ⟨k.1, k.2.2⟩)
    (fun j j0 jL => by_contra fun c => acting ⟨j, j0, jL, c⟩) f
    (fun j jv => read j (lt_of_lt_of_le jv (le_max_left _ _))) zero all.1 all.2

end SkewExistenceAyb.History
