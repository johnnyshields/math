/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.TiedDistinctPeriods
import SkewExistenceAyb.ChangeWords.TiedOneGridFailure

/-!
# Selected tied grid (`lem:whole-layer`, `subsec:first-grid`, `subsec:tied-first`)

The strict old grid and the leading pivot are read on the selected carrier.
The through-span comparison grid remains a branch, not a consequence of selection.
-/
namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset Function
open PowerSeries (coeff)

/-- Before the first selected pulse, the old leading support and the actual
empty layers give the strict two-exponent grid at any divisor of the carrier grid. -/
theorem tied_selected_strict_old_grid {D d a : ℕ} [NeZero D]
    (S : Carrier HField D) (dd : d ∣ D) (ae : a ≤ S.c) (low : S.Lower a) :
    ∀ i j, i + j < S.m + a → S.X i j ≠ 0 → d ∣ i ∧ d ∣ j := by
  intro i j lt nz
  rcases lt_trichotomy (i + j) S.m with before | total | after
  · exact False.elim (nz (S.X_below i j before))
  · have hi : D ∣ i := (S.a_supp i j total nz).1
    have hd : d ∣ i := dd.trans hi
    have hn : d ∣ S.m := dd.trans S.hdm
    have hj : d ∣ S.m - i := Nat.dvd_sub hn hd
    exact ⟨hd, by simpa [show S.m - i = j by omega] using hj⟩
  · have zero := low i (by omega) j (by omega) after lt
    exact False.elim (nz zero)

/-- The selected anchor at first support site `t` is the actual pivot at
`(t,m-t)`, with skewness supplying its orientation. -/
theorem tied_selected_anchor_pivot {D t : ℕ} [NeZero D]
    (S : Carrier HField D) (tm : t ≤ S.m)
    (anchor : Guard.layer S.Y S.m 0 (S.m - t) ≠ 0) : S.Y t (S.m - t) ≠ 0 := by
  have h : S.Y (S.m - t) t ≠ 0 := by
    simpa [Guard.layer, show S.m - (S.m - t) = t by omega] using anchor
  intro z
  apply h
  rw [S.Y_skew, z, neg_zero]

/-- The through-span branch supplies both the leading grid and the true
positive zero band; it is never inferred from whole-layer selection. -/
theorem tied_selected_complete_grid {D d : ℕ} [NeZero D] [NeZero d]
    (S : Carrier HField D) (dc : S.c < d) (dn : d ∣ S.m)
    (grid : ∀ i ≤ S.m + S.c, ∀ j ≤ S.m + S.c,
      i + j ≤ S.m + S.c → S.Y i j ≠ 0 → d ∣ i ∧ d ∣ j) :
    (∀ i ≤ S.m, S.Y i (S.m - i) ≠ 0 → d ∣ i) ∧
    (∀ i j, S.m < i + j → i + j ≤ S.m + S.c → S.Y i j = 0) := by
  constructor
  · intro i hi nz
    exact (grid i (by omega) (S.m - i) (by omega) (by omega) nz).1
  · exact tied_carrier_grid_band S rfl rfl dn dc grid

/-- The selected period divides the true old support gcd, because every
generator of that gcd lies on the original carrier grid. -/
theorem tied_selected_period_dvd_old_gcd {D d p : ℕ} [NeZero D]
    (S : Carrier HField D) (G : Guard S.X S.Y S.m S.m 1 p) (dd : d ∣ D) : d ∣ p := by
  have gen : (p : ℤ) ∈ AddSubgroup.closure
      {z : ℤ | ∃ x ≤ S.m, S.X x (S.m - x) ≠ 0 ∧ (x : ℤ) = z} := by
    rw [G.gen]
    exact AddSubgroup.mem_zmultiples _
  have sub : AddSubgroup.closure
      {z : ℤ | ∃ x ≤ S.m, S.X x (S.m - x) ≠ 0 ∧ (x : ℤ) = z} ≤
      AddSubgroup.zmultiples (d : ℤ) := by
    apply (AddSubgroup.closure_le _).2
    rintro z ⟨x, xm, nz, rfl⟩
    apply Int.mem_zmultiples_iff.2
    exact_mod_cast dd.trans (S.a_supp x (S.m - x) (by omega) nz).1
  exact_mod_cast Int.mem_zmultiples_iff.1 (sub gen)

/-- A nonconstant selected completion has a nonzero proper physical lift.
Together with the selected empty lower layers this is the actual first pulse. -/
theorem tied_selected_first_pulse {D d a : ℕ} [NeZero D]
    (S : Carrier HField D) (a0 : 0 < a) (ae : a ≤ S.c) (low : S.Lower a)
    (Q : ZMod D → HField) (d1 : 1 < d)
    (least : ∀ r : ℕ, (∀ z, Q (z + r) = Q z) → d ∣ r)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = S.m + a →
      S.X u v = Q (-(u : ℤ))) :
    TiedFirstXPulse S.X S.m (S.m + S.c) a := by
  have nonzero : ∃ z, Q z ≠ 0 := by
    by_contra bad
    push Not at bad
    have per : ∀ z, Q (z + (1 : ℕ)) = Q z := by simp [bad]
    have one := least 1 per
    have le := Nat.le_of_dvd (by omega : 0 < 1) one
    omega
  obtain ⟨z, nz⟩ := nonzero
  let u : ℕ := (-z).val + D
  have D0 : 0 < D := NeZero.pos D
  have val := ZMod.val_lt (-z)
  have hd := S.hd
  have hm := S.hm
  have u0 : 0 < u := by dsimp [u]; omega
  have um : u < S.m + a := by dsimp [u]; omega
  have uz : (-(u : ℤ) : ZMod D) = z := by
    dsimp [u]
    push_cast
    simp
  refine ⟨a0, ?_, ?_⟩
  · intro r r0 ra i iM j jM total
    exact low i iM j jM (by omega) (by omega)
  · refine ⟨u, by omega, S.m + a - u, by omega, by omega, ?_⟩
    rw [slice u (S.m + a - u) u0 (by omega) (by omega)]
    rwa [uz]

/-- The selected first pulse and inherited leading comparison grid assemble
the exact restart-ready record on the same carrier. -/
theorem tied_selected_restart_ready
    {D d p q k a : ℕ} [NeZero D] {W : ℤ → HField}
    (S : Carrier HField D) (G : Guard S.X S.Y S.m S.m 1 p)
    (profile : SkewExistenceAyb.Induction.Profile S.Y S.m S.m p q d k W)
    (a0 : 0 < a) (ae : a ≤ S.c) (low : S.Lower a) (short : S.c < d)
    (dd : d ∣ D) (d1 : 1 < d)
    (support : ∀ j ≤ S.m, S.Y j (S.m - j) ≠ 0 → d ∣ j)
    (anchor : Guard.layer S.Y S.m 0 (S.m - d) ≠ 0)
    (Q : ZMod D → HField)
    (least : ∀ r : ℕ, (∀ z, Q (z + r) = Q z) → d ∣ r)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = S.m + a →
      S.X u v = Q (-(u : ℤ))) :
    TiedRestartReady S p q d d k a W :=
  { guard := G
    profile := profile
    pulse := tied_selected_first_pulse S a0 ae low Q d1 least slice
    pulse_fit := ae
    short := by omega
    tpos := by omega
    h_t := dvd_rfl
    h_p := tied_selected_period_dvd_old_gcd S G dd
    support := support
    anchor := anchor }

/-- In the `t=d` branch the old age bounds follow from the real guard and
comparison profile, not from an equality of their two periods. -/
theorem tied_selected_old_age_bounds
    {X Y : ℕ → ℕ → HField} {n d M P p q k : ℕ} [NeZero d]
    {W : ℤ → HField}
    (G : Guard X Y n n 1 p)
    (profile : SkewExistenceAyb.Induction.Profile Y n n p q d k W)
    (grid : n = M * d) (old : d * P = p) :
    3 ≤ P ∧ P ∣ M ∧ P < M ∧ 9 ≤ M := by
  have d0 : 0 < d := NeZero.pos d
  have q0 : 0 < q := by
    by_contra nq
    have qz : q = 0 := by omega
    have hk := profile.qd
    rw [qz, zero_dvd_iff] at hk
    have := profile.d0
    omega
  have kp : k ≤ p := Nat.le_of_dvd (by have := G.room; omega) profile.dp
  have bound : 2 * d + q ≤ k := by
    simpa using profile.bound
  have P3 : 3 ≤ P := by
    rw [← old] at kp
    nlinarith
  have pdiv : P ∣ M := by
    apply (Nat.mul_dvd_mul_iff_left d0).1
    rw [old, Nat.mul_comm d M, ← grid]
    exact G.p_dvd
  have size : 3 * P ≤ M := by
    have h := G.three
    rw [← old, grid] at h
    nlinarith
  exact ⟨P3, pdiv, by omega, by omega⟩

/-- On the selected carrier, the `t=d` data and the through-span grid branch
feed the complete two-table grade construction. No strict old grid, leading
pivot, or old age-size inequality is assumed separately. -/
theorem tied_selected_grid_to_all_grades
    {D d : ℕ} [NeZero D] [NeZero d] {F₀ G₀ : Diagram} {N n a e M P p q k : ℕ}
    {W : ℤ → HField} (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : Carrier HField D) (em : S.m = n) (tie : S.H = 0)
    (span : N = n + e) (ec : S.c = e) (a0 : 0 < a) (ae : a ≤ e) (ed : e < d)
    (grid : n = M * d) (old_eq : d * P = p)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (identX : S.X = substXY Ψ (ent h.turn.xM))
    (identY : S.Y = substXY Ψ (ent h.xM))
    (G : Guard S.X S.Y n n 1 p)
    (Wdata : SkewExistenceAyb.Induction.Profile S.Y n n p q d k W)
    (anchor : Guard.layer S.Y n 0 (n - d) ≠ 0)
    (dd : d ∣ D) (low : S.Lower a)
    (through : ∀ i ≤ S.m + S.c, ∀ j ≤ S.m + S.c,
      i + j ≤ S.m + S.c → S.Y i j ≠ 0 → d ∣ i ∧ d ∣ j)
    (Q : ZMod D → HField)
    (perQ : ∀ z, Q (z + d) = Q z)
    (leastQ : ∀ r : ℕ, (∀ z, Q (z + r) = Q z) → d ∣ r)
    (oddQ : ∀ z, Q (-(a : ZMod D) - z) = -Q z)
    (blankQ : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → Q z = 0)
    (sliceQ : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → S.X u v = Q (-(u : ℤ))) :
    let profile : ℤ → HField := fun z => Q z
    let F : ZMod d → HField := tiedPulseCycle (fun z => profile (z - a)) d
    ∃ B : ℤ → HField, ∃ Φ : PowerSeries HField,
      LowerHistoryChain e Ψ (d - 1 - e) Φ ∧
      PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      TiedData d n a e N M P (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) F B ∧
      ∃ X₁ Y₁ X₂ Y₂ : ℕ → ℕ → HField,
        IntermediatePostcomposition d a (substXY Φ (ent h.turn.xM))
          (substXY Φ (ent h.xM)) X₁ Y₁ ∧
        HigherPostcomposition d a e X₁ Y₁ X₂ Y₂ ∧
        UpperData d n a e N M P X₂ Y₂ F B ∧
        (∀ l, 0 < l → l < d → ∀ j, ent h.xM (d + l) j = 0) ∧
        (∀ x q, d < x → x < 2 * d → Y₂ x q = 0) ∧
        (∀ i j, i + j < n + (d + 1) →
          X₂ i j = substXY Φ (ent h.turn.xM) i j ∧ Y₂ i j = substXY Φ (ent h.xM) i j) ∧
        (∀ s, 0 < s → s ≤ d + e → s ≠ d → Y₂ (n - d) (d + s) = 0) ∧
        (∀ b, a ≤ b → b ≤ e → ∀ x q,
          x + q = n + (d + b) → Y₂ x q ≠ 0 → x = d ∨ q = d) ∧
        ∀ b, a ≤ b → b ≤ e → ∀ j,
          ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
          X₂ (n + a - j) (j + (d + b)) =
            X₂ (n + a - (j + d)) (j + d + (d + b)) := by
  obtain ⟨three, pdiv, pM, _⟩ := tied_selected_old_age_bounds G Wdata grid old_eq
  have old : ∀ i j, i + j < n + a → S.X i j ≠ 0 → d ∣ i ∧ d ∣ j := by
    simpa [em] using tied_selected_strict_old_grid S dd (by omega) low
  have lead : ∀ i ≤ n, S.Y i (n - i) ≠ 0 → d ∣ i := by
    intro i hi nz
    exact (through i (by omega) (n - i) (by omega) (by omega) nz).1
  have pivot : S.Y d (n - d) ≠ 0 := by
    have dm : d ≤ S.m := by
      have bound := Wdata.bound
      have kp := Nat.le_of_dvd (by have := G.room; omega) Wdata.dp
      have n0 : 0 < n := by
        have := G.room
        have := G.three
        omega
      have pn := Nat.le_of_dvd n0 G.p_dvd
      omega
    have h : Guard.layer S.Y S.m 0 (S.m - d) ≠ 0 := by simpa [em] using anchor
    simpa [em] using tied_selected_anchor_pivot S dm h
  have ygrid : ∀ i j, n < i + j → i + j ≤ n + e → S.Y i j ≠ 0 →
      d ∣ i ∧ d ∣ j := by
    intro i j _ hi nz
    exact through i (by omega) j (by omega) (by omega) nz
  exact tied_distinct_selected_to_all_grades h zero one S em tie span ec a0 ae ed grid
    three pdiv pM belowX belowY agree ne identX identY G Wdata old_eq old ygrid lead pivot
    dd Q perQ leastQ oddQ blankQ sliceQ

/-- One application of whole-layer selection supplies the pulse and its
strict old grid on the same actual physical substitution. In the `t=d`
branch its old leading anchor is the required physical pivot. The comparison
grid and resulting zero band are conditional on the complete-grid branch. -/
theorem tied_selected_grid_physical_join
    {D p q t k : ℕ} [NeZero D]
    {F₀ G₀ : Diagram} {N : ℕ} {W : ℤ → HField}
    (h : Coequal F₀ G₀ N) {φ : PowerSeries HField}
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (S : Carrier HField D) (tie : S.H = 0)
    (identX : S.X = substXY φ (ent h.turn.xM))
    (identY : S.Y = substXY φ (ent h.xM))
    (G : Guard S.X S.Y S.m S.m 1 p)
    (P : SkewExistenceAyb.Induction.Profile S.Y S.m S.m p q t k W)
    (tm : t ≤ S.m) (anchor : Guard.layer S.Y S.m 0 (S.m - t) ≠ 0) :
    ∃ S' : Carrier HField D, ∃ Ψ : PowerSeries HField,
      S'.m = S.m ∧ S'.H = 0 ∧ S'.c = S.c ∧
      PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, S'.X i j = substXY Ψ (ent h.turn.xM) i j) ∧
      (∀ i j, S'.Y i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ i j, i + j = S.m →
        S'.X i j = S.X i j ∧ S'.Y i j = S.Y i j) ∧
      Guard S'.X S'.Y S'.m S'.m 1 p ∧
      SkewExistenceAyb.Induction.Profile S'.Y S'.m S'.m p q t k W ∧
      (∀ r, (∀ j ≤ S.m, S.Y j (S.m - j) ≠ 0 → r ∣ j) →
        ∀ j ≤ S'.m, S'.Y j (S'.m - j) ≠ 0 → r ∣ j) ∧
      (S'.Lower (S.c + 1) ∨
        ∃ (a : ℕ) (_a0 : 0 < a) (_ae : a ≤ S'.c) (_low : S'.Lower a)
          (d : ℕ) (Q : ZMod D → HField),
          1 < d ∧ d < D ∧ d ∣ D ∧
          (∀ z, Q (z + d) = Q z) ∧
          (∀ k : ℕ, (∀ z, Q (z + k) = Q z) → d ∣ k) ∧
          (∀ z, Q (-(a : ZMod D) - z) = -Q z) ∧
          (∀ z : ℤ, 1 ≤ z → z ≤ (S'.c : ℤ) - a → Q z = 0) ∧
          (∀ z : ℤ, -(S'.c : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → Q z = 0) ∧
          (∀ u v : ℕ, 0 < u → 0 < v → u + v = S'.m + a →
            S'.X u v = Q (-(u : ℤ))) ∧
          TiedFirstXPulse S'.X S'.m (S'.m + S'.c) a ∧
          d ∣ p ∧
          (∀ i j, i + j < S'.m + a → S'.X i j ≠ 0 → d ∣ i ∧ d ∣ j) ∧
          (t = d → S'.Y d (S'.m - d) ≠ 0) ∧
          (S'.c < d →
            (∀ i ≤ S'.m + S'.c, ∀ j ≤ S'.m + S'.c,
              i + j ≤ S'.m + S'.c → S'.Y i j ≠ 0 → d ∣ i ∧ d ∣ j) →
            (∀ i ≤ S'.m, S'.Y i (S'.m - i) ≠ 0 → d ∣ i) ∧
            (∀ i j, S'.m < i + j → i + j ≤ S'.m + S'.c → S'.Y i j = 0))) := by
  have support : ∀ j ≤ S.m, S.Y j (S.m - j) ≠ 0 → 1 ∣ j := by
    intro j _ _
    exact one_dvd j
  obtain ⟨S', Ψ, em, eH, ec, Ψ0, Ψ1, ex, ey, diag, guard, prof, _, piv, alt⟩ :=
    tied_selected_physical_join h φ0 φ1 S tie identX identY G P tm support anchor
  refine ⟨S', Ψ, em, eH, ec, Ψ0, Ψ1, ex, ey, diag, guard, prof, ?_, ?_⟩
  · intro r pre j jm nz
    apply pre j (by omega)
    have eq := (diag j (S.m - j) (by omega)).2
    have nz' : S'.Y j (S.m - j) ≠ 0 := by simpa [em] using nz
    rwa [← eq]
  rcases alt with noPulse | ⟨a, a0, ae, low, d, Q, d1, dD, dd, per, least, odd,
    blank1, blank2, slice⟩
  · exact Or.inl noPulse
  · right
    refine ⟨a, a0, ae, low, d, Q, d1, dD, dd, per, least, odd, blank1, blank2,
      slice, tied_selected_first_pulse S' a0 ae low Q d1 least slice,
      tied_selected_period_dvd_old_gcd S' guard dd,
      tied_selected_strict_old_grid S' dd ae low, ?_, ?_⟩
    · intro td
      subst d
      exact tied_selected_anchor_pivot S' (by omega) piv
    · intro dc grid
      let : NeZero d := ⟨by omega⟩
      exact tied_selected_complete_grid S' dc (dd.trans S'.hdm) grid

/-- Any actual finite common change after selection remains one substitution
on the two original physical tables. -/
theorem tied_changed_physical_substitution {D : ℕ} [NeZero D]
    {F₀ G₀ : Diagram} {N : ℕ} (h : Coequal F₀ G₀ N)
    (S T : Carrier HField D) {φ : PowerSeries HField}
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (identX : S.X = substXY φ (ent h.turn.xM))
    (identY : S.Y = substXY φ (ent h.xM))
    (changed : Changed S.X S.Y T.X T.Y) :
    ∃ Ψ : PowerSeries HField,
      PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, T.X i j = substXY Ψ (ent h.turn.xM) i j) ∧
      ∀ i j, T.Y i j = substXY Ψ (ent h.xM) i j := by
  obtain ⟨χ, χ0, χ1, ex, ey⟩ := OriginalStop.changed_subst_both changed
  let Ψ := PowerSeries.subst χ φ
  have Ψ0 : PowerSeries.constantCoeff Ψ = 0 := by
    have val := powC_subst (χ := φ) χ0 0 1
    rw [sum_range_one, show powC φ 0 1 = 0 from powC_of_lt φ0 (by omega), mul_zero] at val
    simpa only [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] using val
  have Ψ1 : coeff 1 Ψ = 1 := by
    have val := powC_subst (χ := φ) χ0 1 1
    rw [sum_range_succ, sum_range_one, show powC φ 0 1 = 0 from powC_of_lt φ0 (by omega),
      mul_zero, zero_add, powC_self χ0 χ1, one_mul] at val
    simpa only [powC, pow_one, φ1] using val
  refine ⟨Ψ, Ψ0, Ψ1, ?_, ?_⟩
  · intro i j
    rw [ex, identX, substXY_comp χ0 φ0]
  · intro i j
    rw [ey, identY, substXY_comp χ0 φ0]

/-- A genuine post-pulse restart retains the selected proper pulse and one
common physical substitution. The complete-grid outcome is kept as one
alternative alongside the actual remaining first-failure outcome. -/
theorem tied_selected_restart_physical_join
    {D p q d t k a s : ℕ} [NeZero D]
    {F₀ G₀ : Diagram} {N : ℕ} {W : ℤ → HField}
    (h : Coequal F₀ G₀ N) {φ : PowerSeries HField}
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (S : Carrier HField D)
    (identX : S.X = substXY φ (ent h.turn.xM))
    (identY : S.Y = substXY φ (ent h.xM))
    (ready : TiedRestartReady S p q d t k a W)
    (failure : TiedFirstYFailure S.Y S.m (S.m + S.c) d s) (as : a < s)
    (Q : ZMod D → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = S.m + a → S.X u v = Q (-(u : ℤ))) :
    ∃ T : Carrier HField D, ∃ Ψ : PowerSeries HField,
      T.m = S.m ∧ T.H = S.H ∧ T.c = S.c ∧
      PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, T.X i j = substXY Ψ (ent h.turn.xM) i j) ∧
      (∀ i j, T.Y i j = substXY Ψ (ent h.xM) i j) ∧
      TiedRestartReady T p q d t k a W ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u + v = T.m + a → T.X u v = Q (-(u : ℤ))) ∧
      TiedRestartOutcome T p d t s := by
  obtain ⟨T, em, eH, ec, _, _, changed, ready', same, out⟩ :=
    Carrier.tied_restart S ready failure as
  obtain ⟨Ψ, Ψ0, Ψ1, ex, ey⟩ :=
    tied_changed_physical_substitution h S T φ0 φ1 identX identY changed
  refine ⟨T, Ψ, em, eH, ec, Ψ0, Ψ1, ex, ey, ready', ?_, out⟩
  intro u v u0 v0 uv
  have uv' : u + v = S.m + a := by omega
  rw [(same u v (by omega)).1]
  exact slice u v u0 v0 uv'

end SkewExistenceAyb.FirstGrid
