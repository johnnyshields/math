/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowTerminalClassMean
import SkewExistenceAyb.History.WindowAllAnchor

/-!
# All-argument terminal regular assembly

The same `table Y n v s τ` supplies both the leading-age and terminal-age
readings.  Only the original physical short starts are asserted.  The anchor
and the high-counted providers retain their exact first-post hypotheses.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- Same-table physical reading and payment at an active leading site.
The final equation is asserted only at true short starts, and the `P`-period
is a property of the leading-age cycle, not of an independently chosen table. -/
structure AllTerminalRegularFit
    (X Y : ℕ → ℕ → HField) (n R s v τ a y P q γ : ℕ)
    (f : ℕ → ZMod s → HField) (U : ZMod q → HField) : Prop where
  leading_reads : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
    table Y n v s τ (R - a) (i : ℤ) = U i ∧
    table Y n v s τ (R - a) ((i : ℤ) + y - a) = U ((i : ZMod q) + y - a)
  leading_period : Function.Periodic U (P : ZMod q)
  grid_charge_zero : cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0
  terminal_paid : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
    X (y * s) ((R - y) * s) *
      (table Y n v s τ 0 i - table Y n v s τ 0 ((i : ℤ) + y - R)) = 0

/-- The terminal-age completion is read from the same table as the
leading-age cycle.  Both endpoint reads are required only at physical starts. -/
structure AllTerminalCurrentFit
    (X Y : ℕ → ℕ → HField) (n R s v τ y L q : ℕ)
    (T : ZMod q → HField) : Prop where
  current_reads : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
    table Y n v s τ 0 (i : ℤ) = T i ∧
    table Y n v s τ 0 ((i : ℤ) + y - R) = T ((i : ZMod q) + y - R)
  earlier_period : Function.Periodic T (L : ZMod q)
  terminal_weighted : ∀ z : ZMod q, X (y * s) ((R - y) * s) *
    (T z - T (z - ((R - y : ℕ) : ZMod q))) = 0
  terminal_period : X (y * s) ((R - y) * s) ≠ 0 →
    Function.Periodic T ((R - y : ℕ) : ZMod q)

/-- The terminal `L`-cycle is fitted from the actual linked current table.
The already-paid terminal multiplier supplies its additional physical
`R-y` period when that multiplier is nonzero. -/
theorem all_terminal_current_from_linked
    {a q P R W L s n v τ y γ : ℕ} {l₀ : ℤ}
    {X Y : ℕ → ℕ → HField} {A : ℕ → ℕ → HField} {f : ℕ → ZMod s → HField}
    [NeZero q]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (aR : a < R) (qy : q < y) (yR : y < R)
    (Ldef : L = earlierGcd X R s P)
    (sites : ∀ z ∈ earlierSites X R s, ∃ j ≤ W, A j (a + j - z) ≠ 0)
    {U : ZMod q → HField} (fit : AllTerminalRegularFit X Y n R s v τ a y P q γ f U) :
    ∃ T, AllTerminalCurrentFit X Y n R s v τ y L q T := by
  let T := gridTableCompletion Y n v s τ 1 P q 0
  have per : Function.Periodic T (L : ZMod q) :=
    older_current_completion_gcd_period linked sites Ldef
  have reads : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      table Y n v s τ 0 (i : ℤ) = T i ∧
      table Y n v s τ 0 ((i : ℤ) + y - R) = T ((i : ZMod q) + y - R) := by
    intro i st fi
    have r := older_true_completion_reads linked (ell := R) (y := y) (i := i) aR le_rfl yR.le st fi
    simpa only [Nat.sub_self] using r
  have shift : ∀ z : ZMod q, z + y - R = z - ((R - y : ℕ) : ZMod q) := by
    intro z
    rw [Nat.cast_sub yR.le]
    ring
  have weighted : ∀ z : ZMod q, X (y * s) ((R - y) * s) *
      (T z - T (z - ((R - y : ℕ) : ZMod q))) = 0 := by
    intro z
    let i := gridStart q (R - y + 1) z
    have bounds := gridStart_short_bounds (q := q) (R := R) (y := y) yR.le qy z
    have iz : (i : ZMod q) = z := bounds.2.2
    have r := reads i bounds.1 bounds.2.1
    have e := fit.terminal_paid i bounds.1 bounds.2.1
    rw [r.1, r.2, iz, shift] at e
    exact e
  have period : X (y * s) ((R - y) * s) ≠ 0 →
      Function.Periodic T ((R - y : ℕ) : ZMod q) := by
    intro active z
    have e := weighted (z + ((R - y : ℕ) : ZMod q))
    have diff := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left active)
    simpa using diff
  exact ⟨T, ⟨reads, per, weighted, period⟩⟩

/-- Two physical periods of a finite cyclic reading give their gcd. -/
theorem terminal_cyclic_gcd_period {q L d : ℕ} [NeZero q]
    (T : ZMod q → HField) (pL : Function.Periodic T (L : ZMod q))
    (pd : Function.Periodic T (d : ZMod q)) :
    Function.Periodic T ((Nat.gcd d L : ℕ) : ZMod q) := by
  let F : ℤ → HField := fun z => T z
  have pL' : Function.Periodic F (L : ℤ) := by
    intro z
    dsimp [F]
    simpa only [Int.cast_add, Int.cast_natCast] using pL (z : ZMod q)
  have pd' : Function.Periodic F (d : ℤ) := by
    intro z
    dsimp [F]
    simpa only [Int.cast_add, Int.cast_natCast] using pd (z : ZMod q)
  have pg := periodic_gcd pL' ({d} : Finset ℕ) (by
    intro j hj
    have : j = d := by simpa using hj
    subst j
    exact pd')
  simp only [Finset.gcd_singleton, id_eq] at pg
  have norm : _root_.normalize d = d := by simp
  rw [norm] at pg
  intro z
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
  simpa only [F, Int.cast_add, Int.cast_natCast] using pg i

/-- An active terminal multiplier combines its tested physical shift with
the earlier gcd-period on the same terminal-age cycle. -/
theorem all_terminal_current_gcd_period
    {q L R s n v τ y : ℕ} {X Y : ℕ → ℕ → HField} [NeZero q] {T : ZMod q → HField}
    (fit : AllTerminalCurrentFit X Y n R s v τ y L q T)
    (active : X (y * s) ((R - y) * s) ≠ 0) :
    Function.Periodic T ((Nat.gcd (R - y) L : ℕ) : ZMod q) :=
  terminal_cyclic_gcd_period T fit.earlier_period (fit.terminal_period active)

/-- Array-level same-table terminal period: linked lists and all earlier
score sites are obtained from the producer at the identical grade/residue. -/
theorem all_terminal_current_from_arrays
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e v τ σ y : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (qy : Q / s < y) (ya : y < m / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (f : ℕ → ZMod s → HField) {U : ZMod (Q / s) → HField}
    (fit : AllTerminalRegularFit X Y n R s v τ (m / s) y (p / s) (Q / s) γ f U) :
    ∃ T, AllTerminalCurrentFit X Y n R s v τ y (earlierGcd X R s (p / s)) (Q / s) T := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨P0, q0, Pq, Pa, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  let : NeZero (Q / s) := ⟨q0.ne'⟩
  set a := m / s with ha
  have am : a * s = m := Nat.div_mul_cancel (sp.trans LD.p_dvd)
  have reg : RegularSplit s n ((N : ℤ) - n) v R τ σ R γ :=
    { s_pos := by exact_mod_cast s0
      v0 := by omega
      vs := by exact_mod_cast vs
      e0 := by omega
      es := by omega
      γ0 := by omega
      γs := by exact_mod_cast γs
      total := by
        have nr := congrArg (fun z : ℕ => (z : ℤ)) NR
        push_cast at nr
        omega
      split := by exact_mod_cast split
      τ0 := by exact_mod_cast τ0
      τs := by exact_mod_cast τs
      σ0 := by exact_mod_cast σ0
      σs := by exact_mod_cast σs }
  have R0 : 0 < R := Nat.pos_of_ne_zero (fun e => by subst R; exact (Nat.not_lt_zero _) aR)
  have rs : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have grid' : ∀ u u', u + u' ≤ (R - 1) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (by omega)
  have linked := current_lists_of_arrays data LD pQ lowm mN pre s0 sp aR reg grid'
  let A : ℕ → ℕ → HField := fun j z => if j ≤ R - 1 - a then score X a s j z else 0
  have sites : ∀ w ∈ earlierSites X R s, ∃ j ≤ R - 1 - a, A j (a + j - w) ≠ 0 := by
    intro w hw
    obtain ⟨_, ell, ellR, well, ne⟩ := mem_filter.1 hw
    have w0 : 0 < w := Nat.pos_of_ne_zero fun k => ne (by rw [k, zero_mul, (arrayFacts data pre).X_row])
    have wlt : w < ell := by
      refine lt_of_le_of_ne well fun k => ne ?_
      rw [k, Nat.sub_self, zero_mul, (arrayFacts data pre).X_skew, (arrayFacts data pre).X_row, neg_zero]
    have aell : a ≤ ell := by
      by_contra small
      refine ne ((arrayFacts data pre).X_below _ _ ?_)
      rw [← add_mul, Nat.add_sub_cancel' well, ← am]
      exact Nat.mul_lt_mul_of_pos_right (by omega) s0
    refine ⟨ell - a, by omega, ?_⟩
    have ae : a + (ell - a) = ell := by omega
    have jW : ell - a ≤ R - 1 - a := by omega
    simp only [A, ite_eq_left jW, score, ae]
    rw [ite_eq_left (show ell - w < ell by omega), Nat.sub_sub_self well, (arrayFacts data pre).X_skew]
    exact neg_ne_zero.2 ne
  exact all_terminal_current_from_linked linked aR qy (by omega) rfl sites fit

/-- The existing all-argument joint provider and private-leg payments give
the exact combined contribution used by the physical orbit theorem. -/
theorem all_terminal_combined_paid
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v τ σ κ y : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (γs : γ < s) (es : e < s) (vs : v < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') → g = 1)
    (nopost : ∀ I J, R * s + γ < I + J → I + J < R * s + κ → X I J = 0)
    (δκ : R * s ≤ n + κ)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ x, 0 < x → x < R → ¬earlierGcd X R s (p / s) ∣ x → gridJ Y R s x = 0))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (high_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0)
    (yR : y < R) :
    ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      jointTerm X Y n R s γ v y ((i * s + τ : ℕ) : ℤ) +
      (cycleCharge (postCoeff X R s) f γ v (i * s + τ)
          (((R + (R - y) - i) * s + σ : ℕ) : ZMod s) +
        cycleCharge (postCoeff X R s) f γ v ((R + (R - y) - i) * s + σ)
          ((y * s : ℕ) : ZMod s)) = 0 := by
  intro i st fi
  have quiet := joint_quiet data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN τ0 τs σ0 σs
    split grid coarsest nopost δκ choice f read zero high_paid private_paid yR st fi
  obtain ⟨_, bn, cn, pb, pc, _⟩ :=
    grid_short_physical_triple (γ := γ) τ0 τs σ0 σs split yR.le st fi
  rw [quiet, private_paid _ pb (NR ▸ bn), private_paid _ pc (NR ▸ cn)]
  simp

/-- Assembly with a physical anchor step and the available high/private
payment provider.  The output does not assert a fitted `y=q` vertex. -/
theorem all_terminal_regular_from_payments
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v τ σ κ y : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (qy : Q / s < y) (ya : y < m / s)
    (active : X (y * s) ((m / s - y) * s) ≠ 0)
    (generate : Nat.gcd (m / s - y) (Q / s) = p / s)
    (γs : γ < s) (es : e < s) (vs : v < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') → g = 1)
    (nopost : ∀ I J, R * s + γ < I + J → I + J < R * s + κ → X I J = 0)
    (δκ : R * s ≤ n + κ)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ x, 0 < x → x < R → ¬earlierGcd X R s (p / s) ∣ x → gridJ Y R s x = 0))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (step : ∀ i : ℤ, 1 + (R - m / s : ℕ) + Q / s ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - m / s) i = table Y n v s τ (R - m / s) (i - (Q / s : ℕ)))
    (high_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) :
    ∃ U, AllTerminalRegularFit X Y n R s v τ (m / s) y (p / s) (Q / s) γ f U := by
  have combined := all_terminal_combined_paid data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN
    τ0 τs σ0 σs split grid coarsest nopost δκ choice f read zero high_paid private_paid (y := y)
    (by omega)
  obtain ⟨U, reads, per, charge, terminal⟩ :=
    older_terminal_class_from_arrays data LD pQ lowm mN pre sp aR qy ya active generate γs es vs NR nN
      τ0 τs σ0 σs split grid f read zero step combined
  exact ⟨U, ⟨reads, per, charge, terminal⟩⟩

/-- The high-counted window discharges both high-protected and private
payments on the same table and grade.  The actual all-argument no-post
cutoff and the anchor step remain explicit. -/
theorem all_terminal_regular_from_high_window
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v τ σ κ κH y : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (large : 5 ≤ R) (qy : Q / s < y) (ya : y < m / s)
    (active : X (y * s) ((m / s - y) * s) ≠ 0)
    (generate : Nat.gcd (m / s - y) (Q / s) = p / s)
    (γs : γ < s) (es : e < s) (γκ : γ < κH) (κs : κH < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') → g = 1)
    (nopost : ∀ I J, R * s + γ < I + J → I + J < R * s + κ → X I J = 0)
    (δκ : R * s ≤ n + κ) (Ds : D ≠ s)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ x, 0 < x → x < R → ¬earlierGcd X R s (p / s) ∣ x → gridJ Y R s x = 0))
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κH)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κH).Nonempty)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e s f) (zero : ZeroCompleted n R f)
    (vg : v < κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH)
    (step : ∀ i : ℤ, 1 + (R - m / s : ℕ) + Q / s ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - m / s) i = table Y n v s τ (R - m / s) (i - (Q / s : ℕ))) :
    ∃ U, AllTerminalRegularFit X Y n R s v τ (m / s) y (p / s) (Q / s) γ f U := by
  have gridN : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (NR ▸ le)
  have two := two_le_lag pair data pre gridN Ds
  obtain ⟨_, _, _, sum_le, _⟩ := counted_gcd_facts (arrayFacts data pre) κs ne
  have rows : ∀ I J, ¬s ∣ I → I < s + κH → R * s + γ < I + J →
      I + J < R * s + (κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH) → X I J = 0 :=
    fun I J _ Il _ _ => rows_below_lag pair data pre I (by omega) J
  have paid := window_high_all data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid first ne
    rows f (fun j jv => read j (by omega)) zero v vg
  have vs : v < s := by omega
  exact all_terminal_regular_from_payments data LD pQ lowm mN pre mn sp aR RP qy ya active generate
    γs es vs NR nN τ0 τs σ0 σs split grid coarsest nopost δκ choice f
    (fun j jv => read j (by omega)) zero step paid.1 paid.2

/-- When the existing anchor and cutoff provider is applicable, this
assembly discharges the physical `q`-step and the cutoff from it.  Its
`residual` premise is deliberately retained: it is the low/unprotected
first-post gap, not a consequence of the high-protected window. -/
theorem all_terminal_regular_from_anchor_provider
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) (above : Normalized (m + p) m Q p X) (mn : m < n)
    {R s γ e v τ σ κH y : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (large : 5 ≤ R) (qy : Q / s < y) (ya : y < m / s)
    (active : X (y * s) ((m / s - y) * s) ≠ 0)
    (generate : Nat.gcd (m / s - y) (Q / s) = p / s)
    (γs : γ < s) (es : e < s) (γκ : γ < κH) (κs : κH < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') → g = 1)
    (Ds : D ≠ s)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ x, 0 < x → x < R → ¬earlierGcd X R s (p / s) ∣ x → gridJ Y R s x = 0))
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κH)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κH).Nonempty)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e s f) (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u)
    (residual : ∀ u, γ < u → u ≤ e → ∀ x J, x * s + J = R * s + u → x ≤ R →
      ¬HighArg (earlierGcd X R s (p / s)) R x → X (x * s) J = 0)
    (vg : v < κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH) :
    ∃ U, AllTerminalRegularFit X Y n R s v τ (m / s) y (p / s) (Q / s) γ f U := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨P0, q0, Pq, Pa, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have qa : Q / s ≤ m / s := by omega
  have anchorIndex : R - (m / s - Q / s) = R - m / s + Q / s := by omega
  obtain ⟨nopost, δκ⟩ := nopost_through_e pair data LD pQ lowm mN pre sp aR large γs es NR nN
    grid Ds f read zero least residual
  have step : ∀ z : ℤ, 1 + (R - m / s : ℕ) + Q / s ≤ z →
      z ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - m / s) z = table Y n v s τ (R - m / s) (z - (Q / s : ℕ)) := by
    intro z lo hi
    have z0 : 0 ≤ z := by omega
    let i := z.toNat
    have iz : (i : ℤ) = z := Int.toNat_of_nonneg z0
    have ihi : i ≤ R - 1 := by exact_mod_cast (show (i : ℤ) ≤ ((R - 1 : ℕ) : ℤ) by omega)
    have istart : R - (m / s - Q / s) + 1 ≤ i := by
      rw [anchorIndex]
      exact_mod_cast (show (((R - m / s + Q / s + 1 : ℕ) : ℤ)) ≤ i by push_cast; omega)
    have hstep := anchor_step pair data LD pQ lowm mN pre above mn sp aR RP large γs es γκ κs NR nN
      τ0 τs σ0 σs split grid coarsest Ds choice first ne f read zero least residual vg istart ihi
    rwa [iz] at hstep
  exact all_terminal_regular_from_high_window pair data LD pQ lowm mN pre mn sp aR RP large qy ya
    active generate γs es γκ κs NR nN τ0 τs σ0 σs split grid coarsest nopost δκ Ds choice first ne
    f read zero vg step

/-- Full same-table assembly: the leading-age `P`-cycle and terminal-age
`L`-cycle come from the same arrays, grade, and regular split.  The terminal
cycle gains the shift `R-y` if its actual multiplier is nonzero. -/
theorem all_terminal_complete_from_anchor_provider
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) (above : Normalized (m + p) m Q p X) (mn : m < n)
    {R s γ e v τ σ κH y : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (large : 5 ≤ R) (qy : Q / s < y) (ya : y < m / s)
    (active : X (y * s) ((m / s - y) * s) ≠ 0)
    (generate : Nat.gcd (m / s - y) (Q / s) = p / s)
    (γs : γ < s) (es : e < s) (γκ : γ < κH) (κs : κH < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') → g = 1)
    (Ds : D ≠ s)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ x, 0 < x → x < R → ¬earlierGcd X R s (p / s) ∣ x → gridJ Y R s x = 0))
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κH)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κH).Nonempty)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e s f) (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u)
    (residual : ∀ u, γ < u → u ≤ e → ∀ x J, x * s + J = R * s + u → x ≤ R →
      ¬HighArg (earlierGcd X R s (p / s)) R x → X (x * s) J = 0)
    (vg : v < κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH) :
    ∃ U T, AllTerminalRegularFit X Y n R s v τ (m / s) y (p / s) (Q / s) γ f U ∧
      AllTerminalCurrentFit X Y n R s v τ y (earlierGcd X R s (p / s)) (Q / s) T := by
  obtain ⟨U, fit⟩ := all_terminal_regular_from_anchor_provider pair data LD pQ lowm mN pre above mn
    sp aR RP large qy ya active generate γs es γκ κs NR nN τ0 τs σ0 σs split grid coarsest Ds
    choice first ne f read zero least residual vg
  obtain ⟨_, _, _, sum_le, _⟩ := counted_gcd_facts (arrayFacts data pre) κs ne
  have vs : v < s := by omega
  obtain ⟨T, current⟩ := all_terminal_current_from_arrays data LD pQ lowm mN pre sp aR qy ya
    γs es vs NR nN τ0 τs σ0 σs split grid f fit
  exact ⟨U, T, fit, current⟩

end SkewExistenceAyb.History
