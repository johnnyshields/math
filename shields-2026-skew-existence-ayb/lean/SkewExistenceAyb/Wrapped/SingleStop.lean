/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wrapped.PrivateSpanLow
import SkewExistenceAyb.Wrapped.SingleArrays
import SkewExistenceAyb.History.CenteredRows
import SkewExistenceAyb.Layers.WholeLayerLag
import SkewExistenceAyb.Signal.Substitution

/-!
# A single visible layer through the window

"A single visible layer" in `app:cutoffs` at `D = s = p`.  `κ` is the first counted cost and `g`
the gcd of `p` with the counted exponents at `κ`.  The grades `κ ≤ v < κ + g` of
`eq:charged-window` are tested in order: the private charges vanish by `subsec:lag-row`, then the
grid charges by the regular equations, and the counted shifts preserve one more grade.  So `g`
preserves every grade below `g`, the regular and mixed lists are constant at every grade below
`κ + g`, the restricted stop `b` divides `g`, and the cap at the argument `1` lies at or above `b`.

The rows below the lag come from `D ≥ p`.  The normalized rows `p + i`, `0 < i < κ`, come from
the physical ones by the marker of `lem:lag-marker`; that the physical rows vanish (the two
stopped powers of `lem:stopped-power` with the cap `eq:one-cap`) is a hypothesis.
-/

namespace SkewExistenceAyb.Wrapped

open Finset
open SkewGluing hiding score
open SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.History
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction SkewExistenceAyb.Cutoffs

variable {F B : Diagram} {N m n Q t D q₀ p l₀ : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **A counted post** `(I, R p + u - I)`: nonzero, with both exponents private or one of them a
grid argument `y p`, `y ≥ 2`. -/
def Counted (X : ℕ → ℕ → HField) (R p u I : ℕ) : Prop :=
  I ≤ R * p + u ∧ X I (R * p + u - I) ≠ 0 ∧
    ((¬p ∣ I ∧ ¬p ∣ R * p + u - I) ∨ (∃ y, 2 ≤ y ∧ I = y * p) ∨
      ∃ y, 2 ≤ y ∧ R * p + u - I = y * p)

open Classical in
/-- `g`: the gcd of `p` and the exponents of the counted posts at `κ`. -/
noncomputable def window (X : ℕ → ℕ → HField) (R p κ : ℕ) : ℕ :=
  Nat.gcd p (((range (R * p + κ + 1)).filter (Counted X R p κ)).gcd id)

theorem window_dvd (R p κ : ℕ) : window X R p κ ∣ p := Nat.gcd_dvd_left _ _

theorem window_dvd_counted {R κ I : ℕ} (c : Counted X R p κ I) : window X R p κ ∣ I := by
  classical
  have mem : I ∈ (range (R * p + κ + 1)).filter (Counted X R p κ) :=
    mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le c.1), c⟩
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) mem)

/-- A cycle preserved by every counted exponent is preserved by `g`. -/
theorem window_period {R κ : ℕ} (f : ZMod p → HField)
    (legs : ∀ I, Counted X R p κ I → Function.Periodic f (I : ZMod p)) :
    Function.Periodic f (window X R p κ : ZMod p) := by
  classical
  have base : Function.Periodic (fun z : ℤ => f (z : ZMod p)) (p : ℤ) := fun z => by
    simp
  have each : ∀ I ∈ (range (R * p + κ + 1)).filter (Counted X R p κ),
      Function.Periodic (fun z : ℤ => f (z : ZMod p)) (I : ℤ) := fun I hI z => by
    have := legs I (mem_filter.1 hI).2 (z : ZMod p)
    simpa using this
  have all := periodic_finset_gcd base _ each
  intro x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have := all z
  simpa [window] using this

/-- Below the first counted cost a post at a private leg has a grid mate, so the private charges
vanish on the completed cycles. -/
theorem private_below {R γ v κ I : ℕ} (f : ℕ → ZMod p → HField) (vκ : v < κ)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I) (priv : ¬p ∣ I) (x : ZMod p) :
    cycleCharge (postCoeff X R p) f γ v I x = 0 := by
  refine sum_eq_zero fun u hu => ?_
  have um := mem_Ioc.1 hu
  by_cases z : postCoeff X R p u I = 0
  · rw [z, zero_mul]
  unfold postCoeff at z
  split_ifs at z with le
  swap
  · exact absurd rfl z
  have mate : p ∣ R * p + u - I := by
    by_contra c
    exact first u um.1 (by omega) I ⟨le, z, Or.inl ⟨priv, c⟩⟩
  have shift : (I : ZMod p) = u := by
    have e := (ZMod.natCast_eq_zero_iff _ _).2 mate
    rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      sub_eq_zero] at e
    exact e.symm
  rw [shift, add_sub_cancel_right, sub_self, mul_zero]

/-- Below the first counted cost the grid charges at `y ≥ 2` are empty. -/
theorem grid_below {R γ v κ y : ℕ} (f : ℕ → ZMod p → HField) (vκ : v < κ)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I) (y2 : 2 ≤ y) (x : ZMod p) :
    phaseCharge X f R γ v y x = 0 := by
  refine sum_eq_zero fun u hu => ?_
  have um := mem_Ioc.1 hu
  by_cases z : postCoeff X R p u (y * p) = 0
  · rw [z, zero_mul]
  unfold postCoeff at z
  split_ifs at z with le
  swap
  · exact absurd rfl z
  exact absurd ⟨le, z, Or.inr (Or.inl ⟨y, y2, rfl⟩)⟩ (first u um.1 (by omega) (y * p))

/-- A charge of the arrays at a private leg, read on the completed cycles. -/
theorem private_read {R γ v I x : ℕ} {f : ℕ → ZMod p → HField} (NR : N = R * p + γ)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (IN : I ≤ N) (xN : x ≤ N) (third : R * p + n + v ≤ I + x + N)
    (total : I + x ≤ R * p + n + v) :
    History.charge X Y n R p γ v I x = cycleCharge (postCoeff X R p) f γ v I (x : ZMod p) := by
  refine sum_congr rfl fun u hu => ?_
  have um := mem_Ioc.1 hu
  have c : ((v - u : ℕ) : ℤ) = v - u := Nat.cast_sub um.2
  have cast : ((R * p : ℕ) : ℤ) = R * p := Nat.cast_mul _ _
  have e₁ := cycle (v - u) (by omega) (x : ℤ) (by omega) (by omega)
  have e₂ := cycle (v - u) (by omega) ((x : ℤ) + I - R * p - u) (by omega) (by omega)
  rw [e₁, e₂]
  simp

/-- The private charges of the arrays vanish below the first counted cost. -/
theorem privateVanish_below {R γ v κ : ℕ} {f : ℕ → ZMod p → HField} (NR : N = R * p + γ)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (vκ : v < κ) (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I) :
    PrivateVanish X Y N n R p γ v := fun I x priv IN xN third total => by
  rw [private_read NR cycle IN xN third total]
  exact private_below f vκ first priv _

private theorem data_at {R γ v : ℕ} (d : SingleData X N m n Q p R γ 0) (vp : v < p)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0) : SingleData X N m n Q p R γ v :=
  { d with v_lt := vp, norm := fun u γu uv => norm u γu (by omega) }

/-- **The rows below the lag** of the normalized array. -/
theorem lag_rows (data : Entry h m n Q t D q₀) (pre : Prepared h m Q p X Y) (mN : m ≤ N)
    {I : ℕ} (ID : I < D) (J : ℕ) : X I J = 0 := by
  have D0 := data.lag_pos
  have DQ := data.lag_le
  have Qm := data.double
  refine Layers.Changed.rows_zero pre.1 I J (fun i iI q _ => ?_) I le_rfl J le_rfl
  by_cases qN : q ≤ N
  · exact Coefficient.rows_below_lag h D0 data.lag_eq (lt_of_le_of_lt iI ID) (by omega) q qN
  · exact dite_eq_right (by omega)

/-- **The charges of both kinds of counted leg** at the grade `v`: every private leg on the
completed cycles, and every grid argument `y p`, `2 ≤ y < R`. -/
def ChargesVanish (X : ℕ → ℕ → HField) (f : ℕ → ZMod p → HField) (N R γ v : ℕ) : Prop :=
  (∀ I, ¬p ∣ I → I ≤ N → ∀ x, cycleCharge (postCoeff X R p) f γ v I x = 0) ∧
    ∀ y, 2 ≤ y → y < R → ∀ x, phaseCharge X f R γ v y x = 0

theorem chargesVanish_below {R γ v κ : ℕ} (f : ℕ → ZMod p → HField) (vκ : v < κ)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I) : ChargesVanish X f N R γ v :=
  ⟨fun _ priv _ x => private_below f vκ first priv x,
    fun _ y2 _ x => grid_below f vκ first y2 x⟩

/-- The mate of a counted post is counted. -/
theorem counted_mate (H : ArrayFacts N m n (ent h.xM) X Y) {R κ I : ℕ}
    (c : Counted X R p κ I) : Counted X R p κ (R * p + κ - I) := by
  obtain ⟨le, ne, kind⟩ := c
  have back : R * p + κ - (R * p + κ - I) = I := by omega
  refine ⟨Nat.sub_le _ _, ?_, ?_⟩
  · rw [back, H.X_skew]
    exact neg_ne_zero.2 ne
  · rw [back]
    rcases kind with k | k | k
    · exact Or.inl ⟨k.2, k.1⟩
    · exact Or.inr (Or.inr k)
    · exact Or.inr (Or.inl k)

/-- `g ∣ κ` and `κ + g ≤ p`. -/
theorem window_divides (H : ArrayFacts N m n (ent h.xM) X Y) {R κ : ℕ} (κp : κ < p)
    (counted : ∃ I, Counted X R p κ I) :
    window X R p κ ∣ κ ∧ κ + window X R p κ ≤ p := by
  obtain ⟨I, c⟩ := counted
  exact counted_divisor (window_dvd R p κ) (window_dvd_counted c)
    (window_dvd_counted (counted_mate H c)) c.1 κp

/-- A counted exponent is a private leg or a grid argument `y p`, `2 ≤ y < R`, by the rows below
`p`. -/
theorem counted_kinds (H : ArrayFacts N m n (ent h.xM) X Y) {R γ κ I : ℕ}
    (NR : N = R * p + γ) (κ0 : 0 < κ) (κp : κ < p) (below : ∀ I J, I < p → X I J = 0)
    (c : Counted X R p κ I) :
    (¬p ∣ I ∧ I ≤ N) ∨ ∃ y, 2 ≤ y ∧ y < R ∧ I = y * p := by
  obtain ⟨le, ne, kind⟩ := c
  have κp' : ¬p ∣ κ := fun d => by
    have := Nat.le_of_dvd κ0 d
    omega
  by_cases pI : p ∣ I
  swap
  · refine Or.inl ⟨pI, ?_⟩
    by_contra big
    refine ne ?_
    rw [H.X_skew, below (R * p + κ - I) I (by omega), neg_zero]
  · have two : ∃ y, 2 ≤ y ∧ I = y * p := by
      rcases kind with k | k | ⟨y, -, hy⟩
      · exact absurd pI k.1
      · exact k
      · refine absurd ?_ κp'
        have all : p ∣ R * p + κ := by
          have := Nat.dvd_add pI (hy ▸ dvd_mul_left p y : p ∣ R * p + κ - I)
          rwa [Nat.add_sub_cancel' le] at this
        exact (Nat.dvd_add_right (dvd_mul_left p R)).1 all
    obtain ⟨y, y2, rfl⟩ := two
    refine Or.inr ⟨y, y2, ?_, rfl⟩
    have yR : y < R + 1 := by
      refine Nat.lt_of_mul_lt_mul_right (a := p) ?_
      rw [add_mul R, one_mul]
      omega
    refine lt_of_le_of_ne (by omega) fun e => ne ?_
    rw [e, show R * p + κ - R * p = κ by omega, H.X_skew, below κ (R * p) κp, neg_zero]

/-- **The counted shifts preserve** the grades `b` with `κ + b ≤ V`, when the charges vanish
through the grade `V`. -/
theorem counted_preserve (H : ArrayFacts N m n (ent h.xM) X Y) {R γ κ V b : ℕ}
    {f : ℕ → ZMod p → HField} (NR : N = R * p + γ) (γκ : γ < κ) (κp : κ < p)
    (below : ∀ I J, I < p → X I J = 0) (zV : ∀ v ≤ V, ChargesVanish X f N R γ v)
    (bV : κ + b ≤ V) : Function.Periodic (f b) (window X R p κ : ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  refine window_period (f b) fun I cI => ?_
  set C : ℕ → ℕ → HField := fun J u => if γ < u then postCoeff X R p u J else 0 with hC
  have zero : ∀ J, Counted X R p κ J → ∀ v ≤ V, ∀ x : ZMod p,
      ∑ u ∈ Ioc γ v, C J u * (f (v - u) x - f (v - u) (x + J - u)) = 0 := by
    intro J cJ v vV x
    have e : ∑ u ∈ Ioc γ v, C J u * (f (v - u) x - f (v - u) (x + J - u))
        = cycleCharge (postCoeff X R p) f γ v J x :=
      sum_congr rfl fun u hu => by simp only [hC, ite_eq_left (mem_Ioc.1 hu).1]
    rw [e]
    rcases counted_kinds H NR (by omega) κp below cJ with ⟨priv, JN⟩ | ⟨y, y2, yR, rfl⟩
    · exact (zV v vV).1 J priv JN x
    · refine Eq.trans (sum_congr rfl fun u _ => ?_) ((zV v vV).2 y y2 yR x)
      rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  have nz : ∀ J, Counted X R p κ J → C J κ ≠ 0 := by
    intro J cJ
    simp only [hC, ite_eq_left γκ, postCoeff, ite_eq_left cJ.1]
    exact cJ.2.1
  have mate := counted_mate H cI
  have le := cI.1
  exact counted_period (C I) (C (R * p + κ - I)) f (R := R) (I := I) (J := R * p + κ - I)
    (γ := γ) (V := V) (κ := κ) (by omega) (fun u le => ite_eq_right (by omega))
    (fun u le => ite_eq_right (by omega)) (zero I cI) (zero _ mate) (nz I cI) (nz _ mate) bV

/-- **The normalized rows `p + i`, `0 < i < κ`, from the physical ones** (`lem:lag-marker`). -/
theorem upper_rows (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l₀ W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (pre : Prepared h m Q p X Y) {R γ κ : ℕ}
    (dat : SingleData X N m n Q p R γ 0) (Qp : Q = p) (pD : p ≤ D) (large : 5 ≤ R)
    (κp : κ < p)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I)
    (physical : ∀ i, 0 < i → i < κ → ∀ a ≤ N, ent h.xM (p + i) a = 0) :
    ∀ i, 0 < i → i < κ → ∀ a ≤ N, X (p + i) a = 0 := by
  have H := arrayFacts data pre
  have p0 := LD.p_pos
  have mR := dat.mR
  have NR := dat.NR
  have γp := dat.γp
  have mN : m ≤ N := by omega
  have Rp : 4 * p ≤ (R - 1) * p := Nat.mul_le_mul_right p (by omega)
  have Rsplit : (R - 1) * p + p = R * p := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  obtain ⟨-, -, -, skew, -, anchor, -, value⟩ := leading_list data LD pQ low mN pre mR
  have q1 : Q / p = 1 := by rw [Qp, Nat.div_self p0]
  have input : X p ((R - 1) * p) ≠ 0 := by
    rw [q1, skew 1 one_pos (by omega), value 1 one_pos (by omega), one_mul] at anchor
    exact neg_ne_zero.1 anchor
  obtain ⟨Ψ, tang, sub⟩ := Signal.changed_eq_subst pre.1
  have marker : ∀ i, γ < i → i < κ → X (p + i) ((R - 1) * p) = 0 := by
    intro i γi iκ
    by_contra nz
    have e : R * p + i - (p + i) = (R - 1) * p := by omega
    refine first i γi iκ (p + i) ⟨by omega, by rwa [e], Or.inr (Or.inr ⟨R - 1, by omega, e⟩)⟩
  intro i i0 iκ
  exact (rows_of_physical_rows (b := κ) h (s := p) (R := R) (γ := γ) (κ := κ) (by omega) γp NR
    le_rfl κp.le (fun j jp => data.lag_eq j (by omega)) tang.1 tang.2 sub
    (fun a c ac ne => dat.grid a c (by omega) ne) input marker physical i i0 iκ).2

/-- **The window of `eq:charged-window`** at `D ≥ p`, `Q = p`: `g ∣ κ`, `κ + g ≤ p`, the private
and grid charges vanish at every grade below `κ + g`, and `g` preserves every grade below `g`. -/
theorem single_layer_window (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ κ : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ 0)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0)
    (Qp : Q = p) (pD : p ≤ D) (large : 5 ≤ R) (γκ : γ < κ) (κp : κ < p)
    (counted : ∃ I, Counted X R p κ I)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I)
    (physical : ∀ i, 0 < i → i < κ → ∀ a ≤ N, ent h.xM (p + i) a = 0)
    (cycle : ∀ j < κ + window X R p κ - 1, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
      x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x) :
    window X R p κ ∣ κ ∧ κ + window X R p κ ≤ p ∧
      (∀ v < κ + window X R p κ,
        PrivateVanish X Y N n R p γ v ∧ ChargesVanish X f N R γ v) ∧
      ∀ j < window X R p κ, Function.Periodic (f j) (window X R p κ : ZMod p) := by
  have H := arrayFacts data pre
  have p0 := LD.p_pos
  have : NeZero p := ⟨p0.ne'⟩
  have NR := dat.NR
  have nN := dat.nN
  have γp := dat.γp
  have e_lt := dat.e_lt
  have mR := dat.mR
  have mN : m ≤ N := by omega
  have below : ∀ I J, I < p → X I J = 0 := fun I J Ip =>
    lag_rows data pre mN (lt_of_lt_of_le Ip pD) J
  have upper := upper_rows data LD pQ low pre dat Qp pD large κp first physical
  have interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0 :=
    Or.inl (by rw [Qp, Nat.div_self p0])
  obtain ⟨gκ, sum_le⟩ := window_divides H κp counted
  set g := window X R p κ with hg
  have gp : g ∣ p := window_dvd R p κ
  have g0 : 0 < g := Nat.pos_of_dvd_of_pos gp p0
  have window_charges : ∀ β < g,
      PrivateVanish X Y N n R p γ (κ + β) ∧ ChargesVanish X f N R γ (κ + β) := by
    intro β
    induction β using Nat.strong_induction_on with
    | _ β ih =>
    intro βg
    have earlier : ∀ v < κ + β, ChargesVanish X f N R γ v := by
      intro v vlt
      by_cases vκ : v < κ
      · exact chargesVanish_below f vκ first
      have := (ih (v - κ) (by omega) (by omega)).2
      rwa [show κ + (v - κ) = v by omega] at this
    have period : ∀ j < β, ∀ x, f j (x + g) = f j x := fun j jβ x =>
      counted_preserve H NR γκ κp below (V := κ + β - 1) (fun v vle => earlier v (by omega))
        (by omega) x
    have cyc : ∀ j < κ + β, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
        x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x :=
      fun j jv => cycle j (by omega)
    have en : (((N - n : ℕ)) : ℤ) = (N : ℤ) - n := Nat.cast_sub nN
    have priv := fun I (pI : ¬p ∣ I) (IN : I ≤ N) =>
      private_charges_vanish_low (s := p) (g := g) (κ := κ) (β := β) (e := N - n) (f := f) H
        (R := R) (γ := γ) large γp e_lt gp gκ sum_le γκ βg NR (by omega) dat.grid
        (fun I J pI Il lo hi => by
          rcases lt_trichotomy I p with c | c | c
          · exact below I J c
          · exact absurd (c ▸ dvd_rfl) pI
          obtain ⟨i, rfl⟩ : ∃ i, I = p + i := ⟨I - p, by omega⟩
          have : p ≤ R * p := Nat.le_mul_of_pos_left _ (by omega)
          exact upper i (by omega) (by omega) J (by omega))
        (fun I J pI IN lo hi ne => by
          by_cases pJ : p ∣ J
          · exact Or.inl pJ
          have cnt : Counted X R p (I + J - R * p) I := by
            refine ⟨by omega, ?_, Or.inl ⟨pI, ?_⟩⟩
            · rwa [show R * p + (I + J - R * p) - I = J by omega]
            · rwa [show R * p + (I + J - R * p) - I = J by omega]
          have uκ : I + J - R * p = κ := by
            by_contra c
            exact first _ (by omega) (by omega) I cnt
          rw [uκ] at cnt
          exact Or.inr ⟨by omega, hg ▸ window_dvd_counted cnt⟩)
        period (by rw [en]; exact cyc) pI IN
    have hpriv : PrivateVanish X Y N n R p γ (κ + β) :=
      fun I x pI IN xN third total => (priv I pI IN).2 x xN third total
    refine ⟨hpriv, fun I pI IN => (priv I pI IN).1, fun y y2 yR => ?_⟩
    exact charges_vanish data LD pQ low pre (data_at (v := κ + β) dat (by omega) norm) hpriv cyc
      interior y2 yR
  have all : ∀ v < κ + g,
      PrivateVanish X Y N n R p γ v ∧ ChargesVanish X f N R γ v := by
    intro v vlt
    by_cases vκ : v < κ
    · exact ⟨privateVanish_below NR (fun j jv => cycle j (by omega)) vκ first,
        chargesVanish_below f vκ first⟩
    have := window_charges (v - κ) (by omega)
    rwa [show κ + (v - κ) = v by omega] at this
  exact ⟨gκ, sum_le, all, fun j jg => counted_preserve H NR γκ κp below (V := κ + g - 1)
    (fun v vle => (all v (by omega)).2) (by omega)⟩

/-- **The mixed lists through the window** (`eq:full-ages`): at every grade `v < κ + g` with
`p ∤ n + v` the list `U_j` is constant on `[1, R]`. -/
theorem single_layer_window_mixed (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ κ : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ 0)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0)
    (Qp : Q = p) (pD : p ≤ D) (large : 5 ≤ R) (γκ : γ < κ) (κp : κ < p)
    (counted : ∃ I, Counted X R p κ I)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I)
    (physical : ∀ i, 0 < i → i < κ → ∀ a ≤ N, ent h.xM (p + i) a = 0)
    (cycle : ∀ j < κ + window X R p κ - 1, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
      x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x) :
    ∀ v < κ + window X R p κ, ¬p ∣ n + v →
      ∀ j : ℕ, 1 ≤ j → j ≤ R → table Y n v p 0 0 j = table Y n v p 0 0 R := by
  intro v vlt pk
  obtain ⟨-, sum_le, all, -⟩ := single_layer_window data LD pQ low pre dat norm Qp pD large γκ κp
    counted first physical cycle
  have p0 := LD.p_pos
  have H := arrayFacts data pre
  have mR := dat.mR
  have NR := dat.NR
  have mN : m ≤ N := by omega
  have q1 : Q / p = 1 := by rw [Qp, Nat.div_self p0]
  refine single_layer_mixed_arrays data LD pQ low pre (data_at (v := v) dat (by omega) norm) pk
    (all v vlt).1 (fun j jv => cycle j (by omega)) (Or.inl q1) fun u γu uv => ⟨?_, fun c => ?_⟩
  · rw [H.X_skew, lag_rows data pre mN (show u < D by omega), neg_zero]
  · omega

/-- **The stop and the cap**, from a window `g` preserving every grade below `g`. -/
private theorem stop_of_window (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ κ d g : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ 0)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0) (κp : κ < p) (κ0 : 0 < κ)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I)
    (gp : g ∣ p) (gκ : g ∣ κ) (keep : ∀ j < g, Function.Periodic (f j) (g : ZMod p))
    (cycle : ∀ j < κ + g - 1, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
      x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0)
    (least : ∀ u : ℕ, Function.Periodic (f 0) (u : ZMod p) → d ∣ u) :
    ∃ b, d ∣ b ∧ b ∣ g ∧ b ≤ κ ∧
      (∀ j < b, Function.Periodic (f j) (b : ZMod p)) ∧
      (∀ c, d ∣ c → c ∣ b → c < b → ∃ j < c, ¬Function.Periodic (f j) (c : ZMod p)) ∧
      ∀ u, γ < u → u < b → X p (R * p + u - p) = 0 := by
  have p0 := LD.p_pos
  have g0 : 0 < g := Nat.pos_of_dvd_of_pos gp p0
  have gκ' : g ≤ κ := Nat.le_of_dvd κ0 gκ
  obtain ⟨b, db, bg, stop, grow⟩ := exists_stop f (least g (keep 0 g0)) keep
  have bg' : b ≤ g := Nat.le_of_dvd g0 bg
  refine ⟨b, db, bg, by omega, stop, grow, ?_⟩
  have cyc : ∀ j < b, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
      x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x :=
    fun j jb => cycle j (by omega)
  exact single_layer_cap data LD pQ low pre (b := b) (d := d)
    (fun v vb => data_at dat (by omega) norm) (bg.trans gp) (by omega)
    (fun v vb => privateVanish_below dat.NR (fun j jv => cyc j (by omega))
      (show v < κ by omega) first)
    cyc interior db stop least grow

/-- **The stop `b` and the cap at `1`, with a counted post.**  `b` divides `g ≤ κ`, the shift `b`
preserves every grade below `b`, no smaller multiple of `d` dividing `b` does, and no cap at the
argument `1` of cost below `b` survives. -/
theorem single_layer_stop (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ κ d : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ 0)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0)
    (Qp : Q = p) (pD : p ≤ D) (large : 5 ≤ R) (γκ : γ < κ) (κp : κ < p)
    (counted : ∃ I, Counted X R p κ I)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I)
    (physical : ∀ i, 0 < i → i < κ → ∀ a ≤ N, ent h.xM (p + i) a = 0)
    (cycle : ∀ j < κ + window X R p κ - 1, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
      x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x)
    (least : ∀ u : ℕ, Function.Periodic (f 0) (u : ZMod p) → d ∣ u) :
    ∃ b, d ∣ b ∧ b ∣ window X R p κ ∧ b ≤ κ ∧
      (∀ j < b, Function.Periodic (f j) (b : ZMod p)) ∧
      (∀ c, d ∣ c → c ∣ b → c < b → ∃ j < c, ¬Function.Periodic (f j) (c : ZMod p)) ∧
      ∀ u, γ < u → u < b → X p (R * p + u - p) = 0 := by
  obtain ⟨gκ, -, -, keep⟩ := single_layer_window data LD pQ low pre dat norm Qp pD large γκ κp
    counted first physical cycle
  exact stop_of_window data LD pQ low pre dat norm κp (by omega) first (window_dvd R p κ) gκ keep
    cycle (Or.inl (by rw [Qp, Nat.div_self LD.p_pos])) least

/-! ### A lag at least `2 p` -/

/-- **The private charges at `D ≥ 2 p`** vanish, by the three private legs: the two lowest lifts
and the top lift lie below the lag, and `private_legs_vanish` clears the others. -/
theorem private_charges_vanish_high (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {R γ v : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ v) (pD : 2 * p ≤ D) (large : 5 ≤ R)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x) :
    ∀ I, ¬p ∣ I → I ≤ N → ∀ x, cycleCharge (postCoeff X R p) f γ v I x = 0 := by
  intro I₀ priv₀ IN₀
  have H := arrayFacts data pre
  have NR := dat.NR
  have nN := dat.nN
  have γp := dat.γp
  have e_lt := dat.e_lt
  have vp := dat.v_lt
  have mR := dat.mR
  have mn := dat.mn
  have mN : m ≤ N := by omega
  have p0 : 0 < p := by omega
  have : NeZero p := ⟨p0.ne'⟩
  have pm : p ≤ m := mR ▸ Nat.le_mul_of_pos_left _ (by omega)
  have Rp : 5 * p ≤ R * p := Nat.mul_le_mul_right p large
  have below : ∀ I J, I < 2 * p → X I J = 0 := fun I J Ip =>
    lag_rows data pre mN (lt_of_lt_of_le Ip pD) J
  set F : ℕ → ℕ → ℕ → HField :=
    fun a b j => cycleCharge (postCoeff X R p) f γ v (a + j * p) (b : ZMod p) with hF
  -- the two lowest lifts and the top one are below the lag
  have lag : ∀ a b j, 0 < a → a < p → (j ≤ 1 ∨ R - 1 ≤ j) → F a b j = 0 := by
    intro a b j a0 ap hj
    refine sum_eq_zero fun u hu => ?_
    have um := mem_Ioc.1 hu
    have z : postCoeff X R p u (a + j * p) = 0 := by
      unfold postCoeff
      split_ifs with le
      swap
      · rfl
      rcases hj with hj | hj
      · have := Nat.mul_le_mul_right p hj
        exact below _ _ (by omega)
      · have h1 := Nat.mul_le_mul_right p hj
        have h2 : (R - 1) * p + p = R * p := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        rw [H.X_skew, below (R * p + u - (a + j * p)) _ (by omega), neg_zero]
    rw [z, zero_mul]
  -- the lifts of a residue
  have lifts : ∀ a, a < p → ∀ j, j ≤ (N - a) / p → a + j * p ≤ N := by
    intro a ap j jX
    have := (Nat.le_div_iff_mul_le p0).1 jX
    omega
  have private_of : ∀ a j, 0 < a → a < p → ¬p ∣ a + j * p := by
    intro a j a0 ap d
    have := Nat.le_of_dvd a0 ((Nat.dvd_add_left (dvd_mul_left p j)).1 d)
    omega
  have cast_leg : ∀ a j : ℕ, ((a + j * p : ℕ) : ZMod p) = a := fun a j => by simp
  -- three private residues
  have three : ∀ a₁ a₂ a₃ : ℕ, 0 < a₁ → a₁ < p → 0 < a₂ → a₂ < p → 0 < a₃ → a₃ < p →
      ((a₁ : ZMod p) + a₂ + a₃ = ((n + v : ℕ) : ZMod p)) → ∀ j ≤ (N - a₁) / p, F a₁ a₂ j = 0 := by
    intro a₁ a₂ a₃ z1 l1 z2 l2 z3 l3 res j jX
    rcases le_or_gt j 1 with j1 | j2
    · exact lag a₁ a₂ j z1 l1 (Or.inl j1)
    -- the level of the slice
    have le3 : a₁ + a₂ + a₃ ≤ R * p + n + v := by omega
    have dv : p ∣ R * p + n + v - (a₁ + a₂ + a₃) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub le3]
      push_cast at res ⊢
      rw [ZMod.natCast_self, mul_zero, zero_add]
      linear_combination -res
    obtain ⟨T, hT⟩ := dv
    have total : a₁ + a₂ + a₃ + T * p = R * p + n + v := by
      rw [mul_comm T]
      omega
    have Tlo : 2 * R - 3 ≤ T := by
      by_contra c
      have := Nat.mul_le_mul_right p (show T + 4 ≤ 2 * R by omega)
      rw [add_mul, mul_assoc] at this
      omega
    have Thi : T ≤ 2 * R + 1 := by
      by_contra c
      have := Nat.mul_le_mul_right p (show 2 * R + 2 ≤ T by omega)
      rw [add_mul, mul_assoc] at this
      omega
    have box : ∀ a, a < p → R - 1 ≤ (N - a) / p ∧ (N - a) / p ≤ R ∧
        N - a < ((N - a) / p) * p + p := by
      intro a ap
      refine ⟨?_, ?_, Nat.lt_div_mul_add p0⟩
      · rw [Nat.le_div_iff_mul_le p0, Nat.sub_mul, one_mul]
        omega
      · have : (N - a) / p < R + 1 := by
          rw [Nat.div_lt_iff_lt_mul p0, add_mul, one_mul]
          omega
        omega
    obtain ⟨b1l, b1h, b1⟩ := box a₁ l1
    obtain ⟨b2l, b2h, b2⟩ := box a₂ l2
    obtain ⟨b3l, b3h, b3⟩ := box a₃ l3
    set X₁ := (N - a₁) / p with hX1
    set X₂ := (N - a₂) / p with hX2
    set X₃ := (N - a₃) / p with hX3
    have start : T ≤ X₂ + X₃ + 2 := by
      by_contra c
      have := Nat.mul_le_mul_right p (show X₂ + X₃ + 3 ≤ T by omega)
      rw [add_mul, add_mul] at this
      omega
    have zero : ∀ i j' k : ℤ, 0 ≤ i → i ≤ X₁ → 0 ≤ j' → j' ≤ X₂ → 0 ≤ k → k ≤ X₃ →
        i + j' + k = T → F a₁ a₂ i.toNat + F a₂ a₃ j'.toNat + F a₃ a₁ k.toNat = 0 := by
      intro i j' k i0 iX j0 jX' k0 kX sum
      obtain ⟨i, rfl⟩ : ∃ c : ℕ, i = c := ⟨i.toNat, (Int.toNat_of_nonneg i0).symm⟩
      obtain ⟨j', rfl⟩ : ∃ c : ℕ, j' = c := ⟨j'.toNat, (Int.toNat_of_nonneg j0).symm⟩
      obtain ⟨k, rfl⟩ : ∃ c : ℕ, k = c := ⟨k.toNat, (Int.toNat_of_nonneg k0).symm⟩
      simp only [Int.toNat_natCast]
      have s' : i + j' + k = T := by exact_mod_cast sum
      have A := lifts a₁ l1 i (by omega)
      have B := lifts a₂ l2 j' (by omega)
      have C := lifts a₃ l3 k (by omega)
      have tot : (a₁ + i * p) + (a₂ + j' * p) + (a₃ + k * p) = R * p + (n + v) := by
        have : i * p + j' * p + k * p = T * p := by rw [← s', add_mul, add_mul]
        omega
      have e := charge_sum_private (γ := γ) (v := v) H (R := R) (s := p) tot dat.grid
        (private_of a₁ i z1 l1) (private_of a₂ j' z2 l2) (private_of a₃ k z3 l3) A B C
      rw [private_read NR cycle A B (by omega) (by omega),
        private_read NR cycle B C (by omega) (by omega),
        private_read NR cycle C A (by omega) (by omega), cast_leg, cast_leg, cast_leg] at e
      exact e
    have van := private_legs_vanish (f := fun i : ℤ => F a₁ a₂ i.toNat)
      (g := fun i : ℤ => F a₂ a₃ i.toNat) (h := fun i : ℤ => F a₃ a₁ i.toNat)
      (X := X₁) (Y := X₂) (Z := X₃) (T := T) (τ := ((R - 1 : ℕ) : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) zero
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simpa using lag a₁ a₂ (R - 1) z1 l1 (Or.inr le_rfl))
      (by simpa using lag a₂ a₃ (R - 1) z2 l2 (Or.inr le_rfl))
      (by simpa using lag a₃ a₁ (R - 1) z3 l3 (Or.inr le_rfl)) (by omega)
    have := van.1 (j : ℤ) (by omega) (by omega) (by omega)
    simpa using this
  -- the leg `I₀`
  set a := I₀ % p with ha
  set k := I₀ / p with hk
  have a0 : 0 < a := Nat.pos_of_ne_zero fun c => priv₀ (Nat.dvd_of_mod_eq_zero c)
  have ap : a < p := Nat.mod_lt _ p0
  have eI : a + k * p = I₀ := Nat.mod_add_div' I₀ p
  have kX : k ≤ (N - a) / p := (Nat.le_div_iff_mul_le p0).2 (by omega)
  have cI : (I₀ : ZMod p) = a := by rw [← eI, cast_leg]
  set c : ZMod p := ((n + v : ℕ) : ZMod p) - a with hc
  have off : ∀ x, x ≠ 0 → x ≠ c → cycleCharge (postCoeff X R p) f γ v I₀ x = 0 := by
    intro x x0 xc
    set b := x.val with hb
    set d := (c - x).val with hd
    have cb : (b : ZMod p) = x := ZMod.natCast_zmod_val _
    have cd : (d : ZMod p) = c - x := ZMod.natCast_zmod_val _
    have b0 : 0 < b := Nat.pos_of_ne_zero fun z => x0 ((ZMod.val_eq_zero x).1 z)
    have d0 : 0 < d := Nat.pos_of_ne_zero fun z =>
      xc (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 z)).symm
    have := three a b d a0 ap b0 (ZMod.val_lt _) d0 (ZMod.val_lt _)
      (by rw [cb, cd, hc]; ring) k kX
    simpa only [hF, eI, cb] using this
  -- reflection and zero mean restore the two omitted phases
  have reflect : ∀ j < v, ∀ x : ZMod p, f j (((n + j : ℕ) : ZMod p) - x) = -f j x := by
    intro j jv x
    set x₀ := j + (x - (j : ZMod p)).val with hx
    have lt : (x - (j : ZMod p)).val < p := ZMod.val_lt _
    have cx : (x₀ : ZMod p) = x := by
      rw [hx, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have A := cycle j jv (x₀ : ℤ) (by omega) (by omega)
    have B := cycle j jv ((n : ℤ) + j - x₀) (by omega) (by omega)
    rw [cycleY_skew H, A] at B
    push_cast [cx] at B ⊢
    exact B.symm
  have mean : ∑ x, cycleCharge (postCoeff X R p) f γ v I₀ x = 0 := by
    unfold cycleCharge
    rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    have shift : ∑ x : ZMod p, f (v - u) (x + I₀ - u) = ∑ x, f (v - u) x :=
      Fintype.sum_equiv (Equiv.addRight ((I₀ : ZMod p) - u)) _ (f (v - u))
        (fun x => by simp [add_sub_assoc])
    rw [shift, sub_self, mul_zero]
  have refl : ∀ x, cycleCharge (postCoeff X R p) f γ v I₀ (c - x)
      = cycleCharge (postCoeff X R p) f γ v I₀ x := by
    intro x
    refine sum_congr rfl fun u hu => ?_
    have um := mem_Ioc.1 hu
    congr 1
    have cu : ((v - u : ℕ) : ZMod p) = v - u := Nat.cast_sub um.2
    have e₁ : c - x = ((n + (v - u) : ℕ) : ZMod p) - (x + I₀ - u) := by
      rw [hc, cI]
      push_cast [cu]
      ring
    have e₂ : c - x + I₀ - u = ((n + (v - u) : ℕ) : ZMod p) - x := by
      rw [hc, cI]
      push_cast [cu]
      ring
    rw [e₂, e₁, reflect _ (show v - u < v by omega), reflect _ (show v - u < v by omega)]
    ring
  exact congrFun (charge_eq_zero _ c refl mean off)

/-- **All charges vanish at `D ≥ 2 p`**, at every grade whose earlier cycles are measured. -/
theorem single_layer_high (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ v : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ v) (pD : 2 * p ≤ D) (large : 5 ≤ R)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0) :
    PrivateVanish X Y N n R p γ v ∧ ChargesVanish X f N R γ v := by
  have priv := private_charges_vanish_high data pre dat pD large cycle
  have hpriv : PrivateVanish X Y N n R p γ v := fun I x pI IN xN third total => by
    rw [private_read dat.NR cycle IN xN third total]
    exact priv I pI IN _
  exact ⟨hpriv, priv, fun y y2 yR => charges_vanish data LD pQ low pre dat hpriv cycle interior
    y2 yR⟩

/-- **The mixed lists at `D ≥ 2 p`**: at `p ∤ n + v` the list `U_j` is constant on `[1, R]`. -/
theorem single_layer_high_mixed (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ v : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ v) (pk : ¬p ∣ n + v) (pD : 2 * p ≤ D) (large : 5 ≤ R)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0) :
    ∀ j : ℕ, 1 ≤ j → j ≤ R → table Y n v p 0 0 j = table Y n v p 0 0 R := by
  have H := arrayFacts data pre
  have mR := dat.mR
  have NR := dat.NR
  have vp := dat.v_lt
  have mN : m ≤ N := by omega
  have pR : p ≤ R * p := Nat.le_mul_of_pos_left _ (by omega)
  refine single_layer_mixed_arrays data LD pQ low pre dat pk
    (single_layer_high data LD pQ low pre dat pD large cycle interior).1 cycle interior
    fun u γu uv => ⟨?_, fun _ => ?_⟩
  · rw [H.X_skew, lag_rows data pre mN (show u < D by omega), neg_zero]
  · exact lag_rows data pre mN (show p < D by omega) _

/-- **The stop `b` and the cap at `1` at `D ≥ 2 p`**, with a counted post.  No row beyond the lag
is needed. -/
theorem single_layer_stop_high (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ κ d : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ 0)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0)
    (pD : 2 * p ≤ D) (large : 5 ≤ R) (γκ : γ < κ) (κp : κ < p)
    (counted : ∃ I, Counted X R p κ I)
    (first : ∀ u, γ < u → u < κ → ∀ I, ¬Counted X R p u I)
    (cycle : ∀ j < κ + window X R p κ - 1, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
      x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0)
    (least : ∀ u : ℕ, Function.Periodic (f 0) (u : ZMod p) → d ∣ u) :
    ∃ b, d ∣ b ∧ b ∣ window X R p κ ∧ b ≤ κ ∧
      (∀ j < b, Function.Periodic (f j) (b : ZMod p)) ∧
      (∀ c, d ∣ c → c ∣ b → c < b → ∃ j < c, ¬Function.Periodic (f j) (c : ZMod p)) ∧
      ∀ u, γ < u → u < b → X p (R * p + u - p) = 0 := by
  have H := arrayFacts data pre
  have mR := dat.mR
  have NR := dat.NR
  have mN : m ≤ N := by omega
  have below : ∀ I J, I < p → X I J = 0 := fun I J Ip =>
    lag_rows data pre mN (show I < D by omega) J
  obtain ⟨gκ, sum_le⟩ := window_divides H κp counted
  have charges : ∀ v < κ + window X R p κ, ChargesVanish X f N R γ v := fun v vlt =>
    (single_layer_high data LD pQ low pre (data_at (v := v) dat (by omega) norm) pD large
      (fun j jv => cycle j (by omega)) interior).2
  have keep : ∀ j < window X R p κ, Function.Periodic (f j) (window X R p κ : ZMod p) :=
    fun j jg => counted_preserve H NR γκ κp below (V := κ + window X R p κ - 1)
      (fun v vle => charges v (by omega)) (by omega)
  exact stop_of_window data LD pQ low pre dat norm κp (by omega) first (window_dvd R p κ) gκ keep
    cycle interior least

/-- **The stop `b` and the cap at `1`, without a counted post.**  Here `b` divides `p`, and at
`b = p` only the cap can remain. -/
theorem single_layer_stop_free (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ d : ℕ} {f : ℕ → ZMod p → HField}
    (dat : SingleData X N m n Q p R γ 0)
    (norm : ∀ u, γ < u → u < p → X (m - Q) (Q + u) = 0)
    (first : ∀ u, γ < u → u < p → ∀ I, ¬Counted X R p u I)
    (cycle : ∀ j < p, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
      x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0)
    (least : ∀ u : ℕ, Function.Periodic (f 0) (u : ZMod p) → d ∣ u) :
    ∃ b, d ∣ b ∧ b ∣ p ∧ (∀ j < b, Function.Periodic (f j) (b : ZMod p)) ∧
      (∀ c, d ∣ c → c ∣ b → c < b → ∃ j < c, ¬Function.Periodic (f j) (c : ZMod p)) ∧
      (b < p → ∀ u, γ < u → u < b → X p (R * p + u - p) = 0) := by
  have p0 := LD.p_pos
  have keep : ∀ j < p, Function.Periodic (f j) (p : ZMod p) := fun j _ x => by
    rw [ZMod.natCast_self, add_zero]
  obtain ⟨b, db, bp, stop, grow⟩ := exists_stop f (least p (keep 0 p0)) keep
  refine ⟨b, db, bp, stop, grow, fun blt => ?_⟩
  have cyc : ∀ j < b, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
      x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x :=
    fun j jb => cycle j (by omega)
  exact single_layer_cap data LD pQ low pre (b := b) (d := d)
    (fun v vb => data_at dat (by omega) norm) bp blt
    (fun v vb => privateVanish_below dat.NR (fun j jv => cyc j (by omega))
      (show v < p by omega) first)
    cyc interior db stop least grow

end SkewExistenceAyb.Wrapped
