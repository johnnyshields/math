/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Charges
import SkewExistenceAyb.History.Ends
import SkewExistenceAyb.History.Growth
import SkewExistenceAyb.History.Range
import SkewExistenceAyb.History.UpperData
import SkewExistenceAyb.History.Window

/-!
# `prop:short-history`

The proposition on the normalized arrays at `eq:short-history`: a proper original chart, or a step
`d ∣ b ∣ p`, `b ∣ D`, obtained by restricted growth, with physical periods at the grades below `b`,
and one of the three end objects.  It is derived here from two named inputs, neither proved:

* `FittedCyclesStatement` (`subsec:cutoff-selection`, `subsec:lag-row`, the genuine simultaneous
  list and the last earlier incidences): a completed table on a step `g`;
* `EndCalibrationStatement` (`subsec:cutoff-geometry`): the end objects at the stopped step.

The comparisons for the upper tests are `UpperComparison`, at positive width.  The first input
follows in turn from `ChargedWindowStatement`, by the period through the charged window.
-/

namespace SkewExistenceAyb.History

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- **The hypotheses of `prop:short-history`** on the normalized arrays, at the parameters
`eq:short-history`. -/
structure Setting {F B : Diagram} {N : ℕ} (h : Coequal F B N) (m n Q t D q₀ : ℕ)
    (P : Parameters) (X Y : ℕ → ℕ → HField) : Prop where
  marks : FirstMarkBelow N
  oriented : OrientedBelow N
  pair : IsNonrotationPair F B
  n_lt : n < N
  m_lt : m < n
  lag_ge : q₀ ≤ D
  lose : TwoReadingsLose F B
  entry : Entry h m n Q t D q₀
  leading : ∃ W, LeadingData h m n P.p P.d W
  m_eq : P.m = m
  n_eq : P.n = n
  N_eq : P.N = N
  D_eq : P.D = D
  gridded : ∃ φ, Gridded h m n P.d D q₀ P.d φ
  prepared : Prepared h m Q P.p X Y
  grid : Grid N P.d (N + 1) X

/-- A completed table agrees with the entries of `[Y]` at the grades below `g`, on the admitted
classes of step `g`, at the true positions `v - e ≤ x ≤ N`. -/
def Physical (N n e g : ℕ) (Y : ℕ → ℕ → HField) (Yc : ℕ → ℤ → HField) : Prop :=
  ∀ v < g, ∀ x : ℤ, (v : ℤ) - e ≤ x → x ≤ N → Admitted (n : ℤ) g v x → Yc v x = cycleY Y n v x

/-- **A fitted table** on the step `g`: `d ∣ g ∣ p`, `g ∣ D`, period `g`, physical below `g`,
leading cycle of least period `d`, and no positive direct cost below `g` except in the cap case
`D = g = p > C`. -/
structure Fitted {F B : Diagram} {N : ℕ} (h : Coequal F B N) (m n D : ℕ) (P : Parameters)
    (X Y : ℕ → ℕ → HField) (g : ℕ) (Yc : ℕ → ℤ → HField) : Prop where
  pos : 0 < g
  d_dvd : P.d ∣ g
  dvd_p : g ∣ P.p
  dvd_D : g ∣ D
  periodic : ∀ v x, Yc v (x + g) = Yc v x
  physical : Physical N n P.e g Y Yc
  least : ∀ u : ℕ, (∀ x, Yc 0 (x + u) = Yc 0 x) → P.d ∣ u
  costs : (∀ u ≤ N, ∀ u' ≤ N, m < u + u' → u + u' < m + g → X u u' = 0) ∨
    (g = P.p ∧ D = P.p ∧ P.C < P.p)

/-- **The fitted cycles.**  A proper chart, or a fitted table.  Not proved here. -/
def FittedCyclesStatement : Prop :=
  ∀ (N : ℕ) (F B : Diagram) (h : Coequal F B N) (m n Q t D q₀ : ℕ) (P : Parameters)
    (X Y : ℕ → ℕ → HField), Setting h m n Q t D q₀ P X Y →
    (∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)) ∨
      ∃ (g : ℕ) (Yc : ℕ → ℤ → HField), Fitted h m n D P X Y g Yc

/-- **The ends**: on one of the two words, one of the three end objects at the origins `Q` and
`m - Q - K` of a holder; at positive width, the comparisons for the upper tests; and at width at
least `d`, the cuts before `b` and after `c` in the initial strip and in its turn. -/
def Ends (F B : Diagram) (N b c Q m p d : ℕ) : Prop :=
  ∃ (A : Diagram) (hA : IsConnectedSkew A) (K : ℕ), (A = F ∨ A = B) ∧ p ∣ K ∧ K ≤ Q ∧
    EndAlternative A hA b c Q (m - Q - K) ∧ (0 < c → UpperComparison A hA N b c) ∧
    (d ≤ c → IsCut A (b - 1) ∧ IsCut A c ∧ IsCut (rotate A) (b - 1) ∧ IsCut (rotate A) c)

/-- **The two actual ends.**  At the stopped step `b` of a fitted table: a proper chart, or one
of the three end objects at the physical width `c = C mod b`, at the origins `Q` and `m - Q - K`
of a holder of width `C + K`.  Not proved here. -/
def EndCalibrationStatement : Prop :=
  ∀ (N : ℕ) (F B : Diagram) (h : Coequal F B N) (m n Q t D q₀ : ℕ) (P : Parameters)
    (X Y : ℕ → ℕ → HField), Setting h m n Q t D q₀ P X Y →
    ∀ (g : ℕ) (Yc : ℕ → ℤ → HField), Fitted h m n D P X Y g Yc →
    ∀ b : ℕ, 0 < b → P.d ∣ b → b ∣ g → Stable Yc (n : ℤ) b →
      (∀ q, 0 < q → P.d ∣ q → Closed Yc (n : ℤ) q → b ∣ q) →
      (∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)) ∨
        Ends F B N b (P.C % b) Q m P.p P.d

/-- **`prop:short-history`.** -/
def ShortHistoryProposition : Prop :=
  ∀ (N : ℕ) (F B : Diagram) (h : Coequal F B N) (m n Q t D q₀ : ℕ) (P : Parameters)
    (X Y : ℕ → ℕ → HField), Setting h m n Q t D q₀ P X Y →
    (∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)) ∨
      ∃ (b : ℕ) (Yc : ℕ → ℤ → HField), 0 < b ∧ P.d ∣ b ∧ b ∣ P.p ∧ b ∣ D ∧
        -- restricted growth: a stable step dividing every closed multiple of `d`
        Stable Yc (n : ℤ) b ∧ (∀ q, 0 < q → P.d ∣ q → Closed Yc (n : ℤ) q → b ∣ q) ∧
        Physical N n P.e b Y Yc ∧
        Ends F B N b (P.C % b) Q m P.p P.d

/-- **`prop:short-history` from the two inputs**, by the restricted growth. -/
theorem shortHistory_of (cycles : FittedCyclesStatement) (ends : EndCalibrationStatement) :
    ShortHistoryProposition := by
  intro N F B h m n Q t D q₀ P X Y S
  rcases cycles N F B h m n Q t D q₀ P X Y S with chart | ⟨g, Yc, T⟩
  · exact Or.inl chart
  have d0 : 0 < P.d := Nat.lt_of_le_of_lt (Nat.zero_le _) P.e_lt
  obtain ⟨b, b0, db, stable, least⟩ :=
    exists_stopped_step (Y := Yc) (n := (n : ℤ)) d0 T.pos T.d_dvd T.periodic
  have bg : b ∣ g := least g T.pos T.d_dvd (closed_of_period T.periodic)
  have physical : Physical N n P.e b Y Yc := fun v vb x lo hi adm =>
    T.physical v (lt_of_lt_of_le vb (Nat.le_of_dvd T.pos bg)) x lo hi (adm.mono bg)
  rcases ends N F B h m n Q t D q₀ P X Y S g Yc T b b0 db bg stable least with chart | alt
  · exact Or.inl chart
  exact Or.inr ⟨b, Yc, b0, db, bg.trans T.dvd_p, bg.trans T.dvd_D, stable, least, physical, alt⟩

/-- **The charged window** on the normalized arrays: a unit `s`, `s ∣ p`, `s ∣ D`, `s ≤ C`, the
counted endpoints `S` at the first counted cost `κ` with their mates, and the completed
`s`-cycles `f`, physical below `g = gcd (s, S)`, with leading cycle of least period `d`, whose
charges vanish through the grades below `κ + g`. -/
structure ChargedWindow {F B : Diagram} {N : ℕ} (h : Coequal F B N) (m n D : ℕ) (P : Parameters)
    (X Y : ℕ → ℕ → HField) (s R γ κ g : ℕ) (S : Finset ℕ) (C : ℕ → ℕ → HField)
    (f : ℕ → ZMod s → HField) : Prop where
  s_pos : 0 < s
  s_dvd_p : s ∣ P.p
  s_dvd_D : s ∣ D
  g_eq : g = (S.gcd id).gcd s
  low : ∀ u ≤ γ, ∀ I, C u I = 0
  counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ C κ I ≠ 0 ∧ C κ J ≠ 0
  zero : ∀ I ∈ S, ∀ v < κ + g, ∀ x,
    ∑ u ∈ Finset.Ioc γ v, C u I * (f (v - u) x - f (v - u) (x + I - u)) = 0
  physical : ∀ v < g, ∀ x : ℤ, (v : ℤ) - P.e ≤ x → x ≤ N → Admitted (n : ℤ) g v x →
    f v (x : ZMod s) = cycleY Y n v x
  least : ∀ u : ℕ, (∀ x : ℤ, f 0 ((x + u : ℤ) : ZMod s) = f 0 (x : ZMod s)) → P.d ∣ u
  costs : (∀ u ≤ N, ∀ u' ≤ N, m < u + u' → u + u' < m + g → X u u' = 0) ∨
    (g = P.p ∧ D = P.p ∧ P.C < P.p)

/-- **The charged window exists**, or a proper chart.  Not proved here. -/
def ChargedWindowStatement : Prop :=
  ∀ (N : ℕ) (F B : Diagram) (h : Coequal F B N) (m n Q t D q₀ : ℕ) (P : Parameters)
    (X Y : ℕ → ℕ → HField), Setting h m n Q t D q₀ P X Y →
    (∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)) ∨
      ∃ (s R γ κ g : ℕ) (S : Finset ℕ) (C : ℕ → ℕ → HField) (f : ℕ → ZMod s → HField),
        ChargedWindow h m n D P X Y s R γ κ g S C f

/-- **The fitted table from the window**: the profiles below `g` have period `g`. -/
theorem fitted_of_window {F B : Diagram} {N m n D s R γ κ g : ℕ} {h : Coequal F B N}
    {P : Parameters} {X Y : ℕ → ℕ → HField} {S : Finset ℕ} {C : ℕ → ℕ → HField}
    {f : ℕ → ZMod s → HField} (W : ChargedWindow h m n D P X Y s R γ κ g S C f) :
    ∃ Yc, Fitted h m n D P X Y g Yc := by
  have : NeZero s := ⟨W.s_pos.ne'⟩
  have gs : g ∣ s := W.g_eq ▸ Nat.gcd_dvd_right _ _
  have g0 : 0 < g := Nat.pos_of_dvd_of_pos gs W.s_pos
  have period := window_period C f S W.g_eq W.low W.counted W.zero
  set Yc : ℕ → ℤ → HField := fun v x => if v < g then f v (x : ZMod s) else 0 with hY
  have periodic : ∀ v x, Yc v (x + g) = Yc v x := fun v x => by
    simp only [hY]
    split_ifs with c
    · rw [Int.cast_add, Int.cast_natCast]
      exact period v c _
    · rfl
  have zero : ∀ x, Yc 0 x = f 0 (x : ZMod s) := fun x => by
    simp only [hY, ite_eq_left g0]
  have least : ∀ u : ℕ, (∀ x, Yc 0 (x + u) = Yc 0 x) → P.d ∣ u := fun u hu =>
    W.least u fun x => by
      rw [← zero, ← zero]
      exact hu x
  refine ⟨Yc, g0, least g (periodic 0), gs.trans W.s_dvd_p, gs.trans W.s_dvd_D, periodic,
    fun v vg x lo hi adm => ?_, least, W.costs⟩
  simp only [hY, ite_eq_left vg]
  exact W.physical v vg x lo hi adm

/-- The fitted cycles from the charged window. -/
theorem fittedCycles_of_window (H : ChargedWindowStatement) : FittedCyclesStatement := by
  intro N F B h m n Q t D q₀ P X Y S
  rcases H N F B h m n Q t D q₀ P X Y S with chart | ⟨s, R, γ, κ, g, T, C, f, W⟩
  · exact Or.inl chart
  obtain ⟨Yc, fit⟩ := fitted_of_window W
  exact Or.inr ⟨g, Yc, fit⟩

end SkewExistenceAyb.History
