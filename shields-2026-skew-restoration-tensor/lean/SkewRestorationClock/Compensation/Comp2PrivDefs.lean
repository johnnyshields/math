/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PrivDefs.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.PeriodMotion
import SkewRestorationClock.Operators.Diagram

/-!
# One-sided periods of a neutral strip: the objects

Formalizes `shields-2026-skew-restoration-clock.tex`, «One-sided periods of a neutral strip»
(`sec:private-period`, `prop:private-period`): "Consider just one neutral reading ... For the
one-sided projection `P` put `p_t(i) = P(i, i + t)`.  Use integer indices by simultaneously translating
row and column by `p`, retaining the zeros across cuts.  In particular a negative row against a
nonnegative column gives zero.  ... call a row private if `g ∤ i`."

**Readings fixed by this formalization.**

* `IntExt p P₀ i j`: the integer extension of the one-sided projection `P₀ : ℕ → ℕ → K`.  If the row is
  negative and the column nonnegative the entry is zero (the cut before `0`); otherwise both indices
  are translated by the least number `shiftCount p i j` of multiples of `p` that makes them
  nonnegative, and `P₀` is read there.  `plist p P₀ t i = IntExt p P₀ i (i + t)` is the list `p_t`.
* A *neutral reading* (`NeutralReading`) is a period `p`, allowed input phases `C ⊆ [0, p)` and prohibited
  output phases `I ⊆ [0, p)`, and a one-sided projection `P₀` that on every prefix `[0, m]` is
  `P = M_{1/u} L M_{𝓗 u}` (for every balanced prefix, i.e. with as many selected rows as columns) for the padded inverse `L` of `M_𝓗` on the periodic selections (columns
  `{k ≠ 0 : k mod p ∈ C}`, rows `{k ≠ 0 : k mod p ∈ I}`: the phase zero is deselected in both lists at the
  origin) and a strip signal pair `u`, `v = 𝓗 u`
  (`Domino.IsStripSignal`: `u` supported on the selected columns and `0`, `u(0) ≠ 0` the restored seat at
  the origin, `v` vanishing on the prohibited outputs).  This is the reading of `Domino/PeriodMotion`
  with the seat at position zero.  It reproduces the paper's pitch-eighteen computation (`u_1 = -h_1`,
  `v_1 = 0`, `P(i, i - 1) = h_1 (1 - c_i) c_{i-1}`; exact census in `scratchpad/comp2/example18b.py`).
* `PrivPeriodic g c F`: `F(i + c) = F(i)` on private rows; `Cond1`, `Cond2` are items (1), (2) of the
  proposition; `JointPeriods`, `eFun` the least joint period `e(v)` of the lists at `t ≥ -v` among
  multiples of `g`.
* `Template D d`: the union modulo `d` of the two labeled support masks (the input label: the selected
  phases `C` and the restored seat `0`; the output label: the allowed output phases, the complement of the
  prohibited set `I` in `[0, p)`, and the restored seat `0`) has `d + 1` occupied bits.  At `d = p` this is
  exactly the cut before `p` (`0 ∈ C ↔ 0 ∈ I`) for readings with `|C| = |I|`.

`PrivatePeriodCriterion D` is the proposition as printed for one reading and all `2 ≤ g ∣ d_* ∣ p`.
No legality hypothesis is added: an exact census (`p ≤ 8`, every nonsingular reading) verifies it, and
the pitch-eighteen example has a template at `d = 18` only.  The implication (3) ⇒ (2) is proved for
`d ∣ d_*` for balanced readings in `Comp2PrivFold` (`criterion_of_template_clauses`: the implication
(3) ⇒ (2) and the last clause); (1) ⇒ (3) and the least-period clause are not.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Domino

section IntegerIndices

variable {K : Type*} [Zero K]

/-- The least number of translations by `p` making both indices nonnegative. -/
def shiftCount (p : ℕ) (i j : ℤ) : ℕ := ((max (-i) (-j) + ((p : ℤ) - 1)) / p).toNat

/-- The integer extension of a one-sided projection: zero across the cut before `0`, otherwise read
after the least simultaneous translation by multiples of `p`. -/
def IntExt (p : ℕ) (P₀ : ℕ → ℕ → K) (i j : ℤ) : K :=
  if i < 0 ∧ 0 ≤ j then 0
  else P₀ (i + shiftCount p i j * p).toNat (j + shiftCount p i j * p).toNat

/-- The list `p_t(i) = P(i, i + t)`. -/
def plist (p : ℕ) (P₀ : ℕ → ℕ → K) (t i : ℤ) : K := IntExt p P₀ i (i + t)

theorem IntExt_cut {p : ℕ} {P₀ : ℕ → ℕ → K} {i j : ℤ} (hi : i < 0) (hj : 0 ≤ j) :
    IntExt p P₀ i j = 0 := by
  simp [IntExt, hi, hj]

theorem shiftCount_zero {p : ℕ} (hp : 0 < p) {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    shiftCount p i j = 0 := by
  unfold shiftCount
  have h1 : max (-i) (-j) ≤ 0 := max_le (by omega) (by omega)
  have h2 : max (-i) (-j) + ((p : ℤ) - 1) < p := by omega
  have h3 : (max (-i) (-j) + ((p : ℤ) - 1)) / p ≤ 0 := by
    have : (max (-i) (-j) + ((p : ℤ) - 1)) / p < 1 :=
      (Int.ediv_lt_iff_lt_mul (by exact_mod_cast hp)).mpr (by omega)
    omega
  omega

theorem IntExt_nonneg {p : ℕ} (hp : 0 < p) (P₀ : ℕ → ℕ → K) {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    IntExt p P₀ i j = P₀ i.toNat j.toNat := by
  unfold IntExt
  rw [if_neg (by omega), shiftCount_zero hp hi hj]
  simp

end IntegerIndices

section Periods

variable {K : Type*} [Zero K]

/-- `F` has period `c` on the private rows (`g ∤ i`). -/
def PrivPeriodic (g c : ℕ) (F : ℤ → K) : Prop :=
  ∀ i : ℤ, ¬ (g : ℤ) ∣ i → F (i + c) = F i

/-- The lists `p_t`, `t` in a set `R` of reaches, have period `c` on private rows. -/
def ListsPeriodic (p g c : ℕ) (P₀ : ℕ → ℕ → K) (R : ℤ → Prop) : Prop :=
  ∀ t, R t → PrivPeriodic g c (plist p P₀ t)

/-- Item (1): period `d_*` at the reaches `t ≥ 2 - d_*`. -/
def Cond1 (p g dstar : ℕ) (P₀ : ℕ → ℕ → K) : Prop :=
  ListsPeriodic p g dstar P₀ fun t => 2 - (dstar : ℤ) ≤ t

/-- Item (2): period `d_*` at every signed reach. -/
def Cond2 (p g dstar : ℕ) (P₀ : ℕ → ℕ → K) : Prop :=
  ListsPeriodic p g dstar P₀ fun _ => True

theorem cond2_imp_cond1 {p g dstar : ℕ} {P₀ : ℕ → ℕ → K} (h : Cond2 p g dstar P₀) :
    Cond1 p g dstar P₀ := fun t _ => h t trivial

/-- The joint periods among multiples of `g` of the lists at the reaches `t ≥ -v`. -/
def JointPeriods (p g : ℕ) (P₀ : ℕ → ℕ → K) (v : ℕ) : Set ℕ :=
  {c | 0 < c ∧ g ∣ c ∧ ListsPeriodic p g c P₀ fun t => -(v : ℤ) ≤ t}

/-- `e(v)`: the least joint period among multiples of `g` at the reaches `t ≥ -v`. -/
noncomputable def eFun (p g : ℕ) (P₀ : ℕ → ℕ → K) (v : ℕ) : ℕ := sInf (JointPeriods p g P₀ v)

end Periods

section Masks

/-- The periodic data of a neutral reading. -/
structure NeutralReading where
  p : ℕ
  hp : 0 < p
  C : Finset ℕ
  I : Finset ℕ
  hC : ∀ r ∈ C, r < p
  hI : ∀ r ∈ I, r < p
  P : ℕ → ℕ → LambdaField
  spec : ∀ m : ℕ,
    (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ C).card =
      (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ I).card →
    ∃ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (u : LambdaField⟦X⟧),
    IsPaddedInverse (mulMat m jtSeries) L
      (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ C)
      (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ I) ∧
    IsStripSignal m (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ C)
      (Finset.univ.filter fun k : Fin (m + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ I) jtSeries u ∧
    ∀ i j : Fin (m + 1), P i j = projOpOf L jtSeries u i j

/-- The union modulo `d` of the input masks: the selected phases and the restored seat at `0`. -/
def maskIn (D : NeutralReading) (d : ℕ) : Finset ℕ := insert 0 (D.C.image fun r => r % d)

/-- The union modulo `d` of the output masks: the allowed output phases (the complement of the
prohibited set `I` in `[0, p)`) and the restored seat at `0`. -/
def maskOut (D : NeutralReading) (d : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range D.p \ D.I).image fun r => r % d)

/-- **A template at `d`**: the union has `d + 1` occupied bits. -/
def Template (D : NeutralReading) (d : ℕ) : Prop :=
  (maskIn D d).card + (maskOut D d).card = d + 1

end Masks

/-- **`prop:private-period`, for one reading.**  For every `2 ≤ g ∣ d_* ∣ p`: (1) ⇔ (2) ⇔ (3) with the
template of the paragraph before the proposition; when they hold the least template divisor `d` of `d_*`
(with `g ∣ d`) is the least joint period among multiples of `g` (`eFun` at `d_* - 2`, and the least period
of all lists); and a template at `d` with `g ∣ d ∣ d_*` gives period `d` at every signed reach on the rows
off the `d`-grid.  Census (exact arithmetic, every nonsingular reading, `p ≤ 8`):
no failure of any clause. -/
def PrivatePeriodCriterion (D : NeutralReading) : Prop :=
  ∀ g dstar : ℕ, 2 ≤ g → g ∣ dstar → dstar ∣ D.p →
    (Cond1 D.p g dstar D.P ↔ Cond2 D.p g dstar D.P) ∧
    (Cond2 D.p g dstar D.P ↔ ∃ d, g ∣ d ∧ d ∣ dstar ∧ Template D d) ∧
    ((∃ d, g ∣ d ∧ d ∣ dstar ∧ Template D d) →
      ∃ d, IsLeast {d | g ∣ d ∧ d ∣ dstar ∧ Template D d} d ∧
        d = eFun D.p g D.P (dstar - 2) ∧
        (∀ c, 0 < c → g ∣ c → ListsPeriodic D.p g c D.P (fun _ => True) → d ≤ c)) ∧
    (∀ d, g ∣ d → d ∣ dstar → Template D d →
      ∀ t i : ℤ, ¬ (d : ℤ) ∣ i → plist D.p D.P t (i + d) = plist D.p D.P t i)

end SkewRestorationClock.Compensation
