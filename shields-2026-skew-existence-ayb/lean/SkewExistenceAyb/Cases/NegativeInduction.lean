/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativePeriods
import SkewExistenceAyb.Algebra.SkewSums

/-!
# The induction on the grade on the gridded positions (`subsec:negative-ages`)

With `T^w(y) = X_{n-y,m-n+r+w+y}` and `C^s_x = Y_{n-x,x+s}`, at the grades `w < q` with `l` not
dividing `r + w`: the gridded list `T^w` has period `q`, and both indices of every pair of `Y` of
positive cost `s` are periods of the lists `T^{w-s}` (`Data.good`).

Here: the data, the square read on the cycle, the projection, and the rows without leading
coefficient.  `NegativeSteps.lean` has the steps off `q ℤ`, the leading rows, the list on `q ℤ`
and the induction `Data.good`.
-/

namespace SkewExistenceAyb.Induction

open Finset Function

/-- The data of the induction: `Negative` together with `η = M - m - r < l`, the bound
`m - n + 2t + q ≤ p` of `eq:higher-data`, and the leading diagonal of `Y`, supported on `q ℤ` and
generating it. -/
structure Data (X Y : ℕ → ℕ → HField) (m n p q l r t M : ℕ) : Prop
    extends Negative X Y m n p q l r t M where
  eta : M < m + r + l
  bound : m - n + 2 * t + q ≤ p
  leadq : ∀ d, Y d (n - d) ≠ 0 → q ∣ d
  base : (q : ℤ) ∈ AddSubgroup.closure
    {x : ℤ | ∃ j : ℕ, j ≤ n ∧ Y j (n - j) ≠ 0 ∧ (j : ℤ) = x}

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M : ℕ}

/-- `T^u(y) = X_{n-y,m-n+r+u+y}`. -/
def T (X : ℕ → ℕ → HField) (m n r u : ℕ) (y : ℤ) : HField :=
  X ((n : ℤ) - y).toNat (((m - n : ℕ) : ℤ) + r + u + y).toNat

/-- The cyclic list of `T^u` on the multiples of `l` modulo `q`. -/
def F (X : ℕ → ℕ → HField) (m n q l r u : ℕ) (g : ZMod (q / l)) : HField :=
  T X m n r u ((l * g.val : ℕ) : ℤ)

/-- The layer of `Y` of cost `s` at the first index `b`. -/
noncomputable abbrev V (Y : ℕ → ℕ → HField) (n s b : ℕ) : HField := Guard.layer Y n s b

/-- The shift class of the site `b` at the cost `s`. -/
def sig (n q l s b : ℕ) : ZMod (q / l) := ((((n + s : ℕ) : ℤ) - b) / l : ℤ)

/-- `z` is a period of `F^u`. -/
def Inv (X : ℕ → ℕ → HField) (m n q l r u : ℕ) (z : ZMod (q / l)) : Prop :=
  ∀ g, F X m n q l r u (g + z) = F X m n q l r u g

/-- The list `T^w` is read on the cycle. -/
def Per (X : ℕ → ℕ → HField) (m n q l r M w : ℕ) : Prop :=
  ∀ y : ℤ, (l : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ y → y ≤ (n : ℤ) - l →
    y ≤ (n : ℤ) + (M - m - r : ℕ) - w → T X m n r w y = F X m n q l r w ((y / l : ℤ) : ZMod (q / l))

/-- The individual zeros of the row `b` at the grade `w`. -/
def RowZero (X Y : ℕ → ℕ → HField) (m n q l r w b : ℕ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ w → V Y n s b ≠ 0 → Inv X m n q l r (w - s) (sig n q l s b)

/-- The assertions at the grade `w`. -/
def Good (X Y : ℕ → ℕ → HField) (m n q l r M w : ℕ) : Prop :=
  Per X m n q l r M w ∧ ∀ b ≤ m, l ∣ b → RowZero X Y m n q l r w b

/-- The grades below `w` in the class of `w`. -/
def Below (X Y : ℕ → ℕ → HField) (m n q l r M w : ℕ) : Prop :=
  ∀ w' < w, ¬l ∣ r + w' → Good X Y m n q l r M w'

theorem facts (D : Data X Y m n p q l r t M) :
    0 < l ∧ 0 < q ∧ 0 < p ∧ l ∣ n ∧ l ∣ m ∧ l ∣ p ∧ l ∣ q ∧ l ∣ t ∧ NeZero (q / l) ∧
      q ≤ m - n ∧ 3 * q ≤ p ∧ 3 * p ≤ m ∧ m - n + t < p := by
  obtain ⟨l0, q0, p0, lt, ln⟩ := D.toNegative.pos
  have qt := D.qt
  have bound := D.bound
  have qH := D.qH
  refine ⟨l0, q0, p0, ln, D.gcd.dvd_p.trans D.guard.p_dvd, D.gcd.dvd_p, D.gcd.dvd_q, lt,
    ⟨(Nat.div_pos (Nat.le_of_dvd q0 D.gcd.dvd_q) l0).ne'⟩, qH, by omega,
    by have := D.guard.three; omega, by omega⟩

/-- The layer is skew: `V_s(b) = -V_s(n + s - b)`. -/
theorem V_skew (D : Data X Y m n p q l r t M) {s b : ℕ} (h : b ≤ n + s) :
    V Y n s b = -V Y n s (n + s - b) :=
  D.guard.layer_skew h

/-- The first diagonal of `X` vanishes off `p ℤ`. -/
theorem off (D : Data X Y m n p q l r t M) {d : ℕ} (h : ¬p ∣ d) : X d (m - d) = 0 := by
  rcases le_or_gt d m with c | c
  · by_contra ne
    exact h (D.guard.supp d c ne)
  · rw [Nat.sub_eq_zero_of_le c.le, D.guard.skX, D.guard.rowX, neg_zero]

/-- A row with a layer below `q` carries no leading coefficient of `X`. -/
theorem old (D : Data X Y m n p q l r t M) {s b : ℕ} (sq : s < q) (ne : V Y n s b ≠ 0) :
    X b (m - b) = 0 := by
  obtain ⟨-, -, p0, -, -, -, -, -, -, qH, qp, three, -⟩ := D.facts
  rcases le_or_gt b m with c | c
  · by_contra h
    exact ne ((D.guard.active_guard s (by omega) b c).1 h)
  · rw [Nat.sub_eq_zero_of_le c.le, D.guard.skX, D.guard.rowX, neg_zero]

/-- A position `n - y` with `0 < m - n + y < p` is off `p ℤ`. -/
theorem off_of_range (D : Data X Y m n p q l r t M) {y : ℤ} (yn : y ≤ n)
    (h0 : 0 < ((m - n : ℕ) : ℤ) + y) (h1 : ((m - n : ℕ) : ℤ) + y < p) :
    X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0 := by
  refine D.off fun d => ?_
  have nm := D.guard.nm
  have pm : (p : ℤ) ∣ m := by exact_mod_cast D.guard.p_dvd
  have d' : (p : ℤ) ∣ (((n : ℤ) - y).toNat : ℤ) := by exact_mod_cast d
  rw [Int.toNat_of_nonneg (by omega)] at d'
  have := dvd_sub pm d'
  rw [show (m : ℤ) - ((n : ℤ) - y) = ((m - n : ℕ) : ℤ) + y by omega] at this
  have := Int.le_of_dvd h0 this
  omega

/-- The value `y = -(m - n)` sits at `m`, on the zero row. -/
theorem off_top (D : Data X Y m n p q l r t M) {y : ℤ} (yn : y ≤ n)
    (h0 : 0 ≤ ((m - n : ℕ) : ℤ) + y) (h1 : ((m - n : ℕ) : ℤ) + y < p) :
    X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0 := by
  rcases eq_or_lt_of_le h0 with c | c
  · have nm := D.guard.nm
    have : ((n : ℤ) - y).toNat = m := by omega
    rw [this, Nat.sub_self, D.guard.skX, D.guard.rowX, neg_zero]
  · exact D.off_of_range yn c h1

/-! ## The square on the cycle -/

/-- **The conversion of the layer sum of `eq:negative-square` to the cycle**: the lower costs are
replaced by their cyclic values, the landing at `n` by the cancellation of the two layers. -/
theorem csquare_eq (D : Data X Y m n p q l r t M) {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) {x y : ℤ} (lx : (l : ℤ) ∣ x) (ly : (l : ℤ) ∣ y)
    (xn : x ≤ (n : ℤ) - l) (yn : y ≤ (n : ℤ) - l) (xlo : -((m - n : ℕ) : ℤ) ≤ x)
    (ylo : -((m - n : ℕ) : ℤ) ≤ y) (sum : -((m - n : ℕ) : ℤ) ≤ x + y)
    (top : x + y + w ≤ (n : ℤ) + (M - m - r : ℕ))
    (xR : ∀ s, 1 ≤ s → s ≤ w → V Y n s ((n : ℤ) - y).toNat ≠ 0 →
      x ≤ (n : ℤ) + (M - m - r : ℕ) - (w - s : ℕ))
    (yR : ∀ s, 1 ≤ s → s ≤ w → V Y n s ((n : ℤ) - x).toNat ≠ 0 →
      y ≤ (n : ℤ) + (M - m - r : ℕ) - (w - s : ℕ))
    :
    ∑ s ∈ range (w + 1),
      (V Y n s ((n : ℤ) - x).toNat
          * (X ((n : ℤ) - y).toNat (m + r + (w - s) - ((n : ℤ) - y).toNat)
            - X (m + r + (w - s) - (((m - n : ℕ) : ℤ) + r + w + x + y).toNat)
              (((m - n : ℕ) : ℤ) + r + w + x + y).toNat)
        + V Y n s ((n : ℤ) - y).toNat
          * (X ((n : ℤ) - x).toNat (m + r + (w - s) - ((n : ℤ) - x).toNat)
            - X (m + r + (w - s) - (((m - n : ℕ) : ℤ) + r + w + x + y).toNat)
              (((m - n : ℕ) : ℤ) + r + w + x + y).toNat))
      =
    V Y n 0 ((n : ℤ) - x).toNat * (T X m n r w y - T X m n r w (x + y))
      + V Y n 0 ((n : ℤ) - y).toNat * (T X m n r w x - T X m n r w (x + y))
      + ∑ s ∈ Ico 1 (w + 1),
        (V Y n s ((n : ℤ) - x).toNat
            * (F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l))
              - F X m n q l r (w - s)
                (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l)) + ((s / l : ℕ) :
                  ZMod (q / l))))
          + V Y n s ((n : ℤ) - y).toNat
            * (F X m n q l r (w - s) ((x / l : ℤ) : ZMod (q / l))
              - F X m n q l r (w - s)
                (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l)) + ((s / l : ℕ) :
                  ZMod (q / l)))))
:= by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, _, qH, qp, three, -⟩ := D.facts
  have nm := D.guard.nm
  have mM := D.mM
  have eta := D.eta
  have lH : (l : ℤ) ∣ ((m - n : ℕ) : ℤ) := by
    exact_mod_cast Nat.dvd_sub lm ln
  set a := ((n : ℤ) - x).toNat with ha
  set b := ((n : ℤ) - y).toNat with hb
  set c := (((m - n : ℕ) : ℤ) + r + w + x + y).toNat with hc
  have az : (a : ℤ) = n - x := Int.toNat_of_nonneg (by omega)
  have bz : (b : ℤ) = n - y := Int.toNat_of_nonneg (by omega)
  have cz : (c : ℤ) = ((m - n : ℕ) : ℤ) + r + w + x + y := Int.toNat_of_nonneg (by omega)
  have lc : ¬l ∣ c := by
    intro d
    refine hw ?_
    have d' : (l : ℤ) ∣ (c : ℤ) := by exact_mod_cast d
    rw [cz] at d'
    have := dvd_sub (dvd_sub (dvd_sub d' lH) lx) ly
    rw [show ((m - n : ℕ) : ℤ) + r + w + x + y - ((m - n : ℕ) : ℤ) - x - y
      = ((r + w : ℕ) : ℤ) by push_cast; ring] at this
    exact_mod_cast this
  have eqs : ∀ s ∈ range (w + 1),
      V Y n s a * (X b (m + r + (w - s) - b) - X (m + r + (w - s) - c) c)
        + V Y n s b * (X a (m + r + (w - s) - a) - X (m + r + (w - s) - c) c)
      = V Y n s a * (T X m n r (w - s) y - T X m n r (w - s) (x + y + s))
        + V Y n s b * (T X m n r (w - s) x - T X m n r (w - s) (x + y + s)) := by
    intro s hs
    rw [mem_range] at hs
    have e1 : X b (m + r + (w - s) - b) = T X m n r (w - s) y := by
      unfold T
      rw [← hb, show (((m - n : ℕ) : ℤ) + r + (w - s : ℕ) + y).toNat = m + r + (w - s) - b by
        omega]
    have e2 : X a (m + r + (w - s) - a) = T X m n r (w - s) x := by
      unfold T
      rw [← ha, show (((m - n : ℕ) : ℤ) + r + (w - s : ℕ) + x).toNat = m + r + (w - s) - a by
        omega]
    have e3 : X (m + r + (w - s) - c) c = T X m n r (w - s) (x + y + s) := by
      unfold T
      rw [show ((n : ℤ) - (x + y + s)).toNat = m + r + (w - s) - c by omega,
        show (((m - n : ℕ) : ℤ) + r + (w - s : ℕ) + (x + y + s)).toNat = c by omega]
    rw [e1, e2, e3]
  rw [sum_congr rfl eqs, range_eq_Ico, sum_eq_sum_Ico_succ_bot (show 0 < w + 1 by omega)]
  simp only [Nat.sub_zero, Nat.cast_zero, add_zero, zero_add]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  rw [mem_Ico] at hs
  by_cases za : V Y n s a = 0 ∧ V Y n s b = 0
  · rw [za.1, za.2, zero_mul, zero_mul, zero_mul, zero_mul]
  have ls : l ∣ s := by
    rcases not_and_or.1 za with h | h
    · exact (D.toNegative.cost (by
        have : (l : ℤ) ∣ (a : ℤ) := by rw [az]; exact dvd_sub (by exact_mod_cast ln) lx
        exact_mod_cast this) (show s < q by omega) h).1
    · exact (D.toNegative.cost (by
        have : (l : ℤ) ∣ (b : ℤ) := by rw [bz]; exact dvd_sub (by exact_mod_cast ln) ly
        exact_mod_cast this) (show s < q by omega) h).1
  have ls' : (l : ℤ) ∣ s := by exact_mod_cast ls
  have hw' : ¬l ∣ r + (w - s) := fun d => hw (by
    have := Nat.dvd_add d ls
    rwa [show r + (w - s) + s = r + w by omega] at this)
  have P := (IH (w - s) (by omega) hw').1
  -- the landing is at most `n`
  have le_n : x + y + s ≤ n := by
    by_contra h
    have d : (l : ℤ) ∣ x + y + s - n := dvd_sub (dvd_add (dvd_add lx ly) ls') (by exact_mod_cast ln)
    have := Int.le_of_dvd (by omega) d
    omega
  have fy : V Y n s a ≠ 0 → T X m n r (w - s) y
      = F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l)) := fun h =>
    P y ly ylo yn (by
      have := yR s hs.1 (by omega) h
      omega)
  have fx : V Y n s b ≠ 0 → T X m n r (w - s) x
      = F X m n q l r (w - s) ((x / l : ℤ) : ZMod (q / l)) := fun h =>
    P x lx xlo xn (by
      have := xR s hs.1 (by omega) h
      omega)
  have vy : V Y n s a * T X m n r (w - s) y
      = V Y n s a * F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l)) := by
    by_cases h : V Y n s a = 0
    · rw [h, zero_mul, zero_mul]
    · rw [fy h]
  have vx : V Y n s b * T X m n r (w - s) x
      = V Y n s b * F X m n q l r (w - s) ((x / l : ℤ) : ZMod (q / l)) := by
    by_cases h : V Y n s b = 0
    · rw [h, zero_mul, zero_mul]
    · rw [fx h]
  rcases lt_or_eq_of_le le_n with lt' | eqn
  · have third : T X m n r (w - s) (x + y + s) = F X m n q l r (w - s)
        (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l))
          + ((s / l : ℕ) : ZMod (q / l))) := by
      have d : (l : ℤ) ∣ x + y + s := dvd_add (dvd_add lx ly) ls'
      have below : x + y + s ≤ (n : ℤ) - l := by
        have d' : (l : ℤ) ∣ n - (x + y + s) := dvd_sub (by exact_mod_cast ln) d
        have := Int.le_of_dvd (by omega) d'
        omega
      rw [P _ d (by omega) below (by omega)]
      congr 1
      rw [Int.add_ediv_of_dvd_right ls', Int.add_ediv_of_dvd_right ly, Int.cast_add,
        Int.cast_add, show (s : ℤ) / l = ((s / l : ℕ) : ℤ) from (Int.natCast_ediv s l).symm,
        Int.cast_natCast]
    rw [third]
    linear_combination vy + vx
  · have skew : V Y n s b = -V Y n s a := by
      have e : b = n + s - a := by omega
      rw [e, D.V_skew (show a ≤ n + s by omega), neg_neg]
    rw [skew] at vx ⊢
    linear_combination vy + vx


/-- **`eq:negative-square`, read on the cycle**: the lower costs are replaced by their cyclic
values, the landing at `n` by the cancellation of the two layers. -/
theorem csquare (D : Data X Y m n p q l r t M) {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) {x y : ℤ} (lx : (l : ℤ) ∣ x) (ly : (l : ℤ) ∣ y)
    (xn : x ≤ (n : ℤ) - l) (yn : y ≤ (n : ℤ) - l) (xlo : -((m - n : ℕ) : ℤ) ≤ x)
    (ylo : -((m - n : ℕ) : ℤ) ≤ y) (sum : -((m - n : ℕ) : ℤ) ≤ x + y)
    (top : x + y + w ≤ (n : ℤ) + (M - m - r : ℕ))
    (xR : ∀ s, 1 ≤ s → s ≤ w → V Y n s ((n : ℤ) - y).toNat ≠ 0 →
      x ≤ (n : ℤ) + (M - m - r : ℕ) - (w - s : ℕ))
    (yR : ∀ s, 1 ≤ s → s ≤ w → V Y n s ((n : ℤ) - x).toNat ≠ 0 →
      y ≤ (n : ℤ) + (M - m - r : ℕ) - (w - s : ℕ))
    (safe : (X ((n : ℤ) - x).toNat (m - ((n : ℤ) - x).toNat) = 0 ∧
        X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0) ∨ ∀ d, V Y n (r + w) d = 0) :
    V Y n 0 ((n : ℤ) - x).toNat * (T X m n r w y - T X m n r w (x + y))
      + V Y n 0 ((n : ℤ) - y).toNat * (T X m n r w x - T X m n r w (x + y))
      + ∑ s ∈ Ico 1 (w + 1),
        (V Y n s ((n : ℤ) - x).toNat
            * (F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l))
              - F X m n q l r (w - s)
                (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l)) + ((s / l : ℕ) :
                  ZMod (q / l))))
          + V Y n s ((n : ℤ) - y).toNat
            * (F X m n q l r (w - s) ((x / l : ℤ) : ZMod (q / l))
              - F X m n q l r (w - s)
                (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l)) + ((s / l : ℕ) :
                  ZMod (q / l)))))
      = 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, _, qH, qp, three, -⟩ := D.facts
  have nm := D.guard.nm
  have mM := D.mM
  have eta := D.eta
  have lH : (l : ℤ) ∣ ((m - n : ℕ) : ℤ) := by
    exact_mod_cast Nat.dvd_sub lm ln
  have lc : ¬l ∣ (((m - n : ℕ) : ℤ) + r + w + x + y).toNat := by
    intro d
    refine hw ?_
    have d' : (l : ℤ) ∣ ((((m - n : ℕ) : ℤ) + r + w + x + y).toNat : ℤ) := by exact_mod_cast d
    rw [Int.toNat_of_nonneg (by omega)] at d'
    have := dvd_sub (dvd_sub (dvd_sub d' lH) lx) ly
    rw [show ((m - n : ℕ) : ℤ) + r + w + x + y - ((m - n : ℕ) : ℤ) - x - y
      = ((r + w : ℕ) : ℤ) by push_cast; ring] at this
    exact_mod_cast this
  have key := D.guard.negative_square (w := w) (M := M) (a := ((n : ℤ) - x).toNat)
    (b := ((n : ℤ) - y).toNat) (c := (((m - n : ℕ) : ℤ) + r + w + x + y).toNat) D.gcd D.pol
    D.lower wq (by omega) (by omega) (by omega) (by omega) lc safe
  rw [← D.csquare_eq wq hw IH lx ly xn yn xlo ylo sum top xR yR]
  exact key

/-! ## The projection -/

/-- **`lem:product` on the cycle** for the row `b`: if the costs below `l i₀` are individual at
the grade `w` and the sum of the differences vanishes, every cost from `l i₀` on is individual. -/
theorem project (D : Data X Y m n p q l r t M) {w b i₀ : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (bm : b ≤ m) (lb : l ∣ b) (i1 : 1 ≤ i₀)
    (low : ∀ s, 1 ≤ s → s < l * i₀ → s ≤ w → V Y n s b ≠ 0 →
      Inv X m n q l r (w - s) (sig n q l s b))
    (eq : ∀ g, ∑ s ∈ Ico 1 (w + 1), V Y n s b
      * (F X m n q l r (w - s) (g + sig n q l s b) - F X m n q l r (w - s) g) = 0) :
    ∀ s, l * i₀ ≤ s → s ≤ w → V Y n s b ≠ 0 → Inv X m n q l r (w - s) (sig n q l s b) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, -⟩ := D.facts
  intro s s0 sw ne g
  have ls := (D.toNegative.cost lb (show s < q by omega) ne).1
  obtain ⟨i, rfl⟩ := ls
  have ii : i₀ ≤ i := Nat.le_of_mul_le_mul_left s0 l0
  set v := w % l with hv
  set W := w / l with hW
  have split : v + l * W = w := Nat.mod_add_div w l
  have iW : i ≤ W := (Nat.le_div_iff_mul_le l0).2 (by rw [mul_comm]; exact sw)
  set T0 := W - i₀ with hT0
  set coef : ℕ → HField := fun j => V Y n (l * (i₀ + j)) b with hcoef
  set G : ℕ → ZMod (q / l) → HField := fun k => F X m n q l r (v + l * k) with hG
  set sh : ℕ → ZMod (q / l) := fun j => sig n q l (l * (i₀ + j)) b with hsh
  have eqs : ∀ N' ≤ T0, ∃ β : HField, ∀ y, ∑ e ∈ antidiagonal N',
      coef e.1 * (G e.2 (y + sh e.1) - G e.2 y) = β := by
    intro N' N'T
    refine ⟨0, fun y => ?_⟩
    set w' := v + l * (i₀ + N') with hw'
    have w'w : w' ≤ w := by
      have : l * (i₀ + N') ≤ l * W := Nat.mul_le_mul_left _ (by omega)
      omega
    have cls : ¬l ∣ r + w' := fun d => hw (by
      have h1 : l ∣ r + v := by
        rw [hw', ← add_assoc] at d
        exact (Nat.dvd_add_left (dvd_mul_right _ _)).1 d
      rw [← split, ← add_assoc]
      exact Nat.dvd_add h1 (dvd_mul_right _ _))
    have total : ∑ s ∈ Ico 1 (w' + 1), V Y n s b
        * (F X m n q l r (w' - s) (y + sig n q l s b) - F X m n q l r (w' - s) y) = 0 := by
      rcases lt_or_eq_of_le w'w with c | c
      · refine sum_eq_zero fun s hs => ?_
        rw [mem_Ico] at hs
        by_cases z : V Y n s b = 0
        · rw [z, zero_mul]
        rw [(IH w' c cls).2 b bm lb s hs.1 (by omega) z y, sub_self, mul_zero]
      · rw [c]
        exact eq y
    -- the low costs are individual
    have lows : ∀ s ∈ Ico 1 (w' + 1), s < l * i₀ → V Y n s b
        * (F X m n q l r (w' - s) (y + sig n q l s b) - F X m n q l r (w' - s) y) = 0 := by
      intro s hs sl
      rw [mem_Ico] at hs
      by_cases z : V Y n s b = 0
      · rw [z, zero_mul]
      rcases lt_or_eq_of_le w'w with c | c
      · rw [(IH w' c cls).2 b bm lb s hs.1 (by omega) z y, sub_self, mul_zero]
      · rw [c, low s hs.1 sl (by omega) z y, sub_self, mul_zero]
    have image : ∑ j ∈ range (N' + 1), V Y n (l * (i₀ + j)) b
        * (F X m n q l r (w' - l * (i₀ + j)) (y + sig n q l (l * (i₀ + j)) b)
          - F X m n q l r (w' - l * (i₀ + j)) y) = 0 := by
      rw [← total]
      have inj : Set.InjOn (fun j => l * (i₀ + j)) (range (N' + 1) : Set ℕ) := fun x _ z _ h => by
        have := Nat.eq_of_mul_eq_mul_left l0 h
        omega
      rw [← sum_image (f := fun s => V Y n s b
        * (F X m n q l r (w' - s) (y + sig n q l s b) - F X m n q l r (w' - s) y)) inj]
      refine sum_subset (fun s hs => ?_) (fun s hs hn => ?_)
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
        rw [mem_range] at hj
        rw [mem_Ico]
        have h1 : l * (i₀ + j) ≤ l * (i₀ + N') := Nat.mul_le_mul_left _ (by omega)
        have h2 : 0 < l * (i₀ + j) := Nat.mul_pos l0 (by omega)
        omega
      by_cases c : s < l * i₀
      · exact lows s hs c
      by_cases z : V Y n s b = 0
      · rw [z, zero_mul]
      rw [mem_Ico] at hs
      obtain ⟨j, rfl⟩ := (D.toNegative.cost lb (show s < q by omega) z).1
      have j0 : i₀ ≤ j := Nat.le_of_mul_le_mul_left (not_lt.1 c) l0
      have jN : j ≤ i₀ + N' := by
        by_contra h
        have : l * (i₀ + N' + 1) ≤ l * j := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add, mul_one] at this
        have : v < l := Nat.mod_lt _ l0
        omega
      refine absurd (mem_image.2 ⟨j - i₀, mem_range.2 (by omega), ?_⟩) hn
      rw [Nat.add_sub_cancel' j0]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← image]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have e : w' - l * (i₀ + j) = v + l * (N' - j) := by
      have : l * (N' - j) + l * (i₀ + j) = l * (i₀ + N') := by
        rw [← mul_add]
        congr 1
        omega
      omega
    simp only [hcoef, hG, hsh, e]
  have key := mul_diff_eq_zero coef sh G T0 eqs (a := i - i₀) (b := T0 - (i - i₀)) (by omega) g
  have e1 : i₀ + (i - i₀) = i := by omega
  have e2 : v + l * (T0 - (i - i₀)) = w - l * i := by
    have : l * (T0 - (i - i₀)) + l * i = l * W := by
      rw [← mul_add]
      congr 1
      omega
    omega
  simp only [hcoef, hG, hsh, e1, e2] at key
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left ne)

/-- A row is settled from the sum of its differences. -/
theorem row_of_sum (D : Data X Y m n p q l r t M) {w b : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (bm : b ≤ m) (lb : l ∣ b)
    (eq : ∀ g, ∑ s ∈ Ico 1 (w + 1), V Y n s b
      * (F X m n q l r (w - s) (g + sig n q l s b) - F X m n q l r (w - s) g) = 0) :
    RowZero X Y m n q l r w b := by
  intro s s1 sw ne
  obtain ⟨l0, -⟩ := D.facts
  refine D.project wq hw IH bm lb (i₀ := 1) le_rfl (fun s' s1' sl sw' ne' => ?_) eq s ?_ sw ne
  · have ls := (D.toNegative.cost lb (show s' < q by omega) ne').1
    have := Nat.le_of_dvd s1' ls
    omega
  · rw [mul_one]
    exact Nat.le_of_dvd s1 (D.toNegative.cost lb (show s < q by omega) ne).1

/-! ## Cyclic positions -/

theorem cast_val (D : Data X Y m n p q l r t M) (g : ZMod (q / l)) :
    ((((l * g.val : ℕ) : ℤ) / l : ℤ) : ZMod (q / l)) = g := by
  obtain ⟨l0, -, -, -, -, -, -, -, inst, -⟩ := D.facts
  rw [Nat.cast_mul, Int.mul_ediv_cancel_left _ (by omega : (l : ℤ) ≠ 0), Int.cast_natCast,
    ZMod.natCast_zmod_val]

theorem cast_qmul (D : Data X Y m n p q l r t M) {y : ℤ} (qy : (q : ℤ) ∣ y) :
    ((y / l : ℤ) : ZMod (q / l)) = 0 := by
  obtain ⟨l0, -, -, -, -, -, lq, -⟩ := D.facts
  obtain ⟨k, rfl⟩ := qy
  have e : (q : ℤ) = l * ((q / l : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' lq).symm
  rw [e, mul_assoc, Int.mul_ediv_cancel_left _ (by omega : (l : ℤ) ≠ 0), Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul]

theorem val_lt (D : Data X Y m n p q l r t M) (g : ZMod (q / l)) : l * g.val < q := by
  obtain ⟨l0, -, -, -, -, -, lq, -, inst, -⟩ := D.facts
  have := Nat.mul_lt_mul_of_pos_left g.val_lt l0
  rwa [Nat.mul_div_cancel' lq] at this

theorem sig_eq (_D : Data X Y m n p q l r t M) {s b : ℕ} {x : ℤ} (ls : l ∣ s) (_lx : (l : ℤ) ∣ x)
    (e : (b : ℤ) = n - x) :
    sig n q l s b = ((x / l : ℤ) : ZMod (q / l)) + ((s / l : ℕ) : ZMod (q / l)) := by
  have ls' : (l : ℤ) ∣ s := by exact_mod_cast ls
  unfold sig
  rw [show ((n + s : ℕ) : ℤ) - b = x + s by rw [e]; push_cast; ring,
    Int.add_ediv_of_dvd_right ls', Int.cast_add,
    show (s : ℤ) / l = ((s / l : ℕ) : ℤ) from (Int.natCast_ediv s l).symm, Int.cast_natCast]

/-- The periods of `F^u` form a subgroup. -/
def periodGroup (X : ℕ → ℕ → HField) (m n q l r u : ℕ) : AddSubgroup (ZMod (q / l)) where
  carrier := {z | Inv X m n q l r u z}
  zero_mem' := fun g => by rw [add_zero]
  add_mem' := fun {a b} ha hb g => by rw [← add_assoc, hb, ha]
  neg_mem' := fun {a} ha g => by
    have := ha (g + -a)
    rw [neg_add_cancel_right] at this
    exact this.symm

/-- A layer of cost zero is a leading coefficient: its site lies on `q ℤ` inside `(0, n)`. -/
theorem lead_site (D : Data X Y m n p q l r t M) {d : ℕ} (ne : V Y n 0 d ≠ 0) :
    q ∣ d ∧ 0 < d ∧ d < n := by
  unfold V Guard.layer at ne
  rw [Nat.add_zero] at ne
  split_ifs at ne with h
  swap
  · exact absurd rfl ne
  refine ⟨D.leadq d ne, Nat.pos_of_ne_zero fun z => ne ?_, lt_of_le_of_ne h fun e => ne ?_⟩
  · rw [z]
    exact D.guard.rows 0 one_pos _
  · rw [e, Nat.sub_self, D.guard.skY, D.guard.rows 0 one_pos, neg_zero]

theorem V_zero_row (D : Data X Y m n p q l r t M) (s : ℕ) : V Y n s 0 = 0 := by
  unfold V Guard.layer
  split_ifs
  exacts [D.guard.rows 0 one_pos _, rfl]

theorem V_far {s b : ℕ} (h : n + s < b) : V Y n s b = 0 := ite_eq_right (by omega)

/-! ## The rows -/

/-- **The rows of the first lift block**, by `lem:skew-sums`. -/
theorem row_block (D : Data X Y m n p q l r t M) {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (x₀ : ZMod (q / l)) :
    RowZero X Y m n q l r w (n - l * x₀.val) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qt := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have class_of : ∀ i : ℕ, l * i ≤ w → ¬l ∣ r + (w - l * i) := fun i h d => hw (by
    have := Nat.dvd_add d (dvd_mul_right l i)
    rwa [show r + (w - l * i) + l * i = r + w by omega] at this)
  set a : Fin (w / l + 1) → ZMod (q / l) → HField :=
    fun i x => if i.val = 0 then 0 else V Y n (l * i.val) (n - l * x.val) with ha
  set G : Fin (w / l + 1) → ZMod (q / l) → HField :=
    fun i => F X m n q l r (w - l * i.val) with hG
  set c : Fin (w / l + 1) → ZMod (q / l) := fun i => (i.val : ZMod (q / l)) with hc
  have le_w : ∀ i : Fin (w / l + 1), l * i.val ≤ w := fun i => by
    have := (Nat.le_div_iff_mul_le l0).1 (Nat.lt_succ_iff.1 i.isLt)
    rwa [mul_comm] at this
  have skew : ∀ x y : ZMod (q / l), (x, y) ≠ (0, 0) →
      ∑ i, (diffMatrix (a i) (G i) (c i) x y + diffMatrix (a i) (G i) (c i) y x) = 0 := by
    intro x y _
    have vx := D.val_lt x
    have vy := D.val_lt y
    have offx : ∀ z : ZMod (q / l), X ((n : ℤ) - (l * z.val : ℕ)).toNat
        (m - ((n : ℤ) - (l * z.val : ℕ)).toNat) = 0 := fun z => by
      have := D.val_lt z
      exact D.off_of_range (by omega) (by omega) (by omega)
    have key := D.csquare (x := ((l * x.val : ℕ) : ℤ)) (y := ((l * y.val : ℕ) : ℤ)) wq hw IH
      (by exact_mod_cast dvd_mul_right _ _) (by exact_mod_cast dvd_mul_right _ _)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega) (Or.inl ⟨offx x, offx y⟩)
    have zero : ∀ z : ZMod (q / l), V Y n 0 ((n : ℤ) - (l * z.val : ℕ)).toNat = 0 := fun z => by
      have vz := D.val_lt z
      by_contra h
      obtain ⟨d, -, dn⟩ := D.lead_site h
      have e : ((n : ℤ) - (l * z.val : ℕ)).toNat = n - l * z.val := by omega
      rw [e] at d dn
      have : q ∣ l * z.val := by
        have := Nat.dvd_sub D.qn d
        rwa [show n - (n - l * z.val) = l * z.val by omega] at this
      rcases Nat.eq_zero_or_pos (l * z.val) with z0 | z0
      · omega
      · exact absurd (Nat.le_of_dvd z0 this) (by omega)
    rw [zero x, zero y, zero_mul, zero_mul, zero_add, zero_add] at key
    simp only [D.cast_val] at key
    have e : ∀ z : ZMod (q / l), ((n : ℤ) - (l * z.val : ℕ)).toNat = n - l * z.val :=
      fun z => by
        have := D.val_lt z
        omega
    rw [e x, e y] at key
    -- the sum over the costs on `l ℤ`
    have reindex : ∑ s ∈ Ico 1 (w + 1),
        (V Y n s (n - l * x.val)
            * (F X m n q l r (w - s) y - F X m n q l r (w - s) (x + y + ((s / l : ℕ) : ZMod (q
              / l))))
          + V Y n s (n - l * y.val)
            * (F X m n q l r (w - s) x
              - F X m n q l r (w - s) (x + y + ((s / l : ℕ) : ZMod (q / l)))))
        = -∑ i, (diffMatrix (a i) (G i) (c i) x y + diffMatrix (a i) (G i) (c i) y x) := by
      rw [← sum_neg_distrib]
      symm
      refine sum_bij_ne_zero (fun i _ _ => l * i.val) (fun i _ ne => ?_)
        (fun i _ _ i' _ _ h => ?_) (fun s hs ne => ?_) (fun i _ ne => ?_)
      · have i0 : i.val ≠ 0 := fun h => ne (by
          simp only [diffMatrix, ha, h, ite_true, zero_mul, add_zero, neg_zero])
        have := le_w i
        have : 0 < l * i.val := Nat.mul_pos l0 (Nat.pos_of_ne_zero i0)
        rw [mem_Ico]
        omega
      · exact Fin.ext (Nat.eq_of_mul_eq_mul_left l0 h)
      · rw [mem_Ico] at hs
        have ls : l ∣ s := by
          have lb : ∀ z : ZMod (q / l), l ∣ n - l * z.val :=
            fun z => Nat.dvd_sub ln (dvd_mul_right _ _)
          by_contra h
          have zz : ∀ z : ZMod (q / l), V Y n s (n - l * z.val) = 0 := fun z => by
            by_contra h'
            exact h (D.toNegative.cost (lb z) (by omega) h').1
          exact ne (by rw [zz x, zz y, zero_mul, zero_mul, add_zero])
        obtain ⟨i, rfl⟩ := ls
        have iw : i < w / l + 1 := Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le l0).2 (by rw [mul_comm]; omega))
        have i0 : i ≠ 0 := fun h => by
          rw [h, mul_zero] at hs
          omega
        have term : diffMatrix (a ⟨i, iw⟩) (G ⟨i, iw⟩) (c ⟨i, iw⟩) x y
            + diffMatrix (a ⟨i, iw⟩) (G ⟨i, iw⟩) (c ⟨i, iw⟩) y x
            = -(V Y n (l * i) (n - l * x.val) * (F X m n q l r (w - l * i) y
                - F X m n q l r (w - l * i) (x + y + ((l * i / l : ℕ) : ZMod (q / l))))
              + V Y n (l * i) (n - l * y.val) * (F X m n q l r (w - l * i) x
                - F X m n q l r (w - l * i) (x + y + ((l * i / l : ℕ) : ZMod (q / l))))) := by
          simp only [diffMatrix, ha, hG, hc, ite_eq_right i0]
          rw [Nat.mul_div_cancel_left _ l0, show y + x + (i : ZMod (q / l)) = x + y + i by ring]
          ring
        refine ⟨⟨i, iw⟩, mem_univ _, ?_, rfl⟩
        rw [term, neg_neg]
        exact ne
      · have i0 : i.val ≠ 0 := fun h => ne (by
          simp only [diffMatrix, ha, h, ite_true, zero_mul, add_zero, neg_zero])
        simp only [diffMatrix, ha, hG, hc, ite_eq_right i0]
        rw [Nat.mul_div_cancel_left _ l0,
          show y + x + (i.val : ZMod (q / l)) = x + y + i.val by ring]
        ring
    rw [reindex, neg_eq_zero] at key
    exact key
  have inv : ∀ w1 v : Fin (w / l + 1), w1 < v → ∀ σ ∈ shiftGroup (a w1) (c w1), ∀ i j,
      diffMatrix (a v) (G v) (c v) i (j + σ) = diffMatrix (a v) (G v) (c v) i j := by
    intro w1 v lt' σ hσ i j
    have mem : σ ∈ periodGroup X m n q l r (w - l * v.val) := by
      refine (AddSubgroup.closure_le _).2 ?_ hσ
      rintro z ⟨x, ne, rfl⟩
      have w10 : w1.val ≠ 0 := fun h => ne (by simp only [ha, h, ite_true])
      simp only [ha, ite_eq_right w10] at ne
      have h1 : w1.val < v.val := lt'
      have h2 := le_w v
      have h3 : l * w1.val < l * v.val := Nat.mul_lt_mul_of_pos_left h1 l0
      have h4 : 0 < l * w1.val := Nat.mul_pos l0 (Nat.pos_of_ne_zero w10)
      set w' := w - l * v.val + l * w1.val with hw'
      have cls : ¬l ∣ r + w' := fun d => class_of v.val h2 (by
        rw [hw', ← add_assoc] at d
        exact (Nat.dvd_add_left (dvd_mul_right _ _)).1 d)
      have row := (IH w' (by omega) cls).2 (n - l * x.val) (by omega)
        (Nat.dvd_sub ln (dvd_mul_right _ _)) (l * w1.val) h4 (by omega) ne
      have vx := D.val_lt x
      have es : sig n q l (l * w1.val) (n - l * x.val) = x + c w1 := by
        rw [D.sig_eq (x := ((l * x.val : ℕ) : ℤ)) (dvd_mul_right _ _)
          (by exact_mod_cast dvd_mul_right _ _) (by omega), D.cast_val,
          Nat.mul_div_cancel_left _ l0]
      rw [show w' - l * w1.val = w - l * v.val by omega, es] at row
      exact row
    have h1 := mem (j + i + c v)
    have h2 := mem j
    simp only [diffMatrix, hG]
    rw [show j + σ + i + c v = j + i + c v + σ by ring, h1, h2]
  have zero := skew_sum_eq_zero a G c 0 skew inv
  intro s s1 sw ne g
  have vx := D.val_lt x₀
  have ls := (D.toNegative.cost (Nat.dvd_sub ln (dvd_mul_right _ _)) (show s < q by omega) ne).1
  obtain ⟨i, rfl⟩ := ls
  have iw : i < w / l + 1 := Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le l0).2 (by rw [mul_comm]; exact sw))
  have i0 : i ≠ 0 := fun h => by
    rw [h, mul_zero] at s1
    omega
  have z := zero ⟨i, iw⟩ x₀ g
  simp only [diffMatrix, ha, hG, hc, ite_eq_right i0] at z
  have es : sig n q l (l * i) (n - l * x₀.val) = x₀ + (i : ZMod (q / l)) := by
    rw [D.sig_eq (x := ((l * x₀.val : ℕ) : ℤ)) (dvd_mul_right _ _)
      (by exact_mod_cast dvd_mul_right _ _) (by omega), D.cast_val, Nat.mul_div_cancel_left _ l0]
  rw [es, ← add_assoc]
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left ne)

/-- **The rows above `n`**: the negative first indices. -/
theorem row_above (D : Data X Y m n p q l r t M) {w b : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (nb : n < b) (bq : b < n + q) (lb : l ∣ b) (bm : b ≤ m) :
    RowZero X Y m n q l r w b := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qt := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  by_cases ex : ∃ s ∈ Ico 1 (w + 1), V Y n s b ≠ 0
  swap
  · intro s s1 sw ne
    exact absurd ⟨s, mem_Ico.2 ⟨s1, by omega⟩, ne⟩ ex
  obtain ⟨s₀, hs₀, ne₀⟩ := ex
  rw [mem_Ico] at hs₀
  refine D.row_of_sum wq hw IH bm lb fun g => ?_
  have vg := D.val_lt g
  set x : ℤ := (n : ℤ) - b with hx
  have lx : (l : ℤ) ∣ x := dvd_sub (by exact_mod_cast ln) (by exact_mod_cast lb)
  have eb : ((n : ℤ) - x).toNat = b := by omega
  have en : ((n : ℤ) - (l * g.val : ℕ)).toNat = n - l * g.val := by omega
  have old := D.old (show s₀ < q by omega) ne₀
  have offg : X ((n : ℤ) - (l * g.val : ℕ)).toNat
      (m - ((n : ℤ) - (l * g.val : ℕ)).toNat) = 0 :=
    D.off_of_range (by omega) (by omega) (by omega)
  have key := D.csquare (x := x) (y := ((l * g.val : ℕ) : ℤ)) wq hw IH lx
    (by exact_mod_cast dvd_mul_right _ _) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)
    (Or.inl ⟨by rw [eb]; exact old, offg⟩)
  have z1 : V Y n 0 b = 0 := V_far (by omega)
  have z2 : V Y n 0 (n - l * g.val) = 0 := by
    by_contra h
    obtain ⟨d, -, dn⟩ := D.lead_site h
    have : q ∣ l * g.val := by
      have := Nat.dvd_sub D.qn d
      rwa [show n - (n - l * g.val) = l * g.val by omega] at this
    rcases Nat.eq_zero_or_pos (l * g.val) with z0 | z0
    · omega
    · exact absurd (Nat.le_of_dvd z0 this) (by omega)
  rw [eb, en, z1, z2, zero_mul, zero_mul, zero_add, zero_add, D.cast_val] at key
  rw [← neg_eq_zero, ← sum_neg_distrib, ← key]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_Ico] at hs
  have second : V Y n s (n - l * g.val) * (F X m n q l r (w - s) ((x / l : ℤ) : ZMod (q / l))
      - F X m n q l r (w - s)
        (((x / l : ℤ) : ZMod (q / l)) + g + ((s / l : ℕ) : ZMod (q / l)))) = 0 := by
    by_cases h : V Y n s (n - l * g.val) = 0
    · rw [h, zero_mul]
    have ls := (D.toNegative.cost (Nat.dvd_sub ln (dvd_mul_right _ _)) (show s < q by omega) h).1
    have row := D.row_block wq hw IH g s hs.1 (by omega) h
    have es : sig n q l s (n - l * g.val) = g + ((s / l : ℕ) : ZMod (q / l)) := by
      rw [D.sig_eq (x := ((l * g.val : ℕ) : ℤ)) ls (by exact_mod_cast dvd_mul_right _ _)
        (by omega), D.cast_val]
    have := row ((x / l : ℤ) : ZMod (q / l))
    rw [es, ← add_assoc] at this
    rw [this, sub_self, mul_zero]
  rw [second, add_zero]
  by_cases h : V Y n s b = 0
  · rw [h, zero_mul, zero_mul, neg_zero]
  have ls := (D.toNegative.cost lb (show s < q by omega) h).1
  rw [D.sig_eq (x := x) ls lx (by omega),
    show g + (((x / l : ℤ) : ZMod (q / l)) + ((s / l : ℕ) : ZMod (q / l)))
      = ((x / l : ℤ) : ZMod (q / l)) + g + ((s / l : ℕ) : ZMod (q / l)) by ring]
  ring

/-- Every row above `n - q`. -/
theorem row_top (D : Data X Y m n p q l r t M) {w b : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (nb : n < b + q) (lb : l ∣ b) (bm : b ≤ m) :
    RowZero X Y m n q l r w b := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, -⟩ := D.facts
  rcases le_or_gt b n with bn | bn
  · have d : l ∣ n - b := Nat.dvd_sub ln lb
    have lt' : (n - b) / l < q / l := Nat.div_lt_div_of_lt_of_dvd lq (by omega)
    have e : (((n - b) / l : ℕ) : ZMod (q / l)).val = (n - b) / l := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt']
    have := D.row_block wq hw IH (((n - b) / l : ℕ) : ZMod (q / l))
    rwa [e, Nat.mul_div_cancel' d, Nat.sub_sub_self bn] at this
  rcases lt_or_ge b (n + q) with c | c
  · exact D.row_above wq hw IH bn c lb bm
  · intro s s1 sw ne
    exact absurd (V_far (Y := Y) (show n + s < b by omega)) ne

/-- **The rows without leading coefficient below `n - q`**, `b ≥ q`. -/
theorem row_middle (D : Data X Y m n p q l r t M) {w b : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (qb : q ≤ b) (bn : b + q ≤ n) (lb : l ∣ b)
    (b0 : V Y n 0 b = 0) : RowZero X Y m n q l r w b := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qt := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have bm : b ≤ m := by omega
  by_cases ex : ∃ s ∈ Ico 1 (w + 1), V Y n s b ≠ 0
  swap
  · intro s s1 sw ne
    exact absurd ⟨s, mem_Ico.2 ⟨s1, by omega⟩, ne⟩ ex
  obtain ⟨s₀, hs₀, ne₀⟩ := ex
  rw [mem_Ico] at hs₀
  refine D.row_of_sum wq hw IH bm lb fun g => ?_
  have vg := D.val_lt g
  set x : ℤ := (n : ℤ) - b with hx
  set y : ℤ := -(q : ℤ) + (l * g.val : ℕ) with hy
  have lx : (l : ℤ) ∣ x := dvd_sub (by exact_mod_cast ln) (by exact_mod_cast lb)
  have ly : (l : ℤ) ∣ y := dvd_add (dvd_neg.2 (by exact_mod_cast lq))
    (by exact_mod_cast dvd_mul_right _ _)
  have gy : ((y / l : ℤ) : ZMod (q / l)) = g := by
    rw [hy, Int.add_ediv_of_dvd_left (dvd_neg.2 (by exact_mod_cast lq)), Int.cast_add,
      D.cast_qmul (dvd_neg.2 dvd_rfl), zero_add, D.cast_val]
  have eb : ((n : ℤ) - x).toNat = b := by omega
  have old := D.old (show s₀ < q by omega) ne₀
  have offy : X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0 :=
    D.off_top (by omega) (by omega) (by omega)
  have key := D.csquare (x := x) (y := y) wq hw IH lx ly (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)
    (Or.inl ⟨by rw [eb]; exact old, offy⟩)
  have z2 : V Y n 0 ((n : ℤ) - y).toNat = 0 := V_far (by omega)
  rw [eb, b0, z2, zero_mul, zero_mul, zero_add, zero_add, gy] at key
  rw [← neg_eq_zero, ← sum_neg_distrib, ← key]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_Ico] at hs
  have second : V Y n s ((n : ℤ) - y).toNat
      * (F X m n q l r (w - s) ((x / l : ℤ) : ZMod (q / l))
        - F X m n q l r (w - s)
          (((x / l : ℤ) : ZMod (q / l)) + g + ((s / l : ℕ) : ZMod (q / l)))) = 0 := by
    by_cases h : V Y n s ((n : ℤ) - y).toNat = 0
    · rw [h, zero_mul]
    have lb' : l ∣ ((n : ℤ) - y).toNat := by
      have : (l : ℤ) ∣ (((n : ℤ) - y).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega)]
        exact dvd_sub (by exact_mod_cast ln) ly
      exact_mod_cast this
    have ls := (D.toNegative.cost lb' (show s < q by omega) h).1
    have le : ((n : ℤ) - y).toNat ≤ n + s := by
      by_contra c
      exact h (V_far (by omega))
    have row := D.row_top (b := ((n : ℤ) - y).toNat) wq hw IH (by omega) lb' (by omega)
      s hs.1 (by omega) h
    have es := D.sig_eq (b := ((n : ℤ) - y).toNat) (x := y) ls ly (by omega)
    rw [gy] at es
    have := row ((x / l : ℤ) : ZMod (q / l))
    rw [es, ← add_assoc] at this
    rw [this, sub_self, mul_zero]
  rw [second, add_zero]
  by_cases h : V Y n s b = 0
  · rw [h, zero_mul, zero_mul, neg_zero]
  have ls := (D.toNegative.cost lb (show s < q by omega) h).1
  rw [D.sig_eq (x := x) ls lx (by omega),
    show g + (((x / l : ℤ) : ZMod (q / l)) + ((s / l : ℕ) : ZMod (q / l)))
      = ((x / l : ℤ) : ZMod (q / l)) + g + ((s / l : ℕ) : ZMod (q / l)) by ring]
  ring

/-- **The small rows without leading coefficient**, by induction on the cost with the mirror
periods. -/
theorem row_small (D : Data X Y m n p q l r t M) {w b : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (bpos : 0 < b) (bq : b < q) (lb : l ∣ b)
    (b0 : V Y n 0 b = 0) : RowZero X Y m n q l r w b := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qt := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have bm : b ≤ m := by omega
  have lb' := Nat.le_of_dvd bpos lb
  have main : ∀ i₀, 1 ≤ i₀ → ∀ s, 1 ≤ s → s < l * i₀ → s ≤ w → V Y n s b ≠ 0 →
      Inv X m n q l r (w - s) (sig n q l s b) := by
    intro i₀ h1
    induction i₀, h1 using Nat.le_induction with
    | base =>
      intro s s1 sl sw ne
      have ls := (D.toNegative.cost lb (show s < q by omega) ne).1
      have := Nat.le_of_dvd s1 ls
      omega
    | succ i₀ i1 ih =>
      intro s s1 sl sw ne
      rcases lt_or_ge s (l * i₀) with c | c
      · exact ih s s1 c sw ne
      have ls := (D.toNegative.cost lb (show s < q by omega) ne).1
      obtain ⟨i, rfl⟩ := ls
      have ei : i = i₀ := by
        have h1 := Nat.le_of_mul_le_mul_left c l0
        have h2 := Nat.lt_of_mul_lt_mul_left sl
        omega
      subst ei
      set s := l * i with hs
      -- the mirror row
      set J := n + s - b with hJ
      have bs : b ≤ n + s := by omega
      have lJ : l ∣ J := Nat.dvd_sub (Nat.dvd_add ln (dvd_mul_right _ _)) lb
      have Jm : J ≤ m := by omega
      have neJ : V Y n s J ≠ 0 := by
        rw [D.V_skew (show J ≤ n + s by omega), show n + s - J = b by omega]
        exact neg_ne_zero.2 ne
      have sJ : sig n q l s J = ((b / l : ℕ) : ZMod (q / l)) := by
        unfold sig
        rw [show ((n + s : ℕ) : ℤ) - J = (b : ℤ) by omega,
          show (b : ℤ) / l = ((b / l : ℕ) : ℤ) from (Int.natCast_ediv b l).symm,
          Int.cast_natCast]
      -- the mirror periods of the layers of total at most `w - s`
      have mirror : ∀ s', s ≤ s' → s' ≤ w → l ∣ s' →
          Inv X m n q l r (w - s') ((b / l : ℕ) : ZMod (q / l)) := by
        intro s' ss s'w ls'
        set w' := w - s' + s with hw'
        have cls : ¬l ∣ r + w' := fun d => hw (by
          have h1 : l ∣ s' - s := Nat.dvd_sub ls' (dvd_mul_right _ _)
          have := Nat.dvd_add d h1
          rwa [show r + w' + (s' - s) = r + w by omega] at this)
        have row : RowZero X Y m n q l r w' J := by
          rcases lt_or_eq_of_le (show w' ≤ w by omega) with c' | c'
          · exact (IH w' c' cls).2 J Jm lJ
          · rw [c']
            exact D.row_top wq hw IH (by omega) lJ Jm
        have := row s s1 (by omega) neJ
        rwa [sJ, show w' - s = w - s' by omega] at this
      -- the whole sum, read at the representatives below `b / l`
      set τ : ZMod (q / l) → HField := fun g => ∑ u ∈ Ico 1 (w + 1), V Y n u b
        * (F X m n q l r (w - u) (g + sig n q l u b) - F X m n q l r (w - u) g) with hτ
      have per : ∀ g, τ (g + ((b / l : ℕ) : ZMod (q / l))) = τ g := by
        intro g
        refine sum_congr rfl fun u hu => ?_
        rw [mem_Ico] at hu
        by_cases z : V Y n u b = 0
        · rw [z, zero_mul, zero_mul]
        rcases lt_or_ge u s with c' | c'
        · have low := ih u hu.1 c' (by omega) z
          rw [low (g + _), low g, sub_self, sub_self]
        have lu := (D.toNegative.cost lb (show u < q by omega) z).1
        have m1 := mirror u c' (by omega) lu
        rw [show g + ((b / l : ℕ) : ZMod (q / l)) + sig n q l u b
          = g + sig n q l u b + ((b / l : ℕ) : ZMod (q / l)) by ring, m1, m1]
      have reps : ∀ j < b / l, τ (j : ZMod (q / l)) = 0 := by
        intro j jb
        have lj : l * j + l ≤ b := by
          have : l * (j + 1) ≤ l * (b / l) := Nat.mul_le_mul_left _ jb
          rwa [mul_add, mul_one, Nat.mul_div_cancel' lb] at this
        set x : ℤ := (n : ℤ) - b with hx
        set y : ℤ := -(q : ℤ) + (l * j : ℕ) with hy
        have lx : (l : ℤ) ∣ x := dvd_sub (by exact_mod_cast ln) (by exact_mod_cast lb)
        have ly : (l : ℤ) ∣ y := dvd_add (dvd_neg.2 (by exact_mod_cast lq))
          (by exact_mod_cast dvd_mul_right _ _)
        have gy : ((y / l : ℤ) : ZMod (q / l)) = (j : ZMod (q / l)) := by
          rw [hy, Int.add_ediv_of_dvd_left (dvd_neg.2 (by exact_mod_cast lq)), Int.cast_add,
            D.cast_qmul (dvd_neg.2 dvd_rfl), zero_add, Nat.cast_mul,
            Int.mul_ediv_cancel_left _ (by omega : (l : ℤ) ≠ 0), Int.cast_natCast]
        have eb : ((n : ℤ) - x).toNat = b := by omega
        have old := D.old (show s < q by omega) ne
        have offy : X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0 :=
          D.off_top (by omega) (by omega) (by omega)
        have xR : ∀ u, 1 ≤ u → u ≤ w → V Y n u ((n : ℤ) - y).toNat ≠ 0 →
            x ≤ (n : ℤ) + (M - m - r : ℕ) - (w - u : ℕ) := by
          intro u u1 uw h
          have : ((n : ℤ) - y).toNat ≤ n + u := by
            by_contra c'
            exact h (V_far (by omega))
          omega
        have key := D.csquare (x := x) (y := y) wq hw IH lx ly (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) xR (fun _ _ _ _ => by omega)
          (Or.inl ⟨by rw [eb]; exact old, offy⟩)
        have z2 : V Y n 0 ((n : ℤ) - y).toNat = 0 := V_far (by omega)
        rw [eb, b0, z2, zero_mul, zero_mul, zero_add, zero_add, gy] at key
        simp only [hτ]
        rw [← neg_eq_zero, ← sum_neg_distrib, ← key]
        refine sum_congr rfl fun u hu => ?_
        rw [mem_Ico] at hu
        have second : V Y n u ((n : ℤ) - y).toNat
            * (F X m n q l r (w - u) ((x / l : ℤ) : ZMod (q / l))
              - F X m n q l r (w - u) (((x / l : ℤ) : ZMod (q / l)) + (j : ZMod (q / l))
                  + ((u / l : ℕ) : ZMod (q / l)))) = 0 := by
          by_cases h : V Y n u ((n : ℤ) - y).toNat = 0
          · rw [h, zero_mul]
          have lc : l ∣ ((n : ℤ) - y).toNat := by
            have : (l : ℤ) ∣ (((n : ℤ) - y).toNat : ℤ) := by
              rw [Int.toNat_of_nonneg (by omega)]
              exact dvd_sub (by exact_mod_cast ln) ly
            exact_mod_cast this
          have lu := (D.toNegative.cost lc (show u < q by omega) h).1
          have le : ((n : ℤ) - y).toNat ≤ n + u := by
            by_contra c'
            exact h (V_far (by omega))
          have row := D.row_top (b := ((n : ℤ) - y).toNat) wq hw IH (by omega) lc (by omega)
            u hu.1 (by omega) h
          have es := D.sig_eq (b := ((n : ℤ) - y).toNat) (x := y) lu ly (by omega)
          rw [gy] at es
          have := row ((x / l : ℤ) : ZMod (q / l))
          rw [es, ← add_assoc] at this
          rw [this, sub_self, mul_zero]
        rw [second, add_zero]
        by_cases h : V Y n u b = 0
        · rw [h, zero_mul, zero_mul, neg_zero]
        have lu := (D.toNegative.cost lb (show u < q by omega) h).1
        rw [D.sig_eq (x := x) lu lx (by omega),
          show (j : ZMod (q / l)) + (((x / l : ℤ) : ZMod (q / l)) + ((u / l : ℕ) : ZMod (q / l)))
            = ((x / l : ℤ) : ZMod (q / l)) + j + ((u / l : ℕ) : ZMod (q / l)) by ring]
        ring
      have everywhere : ∀ g, τ g = 0 := by
        intro g
        have b' : 0 < b / l := Nat.div_pos lb' l0
        have many : ∀ (k : ℕ) (h : ZMod (q / l)),
            τ (h + k * ((b / l : ℕ) : ZMod (q / l))) = τ h := by
          intro k
          induction k with
          | zero => intro h; rw [Nat.cast_zero, zero_mul, add_zero]
          | succ k ik =>
            intro h
            rw [Nat.cast_succ, add_one_mul, ← add_assoc, per, ik]
        have split : g = ((g.val % (b / l) : ℕ) : ZMod (q / l))
            + (g.val / (b / l) : ℕ) * ((b / l : ℕ) : ZMod (q / l)) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, mul_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]
        rw [split, many]
        exact reps _ (Nat.mod_lt _ b')
      exact D.project wq hw IH bm lb (i₀ := i) i1 ih everywhere s le_rfl sw ne
  intro s s1 sw ne
  refine main (s + 1) (by omega) s s1 ?_ sw ne
  have : s + 1 ≤ l * (s + 1) := Nat.le_mul_of_pos_left _ l0
  omega

/-- **Every row without leading coefficient.** -/
theorem row_free (D : Data X Y m n p q l r t M) {w b : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (bm : b ≤ m) (lb : l ∣ b) (b0 : V Y n 0 b = 0) :
    RowZero X Y m n q l r w b := by
  rcases Nat.eq_zero_or_pos b with rfl | bpos
  · intro s _ _ ne
    exact absurd (D.V_zero_row s) ne
  rcases lt_or_ge b q with c | c
  · exact D.row_small wq hw IH bpos c lb b0
  rcases le_or_gt (b + q) n with c' | c'
  · exact D.row_middle wq hw IH c c' lb b0
  · exact D.row_top wq hw IH c' lb bm

end Data

end SkewExistenceAyb.Induction
