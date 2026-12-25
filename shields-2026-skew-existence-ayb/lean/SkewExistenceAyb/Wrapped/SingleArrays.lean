/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wrapped.SingleLayer
import SkewExistenceAyb.History.Arrays
import SkewExistenceAyb.History.Charges
import SkewExistenceAyb.History.Splits

/-!
# A single visible layer, from the arrays

"A single visible layer" in `app:cutoffs`, at `s = p`: the leading layer is the only visible one,
`X` lies on `p ℤ²` through total `N = R p + γ` with `R = m / p`.  The regular and mixed equations
are derived from `eq:polarized`, with the terminal costs `eq:cost-charge`, and solved.  Then the
restricted stop `b` and the cap at the argument `1`.

The inputs from outside the paragraph are hypotheses:

* `hpriv`: the charges of the private legs vanish (`subsec:lag-row`);
* `hnorm`: the normalization `X_{m-Q, Q+u} = 0` continued above total `N`;
* `interior`: the leading list has an interior pair, or `Q = p`.  The complementary case, two
  leading sites, is the two-loss return of `lem:losses`;
* `hlag`: the costs at the arguments `R` and, at `Q > p`, `1` vanish by the lag;
* `cycle`: `f j` is the completed `p`-cycle of grade `j` on the true positions.
-/

namespace SkewExistenceAyb.Wrapped

open Finset
open SkewGluing hiding score
open SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.History
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l₀ : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- The costs `γ < u ≤ v` of the grid argument `y p` against the phase `x`, on the completed
cycles. -/
noncomputable def phaseCharge (X : ℕ → ℕ → HField) (f : ℕ → ZMod p → HField) (R γ v y : ℕ)
    (x : ZMod p) : HField :=
  ∑ u ∈ Ioc γ v, postCoeff X R p u (y * p) * (f (v - u) x - f (v - u) (x - u))

/-- The private charges vanish through the grade `v`. -/
def PrivateVanish (X Y : ℕ → ℕ → HField) (N n R p γ v : ℕ) : Prop :=
  ∀ I x, ¬p ∣ I → I ≤ N → x ≤ N → R * p + n + v ≤ I + x + N → I + x ≤ R * p + n + v →
    History.charge X Y n R p γ v I x = 0

private theorem atZ_skew (H : ArrayFacts N m n (ent h.xM) X Y) (x z : ℤ) :
    atZ Y x z = -atZ Y z x := by
  unfold atZ
  by_cases c : 0 ≤ x ∧ 0 ≤ z
  · rw [ite_eq_left c, ite_eq_left c.symm, H.Y_skew]
  · rw [ite_eq_right c, ite_eq_right fun d => c d.symm, neg_zero]

/-- **The direct part of a grid argument** `y p` when the leading layer is the only visible one:
one term, at the total `m = R p`. -/
private theorem direct_part (H : ArrayFacts N m n (ent h.xM) X Y) {R γ y b c : ℕ}
    (mR : m = R * p) (NR : N = R * p + γ) (γp : γ < p) (yR : y ≤ R)
    (grid : ∀ u u', u + u' ≤ R * p + γ → X u u' ≠ 0 → p ∣ u ∧ p ∣ u') :
    ∑ q ∈ range (b + 1), (if y * p + q ≤ R * p + γ then X (y * p) q * Y (b - q) c else 0)
      = X (y * p) ((R - y) * p) * atZ Y ((b : ℤ) - ((R : ℤ) - y) * p) c := by
  have p0 : 0 < p := by omega
  set q0 := (R - y) * p with hq0
  have total : y * p + q0 = R * p := by
    rw [hq0, ← add_mul]
    congr 1
    omega
  have cast : ((R : ℤ) - y) * p = (q0 : ℤ) := by
    rw [hq0, Nat.cast_mul, Nat.cast_sub yR]
  have other : ∀ q, q ≠ q0 →
      (if y * p + q ≤ R * p + γ then X (y * p) q * Y (b - q) c else 0) = 0 := by
    intro q ne
    split_ifs with le
    swap
    · rfl
    rw [show X (y * p) q = 0 from by_contra fun nz => ne ?_, zero_mul]
    obtain ⟨-, k, hk⟩ := grid _ _ le nz
    have low : R * p ≤ y * p + q := by
      by_contra c'
      exact nz (H.X_below _ _ (by omega))
    have e : y * p + q = (y + k) * p := by rw [hk]; ring
    have k1 : R ≤ y + k := Nat.le_of_mul_le_mul_right (e ▸ low) p0
    have k2 : y + k < R + 1 := by
      refine Nat.lt_of_mul_lt_mul_right (a := p) ?_
      rw [← e, add_mul R, one_mul]
      omega
    rw [hk, hq0, show R - y = k by omega, mul_comm]
  unfold atZ
  rw [cast]
  by_cases le : q0 ≤ b
  · rw [sum_eq_single q0 (fun q _ ne => other q ne)
        (fun nm => absurd (mem_range.2 (by omega)) nm), ite_eq_left (by omega),
      ite_eq_left (⟨by omega, Int.natCast_nonneg _⟩ :
        0 ≤ (b : ℤ) - q0 ∧ 0 ≤ (c : ℤ)),
      Int.toNat_natCast, show ((b : ℤ) - q0).toNat = b - q0 by omega]
  · rw [ite_eq_right (show ¬(0 ≤ (b : ℤ) - q0 ∧ 0 ≤ (c : ℤ)) by omega), mul_zero]
    refine sum_eq_zero fun q hq => other q ?_
    have := mem_range.1 hq
    omega

/-- **The regular equation at a grid argument**, with its terminal costs: `A_y (V(i) -
V(i + y - R)) + λ_{y p}(i p + τ) = 0`. -/
theorem regular_equation (H : ArrayFacts N m n (ent h.xM) X Y) {R γ v τ y i c : ℕ}
    (mR : m = R * p) (NR : N = R * p + γ) (γp : γ < p) (yR : y ≤ R)
    (grid : ∀ u u', u + u' ≤ R * p + γ → X u u' ≠ 0 → p ∣ u ∧ p ∣ u')
    (hpriv : PrivateVanish X Y N n R p γ v)
    (total : y * p + (i * p + τ) + c = R * p + (n + v)) (pb : ¬p ∣ i * p + τ) (pc : ¬p ∣ c)
    (yN : y * p ≤ N) (bN : i * p + τ ≤ N) (cN : c ≤ N) :
    X (y * p) ((R - y) * p)
        * (table Y n v p τ 0 i - table Y n v p τ 0 ((i : ℤ) + y - R))
      + History.charge X Y n R p γ v (y * p) (i * p + τ) = 0 := by
  have e := terminal_equation (γ := γ) (v := v) H total grid pb pc yN bN cN
  rw [hpriv _ _ pb bN cN (by omega) (by omega), hpriv _ _ pc cN yN (by omega) (by omega),
    add_zero, add_zero, direct_part H mR NR γp yR grid, direct_part H mR NR γp yR grid] at e
  have cz : (c : ℤ) = R * p + (n + v) - y * p - (i * p + τ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) total
    push_cast at this
    linear_combination this
  have first : atZ Y (((i * p + τ : ℕ) : ℤ) - ((R : ℤ) - y) * p) c
      = table Y n v p τ 0 ((i : ℤ) + y - R) := by
    unfold table
    rw [cz]
    push_cast
    congr 1 <;> ring
  have second : atZ Y ((c : ℤ) - ((R : ℤ) - y) * p) (i * p + τ : ℕ)
      = -table Y n v p τ 0 i := by
    rw [atZ_skew H]
    unfold table
    rw [cz]
    push_cast
    congr 2
    ring
  have cb : ((i * p + τ : ℕ) : ℤ) = i * p + τ := by push_cast; ring
  rw [first, second, cb] at e
  linear_combination -e

/-- **A regular charge read on the completed cycles**: independent of the lift. -/
theorem charge_read {R γ v y i τ : ℕ} {f : ℕ → ZMod p → HField} (NR : N = R * p + γ)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (bN : i * p + τ ≤ N) (yR : y ≤ R)
    (low : (v : ℤ) - ((N : ℤ) - n) ≤ ((i : ℤ) + y - R) * p + τ) :
    History.charge X Y n R p γ v (y * p) (i * p + τ) = phaseCharge X f R γ v y (τ : ZMod p) := by
  refine sum_congr rfl fun u hu => ?_
  have um := mem_Ioc.1 hu
  have c : ((v - u : ℕ) : ℤ) = v - u := Nat.cast_sub um.2
  have yR' : (y : ℤ) * p ≤ R * p := by exact_mod_cast Nat.mul_le_mul_right p yR
  have pos : ((y * p : ℕ) : ℤ) = y * p := Nat.cast_mul _ _
  have low' : (v : ℤ) - ((N : ℤ) - n)
      ≤ ((i * p + τ : ℕ) : ℤ) + (y * p : ℕ) - R * p := by
    push_cast
    linear_combination low
  have up : ((i * p + τ : ℕ) : ℤ) + (y * p : ℕ) - R * p ≤ (i * p + τ : ℕ) := by
    rw [pos]
    omega
  have bN' : ((i * p + τ : ℕ) : ℤ) ≤ N := by exact_mod_cast bN
  have e₁ := cycle (v - u) (by omega) ((i : ℤ) * p + τ)
    (by push_cast at low' up bN'; omega) (by push_cast at bN'; omega)
  have e₂ := cycle (v - u) (by omega)
    ((i : ℤ) * p + τ + (y * p : ℕ) - R * p - u) (by push_cast at low' up bN' ⊢; omega)
    (by push_cast at up bN' ⊢; omega)
  rw [e₁, e₂]
  congr 3 <;> simp

/-- The data of a single visible layer at the grade `v`. -/
structure SingleData (X : ℕ → ℕ → HField) (N m n Q p R γ v : ℕ) : Prop where
  mR : m = R * p
  NR : N = R * p + γ
  γp : γ < p
  nN : n ≤ N
  e_lt : N - n < p
  v_lt : v < p
  mn : m < n
  /-- `X` on `p ℤ²` through total `N`. -/
  grid : ∀ u u', u + u' ≤ R * p + γ → X u u' ≠ 0 → p ∣ u ∧ p ∣ u'
  /-- The normalization continued above total `N`. -/
  norm : ∀ u, γ < u → u ≤ v → X (m - Q) (Q + u) = 0

/-- The regular split of the phases `τ`, `σ`. -/
private theorem split_of {R γ v τ σ : ℕ} (d : SingleData X N m n Q p R γ v) {l : ℤ}
    (e : (n : ℤ) + v = l * p + τ + σ) (τ0 : 0 < τ) (τp : τ < p) (σ0 : 0 < σ) (σp : σ < p) :
    RegularSplit p n ((N : ℤ) - n) v l τ σ R γ := by
  have nN := d.nN
  have e_lt := d.e_lt
  have NR : (N : ℤ) = R * p + γ := by exact_mod_cast d.NR
  exact
    { s_pos := by have := d.γp; omega
      v0 := Int.natCast_nonneg _
      vs := by exact_mod_cast d.v_lt
      e0 := by omega
      es := by omega
      γ0 := Int.natCast_nonneg _
      γs := by exact_mod_cast d.γp
      total := by linear_combination NR
      split := e
      τ0 := by exact_mod_cast τ0
      τs := by exact_mod_cast τp
      σ0 := by exact_mod_cast σ0
      σs := by exact_mod_cast σp }

/-- **The leading list in units of `p`.** -/
theorem leading_list (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l₀ W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R : ℕ} (mR : m = R * p) :
    0 < Q / p ∧ 2 * (Q / p) < R ∧ 3 ≤ R ∧
      (∀ y, 0 < y → y < R → leadScore h m p (R - y) = -leadScore h m p y) ∧
      (∀ y, leadScore h m p y ≠ 0 → 0 < y ∧ y < R ∧ Q / p ≤ y) ∧
      leadScore h m p (R - Q / p) ≠ 0 ∧
      AddSubgroup.closure {z : ZMod R | ∃ y, y < R ∧ leadScore h m p y ≠ 0 ∧ (y : ZMod R) = z}
        = ⊤ ∧
      (∀ y, 0 < y → y < R → leadScore h m p y = X (y * p) ((R - y) * p)) := by
  have p0 := LD.p_pos
  have H := arrayFacts data pre
  obtain ⟨-, q0, -, -, large, sites, skew, anchor, -, gen⟩ :=
    leadScore_facts data LD pQ low mN p0 dvd_rfl
  have aR : m / p = R := by rw [mR, Nat.mul_div_cancel _ p0]
  have pp : p / p = 1 := Nat.div_self p0
  rw [aR] at large sites skew anchor gen
  rw [pp] at large gen
  have gen' : ∀ P, P = 1 → AddSubgroup.closure {z : ZMod (R / P) | ∃ i, i < R / P ∧
        leadScore h m p (i * P) ≠ 0 ∧ (i : ZMod (R / P)) = z} = ⊤ →
      AddSubgroup.closure {z : ZMod R | ∃ y, y < R ∧ leadScore h m p y ≠ 0 ∧ (y : ZMod R) = z}
        = ⊤ := by
    rintro P rfl g
    rw [Nat.div_one] at g
    simpa only [mul_one] using g
  refine ⟨q0, by omega, by omega, skew, fun y ne => ?_, anchor, gen' 1 rfl gen, fun y y0 yR => ?_⟩
  · refine ⟨(sites y ne).1, (sites y ne).2.1, ?_⟩
    by_contra c
    exact ne (leadScore_eq_zero_below data p0 pQ (by omega))
  · have sm : p ∣ m := LD.p_dvd
    rw [leadScore_eq_score H sm y0]
    unfold score
    rw [aR, ite_eq_left (by omega), Nat.add_zero]

/-- **The regular lists of a single visible layer, from the arrays.**  `V` is constant on the
lifts of the phase `τ` and every charge at `y ≥ 2` vanishes. -/
theorem single_layer_regular_arrays (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ v τ σ : ℕ} {l : ℤ} {f : ℕ → ZMod p → HField}
    (d : SingleData X N m n Q p R γ v) (split : (n : ℤ) + v = l * p + τ + σ)
    (τ0 : 0 < τ) (τp : τ < p) (σ0 : 0 < σ) (σp : σ < p)
    (hpriv : PrivateVanish X Y N n R p γ v)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0) :
    let lo := l - ((N : ℤ) - σ) / p
    let hi := ((N : ℤ) - τ) / p
    (∀ i, lo ≤ i → i ≤ hi → table Y n v p τ 0 i = table Y n v p τ 0 lo) ∧
      ∀ y, 2 ≤ y → y < R → phaseCharge X f R γ v y (τ : ZMod p) = 0 := by
  intro lo hi
  have H := arrayFacts data pre
  have p0 := LD.p_pos
  have nN := d.nN
  have NR := d.NR
  have mR := d.mR
  have mn := d.mn
  have mN : m ≤ N := by omega
  obtain ⟨q0, large, R3, skew, below, anchor, gen, value⟩ :=
    leading_list data LD pQ low mN pre mR
  have S := split_of d split τ0 τp σ0 σp
  have bounds := regular_bounds S
  rw [show (n : ℤ) + ((N : ℤ) - n) = N by ring] at bounds
  change -1 ≤ lo ∧ lo ≤ 1 ∧ hi ≤ l + 1 ∧ (R : ℤ) - 1 ≤ hi - lo + 1 at bounds
  obtain ⟨lo1, lo2, hil, len⟩ := bounds
  have pz : (0 : ℤ) < p := by exact_mod_cast p0
  have τz : (0 : ℤ) < τ := by exact_mod_cast τ0
  have lo_mul : (lo : ℤ) * p = n + v - τ - σ - (((N : ℤ) - σ) / p) * p := by
    simp only [lo]
    linear_combination -split
  have lo_low : (v : ℤ) - ((N : ℤ) - n) ≤ lo * p + τ := by
    have := Int.ediv_mul_le ((N : ℤ) - σ) pz.ne'
    omega
  have lifts : ∀ i : ℕ, (i : ℤ) ≤ hi → i * p + τ ≤ N := by
    intro i le
    have := (Int.le_ediv_iff_mul_le pz).1 le
    have : ((i * p + τ : ℕ) : ℤ) ≤ N := by
      push_cast
      omega
    exact_mod_cast this
  -- the equation at every grid argument
  have equation : ∀ y, 2 ≤ y → y < R → ∀ i : ℤ, lo ≤ i → i < lo + (hi - lo + 1).toNat →
      lo ≤ i + y - R → leadScore h m p y * (table Y n v p τ 0 i - table Y n v p τ 0 (i + y - R))
        + phaseCharge X f R γ v y (τ : ZMod p) = 0 := by
    intro y y2 yR i il iu iB
    obtain ⟨i, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have ihi : (i : ℤ) ≤ hi := by omega
    have bN := lifts i ihi
    have gap : 0 ≤ (R : ℤ) - y - i + l := by omega
    have gap' : (R : ℤ) - y - i + l ≤ ((N : ℤ) - σ) / p := by omega
    obtain ⟨c, total, cz⟩ : ∃ c : ℕ, y * p + (i * p + τ) + c = R * p + (n + v) ∧
        (c : ℤ) = ((R : ℤ) - y - i + l) * p + σ := by
      have nn : 0 ≤ ((R : ℤ) - y - i + l) * p + σ :=
        add_nonneg (mul_nonneg gap pz.le) (Int.natCast_nonneg _)
      refine ⟨(((R : ℤ) - y - i + l) * p + σ).toNat, ?_, Int.toNat_of_nonneg nn⟩
      have : ((y * p + (i * p + τ) + (((R : ℤ) - y - i + l) * p + σ).toNat : ℕ) : ℤ)
          = ((R * p + (n + v) : ℕ) : ℤ) := by
        push_cast [Int.toNat_of_nonneg nn]
        linear_combination -split
      exact_mod_cast this
    have pb : ¬p ∣ i * p + τ := fun dv => by
      have := Nat.le_of_dvd τ0 ((Nat.dvd_add_right (dvd_mul_left _ _)).1 dv)
      omega
    have pc : ¬p ∣ c := fun dv => by
      have dv' : (p : ℤ) ∣ (σ : ℤ) := by
        have c' : (p : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.2 dv
        rw [cz] at c'
        exact (Int.dvd_add_right (dvd_mul_left _ _)).1 c'
      have := Nat.le_of_dvd σ0 (Int.natCast_dvd_natCast.1 dv')
      omega
    have yN : y * p ≤ N := by
      have := Nat.mul_le_mul_right p yR.le
      omega
    have cN : c ≤ N := by
      have := (Int.le_ediv_iff_mul_le pz).1 gap'
      have : (c : ℤ) ≤ N := by
        rw [cz]
        omega
      exact_mod_cast this
    have e := regular_equation H mR NR d.γp yR.le d.grid hpriv total pb pc yN bN cN
    rw [charge_read NR cycle bN yR.le ?_] at e
    · rwa [value y (by omega) yR]
    · have := mul_le_mul_of_nonneg_right iB pz.le
      omega
  have anchor_charge : phaseCharge X f R γ v (R - Q / p) (τ : ZMod p) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have um := mem_Ioc.1 hu
    have qp : Q / p * p = Q := Nat.div_mul_cancel pQ
    have e1 : (R - Q / p) * p = m - Q := by rw [Nat.sub_mul, qp, ← mR]
    unfold postCoeff
    rw [e1, ite_eq_left (by omega), show R * p + u - (m - Q) = Q + u by omega,
      d.norm u um.1 um.2, zero_mul]
  have res := single_layer_regular (R := R) (q := Q / p) (len := (hi - lo + 1).toNat) (lo := lo)
    (leadScore h m p) (fun y => phaseCharge X f R γ v y (τ : ZMod p)) (table Y n v p τ 0) R3 q0
    large (by omega) skew below anchor anchor_charge interior gen equation
  exact ⟨fun i il iu => res.1 i il (by omega), res.2⟩

/-- **The charges vanish on every phase**: the two omitted phases by reflection and zero mean. -/
theorem phaseCharge_eq_zero [NeZero p] (H : ArrayFacts N m n (ent h.xM) X Y) {R γ v y : ℕ}
    {f : ℕ → ZMod p → HField} (NR : N = R * p + γ) (nN : n ≤ N) (pn : p ≤ n)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (off : ∀ x : ZMod p, x ≠ 0 → x ≠ ((n + v : ℕ) : ZMod p) → phaseCharge X f R γ v y x = 0) :
    ∀ x, phaseCharge X f R γ v y x = 0 := by
  -- reflection of a completed cycle, read at a representative in `[j, j + p)`
  have reflect : ∀ j < v, ∀ x : ZMod p, f j (((n + j : ℕ) : ZMod p) - x) = -f j x := by
    intro j jv x
    set x₀ := j + (x - (j : ZMod p)).val with hx
    have lt : (x - (j : ZMod p)).val < p := ZMod.val_lt _
    have cx : (x₀ : ZMod p) = x := by
      rw [hx, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have a := cycle j jv (x₀ : ℤ) (by omega) (by omega)
    have b := cycle j jv ((n : ℤ) + j - x₀) (by omega) (by omega)
    rw [cycleY_skew H, a] at b
    push_cast [cx] at b ⊢
    exact b.symm
  have mean : ∑ x, phaseCharge X f R γ v y x = 0 := by
    unfold phaseCharge
    rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    have shift : ∑ x : ZMod p, f (v - u) (x - u) = ∑ x, f (v - u) x :=
      Equiv.sum_comp (Equiv.subRight (u : ZMod p)) (f (v - u))
    rw [shift, sub_self, mul_zero]
  have refl : ∀ x, phaseCharge X f R γ v y (((n + v : ℕ) : ZMod p) - x)
      = phaseCharge X f R γ v y x := by
    intro x
    refine sum_congr rfl fun u hu => ?_
    have um := mem_Ioc.1 hu
    congr 1
    have c : ((v - u : ℕ) : ZMod p) = v - u := Nat.cast_sub um.2
    have e₁ : ((n + v : ℕ) : ZMod p) - x = ((n + (v - u) : ℕ) : ZMod p) - (x - u) := by
      push_cast [c]
      ring
    have e₂ : ((n + v : ℕ) : ZMod p) - x - u = ((n + (v - u) : ℕ) : ZMod p) - x := by
      push_cast [c]
      ring
    rw [e₂, e₁, reflect _ (show v - u < v by omega), reflect _ (show v - u < v by omega)]
    ring
  exact congrFun (charge_eq_zero (phaseCharge X f R γ v y) _ refl mean off)

/-- **The regular charges at `y ≥ 2` vanish on every phase.** -/
theorem charges_vanish (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ v y : ℕ} {f : ℕ → ZMod p → HField}
    (d : SingleData X N m n Q p R γ v) (hpriv : PrivateVanish X Y N n R p γ v)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0)
    (y2 : 2 ≤ y) (yR : y < R) : ∀ x, phaseCharge X f R γ v y x = 0 := by
  have p0 := LD.p_pos
  have : NeZero p := ⟨p0.ne'⟩
  have H := arrayFacts data pre
  have mn := d.mn
  have pm : p ≤ m := by omega
  refine phaseCharge_eq_zero H d.NR d.nN (by omega) cycle fun x x0 xt => ?_
  set τ := x.val with hτ
  set σ := (((n + v : ℕ) : ZMod p) - x).val with hσ
  have cτ : (τ : ZMod p) = x := ZMod.natCast_zmod_val _
  have cσ : (σ : ZMod p) = ((n + v : ℕ) : ZMod p) - x := ZMod.natCast_zmod_val _
  have τ0 : 0 < τ := Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c)
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun c =>
    xt (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 c)).symm
  have dv : (p : ℤ) ∣ (n : ℤ) + v - τ - σ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [cτ, cσ]
    ring
  obtain ⟨l, hl⟩ := dv
  have res := single_layer_regular_arrays (l := l) data LD pQ low pre d
    (by linear_combination hl) τ0 (ZMod.val_lt _) σ0 (ZMod.val_lt _) hpriv cycle interior
  rw [← cτ]
  exact res.2 y y2 yR

/-- **The mixed lists of a single visible layer, from the arrays**: at `p ∤ n + v` the list
`U_j = Y_{j p, n + v - j p}` is constant on `[1, R]`. -/
theorem single_layer_mixed_arrays (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ v : ℕ} {f : ℕ → ZMod p → HField}
    (d : SingleData X N m n Q p R γ v) (pk : ¬p ∣ n + v)
    (hpriv : PrivateVanish X Y N n R p γ v)
    (cycle : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0)
    (hlag : ∀ u, γ < u → u ≤ v → X (R * p) u = 0 ∧ (1 < Q / p → X p (R * p + u - p) = 0)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ R → table Y n v p 0 0 j = table Y n v p 0 0 R := by
  have H := arrayFacts data pre
  have p0 := LD.p_pos
  have nN := d.nN
  have NR := d.NR
  have mR := d.mR
  have mn := d.mn
  have γp := d.γp
  have vp := d.v_lt
  have pm : p ≤ m := by omega
  have mN : m ≤ N := by omega
  obtain ⟨q0, large, R3, skew, below, anchor, gen, value⟩ :=
    leading_list data LD pQ low mN pre mR
  -- the score at every argument of `[1, R]`
  have score_at : ∀ y, 1 ≤ y → y ≤ R → leadScore h m p y = X (y * p) ((R - y) * p) := by
    intro y y1 yR
    rcases eq_or_lt_of_le yR with rfl | yR
    · have z : leadScore h m p y = 0 := by_contra fun ne => by
        have := (below y ne).2.1
        omega
      rw [z, Nat.sub_self, zero_mul, H.X_skew, H.X_row, neg_zero]
    · exact value y (by omega) yR
  have zero : ∀ y, 1 ≤ y → y ≤ R → (Q / p = 1 → 2 ≤ y) → phaseCharge X f R γ v y 0 = 0 := by
    intro y y1 yR om
    rcases eq_or_lt_of_le yR with rfl | yR
    · refine sum_eq_zero fun u hu => ?_
      have um := mem_Ioc.1 hu
      unfold postCoeff
      rw [ite_eq_left (by omega), show y * p + u - y * p = u by omega, (hlag u um.1 um.2).1,
        zero_mul]
    rcases eq_or_lt_of_le y1 with rfl | y2
    · have q1 : 1 < Q / p := by
        by_contra c
        have := om (by omega)
        omega
      refine sum_eq_zero fun u hu => ?_
      have um := mem_Ioc.1 hu
      have : p ≤ R * p := Nat.le_mul_of_pos_left _ (by omega)
      unfold postCoeff
      rw [one_mul, ite_eq_left (by omega), (hlag u um.1 um.2).2 q1, zero_mul]
    · exact charges_vanish data LD pQ low pre d hpriv cycle interior y2 yR 0
  -- the charge of a grid argument against a grid argument
  have read : ∀ y i : ℕ, y ≤ R → i ≤ R → R + 1 ≤ i + y →
      History.charge X Y n R p γ v (y * p) (i * p) = phaseCharge X f R γ v y 0 := by
    intro y i yR iR sum
    refine sum_congr rfl fun u hu => ?_
    have um := mem_Ioc.1 hu
    have yz : (y : ℤ) * p ≤ R * p := by exact_mod_cast Nat.mul_le_mul_right p yR
    have iz : (i : ℤ) * p ≤ R * p := by exact_mod_cast Nat.mul_le_mul_right p iR
    have syz : (R : ℤ) * p + p ≤ i * p + y * p := by
      have := Nat.mul_le_mul_right p sum
      rw [add_mul, one_mul, add_mul] at this
      exact_mod_cast this
    have iN : (i : ℤ) * p ≤ N := by
      have := Nat.mul_le_mul_right p iR
      have : i * p ≤ N := by omega
      exact_mod_cast this
    have pos : (0 : ℤ) ≤ i * p := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have c₂ : ((y * p : ℕ) : ℤ) = y * p := Nat.cast_mul _ _
    have e₁ := cycle (v - u) (by omega) ((i : ℤ) * p) (by omega) (by omega)
    have e₂ := cycle (v - u) (by omega)
      ((i : ℤ) * p + (y * p : ℕ) - R * p - u) (by omega) (by omega)
    rw [e₁, e₂]
    congr 3 <;> simp
  set U : ℕ → HField := fun j => table Y n v p 0 0 j with hU
  have equation : ∀ i y, 1 ≤ i → i ≤ R → 1 ≤ y → y ≤ R → R + 1 ≤ i + y →
      (Q / p = 1 → 2 ≤ i ∧ 2 ≤ y) →
      leadScore h m p y * (U i - U (i + y - R)) + leadScore h m p i * (U y - U (i + y - R))
        = 0 := by
    intro i y i1 iR y1 yR sum om
    set z := i + y - R with hz
    have zR : z * p ≤ R * p := Nat.mul_le_mul_right p (by omega)
    have z1 : p ≤ z * p := Nat.le_mul_of_pos_left _ (by omega)
    set c := n + v - z * p with hc
    have yN : y * p ≤ N := by
      have := Nat.mul_le_mul_right p yR
      omega
    have iN : i * p ≤ N := by
      have := Nat.mul_le_mul_right p iR
      omega
    have cN : c ≤ N := by omega
    have total : y * p + i * p + c = R * p + (n + v) := by
      have : y * p + i * p = R * p + z * p := by
        rw [← add_mul, ← add_mul]
        congr 1
        omega
      omega
    have pc : ¬p ∣ c := fun dv => pk (by
      have := Nat.dvd_add dv (dvd_mul_left p z)
      rwa [show c + z * p = n + v by omega] at this)
    have e := legTerm_sum H yN iN cN
    have ci : ((i * p : ℕ) : ℤ) = i * p := Nat.cast_mul _ _
    have cy : ((y * p : ℕ) : ℤ) = y * p := Nat.cast_mul _ _
    have swap : legTerm X Y (i * p) c (y * p) = legTerm X Y (i * p) (y * p) c := by
      unfold legTerm
      rw [add_comm]
    rw [swap, legTerm_eq H (γ := γ) total,
      legTerm_eq H (γ := γ) (show i * p + y * p + c = R * p + (n + v) by omega),
      legTerm_private H (show c + y * p + i * p = R * p + (n + v) by omega) d.grid pc,
      hpriv _ _ pc cN yN (by omega) (by omega),
      direct_part H mR NR γp yR d.grid, direct_part H mR NR γp yR d.grid,
      direct_part H mR NR γp iR d.grid, direct_part H mR NR γp iR d.grid, ci, cy,
      read y i yR iR sum, read i y iR yR (by omega),
      zero y y1 yR (fun q => (om q).2), zero i i1 iR (fun q => (om q).1),
      ← score_at y y1 yR, ← score_at i i1 iR] at e
    have cz : (c : ℤ) = n + v - z * p := by
      rw [hc, Nat.cast_sub (by omega)]
      push_cast
      ring
    have zz : (z : ℤ) = i + y - R := by omega
    have first : ∀ y i : ℕ, (z : ℤ) = i + y - R →
        atZ Y ((i : ℤ) * p - ((R : ℤ) - y) * p) c = U z := by
      intro y i zz
      simp only [hU, table]
      rw [cz]
      push_cast
      rw [zz]
      congr 1 <;> ring
    have second : ∀ y i : ℕ, (z : ℤ) = i + y - R →
        atZ Y ((c : ℤ) - ((R : ℤ) - y) * p) ((i : ℤ) * p) = -U i := by
      intro y i zz
      rw [atZ_skew H]
      simp only [hU, table]
      rw [cz]
      push_cast
      rw [zz]
      congr 2; ring
    rw [first y i zz, second y i zz, first i y (by omega), second i y (by omega)] at e
    linear_combination -e
  exact single_layer_mixed (R := R) (q := Q / p) (leadScore h m p) U R3 skew
    (fun y ne => ⟨(below y ne).1, (below y ne).2.1⟩) anchor gen equation

/-- **The restricted stop.**  `d` divides `g`, and `g` preserves every grade below `g`: there is
`b` between them whose shift preserves every grade below it, and no smaller multiple of `d`
dividing `b` does. -/
theorem exists_stop {K : Type*} {p d g : ℕ} (f : ℕ → ZMod p → K) (dg : d ∣ g)
    (keep : ∀ j < g, Function.Periodic (f j) (g : ZMod p)) :
    ∃ b, d ∣ b ∧ b ∣ g ∧ (∀ j < b, Function.Periodic (f j) (b : ZMod p)) ∧
      ∀ c, d ∣ c → c ∣ b → c < b → ∃ j < c, ¬Function.Periodic (f j) (c : ZMod p) := by
  classical
  have ex : ∃ b, d ∣ b ∧ b ∣ g ∧ ∀ j < b, Function.Periodic (f j) (b : ZMod p) :=
    ⟨g, dg, dvd_rfl, keep⟩
  obtain ⟨db, bg, per⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, db, bg, per, fun c dc cb lt => ?_⟩
  by_contra none
  push Not at none
  exact Nat.find_min ex lt ⟨dc, cb.trans bg, none⟩

/-- **The cap at the argument `1`** lies at or above the stop `b`. -/
theorem single_layer_cap (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l₀ W') (pQ : p ∣ Q) (low : 2 * Q + p ≤ m)
    (pre : Prepared h m Q p X Y) {R γ b d : ℕ} {f : ℕ → ZMod p → HField}
    (dat : ∀ v < b, SingleData X N m n Q p R γ v) (bp : b ∣ p) (blt : b < p)
    (hpriv : ∀ v < b, PrivateVanish X Y N n R p γ v)
    (cycle : ∀ j < b, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (interior : Q / p = 1 ∨ ∃ y, Q / p < y ∧ y < R - Q / p ∧ leadScore h m p y ≠ 0)
    (db : d ∣ b) (stop : ∀ j < b, Function.Periodic (f j) (b : ZMod p))
    (least : ∀ u : ℕ, Function.Periodic (f 0) (u : ZMod p) → d ∣ u)
    (grow : ∀ c, d ∣ c → c ∣ b → c < b → ∃ j < c, ¬Function.Periodic (f j) (c : ZMod p)) :
    ∀ u, γ < u → u < b → X p (R * p + u - p) = 0 := by
  have H := arrayFacts data pre
  have p0 := LD.p_pos
  have : NeZero p := ⟨p0.ne'⟩
  have two : 2 * b ≤ p := by
    obtain ⟨k, hk⟩ := bp
    have k2 : 2 ≤ k := by
      by_contra c
      have := Nat.mul_le_mul_left b (show k ≤ 1 by omega)
      omega
    have := Nat.mul_le_mul_left b k2
    omega
  -- the charge of the argument `1` vanishes at every grade below `b`
  have zero : ∀ v < b, ∀ x, phaseCharge X f R γ v 1 x = 0 := by
    intro v vb
    have d' := dat v vb
    have mn := d'.mn
    have mR := d'.mR
    have nN := d'.nN
    have NR := d'.NR
    have γp := d'.γp
    have mN : m ≤ N := by omega
    have pm : p ≤ m := by omega
    obtain ⟨-, large, R3, -, -, -, -, value⟩ := leading_list data LD pQ low mN pre mR
    have cyc : ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - ((N : ℤ) - n)) ≤ x →
        x ≤ max (N : ℤ) (n + j) → cycleY Y n j x = f j x :=
      fun j jv => cycle j (lt_trans jv vb)
    have periodic : Function.Periodic (phaseCharge X f R γ v 1) (b : ZMod p) := by
      intro x
      refine sum_congr rfl fun u hu => ?_
      have um := mem_Ioc.1 hu
      have per := stop (v - u) (by omega)
      rw [per x, add_sub_right_comm, per (x - u)]
    -- a list of length at least `R` kills the charge at its phase
    have long : ∀ (τ σ : ℕ) (l : ℤ), (n : ℤ) + v = l * p + τ + σ → 0 < τ → τ < p → 0 < σ →
        σ < p → ¬(γ < τ ∧ γ < σ ∧ (τ : ℤ) + σ = γ + v - ((N : ℤ) - n)) →
        phaseCharge X f R γ v 1 (τ : ZMod p) = 0 := by
      intro τ σ l split τ0 τp σ0 σp notshort
      have res := single_layer_regular_arrays (l := l) data LD pQ low pre d' split τ0 τp σ0 σp
        (hpriv v vb) cyc interior
      have S := split_of d' split τ0 τp σ0 σp
      have bounds := regular_bounds S
      have len := S.length
      rw [show (n : ℤ) + ((N : ℤ) - n) = N by ring] at bounds len
      set lo := l - ((N : ℤ) - σ) / p with hlo
      set hi := ((N : ℤ) - τ) / p with hhi
      have lenR : (R : ℤ) ≤ hi - lo + 1 := by
        by_contra c
        have e1 := len.2 (by have := len.1; omega)
        exact notshort ⟨by omega, by omega, e1.2.2⟩
      obtain ⟨lo1, lo2, hil, -⟩ := bounds
      have pz : (0 : ℤ) < p := by exact_mod_cast p0
      obtain ⟨i, hi'⟩ : ∃ i : ℕ, (i : ℤ) = lo + R - 1 :=
        ⟨(lo + R - 1).toNat, Int.toNat_of_nonneg (by omega)⟩
      have ihi : (i : ℤ) ≤ hi := by omega
      have bN : i * p + τ ≤ N := by
        have := (Int.le_ediv_iff_mul_le pz).1 (hhi ▸ ihi)
        have : ((i * p + τ : ℕ) : ℤ) ≤ N := by
          push_cast
          omega
        exact_mod_cast this
      have gap : 0 ≤ (R : ℤ) - 1 - i + l := by omega
      have gap' : (R : ℤ) - 1 - i + l ≤ ((N : ℤ) - σ) / p := by omega
      obtain ⟨c, total, cz⟩ : ∃ c : ℕ, 1 * p + (i * p + τ) + c = R * p + (n + v) ∧
          (c : ℤ) = ((R : ℤ) - 1 - i + l) * p + σ := by
        have nn : 0 ≤ ((R : ℤ) - 1 - i + l) * p + σ :=
          add_nonneg (mul_nonneg gap pz.le) (Int.natCast_nonneg _)
        refine ⟨(((R : ℤ) - 1 - i + l) * p + σ).toNat, ?_, Int.toNat_of_nonneg nn⟩
        have : ((1 * p + (i * p + τ) + (((R : ℤ) - 1 - i + l) * p + σ).toNat : ℕ) : ℤ)
            = ((R * p + (n + v) : ℕ) : ℤ) := by
          push_cast [Int.toNat_of_nonneg nn]
          linear_combination -split
        exact_mod_cast this
      have pb : ¬p ∣ i * p + τ := fun dv => by
        have := Nat.le_of_dvd τ0 ((Nat.dvd_add_right (dvd_mul_left _ _)).1 dv)
        omega
      have pc : ¬p ∣ c := fun dv => by
        have dv' : (p : ℤ) ∣ (σ : ℤ) := by
          have c' : (p : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.2 dv
          rw [cz] at c'
          exact (Int.dvd_add_right (dvd_mul_left _ _)).1 c'
        have := Nat.le_of_dvd σ0 (Int.natCast_dvd_natCast.1 dv')
        omega
      have yN : 1 * p ≤ N := by omega
      have cN : c ≤ N := by
        have := (Int.le_ediv_iff_mul_le pz).1 gap'
        have : (c : ℤ) ≤ N := by
          rw [cz]
          omega
        exact_mod_cast this
      have e := regular_equation H mR NR γp (show 1 ≤ R by omega) d'.grid (hpriv v vb) total pb pc
        yN bN cN
      have lo_low : (v : ℤ) - ((N : ℤ) - n) ≤ lo * p + τ := by
        have lo_mul : (lo : ℤ) * p = n + v - τ - σ - (((N : ℤ) - σ) / p) * p := by
          rw [hlo]
          linear_combination -split
        have := Int.ediv_mul_le ((N : ℤ) - σ) pz.ne'
        omega
      rw [charge_read (y := 1) NR cyc bN (by omega) (by
          rw [show (i : ℤ) + (1 : ℕ) - R = lo by omega]
          exact lo_low),
        show (i : ℤ) + (1 : ℕ) - R = lo by omega, res.1 (i : ℤ) (by omega) ihi, sub_self,
        mul_zero, zero_add] at e
      exact e
    refine phaseCharge_eq_zero H NR nN (by omega) cyc fun x x0 xt => ?_
    set τ := x.val with hτ
    set σ := (((n + v : ℕ) : ZMod p) - x).val with hσ
    have cτ : (τ : ZMod p) = x := ZMod.natCast_zmod_val _
    have cσ : (σ : ZMod p) = ((n + v : ℕ) : ZMod p) - x := ZMod.natCast_zmod_val _
    have τ0 : 0 < τ := Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c)
    have σ0 : 0 < σ := Nat.pos_of_ne_zero fun c =>
      xt (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 c)).symm
    have τp : τ < p := ZMod.val_lt _
    have σp : σ < p := ZMod.val_lt _
    have dv : (p : ℤ) ∣ (n : ℤ) + v - τ - σ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [cτ, cσ]
      ring
    obtain ⟨l, hl⟩ := dv
    have split : (n : ℤ) + v = l * p + τ + σ := by linear_combination hl
    rw [← cτ]
    by_cases short : γ < τ ∧ γ < σ ∧ (τ : ℤ) + σ = γ + v - ((N : ℤ) - n)
    swap
    · exact long τ σ l split τ0 τp σ0 σp short
    -- the short split: move both phases by `b`
    obtain ⟨s1, s2, s3⟩ := short
    have τb : τ < b := by omega
    have σb : σ < b := by omega
    have shifted := long (τ + b) (σ + (p - b)) (l - 1) (by
      push_cast [Nat.cast_sub blt.le]
      linear_combination split) (by omega) (by omega) (by omega) (by omega)
      (fun c => by
        have := c.2.2
        push_cast [Nat.cast_sub blt.le] at this
        omega)
    rw [Nat.cast_add, periodic] at shifted
    exact shifted
  -- every surviving cost preserves the grades below `b - u`
  intro u γu ub
  by_contra ne
  set C : ℕ → HField := fun u => if γ < u then postCoeff X R p u p else 0 with hC
  have d0 := dat u ub
  have mR := d0.mR
  have mn := d0.mn
  have pR : p ≤ R * p := by omega
  have Cu : C u ≠ 0 := by
    simp only [hC, ite_eq_left γu, postCoeff]
    rwa [ite_eq_left (by omega)]
  have preserves : ∀ j, u + j ≤ b - 1 → Function.Periodic (f j) (u : ZMod p) := by
    intro j uj
    have key : ∀ x, f j (x + ((p : ZMod p) - u)) = f j x := by
      intro x
      have e := charge_preserves C f p γ (b - 1) (fun u le => ite_eq_right (by omega))
        (fun v vb x => ?_) uj x
      · exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left Cu)
      have z := zero v (by omega) x
      unfold phaseCharge at z
      refine Eq.trans (sum_congr rfl fun w hw => ?_) z
      have wm := mem_Ioc.1 hw
      simp only [hC, ite_eq_left wm.1, one_mul, ZMod.natCast_self, add_zero]
    have neg : Function.Periodic (f j) (-(u : ZMod p)) := fun x => by
      have := key x
      rwa [ZMod.natCast_self, zero_sub] at this
    simpa using neg.neg
  have u0 : 0 < u := by omega
  have du : d ∣ u := least u (preserves 0 (by omega))
  set c := Nat.gcd u b with hc
  have cu : c ∣ u := Nat.gcd_dvd_left _ _
  have cb : c ∣ b := Nat.gcd_dvd_right _ _
  have clt : c < b := lt_of_le_of_lt (Nat.le_of_dvd u0 cu) ub
  obtain ⟨j, jc, nper⟩ := grow c (Nat.dvd_gcd du db) cb clt
  have room : u + c ≤ b := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub cb cu)
    omega
  refine nper ?_
  have pu := preserves j (by omega)
  have pb := stop j (by omega)
  have bez : (c : ZMod p) = (Nat.gcdA u b : ZMod p) * u + (Nat.gcdB u b : ZMod p) * b := by
    have := congrArg (Int.cast : ℤ → ZMod p) (Nat.gcd_eq_gcd_ab u b)
    push_cast at this
    rw [hc, this]
    ring
  rw [bez]
  have a := pu.int_mul (Nat.gcdA u b)
  have b' := pb.int_mul (Nat.gcdB u b)
  exact a.add_period b'

end SkewExistenceAyb.Wrapped
