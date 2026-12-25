/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowGridCharges

/-!
# `subsec:lag-row`: the genuine simultaneous list

The fitted cycles `f` are read on the arrays only away from the simultaneous grid pairs, and are
completed by zero there.  The regular test at a grid argument then has the separate term
`J_y ΔW` of `eq:short-joint`, with `J_y = Y_{ys,(R-y)s}` and `W(x) = X_{x, Rs+u-x}` on the true
positions, zero on the negative pads.  No simultaneous entry is replaced by a cycle value.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- The fitted cycles of the grades below `v`, read on the true positions away from the
simultaneous grid pairs. -/
def OffJoint (Y : ℕ → ℕ → HField) (N n R e v : ℕ) {s : ℕ} (f : ℕ → ZMod s → HField) : Prop :=
  ∀ j < v, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
    ((x : ZMod s) ≠ 0 ∨ n + j ≠ R * s) → cycleY Y n j x = f j x

/-- The simultaneous residue of a cycle is completed by zero. -/
def ZeroCompleted (n R : ℕ) {s : ℕ} (f : ℕ → ZMod s → HField) : Prop :=
  ∀ j, n + j = R * s → f j 0 = 0

/-- `W` at the total `R s + u`: the post coefficient, on every integer position. -/
theorem postCoeff_eq_cycle (R s u I : ℕ) :
    postCoeff X R s u I = cycleY X (R * s) u I := by
  have cast : ((R * s : ℕ) : ℤ) = R * s := Nat.cast_mul _ _
  unfold postCoeff cycleY atZ
  split_ifs with fit pad pad
  · rw [Int.toNat_natCast, show (((R * s : ℕ) : ℤ) + u - I).toNat = R * s + u - I by omega]
  · omega
  · omega
  · rfl

theorem cycleX_skew (H : ArrayFacts N m n (ent h.xM) X Y) (T u : ℕ) (x : ℤ) :
    cycleY X T u ((T : ℤ) + u - x) = -cycleY X T u x := by
  unfold cycleY atZ
  rw [show (T : ℤ) + u - ((T : ℤ) + u - x) = x by ring]
  by_cases c : 0 ≤ x ∧ 0 ≤ (T : ℤ) + u - x
  · rw [ite_eq_left c, ite_eq_left c.symm, H.X_skew]
  · rw [ite_eq_right c, ite_eq_right fun d => c d.symm, neg_zero]

/-- A charge of any leg against a private argument with private third argument never reads a
simultaneous pair at an unfitted grade: its completed value is the actual one, provided no cost
reads the simultaneous grade, or the argument is read at cost `u` only away from the list. -/
theorem charge_eq_cycleCharge_regular {R s γ e v I x c : ℕ} [NeZero s]
    (NR : N = R * s + γ) (nN : n + e = N)
    (total : I + x + c = R * s + (n + v))
    (px : ¬s ∣ x) (pc : ¬s ∣ c) (IN : I ≤ N) (xN : x ≤ N) (cN : c ≤ N)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) :
    charge X Y n R s γ v I x = cycleCharge (postCoeff X R s) f γ v I (x : ZMod s) := by
  have pair : ∀ u ∈ Ioc γ v,
      cycleY Y n (v - u) (x : ℤ) - f (v - u) ((x : ℤ) : ZMod s) =
        cycleY Y n (v - u) ((x : ℤ) + I - R * s - u) -
          f (v - u) (((x : ℤ) : ZMod s) + I - u) := by
    intro u hu
    have um := mem_Ioc.1 hu
    have uj : v - u < v := by omega
    have first := read (v - u) uj (x : ℤ) (by omega) (by omega) (Or.inl (by
      rw [Int.cast_natCast]
      exact fun z => px ((ZMod.natCast_eq_zero_iff x s).1 z)))
    have other := read (v - u) uj ((x : ℤ) + I - R * s - u) (by omega) (by omega) (by
      by_cases j : n + (v - u) = R * s
      swap
      · exact Or.inr j
      refine Or.inl fun z => pc ((ZMod.natCast_eq_zero_iff c s).1 ?_)
      have t := congrArg (Nat.cast : ℕ → ZMod s) total
      have j' := congrArg (Nat.cast : ℕ → ZMod s) j
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub um.2, ZMod.natCast_self, mul_zero,
        zero_add] at t j'
      push_cast [ZMod.natCast_self] at z
      linear_combination t + j' - z)
    have cast : (((x : ℤ) + I - R * s - u : ℤ) : ZMod s) = ((x : ℤ) : ZMod s) + I - u := by simp
    rw [first, other, cast, sub_self, sub_self]
  have e := grid_charge_of_paired_reads (X := X) f (x : ℤ) pair
  simpa only [Int.cast_natCast] using e

/-- The reflection of the completed cycles, the simultaneous residue included. -/
theorem offJoint_reflect (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v j : ℕ} [NeZero s] (large : 2 ≤ R) (es : e < s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (jv : j < v) (z : ZMod s) : f j ((n : ZMod s) + j - z) = -f j z := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have twoR : 2 * s ≤ R * s := Nat.mul_le_mul_right s large
  by_cases joint : z = 0 ∧ n + j = R * s
  · obtain ⟨z0, total⟩ := joint
    have c : (n : ZMod s) + j = 0 := by
      have t := congrArg (Nat.cast : ℕ → ZMod s) total
      simpa using t
    rw [z0, c, sub_zero, zero j total, neg_zero]
  have lt : z.val < s := ZMod.val_lt _
  -- a representative in `[0, s)`; its mirror is on the true positions
  have other : (z ≠ 0 ∨ n + j ≠ R * s) := by
    by_cases z0 : z = 0
    · exact Or.inr fun t => joint ⟨z0, t⟩
    · exact Or.inl z0
  have a := read j jv (z.val : ℤ) (by omega) (by omega) (by simpa using other)
  have b := read j jv ((n : ℤ) + j - z.val) (by omega) (by omega) (by
    by_cases total : n + j = R * s
    swap
    · exact Or.inr total
    have c : (n : ZMod s) + j = 0 := by
      have t := congrArg (Nat.cast : ℕ → ZMod s) total
      simpa using t
    refine Or.inl ?_
    push_cast [ZMod.natCast_zmod_val]
    rw [c, zero_sub, neg_ne_zero]
    exact other.resolve_right (not_not.2 total))
  rw [cycleY_skew H, a] at b
  simpa using b.symm

/-- A charge of grade `w ≤ v` reads only the profiles below `v`. -/
theorem cycleCharge_congr {K : Type*} [Field K] [CharZero K] {s : ℕ} (C : ℕ → ℕ → K)
    {f f' : ℕ → ZMod s → K} {γ v w : ℕ} (wv : w ≤ v) (eq : ∀ j < v, f' j = f j) (I : ℕ)
    (x : ZMod s) : cycleCharge C f' γ w I x = cycleCharge C f γ w I x := by
  refine sum_congr rfl fun u hu => ?_
  have um := mem_Ioc.1 hu
  rw [eq (w - u) (by omega)]

/-- **The three private legs with a genuine simultaneous list.**  As `private_charges_vanish`,
with the cycles of the grades below `κ + β` only, read away from the simultaneous pairs: no
reading of three private legs touches that list. -/
theorem private_charge_offJoint (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g β : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ) (βg : β < g)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J ≤ R * s + (κ + β) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (period : ∀ j < β, ∀ x, f j (x + g) = f j x)
    (read : OffJoint Y N n R e (κ + β) f) (zero : ZeroCompleted n R f)
    {I : ℕ} (priv : ¬s ∣ I) (IN : I ≤ N) (x : ZMod s) :
    cycleCharge (postCoeff X R s) f γ (κ + β) I x = 0 := by
  have g0 : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) βg
  have gκ' : g ≤ κ := Nat.le_of_dvd (by omega) gκ
  have vs : κ + β < s := by omega
  have R5 : 5 * s ≤ R * s := Nat.mul_le_mul_right s large
  -- the profiles from the tested grade on are never read; complete them by zero
  set f' : ℕ → ZMod s → HField := fun j => if j < κ + β then f j else 0 with hf'
  have eq : ∀ j < κ + β, f' j = f j := fun j jv => ite_eq_left jv
  have read' : OffJoint Y N n R e (κ + β) f' := fun j jv x lo hi off => by
    rw [eq j jv]
    exact read j jv x lo hi off
  have zero' : ZeroCompleted n R f' := fun j total => by
    simp only [hf']
    split_ifs
    · exact zero j total
    · rfl
  have charge_read : ∀ I x c : ℕ, I ≤ N → x ≤ N → c ≤ N → ¬s ∣ x → ¬s ∣ c →
      I + x + c = R * s + (n + (κ + β)) →
      charge X Y n R s γ (κ + β) I x
        = cycleCharge (postCoeff X R s) f' γ (κ + β) I (x : ZMod s) :=
    fun I x c IN xN cN px pc total =>
      charge_eq_cycleCharge_regular NR nN total px pc IN xN cN f' read'
  have P : PrivateSpan (postCoeff X R s) f' R γ e κ g β := by
    refine
      { large := large, γs := γs, es := es, gs := gs, gκ := gκ, sum_le := sum_le, γκ := γκ
        βg := βg
        period := fun j jβ x => by rw [eq j (by omega)]; exact period j jβ x
        skew := fun u _ I J IJ => ?_
        rows := fun u hu I pI Il => ?_
        low := fun u hu uκ I pI Il ne => ?_
        reflect := fun j jv y => ?_
        triple := fun I₁ I₂ I₃ p1 p2 p3 n1 n2 n3 sum => ?_ }
    · unfold postCoeff
      rw [ite_eq_left (show I ≤ R * s + u by omega), ite_eq_left (show J ≤ R * s + u by omega),
        show R * s + u - I = J by omega, show R * s + u - J = I by omega, H.X_skew]
    · have um := mem_Ioc.1 hu
      unfold postCoeff
      rw [ite_eq_left (show I ≤ R * s + u by omega)]
      exact rows _ _ pI Il (by omega) (by omega)
    · have um := mem_Ioc.1 hu
      unfold postCoeff at ne
      split_ifs at ne with le
      swap
      · exact absurd rfl ne
      rcases low I (R * s + u - I) pI (by omega) (by omega) (by omega) ne with d | ⟨d, gI⟩
      · left
        have z := (ZMod.natCast_eq_zero_iff _ _).2 d
        rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
          zero_add, sub_eq_zero] at z
        exact z.symm
      · exact Or.inr ⟨by omega, gI⟩
    · by_cases jlt : j < κ + β
      swap
      · simp only [hf', ite_eq_right jlt, Pi.zero_apply, neg_zero]
      have r := offJoint_reflect H (by omega) es NR nN f' read' zero' jlt y
      have c : (n : ZMod s) = (γ : ZMod s) - e := by
        have z : ((n + e : ℕ) : ZMod s) = ((R * s + γ : ℕ) : ZMod s) := by rw [nN, NR]
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at z
        linear_combination z
      rwa [c] at r
    · have e := charge_sum_private (γ := γ) (v := κ + β) H (R := R) (s := s) (a := I₁) (b := I₂)
        (c := I₃) (by omega) grid p1 p2 p3 (by omega) (by omega) (by omega)
      rwa [charge_read I₁ I₂ I₃ (by omega) (by omega) (by omega) p2 p3 (by omega),
        charge_read I₂ I₃ I₁ (by omega) (by omega) (by omega) p3 p1 (by omega),
        charge_read I₃ I₁ I₂ (by omega) (by omega) (by omega) p1 p2 (by omega)] at e
  rw [← cycleCharge_congr (postCoeff X R s) le_rfl eq]
  exact P.private_charge_zero priv (NR ▸ IN) x

/-- The two direct products of a regular split against a grid argument are the difference of the
two true end positions of the profile of grade `v`; a product which does not fit is the actual zero
of a negative pad. -/
theorem grid_direct_pads (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s v y b c : ℕ} (yR : y ≤ R) (total : y * s + b + c = R * s + (n + v)) :
    ((if (R - y) * s ≤ b then X (y * s) ((R - y) * s) * Y (b - (R - y) * s) c else 0) +
        (if (R - y) * s ≤ c then X (y * s) ((R - y) * s) * Y (c - (R - y) * s) b else 0))
      = X (y * s) ((R - y) * s) *
        (cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) - cycleY Y n v (b : ℤ)) := by
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have first : (if (R - y) * s ≤ b then
        X (y * s) ((R - y) * s) * Y (b - (R - y) * s) c else 0)
      = X (y * s) ((R - y) * s) * cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)) := by
    have other : (n : ℤ) + v - ((b : ℤ) - ((R - y) * s : ℕ)) = c := by omega
    unfold cycleY atZ
    rw [other]
    split_ifs with fit pad pad
    · rw [show ((b : ℤ) - ((R - y) * s : ℕ)).toNat = b - (R - y) * s by omega, Int.toNat_natCast]
    · omega
    · omega
    · rw [mul_zero]
  have second : (if (R - y) * s ≤ c then
        X (y * s) ((R - y) * s) * Y (c - (R - y) * s) b else 0)
      = -(X (y * s) ((R - y) * s) * cycleY Y n v (b : ℤ)) := by
    unfold cycleY atZ
    split_ifs with fit pad pad
    · rw [Int.toNat_natCast, show ((n : ℤ) + v - b).toNat = c - (R - y) * s by omega,
        H.Y_skew (c - (R - y) * s) b, mul_neg]
    · omega
    · omega
    · rw [mul_zero, neg_zero]
  rw [first, second]
  ring

/-- The separate simultaneous term `J_y ΔW` of `eq:short-joint`.  At most one post cost reads the
grade `j` with `n + j = R s`; the sum is empty when there is none. -/
noncomputable def jointTerm (X Y : ℕ → ℕ → HField) (n R s γ v y : ℕ) (b : ℤ) : HField :=
  ∑ u ∈ (Ioc γ v).filter (fun u => n + (v - u) = R * s),
    Y (y * s) ((R - y) * s) *
      (cycleY X (R * s) u b - cycleY X (R * s) u (b - ((R - y) * s : ℕ)))

/-- **The two private legs of a regular test with the genuine list**: their actual charges are
the completed ones plus the separate term `J_y ΔW`.  Nothing is assumed about earlier incidences
at `y`. -/
theorem private_legs_joint (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v y b c : ℕ} [NeZero s] (yR : y ≤ R)
    (NR : N = R * s + γ) (nN : n + e = N)
    (total : y * s + b + c = R * s + (n + v))
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f) :
    charge X Y n R s γ v b c + charge X Y n R s γ v c (y * s : ℕ)
      = cycleCharge (postCoeff X R s) f γ v b (c : ZMod s)
        + cycleCharge (postCoeff X R s) f γ v c ((y * s : ℕ) : ZMod s)
        + jointTerm X Y n R s γ v y b := by
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  unfold jointTerm
  by_cases ex : ∃ u ∈ Ioc γ v, n + (v - u) = R * s
  · obtain ⟨u, cost, joint⟩ := ex
    have um := mem_Ioc.1 cost
    have only : (Ioc γ v).filter (fun u => n + (v - u) = R * s) = {u} := by
      ext w
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hw, jw⟩
        have wm := mem_Ioc.1 hw
        omega
      · rintro rfl
        exact ⟨cost, joint⟩
    obtain ⟨first, second, other_b, other_c⟩ :=
      grid_private_joint_reads NR nN total pb pc yN bN cN cost joint f read
    have pair := grid_joint_private_pair H yR cost total joint f (zero _ joint) first second
      other_b other_c
    have W : postCoeff X R s u b + postCoeff X R s u c
        = cycleY X (R * s) u b - cycleY X (R * s) u ((b : ℤ) - ((R - y) * s : ℕ)) := by
      have mate : (c : ℤ) = ((R * s : ℕ) : ℤ) + u - ((b : ℤ) - ((R - y) * s : ℕ)) := by omega
      rw [postCoeff_eq_cycle, postCoeff_eq_cycle, mate, cycleX_skew H, ← sub_eq_add_neg]
    rw [W] at pair
    rw [pair, only, sum_singleton, mul_comm (Y _ _)]
  · rw [filter_false_of_mem (fun u hu j => ex ⟨u, hu, j⟩), sum_empty, add_zero]
    have plain : ∀ I x : ℕ, I ≤ N → x ≤ N → R * s + n + v ≤ I + x + N →
        I + x ≤ R * s + n + v →
        charge X Y n R s γ v I x = cycleCharge (postCoeff X R s) f γ v I (x : ZMod s) := by
      intro I x IN xN third tot
      have pair : ∀ u ∈ Ioc γ v,
          cycleY Y n (v - u) (x : ℤ) - f (v - u) ((x : ℤ) : ZMod s) =
            cycleY Y n (v - u) ((x : ℤ) + I - R * s - u) -
              f (v - u) (((x : ℤ) : ZMod s) + I - u) := by
        intro u hu
        have um := mem_Ioc.1 hu
        have nj : n + (v - u) ≠ R * s := fun j => ex ⟨u, hu, j⟩
        have first := read (v - u) (by omega) (x : ℤ) (by omega) (by omega) (Or.inr nj)
        have other := read (v - u) (by omega) ((x : ℤ) + I - R * s - u) (by omega) (by omega)
          (Or.inr nj)
        have cast : (((x : ℤ) + I - R * s - u : ℤ) : ZMod s)
            = ((x : ℤ) : ZMod s) + I - u := by simp
        rw [first, other, cast, sub_self, sub_self]
      have r := grid_charge_of_paired_reads (X := X) f (x : ℤ) pair
      simpa only [Int.cast_natCast] using r
    rw [plain b c bN cN (by omega) (by omega),
      plain c (y * s) cN yN (by omega) (by omega)]

/-- **The regular-grid test with the genuine list** (`eq:short-joint` with the three completed
charges).  `y` has no earlier direct incidence.  The profile of grade `v` is read on its two true
positions, pads included; no cycle is assumed at grade `v` or on a simultaneous pair. -/
theorem grid_joint_row (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v y b c : ℕ} [NeZero s] (γs : γ < s) (yR : y ≤ R)
    (NR : N = R * s + γ) (nN : n + e = N)
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N)
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f) :
    X (y * s) ((R - y) * s) *
        (cycleY Y n v (b : ℤ) - cycleY Y n v ((b : ℤ) - ((R - y) * s : ℕ)))
      + jointTerm X Y n R s γ v y b
      + (cycleCharge (postCoeff X R s) f γ v (y * s) (b : ZMod s)
        + cycleCharge (postCoeff X R s) f γ v b (c : ZMod s)
        + cycleCharge (postCoeff X R s) f γ v c ((y * s : ℕ) : ZMod s)) = 0 := by
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have e := terminal_equation H total grid pb pc yN bN cN
  rw [direct_single γs yR grid lower (fun q => Y (b - q) c),
    direct_single γs yR grid lower (fun q => Y (c - q) b),
    grid_direct_pads H yR total,
    charge_eq_cycleCharge_regular NR nN total pb pc yN bN cN f read] at e
  have privates := private_legs_joint H yR NR nN total pb pc yN bN cN f read zero
  linear_combination -e - privates

/-- A mean-zero function on `ℤ/s` which is constant on a subgroup `S`, takes at `t` its value at
`0`, and vanishes elsewhere, is zero. -/
theorem zero_of_mean_subgroup {s : ℕ} [NeZero s] {K : Type*} [Field K] [CharZero K]
    (l : ZMod s → K) (S : AddSubgroup (ZMod s)) (t : ZMod s) (mean : ∑ x, l x = 0)
    (swap : l t = l 0) (on : ∀ x ∈ S, l x = l 0)
    (off : ∀ x ∉ S, x ≠ t → l x = 0) (x : ZMod s) : l x = 0 := by
  classical
  have value : ∀ z, l z = if z ∈ S ∨ z = t then l 0 else 0 := by
    intro z
    split_ifs with c
    · rcases c with c | rfl
      · exact on z c
      · exact swap
    · rw [not_or] at c
      exact off z c.1 c.2
  have zero : l 0 = 0 := by
    rw [sum_congr rfl fun z _ => value z, ← sum_filter, sum_const, nsmul_eq_mul] at mean
    refine (mul_eq_zero.mp mean).resolve_left (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ?_))
    exact ⟨0, mem_filter.mpr ⟨mem_univ _, Or.inl S.zero_mem⟩⟩
  rw [value x, zero, ite_self]

/-- A list of regular splits of the argument `y s` at the residue `z`, over which the leading
difference of grade `v` has sum zero.  `e`, `n`, `N` are the true bounds: every read of a private
pair from these splits is on the true positions. -/
def LeadingMean (X Y : ℕ → ℕ → HField) (N n R s e v y : ℕ) (z : ZMod s) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∃ b : ℕ → ℕ,
    (∀ i < L, b i ≤ N ∧ (R - y) * s + v ≤ b i + e ∧ b i ≤ (R - y) * s + (n + v) ∧
      (b i : ZMod s) = z) ∧
    ∑ i ∈ range L, X (y * s) ((R - y) * s) *
      (cycleY Y n v (b i : ℤ) - cycleY Y n v ((b i : ℤ) - ((R - y) * s : ℕ))) = 0

/-- `LeadingMean` without any mean: one regular split suffices when the leading coefficient
`A_y` vanishes, or when the profile of grade `v` itself is already fitted. -/
theorem leadingMean_of_split {R s γ e v y : ℕ} [NeZero s] (large : 2 ≤ R) (es : e < s)
    (yR : y ≤ R) (width : s + v ≤ y * s + γ + e + 1) (NR : N = R * s + γ) (nN : n + e = N)
    (f : ℕ → ZMod s → HField)
    (silent : X (y * s) ((R - y) * s) = 0 ∨ OffJoint Y N n R e (v + 1) f)
    {z : ZMod s} (z0 : z ≠ 0) : LeadingMean X Y N n R s e v y z := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have twoR : 2 * s ≤ R * s := Nat.mul_le_mul_right s large
  set lo := (R - y) * s + v - e with hlo
  set b := lo + (z - (lo : ZMod s)).val with hb
  have lt : (z - (lo : ZMod s)).val < s := ZMod.val_lt _
  have bz : (b : ZMod s) = z := by
    rw [hb, Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  have bN : b ≤ N := by omega
  have blo : (R - y) * s + v ≤ b + e := by omega
  have bT : b ≤ (R - y) * s + (n + v) := by omega
  refine ⟨1, one_pos, fun _ => b, fun _ _ => ⟨bN, blo, bT, bz⟩, ?_⟩
  rw [sum_range_one]
  rcases silent with A | read
  · rw [A, zero_mul]
  have cast : (((b : ℤ) - ((R - y) * s : ℕ) : ℤ) : ZMod s) = z := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, sub_zero, bz]
  have here := read v (by omega) (b : ℤ) (by omega) (by omega) (Or.inl (by
    rwa [Int.cast_natCast, bz]))
  have shifted := read v (by omega) ((b : ℤ) - ((R - y) * s : ℕ)) (by omega) (by omega)
    (Or.inl (by rwa [cast]))
  rw [Int.cast_natCast, bz] at here
  rw [cast] at shifted
  rw [here, shifted, sub_self, mul_zero]

/-- **The grid charge against the simultaneous list.**  Only the profiles below `v` are fitted.
`S` is a subgroup of residues whose shifts preserve the charge; off `S` the joint term vanishes on
the regular splits and the leading difference has a zero mean.  Then the completed grid charge is
zero on the whole `s`-cycle.  With `S = ⊥` this is the case of a silent list. -/
theorem grid_cycleCharge_zero_offJoint (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v y : ℕ} [NeZero s] (large : 2 ≤ R) (γs : γ < s) (es : e < s) (yR : y ≤ R)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (priv : ∀ I, ¬s ∣ I → I ≤ N → ∀ x, cycleCharge (postCoeff X R s) f γ v I x = 0)
    (S : AddSubgroup (ZMod s))
    (on : ∀ z ∈ S, ∀ x, cycleCharge (postCoeff X R s) f γ v (y * s) (x + z)
      = cycleCharge (postCoeff X R s) f γ v (y * s) x)
    (silent : ∀ b : ℕ, b ≤ N → (R - y) * s + v ≤ b + e → (b : ZMod s) ∉ S → (b : ZMod s) ≠ 0 →
      (b : ZMod s) ≠ (n : ZMod s) + v → jointTerm X Y n R s γ v y b = 0)
    (lead : ∀ z : ZMod s, z ∉ S → z ≠ 0 → z ≠ (n : ZMod s) + v →
      LeadingMean X Y N n R s e v y z)
    (x : ZMod s) : cycleCharge (postCoeff X R s) f γ v (y * s) x = 0 := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have dsum : y * s + (R - y) * s = R * s := by
    rw [← add_mul, Nat.add_sub_cancel' yR]
  have twoR : 2 * s ≤ R * s := Nat.mul_le_mul_right s large
  have yN : y * s ≤ N := by omega
  have gridcast : ((y * s : ℕ) : ZMod s) = 0 := by simp
  set l : ZMod s → HField := cycleCharge (postCoeff X R s) f γ v (y * s) with hl
  -- reflection interchanges the two arguments which have no regular split
  have swap : l ((n : ZMod s) + v) = l 0 := by
    refine sum_congr rfl fun u hu => ?_
    have um := mem_Ioc.1 hu
    have cu : ((v - u : ℕ) : ZMod s) = (v : ZMod s) - u := Nat.cast_sub um.2
    have r := fun z => offJoint_reflect H (j := v - u) large es NR nN f read zero (by omega) z
    have a := r (-(u : ZMod s))
    have b := r 0
    rw [cu, show (n : ZMod s) + (v - u) - -(u : ZMod s) = n + v by ring] at a
    rw [cu, show (n : ZMod s) + (v - u) - 0 = n + v - u by ring] at b
    rw [gridcast, add_zero, add_zero, zero_sub, a, b]
    ring
  refine zero_of_mean_subgroup l S ((n : ZMod s) + v)
    (cycleCharge_sum_zero (postCoeff X R s) f γ v (y * s)) swap
    (fun z hz => by simpa using on z hz 0) (fun z zS zt => ?_) x
  have z0 : z ≠ 0 := fun c => zS (c ▸ S.zero_mem)
  obtain ⟨L, L0, b, splits, sum⟩ := lead z zS z0 zt
  -- `eq:short-joint` on each regular split of the list
  have row : ∀ i ∈ range L, X (y * s) ((R - y) * s) *
      (cycleY Y n v (b i : ℤ) - cycleY Y n v ((b i : ℤ) - ((R - y) * s : ℕ))) + l z = 0 := by
    intro i hi
    obtain ⟨bN, blo, bT, bz⟩ := splits i (mem_range.1 hi)
    set c := (R - y) * s + (n + v) - b i with hc
    have total : y * s + b i + c = R * s + (n + v) := by omega
    have cN : c ≤ N := by omega
    have cz : (c : ZMod s) = (n : ZMod s) + v - z := by
      have t := congrArg (Nat.cast : ℕ → ZMod s) total
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, bz] at t
      linear_combination t
    have pb : ¬s ∣ b i := fun d => z0 (by rw [← bz, (ZMod.natCast_eq_zero_iff _ _).2 d])
    have pc : ¬s ∣ c := fun d => zt (by
      rw [(ZMod.natCast_eq_zero_iff _ _).2 d] at cz
      linear_combination cz)
    have row := grid_joint_row H γs yR NR nN total grid pb pc yN bN cN lower f read zero
    rw [silent (b i) bN blo (bz ▸ zS) (bz ▸ z0) (bz ▸ zt), add_zero, bz, priv (b i) pb bN,
      priv c pc cN, add_zero, add_zero] at row
    exact row
  have all := sum_eq_zero row
  rw [sum_add_distrib, sum, zero_add, sum_const, card_range, nsmul_eq_mul] at all
  exact (mul_eq_zero.mp all).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- **A grid argument with an acting joint level.**  The cost `u` reads the
simultaneous grade; no grid post acts below it; the private charges are paid through `v`.  Then the
endpoints of the private pairs of `W` preserve every profile through `δ = v - u`, the grid charge is
constant on the subgroup they generate and zero outside, hence zero by its mean.  The regular
splits keep both ends of every `W` pair on the true positions.  In the paper `lead` holds since
`A_y = 0` or `L ∣ R - y`. -/
theorem grid_joint_charge_zero (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e v y u : ℕ} [NeZero s] (large : 2 ≤ R) (γs : γ < s) (es : e < s) (yR : y ≤ R)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (lower : ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (lead : ∀ z : ZMod s, z ≠ 0 → z ≠ (n : ZMod s) + v → LeadingMean X Y N n R s e v y z)
    (cost : u ∈ Ioc γ v) (joint : n + (v - u) = R * s)
    (priv : ∀ w ≤ v, ∀ I, ¬s ∣ I → I ≤ N → ∀ x,
      cycleCharge (postCoeff X R s) f γ w I x = 0)
    (below : ∀ w ∈ Ioc γ v, w < u → postCoeff X R s w (y * s) = 0)
    (x : ZMod s) : cycleCharge (postCoeff X R s) f γ v (y * s) x = 0 := by
  have um := mem_Ioc.1 cost
  have cast : ((R * s : ℕ) : ℤ) = R * s := Nat.cast_mul _ _
  have rs : (((R * s : ℕ)) : ZMod s) = 0 := by simp
  -- the residues of the private pairs of `W`
  set S : AddSubgroup (ZMod s) := AddSubgroup.closure
    {z | ∃ I : ℕ, (I : ZMod s) = z ∧ ¬s ∣ I ∧ ¬s ∣ R * s + u - I ∧ I ≤ N ∧ R * s + u - I ≤ N ∧
      I ≤ R * s + u ∧ X I (R * s + u - I) ≠ 0} with hS
  -- each of them preserves the profiles through `v - u`, by the charges of the mate
  have invariant : ∀ z ∈ S, ∀ j ≤ v - u, Function.Periodic (f j) z := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨I, rfl, pI, pJ, IN, JN, Ile, ne⟩ := hz
      intro j jv x
      set J := R * s + u - I with hJ
      have Jle : J ≤ R * s + u := by omega
      have value : postCoeff X R s u J ≠ 0 := by
        unfold postCoeff
        rw [ite_eq_left Jle, show R * s + u - J = I by omega, H.X_skew]
        exact neg_ne_zero.2 ne
      have preserve := charge_preserves (fun w => postOnly X R s γ w J) f J γ v
        (fun w wγ => ite_eq_right (by omega))
        (fun w wv z => by
          have only : ∑ t ∈ Ioc γ w, postOnly X R s γ t J * (f (w - t) z - f (w - t) (z + J - t))
              = cycleCharge (postCoeff X R s) f γ w J z :=
            sum_congr rfl fun t ht => by rw [postOnly, ite_eq_left (mem_Ioc.1 ht).1]
          rw [only]
          exact priv w wv J pJ JN z)
        (u := u) (b := j) (by omega) (x + I)
      rw [postOnly, ite_eq_left um.1] at preserve
      have shift : x + (I : ZMod s) + ((J : ZMod s) - u) = x := by
        rw [hJ, Nat.cast_sub Ile, Nat.cast_add, rs]
        ring
      rw [shift] at preserve
      exact (sub_eq_zero.1 ((mul_eq_zero.1 preserve).resolve_left value)).symm
    | zero => intro j _ x; rw [add_zero]
    | add a b _ _ pa pb =>
      intro j jv x
      rw [← add_assoc, pb j jv, pa j jv]
    | neg a _ pa =>
      intro j jv x
      have := pa j jv (x + -a)
      rw [neg_add_cancel_right] at this
      exact this.symm
  refine grid_cycleCharge_zero_offJoint H large γs es yR NR nN grid lower f read zero
    (priv v le_rfl) S (fun z hz x => ?_) (fun b bN blo bS b0 bt => ?_)
    (fun z _ z0 zt => lead z z0 zt) x
  · refine sum_congr rfl fun w hw => ?_
    by_cases wu : w < u
    · rw [below w hw wu, zero_mul, zero_mul]
    have wm := mem_Ioc.1 hw
    have p := invariant z hz (v - w) (by omega)
    rw [p, show x + z + ((y * s : ℕ) : ZMod s) - (w : ZMod s)
        = x + ((y * s : ℕ) : ZMod s) - w + z by ring, p]
  · -- off `S` there is no private pair of `W` in the residue of `b`
    have ur : (u : ZMod s) = (n : ZMod s) + v := by
      have t : n + v = R * s + u := by omega
      have c := congrArg (Nat.cast : ℕ → ZMod s) t
      rw [Nat.cast_add, Nat.cast_add, rs, zero_add] at c
      exact c.symm
    have vanish : ∀ t : ℤ, (t : ZMod s) = b → (b : ℤ) - ((R - y) * s : ℕ) ≤ t → t ≤ b →
        cycleY X (R * s) u t = 0 := by
      intro t tb tlo thi
      unfold cycleY atZ
      split_ifs with pos
      swap
      · rfl
      by_contra ne
      set I := t.toNat with hI
      have tI : t = (I : ℤ) := (Int.toNat_of_nonneg pos.1).symm
      have Ile : I ≤ R * s + u := by omega
      rw [show (((R * s : ℕ) : ℤ) + u - t).toNat = R * s + u - I by omega] at ne
      have Ib : (I : ZMod s) = b := by rw [← tb, tI, Int.cast_natCast]
      -- both ends are on the true positions, by the bounds of the regular split
      have IN : I ≤ N := by omega
      have JN : R * s + u - I ≤ N := by omega
      have pI : ¬s ∣ I := fun d => b0 (by rw [← Ib, (ZMod.natCast_eq_zero_iff _ _).2 d])
      have member : (b : ZMod s) ∈ S := AddSubgroup.subset_closure
        ⟨I, Ib, pI, fun d => by
          -- the mate of a regular residue is private
          have z := (ZMod.natCast_eq_zero_iff _ _).2 d
          rw [Nat.cast_sub Ile, Nat.cast_add, rs, zero_add, sub_eq_zero, ur, Ib] at z
          exact bt z.symm, IN, JN, Ile, ne⟩
      exact bS member
    refine sum_eq_zero fun w hw => ?_
    obtain ⟨hw, jw⟩ := mem_filter.1 hw
    have wm := mem_Ioc.1 hw
    have wu : w = u := by omega
    subst wu
    have shifted : ((((b : ℤ) - ((R - y) * s : ℕ)) : ℤ) : ZMod s) = b := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self,
        mul_zero, sub_zero]
    rw [vanish _ (Int.cast_natCast b) (by omega) le_rfl, vanish _ shifted le_rfl (by omega),
      sub_self, mul_zero]

/-- **`eq:charged-window` with a genuine simultaneous list.**  Only the profiles below the last
grade of the window are fitted, and only away from the simultaneous pairs.  `lead` is the zero
mean of the leading difference at a counted grid argument.  `below` is the remaining fact from the
mixed test: with all charges below the grade `κ + β` zero, a counted grid argument with `J_y` read
at cost `u` has no post between `γ` and `u`. -/
theorem window_zero_offJoint (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J < R * s + (κ + g) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (κ + g - 1) f)
    (zero : ZeroCompleted n R f)
    (S : Finset ℕ) (S_le : ∀ I ∈ S, I ≤ N) (hg : g = (S.gcd id).gcd s)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0)
    (before : ∀ I ∈ S, ∀ u < κ, postOnly X R s γ u I ≠ 0 → (I : ZMod s) = u)
    (high : ∀ I ∈ S, s ∣ I → 2 * s ≤ I)
    (clean : ∀ y, y * s ∈ S → ∀ l < R, y ≤ l → X (y * s) ((l - y) * s) = 0)
    (lead : ∀ β < g, ∀ y, y * s ∈ S → ∀ z : ZMod s, z ≠ 0 → z ≠ (n : ZMod s) + (κ + β : ℕ) →
      LeadingMean X Y N n R s e (κ + β) y z)
    (below : ∀ β < g,
      (∀ I ∈ S, ∀ v < κ + β, ∀ x,
        ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0) →
      ∀ y, y * s ∈ S → Y (y * s) ((R - y) * s) ≠ 0 → ∀ u ∈ Ioc γ (κ + β),
        n + (κ + β - u) = R * s → ∀ w, γ < w → w < u → postCoeff X R s w (y * s) = 0) :
    ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
  have only : ∀ v J, ∀ φ : ℕ → HField,
      ∑ u ∈ Ioc γ v, postOnly X R s γ u J * φ u = ∑ u ∈ Ioc γ v, postCoeff X R s u J * φ u :=
    fun v J φ => sum_congr rfl fun u hu => by rw [postOnly, ite_eq_left (mem_Ioc.1 hu).1]
  have private_zero : ∀ β < g, (∀ j < β, ∀ x, f j (x + g) = f j x) → ∀ I, ¬s ∣ I → I ≤ N → ∀ x,
      cycleCharge (postCoeff X R s) f γ (κ + β) I x = 0 := fun β βg per I pI IN x =>
    private_charge_offJoint H large γs es gs gκ sum_le γκ βg NR nN grid
      (fun I J pI Il above upto => rows I J pI Il above (by omega)) low f per
      (fun j jv => read j (by omega)) zero pI IN x
  have result := window_zero (postOnly X R s γ) f S (R := R) (γ := γ) (κ := κ) hg
    (fun u uγ I => ite_eq_right (by omega)) counted before (fun β βg per I hI priv x => ?_)
    (fun β βg prev I hI gridI x => ?_)
  · intro I hI v vg x
    rw [← only]
    exact result I hI v vg x
  · rw [only]
    exact private_zero β βg per I priv (S_le I hI) x
  rw [only]
  have period : ∀ j < β, ∀ x, f j (x + g) = f j x :=
    window_period_below (postOnly X R s γ) f S (R := R) (γ := γ) (κ := κ) hg
      (fun u uγ J => ite_eq_right (by omega)) counted
      (fun J hJ v vκ z => prev J hJ v vκ z)
  -- every private charge through the grade `κ + β`
  have priv : ∀ w ≤ κ + β, ∀ J, ¬s ∣ J → J ≤ N → ∀ z,
      cycleCharge (postCoeff X R s) f γ w J z = 0 := by
    intro w wv J pJ JN z
    by_cases wκ : w < κ
    · refine sum_eq_zero fun u hu => ?_
      have um := mem_Ioc.1 hu
      rcases eq_or_ne (postCoeff X R s u J) 0 with c | c
      · rw [c, zero_mul]
      unfold postCoeff at c
      split_ifs at c with le
      swap
      · exact absurd rfl c
      rcases low J (R * s + u - J) pJ JN (by omega) (by omega) c with d | ⟨d, _⟩
      · have shift := (ZMod.natCast_eq_zero_iff _ _).2 d
        rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
          zero_add, sub_eq_zero] at shift
        rw [← shift, add_sub_cancel_right, sub_self, mul_zero]
      · omega
    obtain ⟨β', rfl⟩ : ∃ β', w = κ + β' := ⟨w - κ, by omega⟩
    exact private_zero β' (by omega) (fun j jβ => period j (by omega)) J pJ JN z
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have twice := high I hI gridI
  have IN := S_le I hI
  obtain ⟨y, rfl⟩ := gridI
  rw [mul_comm s y] at hI IN twice ⊢
  have yR : y ≤ R := by
    by_contra c
    have t := Nat.mul_le_mul_right s (show R + 1 ≤ y by omega)
    rw [add_mul, one_mul] at t
    omega
  have readv : OffJoint Y N n R e (κ + β) f := fun j jv => read j (by omega)
  by_cases acting : Y (y * s) ((R - y) * s) ≠ 0 ∧
      ∃ u ∈ Ioc γ (κ + β), n + (κ + β - u) = R * s
  · obtain ⟨J0, u, cost, joint⟩ := acting
    exact grid_joint_charge_zero H (e := e) (by omega) γs es yR NR nN grid
      (clean y hI) f readv zero (lead β βg y hI) cost joint priv
      (fun w hw wu => below β βg (fun J hJ v vκ z => by rw [← only]; exact prev J hJ v vκ z)
        y hI J0 u cost joint w (mem_Ioc.1 hw).1 wu) x
  refine grid_cycleCharge_zero_offJoint H (e := e) (by omega) γs es yR
    NR nN grid (clean y hI) f readv zero (priv _ le_rfl) ⊥ (fun z hz x => ?_)
    (fun b _ _ _ _ _ => ?_) (fun z _ z0 zt => lead β βg y hI z z0 zt) x
  · rw [AddSubgroup.mem_bot.1 hz, add_zero]
  refine sum_eq_zero fun u hu => ?_
  obtain ⟨cost, joint⟩ := mem_filter.1 hu
  have J0 : Y (y * s) ((R - y) * s) = 0 := by_contra fun c => acting ⟨c, u, cost, joint⟩
  rw [J0, zero_mul]

end SkewExistenceAyb.History
