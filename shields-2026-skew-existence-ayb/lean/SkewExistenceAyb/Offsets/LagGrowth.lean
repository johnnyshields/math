/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagMixed
import SkewExistenceAyb.Algebra.SkewSums

/-!
# The lag slice: the growth steps and `lem:lag-slice`

The decreasing cost bound of `lem:lag-slice` at a step `D` of the growth (`eq:shrinking`):

* `LagData.zero_class`: the individual shifts on the zero class, by `lem:skew-sums` applied to
  the skew matrix of the two small legs;
* `LagData.preserves`: every retained coefficient of cost `α ≤ b - D - v` gives a shift of the
  cycle `F v` on all classes mod `D` but the omitted one;
* `LagData.onGrid_of_grows`: every grid reached carries the retained coefficients through cost
  `b - D`;
* `LagData.lag_slice`: **`lem:lag-slice`**: at the stable step `b` the retained slice of cost
  zero vanishes.
-/

namespace SkewExistenceAyb.Offsets

open Finset

variable {K : Type*} [Field K] [CharZero K]

namespace LagData

variable {d b t n : ℕ} {a : ℤ} {D F : ℕ → ℤ → K}

/-- The retained coefficients of cost at most `b - p` have both exponents on `p`. -/
def Supported (D : ℕ → ℤ → K) (b p : ℕ) : Prop :=
  ∀ α, α + p ≤ b → ∀ x, D α x ≠ 0 → OnGrid p α x

omit [CharZero K] in
theorem cost_dvd {p α : ℕ} {x : ℤ} (g : OnGrid p α x) : p ∣ α := by
  have := dvd_sub g.2 g.1
  rw [add_sub_cancel_left] at this
  exact Int.natCast_dvd_natCast.1 this

omit [CharZero K] in
/-- A row off the grid vanishes through the supported costs. -/
theorem row_off {p t s : ℕ} (sup : Supported D b p) (sb : s + p ≤ b) {i : ℤ}
    (hi : ¬(p : ℤ) ∣ i) (m : ℤ) : retainedTerm D F t s i m = 0 := by
  refine sum_eq_zero fun α hα => ?_
  have : D α i = 0 := by
    by_contra c
    have := mem_range.1 hα
    exact hi (sup α (by omega) i c).1
  rw [this, zero_mul]

omit [CharZero K] in
/-- **Reflection of a row**: at third position `k` the row in `p` is the row of `p` at `i`. -/
theorem row_reflect (h : LagData d b t n a D F) {s : ℕ} {i p k : ℤ}
    (e : i + p + k = (n : ℤ) - a - t - s) :
    retainedTerm D F t s p k = retainedTerm D F t s p i := by
  have bn : (b : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.b_n
  have bt : (b : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.b_t
  refine sum_congr rfl fun α hα => ?_
  have αs : α ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hα)
  have cast : ((s - α : ℕ) : ℤ) = s - α := Nat.cast_sub αs
  have e1 : F (s - α) k = -F (s - α) (i + p + t + α) := by
    rw [h.odd (s - α) k]
    congr 1
    refine h.cycle_congr _ ?_
    rw [show -a - ((s - α : ℕ) : ℤ) - k - (i + p + t + α) = -(n : ℤ) by
      rw [cast]; linear_combination -e]
    exact dvd_neg.2 bn
  have e2 : F (s - α) (k + p + t + α) = -F (s - α) i := by
    rw [h.odd (s - α) (k + p + t + α)]
    congr 1
    refine h.cycle_congr _ ?_
    rw [show -a - ((s - α : ℕ) : ℤ) - (k + p + t + α) - i = -(n : ℤ) by
      rw [cast]; linear_combination -e]
    exact dvd_neg.2 bn
  rw [e1, e2]
  congr 1
  ring

/-- **The individual shifts on the zero class** (`eq:shrinking`): for `p` not dividing `a + v`,
at every total `s ≡ v` the small legs act one at a time. -/
theorem zero_class (h : LagData d b t n a D F) {p : ℕ} (dp : d ∣ p) (pb : p ∣ b) (p0 : 0 < p)
    (plt : p < b) (sup : Supported D b p) {v : ℕ} (v0 : 0 < v)
    (pav : ¬(p : ℤ) ∣ a + v) :
    ∀ s, s % p = v → s + p ≤ b → ∀ w < s, ∀ i : ℤ, (p : ℤ) ∣ i → 0 ≤ i → i < b →
      D w i ≠ 0 → ∀ j : ℤ, (p : ℤ) ∣ j → F (s - w) (j + i + t + w) = F (s - w) j := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro sv sb w ws i pi i0 ib ne j pj
    obtain ⟨q, hq⟩ := pb
    have q0 : NeZero q := ⟨fun e => by
      have := h.b_pos
      rw [hq, e, mul_zero] at this
      exact lt_irrefl _ this⟩
    have pt : p ∣ t := (Dvd.intro q hq.symm).trans h.b_t
    have pn : p ∣ n := (Dvd.intro q hq.symm).trans h.b_n
    have nn : (p : ℤ) ∣ n := Int.natCast_dvd_natCast.2 pn
    have tt : (p : ℤ) ∣ t := Int.natCast_dvd_natCast.2 pt
    have pos : (0 : ℤ) < p := by exact_mod_cast p0
    have sN : ¬p ∣ s := fun c => by
      rw [Nat.mod_eq_zero_of_dvd c] at sv; omega
    have s0 : 0 < s := Nat.pos_of_ne_zero fun e => sN (e ▸ dvd_zero _)
    have al := h.a_lt
    have ag := h.a_gt
    have dp' : (d : ℤ) ≤ p := by exact_mod_cast Nat.le_of_dvd p0 dp
    have room4 : (t : ℤ) + 4 * b ≤ n := by exact_mod_cast h.room
    have pb' : (p : ℤ) < b := by exact_mod_cast plt
    have dle := Nat.le_of_dvd p0 dp
    -- the skew matrix on `pℤ / b`
    set e : ℤ := (t : ℤ) / p with he
    have pe : (p : ℤ) * e = t := Int.mul_ediv_cancel' tt
    set A : Fin (s / p + 1) → ZMod q → K := fun c x => D (p * c.val) (p * x.val) with hA
    set G : Fin (s / p + 1) → ZMod q → K := fun c x => F (s - p * c.val) (p * x.val) with hG
    set C : Fin (s / p + 1) → ZMod q := fun c => ((e + c.val : ℤ) : ZMod q) with hC
    have val : ∀ (u : ℕ) (z : ℤ), F u (p * ((z : ZMod q).val : ℤ)) = F u (p * z) := by
      intro u z
      refine (h.cycle_congr u ?_).symm
      have ev : ((z : ZMod q).val : ℤ) = z - q * (z / q) := by
        rw [ZMod.val_intCast, Int.emod_def]
      rw [ev, hq]
      exact ⟨z / q, by push_cast; ring⟩
    have self : ∀ x : ZMod q, ((x.val : ℤ) : ZMod q) = x := fun x => by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have small : ∀ x : ZMod q, (p : ℤ) * x.val + p ≤ b := by
      intro x
      have : p * (x.val + 1) ≤ p * q := Nat.mul_le_mul_left _ (ZMod.val_lt x)
      rw [← hq, mul_add, mul_one] at this
      exact_mod_cast this
    have cost : ∀ c : Fin (s / p + 1), p * c.val < s := by
      intro c
      have : p * c.val ≤ p * (s / p) := Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 c.isLt)
      have le := Nat.mul_div_le s p
      refine lt_of_le_of_ne (by omega) fun eq => sN ⟨c.val, eq.symm⟩
    have matrix : ∀ x y : ZMod q,
        ∑ c, diffMatrix (A c) (G c) (C c) x y
          = -retainedTerm D F t s (p * x.val) (p * y.val) := by
      intro x y
      rw [term_sum p0 t s _ _ fun α hα c => cost_dvd (sup α (by omega) _ c),
        ← Fin.sum_univ_eq_sum_range (fun c => D (p * c) (p * x.val) *
          (F (s - p * c) (p * y.val)
            - F (s - p * c) (p * y.val + p * x.val + t + ((p * c : ℕ) : ℤ)))),
        ← sum_neg_distrib]
      refine sum_congr rfl fun c _ => ?_
      have moved : G c (y + x + C c)
          = F (s - p * c.val) (p * y.val + p * x.val + t + ((p * c.val : ℕ) : ℤ)) := by
        have ex : y + x + C c
            = (((y.val : ℤ) + x.val + (e + c.val) : ℤ) : ZMod q) := by
          simp only [hC, Int.cast_add, self]
        simp only [hG]
        rw [ex, val]
        congr 1
        push_cast
        linear_combination pe
      unfold diffMatrix
      rw [moved]
      simp only [hA, hG]
      ring
    have adm : ∀ x : ZMod q, Admitted b n a (p * x.val) := by
      intro x
      have := small x
      have x0 : (0 : ℤ) ≤ p * x.val := by positivity
      refine ⟨?_, by omega, ?_⟩
      · rcases eq_or_lt_of_le x0 with z | z
        · exact Or.inr z.symm
        · exact Or.inl (by omega)
      · rcases eq_or_lt_of_le x0 with z | z
        · exact Or.inr z.symm
        · exact Or.inl fun c => by
            have := Int.le_of_dvd z c
            omega
    have skew : ∀ x y : ZMod q,
        retainedTerm D F t s (p * x.val) (p * y.val)
          + retainedTerm D F t s (p * y.val) (p * x.val) = 0 := by
      intro x y
      set k : ℤ := (n : ℤ) - a - t - s - p * x.val - p * y.val with hk
      have koff : ¬(p : ℤ) ∣ k := fun c => pav (by
        have h1 : (p : ℤ) ∣ (n : ℤ) - t - p * x.val - p * y.val - k :=
          dvd_sub (dvd_sub (dvd_sub (dvd_sub nn tt) (dvd_mul_right _ _))
            (dvd_mul_right _ _)) c
        rw [show (n : ℤ) - t - p * x.val - p * y.val - k = a + s by rw [hk]; ring] at h1
        have h2 : (p : ℤ) ∣ (s : ℤ) - v := by
          rw [← sv]
          push_cast
          exact Int.dvd_self_sub_emod
        have := dvd_sub h1 h2
        rwa [show a + (s : ℤ) - (s - v) = a + v by ring] at this)
      have k0 : 0 < k := by
        have := small x
        have := small y
        have : (s : ℤ) + p ≤ b := by exact_mod_cast sb
        omega
      have kadm : Admitted b n a k := by
        refine ⟨Or.inl (by omega), ?_, Or.inl fun c => koff
          ((Int.natCast_dvd_natCast.2 (Dvd.intro q hq.symm)).trans c)⟩
        have : (0 : ℤ) ≤ p * x.val := by positivity
        have : (0 : ℤ) ≤ p * y.val := by positivity
        have : (b : ℤ) ≤ t := by exact_mod_cast h.b_le_t
        omega
      have eq := h.shift s s0 (by omega) (p * x.val) (p * y.val) k (by rw [hk]; ring) (adm x)
        (adm y) kadm
      rw [h.row_reflect (i := p * x.val) (p := p * y.val) (k := k) (by rw [hk]; ring),
        row_off sup sb koff, add_zero] at eq
      exact eq
    have zero := skew_sum_eq_zero A G C 0 (fun x y _ => by
        rw [sum_add_distrib, matrix, matrix, ← neg_add, skew, neg_zero])
      (fun c c' cc' g hg x y => by
        have key : ∀ u : ZMod q, G c' (u + g) = G c' u := by
          have : shiftGroup (A c) (C c) ≤ AddSubgroup.closure
              {g : ZMod q | ∀ u, G c' (u + g) = G c' u} := by
            refine (AddSubgroup.closure_le _).2 ?_
            rintro _ ⟨z, hz, rfl⟩
            refine AddSubgroup.subset_closure fun u => ?_
            have cl : p * c'.val < s := cost c'
            have lt : p * c.val < p * c'.val := Nat.mul_lt_mul_of_pos_left cc' p0
            set s' := s - p * c'.val + p * c.val with hs'
            have s's : s' < s := by omega
            have s'v : s' % p = v := by
              have eq : s' + p * c'.val = s + p * c.val := by omega
              have := congrArg (· % p) eq
              simp only [Nat.add_mul_mod_self_left] at this
              rw [this, sv]
            have cz := sup (p * c.val) (by omega) _ hz
            have iz : (p : ℤ) * z.val < b := by
              have := small z
              omega
            have r := ih s' s's s'v (by omega) (p * c.val) (by omega) (p * z.val) cz.1
              (by positivity) iz hz (p * u.val) (dvd_mul_right _ _)
            have idx : s' - p * c.val = s - p * c'.val := by omega
            rw [idx] at r
            have ex : u + (z + C c) = (((u.val : ℤ) + z.val + (e + c.val) : ℤ) : ZMod q) := by
              simp only [hC, Int.cast_add, self]
              abel
            simp only [hG]
            rw [ex, val, ← r]
            congr 1
            push_cast
            linear_combination pe
          have closed : ∀ g ∈ AddSubgroup.closure {g : ZMod q | ∀ u, G c' (u + g) = G c' u},
              ∀ u, G c' (u + g) = G c' u := by
            intro g hg
            induction hg using AddSubgroup.closure_induction with
            | mem x hx => exact hx
            | zero => simp
            | add x y _ _ ihx ihy => intro u; rw [← add_assoc, ihy, ihx]
            | neg x _ ih =>
              intro u
              have := ih (u + -x)
              rwa [neg_add_cancel_right, eq_comm] at this
          exact closed g (this hg)
        unfold diffMatrix
        rw [show y + g + x + C c' = y + x + C c' + g by abel, key, key])
    -- read the individual term
    have pw : p * (w / p) = w := by
      have := (sup w (by omega) i)
      exact Nat.mul_div_cancel' (cost_dvd (this ne))
    have wlt : w / p < s / p + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right ws.le)
    set c : Fin (s / p + 1) := ⟨w / p, wlt⟩ with hc
    set x0 : ℤ := i / p with hx0
    have px : (p : ℤ) * x0 = i := Int.mul_ediv_cancel' pi
    set y0 : ℤ := j / p with hy0
    have py : (p : ℤ) * y0 = j := Int.mul_ediv_cancel' pj
    have x00 : 0 ≤ x0 := Int.ediv_nonneg i0 pos.le
    have x0q : x0 < q := by
      refine lt_of_mul_lt_mul_left ?_ pos.le
      rw [px]
      exact_mod_cast hq ▸ ib
    have xv : (p : ℤ) * ((x0 : ZMod q).val : ℤ) = i := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt x00 x0q, px]
    have key := zero c (x0 : ZMod q) (y0 : ZMod q)
    unfold diffMatrix at key
    have A0 : A c (x0 : ZMod q) = D w i := by
      simp only [hA, hc, pw, xv]
    rw [A0] at key
    have key' := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left ne)
    have ex : (y0 : ZMod q) + (x0 : ZMod q) + C c
        = ((y0 + x0 + (e + (w / p : ℕ)) : ℤ) : ZMod q) := by
      simp only [hC, hc]
      push_cast
      ring
    have w' : (p : ℤ) * ((w / p : ℕ) : ℤ) = w := by exact_mod_cast pw
    simp only [hG, hc, pw] at key'
    rw [hc] at ex
    rw [ex, val, val] at key'
    rw [show (p : ℤ) * (y0 + x0 + (e + ((w / p : ℕ) : ℤ))) = j + i + t + w by
      linear_combination py + px + pe + w', py] at key'
    exact key'

/-- **The shifts of a step** (`eq:shrinking`): a retained coefficient of cost `α` with
`α + v + p ≤ b` gives the shift `x + t + α` of the cycle `F v`, `0 < v < p`, on all classes mod
`p` except the one omitted when `p` divides `a + v`. -/
theorem preserves (h : LagData d b t n a D F) {p : ℕ} (dp : d ∣ p) (pb : p ∣ b) (p0 : 0 < p)
    (plt : p < b) (sup : Supported D b p) {α : ℕ} {x : ℤ} (ne : D α x ≠ 0) {v : ℕ} (v0 : 0 < v)
    (vp : v < p) (αv : α + v + p ≤ b) (j : ℤ) (om : ¬((p : ℤ) ∣ j ∧ (p : ℤ) ∣ a + v)) :
    F v (j + x + t + α) = F v j := by
  have pt : p ∣ t := pb.trans h.b_t
  have pn : p ∣ n := pb.trans h.b_n
  have nn : (p : ℤ) ∣ n := Int.natCast_dvd_natCast.2 pn
  have tt : (p : ℤ) ∣ t := Int.natCast_dvd_natCast.2 pt
  have pos : (0 : ℤ) < p := by exact_mod_cast p0
  have al := h.a_lt
  have ag := h.a_gt
  have dp' : (d : ℤ) ≤ p := by exact_mod_cast Nat.le_of_dvd p0 dp
  have room4 : (t : ℤ) + 4 * b ≤ n := by exact_mod_cast h.room
  have bt : (b : ℤ) ≤ t := by exact_mod_cast h.b_le_t
  have pb' : (p : ℤ) < b := by exact_mod_cast plt
  have vmod : ∀ s : ℕ, s % p = v → ¬p ∣ s := fun s sv c => by
    rw [Nat.mod_eq_zero_of_dvd c] at sv; omega
  have svdvd : ∀ s : ℕ, s % p = v → (p : ℤ) ∣ (s : ℤ) - v := fun s sv => by
    rw [← sv]; push_cast; exact Int.dvd_self_sub_emod
  -- the rows of a gridded position on the representatives of a regular or the zero class
  have reps : ∀ r : ℤ,
      (¬(p : ℤ) ∣ r ∧ ¬(p : ℤ) ∣ a + v + r ∧ 1 ≤ a + r ∧ a + r ≤ p) ∨
        (r = 0 ∧ ¬(p : ℤ) ∣ a + v) →
      ∀ y : ℤ, (p : ℤ) ∣ y → 0 < y → y < n → ¬(b : ℤ) ∣ y →
      ∀ s : ℕ, s % p = v → s + p ≤ b → ∀ L : ℕ, p ∣ L → L ≤ b → (L : ℤ) ≤ n - y - t - s →
      ∀ m < L / p, retainedTerm D F t s y (r + p * m) = 0 := by
    intro r cls y py ylo yhi yoff s sv sb L pL Lb room m hm
    have s0 : 0 < s := Nat.pos_of_ne_zero fun e => vmod s sv (e ▸ dvd_zero _)
    have sb' : (s : ℤ) + p ≤ b := by exact_mod_cast sb
    have Lb' : (L : ℤ) ≤ b := by exact_mod_cast Lb
    have mL : (p : ℤ) * m + p ≤ L := by
      have : p * (m + 1) ≤ p * (L / p) := Nat.mul_le_mul_left _ hm
      rw [Nat.mul_div_cancel' pL, mul_add, mul_one] at this
      exact_mod_cast this
    have pm : (0 : ℤ) ≤ p * m := by positivity
    have pdm : (p : ℤ) ∣ p * m := dvd_mul_right _ _
    set j := r + p * m with hj
    set k := (n : ℤ) - a - t - s - y - j with hk
    have jfacts : (-max a 0 < j ∨ j = 0) ∧ j < n ∧ (¬(b : ℤ) ∣ j ∨ j = 0) ∧ 0 ≤ k ∧ k < n ∧
        ¬(p : ℤ) ∣ k := by
      have ky : (p : ℤ) ∣ (n : ℤ) - t - y - (s - v) :=
        dvd_sub (dvd_sub (dvd_sub nn tt) py) (svdvd s sv)
      rcases cls with ⟨r1, r2, r3, r4⟩ | ⟨rfl, r2⟩
      · have joff : ¬(p : ℤ) ∣ j := fun c => r1 (by
          have := dvd_sub c pdm; rwa [hj, add_sub_cancel_right] at this)
        refine ⟨Or.inl (by omega), by omega, Or.inl fun c =>
          joff ((Int.natCast_dvd_natCast.2 pb).trans c), by omega, by omega, fun c => r2 ?_⟩
        have := dvd_sub (dvd_sub ky c) pdm
        rwa [show (n : ℤ) - t - y - (s - v) - k - p * m = a + v + r by rw [hk, hj]; ring] at this
      · have j0 : 0 ≤ j := by omega
        refine ⟨?_, by omega, ?_, by omega, by omega, fun c => r2 ?_⟩
        · rcases eq_or_lt_of_le j0 with z | z
          · exact Or.inr z.symm
          · exact Or.inl (by omega)
        · rcases eq_or_lt_of_le j0 with z | z
          · exact Or.inr z.symm
          · exact Or.inl fun c => by
              have := Int.le_of_dvd z c
              omega
        · have := dvd_sub (dvd_sub ky c) pdm
          rwa [show (n : ℤ) - t - y - (s - v) - k - p * m = a + v by rw [hk, hj]; ring] at this
    obtain ⟨j1, j2, j3, k1, k2, koff⟩ := jfacts
    have k0 : 0 < k := lt_of_le_of_ne k1 fun c => koff (c ▸ dvd_zero _)
    have eq := h.shift s s0 (by have := Nat.le_of_dvd p0 dp; omega) y j k (by rw [hk]; ring)
      ⟨Or.inl (by omega), yhi, Or.inl yoff⟩ ⟨j1, j2, j3⟩
      ⟨Or.inl (by omega), k2, Or.inl fun c => koff ((Int.natCast_dvd_natCast.2 pb).trans c)⟩
    rw [row_off sup sb koff, add_zero] at eq
    have other : retainedTerm D F t s j k = 0 := by
      rcases cls with ⟨r1, -⟩ | ⟨r0, r2⟩
      · exact row_off sup sb (fun c => r1 (by
          have := dvd_sub c pdm; rwa [hj, add_sub_cancel_right] at this)) _
      · have pj : (p : ℤ) ∣ j := by rw [hj, r0, zero_add]; exact pdm
        have j0 : 0 ≤ j := by omega
        have jb : j < b := by omega
        rw [h.row_reflect (i := y) (p := j) (k := k) (by rw [hk]; ring)]
        refine sum_eq_zero fun β hβ => ?_
        by_cases z : D β j = 0
        · rw [z, zero_mul]
        have βs : β ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hβ)
        have βs' : β < s := lt_of_le_of_ne βs fun e => by
          subst e
          exact vmod β sv (cost_dvd (sup β sb j z))
        rw [h.zero_class dp pb p0 plt sup v0 r2 s sv sb β βs' j pj j0 jb z y py, sub_self,
          mul_zero]
    rwa [other, add_zero] at eq
  -- the shift on the whole of a regular or the zero class
  have αg : OnGrid p α x := sup α (by omega) x ne
  have pα : p ∣ α := cost_dvd αg
  have px : (p : ℤ) ∣ x := αg.1
  have svα : (α + v) % p = v := by
    obtain ⟨c, rfl⟩ := pα
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt vp]
  have bq : b = p * (b / p) := (Nat.mul_div_cancel' pb).symm
  have main : ∀ r : ℤ,
      (¬(p : ℤ) ∣ r ∧ ¬(p : ℤ) ∣ a + v + r ∧ 1 ≤ a + r ∧ a + r ≤ p) ∨
        (r = 0 ∧ ¬(p : ℤ) ∣ a + v) →
      ∀ j : ℤ, (p : ℤ) ∣ j - r → F v (j + x + t + α) = F v j := by
    intro r cls j jr
    obtain ⟨x1, x2⟩ := h.window α x ne
    have xoff := (h.retained α x ne).1
    have rows : ∀ s ≤ α + v, s % p = (α + v) % p → ∀ m < b / p,
        retainedTerm D F t s x (r + p * m) = 0 := by
      intro s ss sv m hm
      rw [svα] at sv
      have sb : s + p ≤ b := by omega
      have sb' : (s : ℤ) + p ≤ b := by exact_mod_cast sb
      by_cases room : (b : ℤ) ≤ n - x - t - s
      · exact reps r cls x px (by omega) (by omega) xoff s sv sb b pb le_rfl room m hm
      rw [not_le] at room
      set I : ℕ := ((n : ℤ) - x).toNat with hI
      have Ic : (I : ℤ) = n - x := by omega
      set g := Nat.gcd b I with hg
      have gB : g ∣ b := Nat.gcd_dvd_left _ _
      have gI : g ∣ I := Nat.gcd_dvd_right _ _
      have pI : p ∣ I := Int.natCast_dvd_natCast.1 (by rw [Ic]; exact dvd_sub nn px)
      have pg : p ∣ g := Nat.dvd_gcd pb pI
      have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ h.b_pos
      have bn : (b : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.b_n
      have bt' : (b : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.b_t
      have Ine : (n : ℤ) - x - t - b ≠ 0 := fun c => xoff (by
        rw [show x = (n : ℤ) - t - b by omega]
        exact dvd_sub (dvd_sub bn bt') dvd_rfl)
      have gle : (g : ℤ) ≤ n - x - t - b := by
        refine Int.le_of_dvd (by omega) ?_
        rw [← Ic]
        exact dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 gI)
          (Int.natCast_dvd_natCast.2 (gB.trans h.b_t))) (Int.natCast_dvd_natCast.2 gB)
      set M := g / p with hM
      have M0 : 0 < M := Nat.div_pos (Nat.le_of_dvd g0 pg) p0
      have gM : (p : ℤ) * M = g := by exact_mod_cast Nat.mul_div_cancel' pg
      have low := reps r cls x px (by omega) (by omega) xoff s sv sb g pg
        (Nat.le_of_dvd h.b_pos gB) (by omega) (m % M) (Nat.mod_lt _ M0)
      rw [← low]
      refine sum_congr rfl fun β hβ => ?_
      by_cases z : D β x = 0
      · simp only [z, zero_mul]
      have βs : β ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hβ)
      have βs' : β < s := lt_of_le_of_ne βs fun e => by
        subst e
        exact vmod β sv (cost_dvd (sup β sb x z))
      have βg := sup β (by omega) x z
      have pβ : p ∣ β := cost_dvd βg
      -- the partner coefficient has room
      set y := (n : ℤ) - t - β - x with hy
      have zy : D β y ≠ 0 := fun c => z (by rw [h.skew β x, ← hy, c, neg_zero])
      have py : (p : ℤ) ∣ y :=
        dvd_sub (dvd_sub (dvd_sub nn tt) (Int.natCast_dvd_natCast.2 pβ)) px
      obtain ⟨y1, y2⟩ := h.window β y zy
      have yoff := (h.retained β y zy).1
      have shift : ∀ i : ℤ, (p : ℤ) ∣ i - r → F (s - β) (i + I) = F (s - β) i := by
        intro i ir
        have := h.shift_of_rows bq p0 py tt (vmod s sv)
          (fun γ hγ c => cost_dvd (sup γ (by omega) y c))
          (fun s' hs' mod' m' hm' => reps r cls y py (by omega) (by omega) yoff s'
            (by rw [mod', sv]) (by omega) b pb le_rfl (by omega) m' hm') βs' zy i ir
        rw [← this]
        congr 1
        rw [hy]
        linear_combination Ic
      have per := h.class_gcd p0 pb pI (s - β) r shift
      rw [← hg, ← hM] at per
      have move : ∀ w : ℤ, (p : ℤ) ∣ w → F (s - β) (r + p * m + w)
          = F (s - β) (r + p * ((m % M : ℕ) : ℤ) + w) := by
        intro w pw
        have dm : ((m % M : ℕ) : ℤ) + M * ((m / M : ℕ) : ℤ) = m := by
          exact_mod_cast Nat.mod_add_div m M
        -- the cycle has period `g` on the class, also at `w` on the grid
        have gen : ∀ i : ℤ, (p : ℤ) ∣ i - r → F (s - β) (i + g) = F (s - β) i := by
          intro i ir
          have e : (p : ℤ) * ((i - r) / p) = i - r := Int.mul_ediv_cancel' ir
          have := per ((i - r) / p)
          simp only at this
          rwa [show r + p * ((i - r) / p + M) = i + g by linear_combination e + gM,
            show r + p * ((i - r) / p) = i by linear_combination e] at this
        have iter : ∀ (c : ℕ) (i : ℤ), (p : ℤ) ∣ i - r →
            F (s - β) (i + g * c) = F (s - β) i := by
          intro c
          induction c with
          | zero => intro i _; simp
          | succ c ih =>
            intro i ir
            have ir' : (p : ℤ) ∣ i + g * c - r := by
              rw [show i + g * (c : ℤ) - r = (i - r) + g * c by ring]
              exact dvd_add ir (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 pg) _)
            rw [show i + g * ((c + 1 : ℕ) : ℤ) = i + g * c + g by push_cast; ring,
              gen _ ir', ih i ir]
        set i := r + p * ((m % M : ℕ) : ℤ) + w with hi
        have e : r + p * m + w = i + g * ((m / M : ℕ) : ℤ) := by
          rw [hi, ← gM]
          linear_combination -(p : ℤ) * dm
        rw [e]
        exact iter _ _ (by
          rw [show i - r = p * ((m % M : ℕ) : ℤ) + w by rw [hi]; ring]
          exact dvd_add (dvd_mul_right _ _) pw)
      have e0 := move 0 (dvd_zero _)
      have e1 := move (x + t + β)
        (dvd_add (dvd_add px tt) (Int.natCast_dvd_natCast.2 pβ))
      simp only [add_zero, ← add_assoc] at e0 e1
      rw [e0, e1]
    have := h.shift_of_rows bq p0 px tt (vmod _ svα)
      (fun γ hγ c => cost_dvd (sup γ (by omega) x c)) rows (α := α) (by omega) ne j jr
    rwa [Nat.add_sub_cancel_left] at this
  by_cases pj : (p : ℤ) ∣ j
  · exact main 0 (Or.inr ⟨rfl, fun c => om ⟨pj, c⟩⟩) j (by rwa [sub_zero])
  by_cases pk : (p : ℤ) ∣ a + v + j
  · have pav : ¬(p : ℤ) ∣ a + v := fun c => pj (by
      have := dvd_sub pk c; rwa [add_sub_cancel_left] at this)
    set j' := -a - (v : ℤ) - j - (x + t + α) with hj'
    have pj' : (p : ℤ) ∣ j' := by
      rw [show j' = -(a + v + j) - (x + t + α) by rw [hj']; ring]
      exact dvd_sub (dvd_neg.2 pk) (dvd_add (dvd_add px tt) (Int.natCast_dvd_natCast.2 pα))
    have z := main 0 (Or.inr ⟨rfl, pav⟩) j' (by rwa [sub_zero])
    rw [h.odd v (j + x + t + α), h.odd v j,
      show -a - (v : ℤ) - (j + x + t + α) = j' by rw [hj']; ring,
      show -a - (v : ℤ) - j = j' + x + t + α by rw [hj']; ring, z]
  set r := (a + j - 1) % p + 1 - a with hr
  have jr : (p : ℤ) ∣ j - r := ⟨(a + j - 1) / p, by rw [hr, Int.emod_def]; ring⟩
  have e0 := Int.emod_nonneg (a + j - 1) pos.ne'
  have e1 := Int.emod_lt_of_pos (a + j - 1) pos
  refine main r (Or.inl ⟨fun c => pj ?_, fun c => pk ?_, by omega, by omega⟩) j jr
  · have := dvd_add jr c; rwa [sub_add_cancel] at this
  · have := dvd_add c jr
    rwa [show a + v + r + (j - r) = a + v + j by ring] at this

/-! ## The growth -/

/-- The shift `I` preserves the cycles `F v`, `0 < v < p`, on all classes mod `p` but the omitted
one. -/
def Preserves (F : ℕ → ℤ → K) (a : ℤ) (p : ℕ) (I : ℤ) : Prop :=
  ∀ v, 0 < v → v < p → ∀ j : ℤ, ¬((p : ℤ) ∣ j ∧ (p : ℤ) ∣ a + v) → F v (j + I) = F v j

/-- **The growth of `lem:lag-slice`**: from `d`, a grid `p` is replaced by a multiple `p'`
dividing `b` which divides every multiple of `p` preserving the cycles below `p`. -/
inductive Grows (F : ℕ → ℤ → K) (a : ℤ) (d b : ℕ) : ℕ → Prop
  | base : Grows F a d b d
  | step {p p' : ℕ} : Grows F a d b p → p ∣ p' → p' ∣ b →
      (∀ I : ℤ, (p : ℤ) ∣ I → Preserves F a p I → (p' : ℤ) ∣ I) → Grows F a d b p'

omit [Field K] [CharZero K] in
theorem Grows.dvd {p : ℕ} (g : Grows F a d b p) (db : d ∣ b) : d ∣ p ∧ p ∣ b := by
  induction g with
  | base => exact ⟨dvd_rfl, db⟩
  | step _ pp' p'b _ ih => exact ⟨ih.1.trans pp', p'b⟩

/-- **The decreasing cost bound**: at every grid `p` reached, the retained coefficients of cost at
most `b - p` have both exponents on `p`. -/
theorem onGrid_of_grows (h : LagData d b t n a D F) {p : ℕ} (g : Grows F a d b p) :
    Supported D b p := by
  induction g with
  | base => exact h.onGrid_base
  | @step p p' g pp' p'b least ih =>
    obtain ⟨dp, pb⟩ := g.dvd h.d_b
    have p0 : 0 < p := Nat.pos_of_dvd_of_pos pb h.b_pos
    have p'0 : 0 < p' := Nat.pos_of_dvd_of_pos p'b h.b_pos
    rcases eq_or_ne p' p with rfl | ne
    · exact ih
    have twice : 2 * p ≤ p' := by
      obtain ⟨c, hc⟩ := pp'
      have c2 : 2 ≤ c := by
        rcases c with _ | _ | c
        · simp at hc; omega
        · exact absurd (by simpa using hc) ne
        · omega
      rw [hc, mul_comm]
      exact Nat.mul_le_mul_left _ c2
    have p'le := Nat.le_of_dvd h.b_pos p'b
    have plt : p < b := by omega
    intro α αb x nz
    have pt : (p : ℤ) ∣ t := Int.natCast_dvd_natCast.2 (pb.trans h.b_t)
    have p't : (p' : ℤ) ∣ t := Int.natCast_dvd_natCast.2 (p'b.trans h.b_t)
    have p'n : (p' : ℤ) ∣ n := Int.natCast_dvd_natCast.2 (p'b.trans h.b_n)
    have key : ∀ y : ℤ, D α y ≠ 0 → (p' : ℤ) ∣ y + t + α := by
      intro y ny
      have gr := ih α (by omega) y ny
      refine least _ (dvd_add (dvd_add gr.1 pt)
        (Int.natCast_dvd_natCast.2 (cost_dvd gr))) fun v v0 vp j om => ?_
      have := h.preserves dp pb p0 plt ih ny v0 vp (by omega) j om
      rwa [show j + (y + t + α) = j + y + t + α by ring]
    have mate : D α ((n : ℤ) - t - α - x) ≠ 0 := fun c => nz (by rw [h.skew α x, c, neg_zero])
    have x' : (p' : ℤ) ∣ x := by
      have := dvd_sub p'n (key _ mate)
      rwa [show (n : ℤ) - ((n : ℤ) - t - α - x + t + α) = x by ring] at this
    refine ⟨x', ?_⟩
    have := dvd_sub (key x nz) p't
    rwa [show x + (t : ℤ) + α - t = x + α by ring] at this

/-- **`lem:lag-slice`**: at the step `b` reached by the growth, the retained slice of cost zero
vanishes. -/
theorem lag_slice (h : LagData d b t n a D F) (g : Grows F a d b b) : ∀ i, D 0 i = 0 := by
  intro i
  by_contra ne
  exact (h.retained 0 i ne).1 (h.onGrid_of_grows g 0 (by omega) i ne).1

/-- **`lem:lag-slice` for the slice itself**: if `D 0` retains the entries of `T` with both
exponents off `b`, then both exponents of every nonzero entry of `T` are on `b`. -/
theorem lag_slice_entries (h : LagData d b t n a D F) (g : Grows F a d b b) (T : ℤ → K)
    (kept : ∀ i, ¬(b : ℤ) ∣ i → D 0 i = T i) {i : ℤ} (ne : T i ≠ 0) :
    (b : ℤ) ∣ i ∧ (b : ℤ) ∣ (n : ℤ) - t - i := by
  have bi : (b : ℤ) ∣ i := by
    by_contra c
    exact ne (by rw [← kept i c, h.lag_slice g i])
  exact ⟨bi, dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 h.b_n)
    (Int.natCast_dvd_natCast.2 h.b_t)) bi⟩

end LagData

/-! ## An instance whose growth reaches `b` -/

/-- A cycle of least period `8`, odd about `-2`. -/
def lagCycle (x : ℤ) : ℚ := if x % 8 = 0 then 1 else if x % 8 = 6 then -1 else 0

/-- **Non-vacuity of `lag_slice`**: `d = 4`, `b = 8`, a cycle of grade `1` of least period `8`,
so that the growth passes from `4` to `8`.  The retained coefficients are zero, as the conclusion
requires at cost zero. -/
theorem lag_slice_witness :
    ∃ F : ℕ → ℤ → ℚ, LagData 4 8 16 64 1 (fun _ _ => 0) F ∧ LagData.Grows F 1 4 8 8 := by
  set F : ℕ → ℤ → ℚ := fun v x =>
    if v = 0 then lagList 0 x else if v = 1 then lagCycle x else 0 with hF
  have base := lagData_witness.1
  have cyc_per : ∀ x, lagCycle (x + 8) = lagCycle x := fun x => by
    unfold lagCycle
    rw [Int.add_emod_right]
  have cyc_odd : ∀ x, lagCycle x = -lagCycle (-1 - 1 - x) := by
    intro x
    unfold lagCycle
    have : x % 8 = 0 ∨ x % 8 = 6 ∨ (x % 8 ≠ 0 ∧ x % 8 ≠ 6) := by omega
    rcases this with c | c | ⟨c1, c2⟩
    · rw [show (-1 - 1 - x) % 8 = 6 by omega, c]; norm_num
    · rw [show (-1 - 1 - x) % 8 = 0 by omega, c]; norm_num
    · have e1 : (-1 - 1 - x) % 8 ≠ 0 := by omega
      have e2 : (-1 - 1 - x) % 8 ≠ 6 := by omega
      rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right e1, ite_eq_right e2, neg_zero]
  refine ⟨F, ⟨base.d_pos, base.d_b, base.b_pos, base.b_t, base.b_le_t, base.b_n, base.room,
    base.a_gt, base.a_lt, fun _ _ c => absurd rfl c, fun _ _ c => absurd rfl c, fun _ _ => by simp,
    fun v x => ?_, fun x => ?_, fun p hp => ?_, fun v x => ?_, fun x x0 x1 => ?_,
    fun _ c => absurd rfl c, fun s _ _ i j k _ _ _ _ => by simp [retainedTerm]⟩, ?_⟩
  · simp only [hF]
    split_ifs
    · exact base.periodic 0 x
    · exact cyc_per x
    · rfl
  · exact base.lead_periodic x
  · exact base.least p hp
  · simp only [hF]
    split_ifs with h0 h1
    · subst h0
      exact base.odd 0 x
    · subst h1
      simpa using cyc_odd x
    · simp
  · omega
  · refine .step .base (by norm_num) dvd_rfl fun I _ pres => ?_
    have := pres 1 one_pos (by norm_num) 0 (by norm_num)
    simp only [hF, one_ne_zero, ite_false, ite_true, zero_add] at this
    unfold lagCycle at this
    push_cast
    split_ifs at this <;> first | omega | norm_num at this

end SkewExistenceAyb.Offsets
