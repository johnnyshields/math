/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeSteps

/-!
# The regular equation at a site beyond the slice (`subsec:negative-ages`)

`eq:negative-shift` at a position `j = -z < 0`, that is at a second site `b = m + r + z` above the
total of the slice (`Data.regular_eq`).  It is read as the cost-graded convolution of the layers
of `Y` at an old site `a` against the differences of the lists `Z^u_j = X_{m+r-j,j+u}`; indices
with a negative second coordinate are zero.
-/

namespace SkewExistenceAyb.Induction

open Finset Function

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M : ℕ}

/-- **`eq:negative-shift` at any second site.**  With `a + b + c = m + n + r + w`, `w < q`, and
neither `b` nor `c` on the grid of `l`, the layers of `Y` at `a` see the differences of the two
lists at `b` and `c`. -/
theorem regular_eq (D : Data X Y m n p q l r t M) {w a b c : ℕ} (wq : w < q)
    (sum : a + b + c = m + n + (r + w)) (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M)
    (lb : ¬l ∣ b) (lc : ¬l ∣ c) :
    ∑ s ∈ range (w + 1), V Y n s a
      * (X b (m + r + (w - s) - b) - X (m + r + (w - s) - c) c) = 0 := by
  have G := D.guard
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  have off : ∀ d, ¬l ∣ d → X d (m - d) = 0 := fun d nd => by
    rcases le_or_gt d m with dm | dm
    · by_contra h
      exact nd (D.gcd.dvd_p.trans (G.supp d dm h))
    · rw [Nat.sub_eq_zero_of_le dm.le]
      exact row0 _
  have priv : ∀ d, ¬l ∣ d → ∀ s < q, V Y n s d = 0 := by
    intro d nd s sq
    unfold V Guard.layer
    split_ifs with h
    swap
    · rfl
    by_contra h'
    exact nd (D.gcd.grid s sq d (n + s - d) (by omega) h').1
  by_cases zero : ∀ s ≤ w, V Y n s a = 0
  · exact sum_eq_zero fun s hs => by
      rw [zero s (by rw [mem_range] at hs; omega), zero_mul]
  push Not at zero
  obtain ⟨s₀, sw, ne⟩ := zero
  have aa : X a (m - a) = 0 := D.old (by omega) ne
  have key := G.negative_square (w := w) (M := M) (a := a) (b := b) (c := c) D.gcd D.pol
    D.lower wq aM bM cM sum lc (Or.inl ⟨aa, off b lb⟩)
  rw [← key]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  rw [show Guard.layer Y n s b = 0 from priv b lb s (by omega), zero_mul, add_zero]

/-- **The grade-`v` slice has step `t` at regular second sites** (`eq:negative-shift` at the first
support site `t`): for `0 < v < l`, the entry at total `m + r + v` with first index `b` equals the
one with first index `b - t`, when neither `b` nor the third site `m + r + v + t - b` is on the
grid of `l`.  Entries with a second index below zero are zero. -/
theorem slice_shift (D : Data X Y m n p q l r t M) {v b : ℕ} (v0 : 0 < v) (vl : v < l)
    (tb : t ≤ b) (bM : b ≤ M) (bc : b ≤ m + r + v + t) (cM : m + r + v + t - b ≤ M)
    (lb : ¬l ∣ b) (lc : ¬l ∣ m + r + v + t - b) :
    X b (m + r + v - b) = X (b - t) (m + r + v - (b - t)) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have mM := D.mM
  have tn := D.tn
  have lq' := Nat.le_of_dvd q0 lq
  have vq : v < q := by omega
  have key := D.regular_eq (w := v) (a := n - t) (b := b) (c := m + r + v + t - b) vq
    (by omega) (by omega) bM cM lb lc
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_zero (s := Ico 1 (v + 1))
    (fun s hs => ?_), add_zero] at key
  · simp only [Nat.sub_zero, Nat.add_zero] at key
    have c0 := D.V0_lift.1
    have := (mul_eq_zero.1 key).resolve_left c0
    rw [show m + r + v - (m + r + v + t - b) = b - t by omega] at this
    rw [show m + r + v - (b - t) = m + r + v + t - b by omega]
    exact sub_eq_zero.1 this
  · rw [mem_Ico] at hs
    by_cases z : V Y n s (n - t) = 0
    · rw [z, zero_mul]
    · exfalso
      have := (D.toNegative.cost (a := n - t) (Nat.dvd_sub ln lt) (by omega) z).1
      have := Nat.le_of_dvd (by omega) this
      omega

/-- **The blank above the slice propagates by `t`**: if `v < z` and `l` divides neither `r + z`
nor `z - v`, the entries `X_{m+r+z-kt, ·}` of the grade-`v` slice vanish as long as the third site
stays in the box. -/
theorem blank_chain (D : Data X Y m n p q l r t M) {v z : ℕ} (v0 : 0 < v) (vl : v < l)
    (vz : v < z) (zM : m + r + z ≤ M) (lz : ¬l ∣ r + z) :
    ∀ k : ℕ, k * t ≤ m + r + z → v + k * t ≤ M + z →
      X (m + r + z - k * t) (m + r + v - (m + r + z - k * t)) = 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have eta := D.eta
  have tpos := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have lzv : ¬(l : ℤ) ∣ (z : ℤ) - v := fun d => by
    have := Int.le_of_dvd (by omega) d
    omega
  intro k
  induction k with
  | zero =>
    intro _ _
    simp only [Nat.zero_mul, Nat.sub_zero]
    rw [Nat.sub_eq_zero_of_le (by omega), D.guard.skX, D.guard.rowX, neg_zero]
  | succ k ih =>
    intro k1 k2
    rw [Nat.succ_mul] at k1 k2 ⊢
    obtain ⟨kt, hkt⟩ : ∃ kt, kt = k * t := ⟨_, rfl⟩
    rw [← hkt] at k1 k2 ih ⊢
    have lkt : l ∣ kt := hkt ▸ lt.mul_left k
    have e1 := ih (by omega) (by omega)
    have step := D.slice_shift (v := v) (b := m + r + z - kt) v0 vl (by omega)
      (by omega) (by omega) (by omega) ?_ ?_
    · rw [e1] at step
      rw [show m + r + z - (kt + t) = m + r + z - kt - t by omega]
      exact step.symm
    · intro d
      have := Nat.dvd_add d lkt
      rw [Nat.sub_add_cancel (by omega), Nat.add_assoc] at this
      exact lz ((Nat.dvd_add_right lm).1 this)
    · intro d
      have d' : (l : ℤ) ∣ ((m + r + v + t - (m + r + z - kt) : ℕ) : ℤ) := by exact_mod_cast d
      have lt' : (l : ℤ) ∣ ((kt + t : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_add lkt lt
      have := dvd_sub lt' d'
      rw [show (((kt + t : ℕ) : ℤ)) - ((m + r + v + t - (m + r + z - kt) : ℕ) : ℤ)
        = (z : ℤ) - v by omega] at this
      exact lzv this

/-- **The `l`-period of the grade-`v` profile at regular sites** (`subsec:negative-ages`): the
entries `X_{m+r-J,J+v}` at two regular `J, J'` of one class modulo `l` agree. -/
theorem period (D : Data X Y m n p q l r t M) {v J J' : ℕ} (vl : v < l) (rJ : r ≤ J)
    (fit : J + v ≤ m + r) (rJ' : r ≤ J') (fit' : J' + v ≤ m + r) (dv : (l : ℤ) ∣ (J' : ℤ) - J)
    (h1 : ¬(l : ℤ) ∣ (J : ℤ) - r) (h2 : ¬l ∣ J + v) :
    X (m + r - J') (J' + v) = X (m + r - J) (J + v) := by
  obtain ⟨l0, q0, p0, -⟩ := D.facts
  have N' := D.toNegative
  have vq : v < q := lt_of_lt_of_le vl (Nat.le_of_dvd q0 D.gcd.dvd_q)
  have reg : Negative.Regular r l v J := ⟨h1, h2⟩
  have reg' : Negative.Regular r l v J' := by
    refine ⟨fun d => h1 ?_, fun d => h2 (Int.natCast_dvd_natCast.1 ?_)⟩
    · have := dvd_sub d dv
      rwa [show (J' : ℤ) - r - ((J' : ℤ) - J) = (J : ℤ) - r by ring] at this
    · have := dvd_sub (Int.natCast_dvd_natCast.2 d) dv
      rwa [show ((J' + v : ℕ) : ℤ) - ((J' : ℤ) - J) = ((J + v : ℕ) : ℤ) by push_cast; ring] at this
  rw [N'.value vq J' rJ' fit' reg', N'.value vq J rJ fit reg]
  obtain ⟨z, hz⟩ := dv
  have mem := AddSubgroup.zsmul_mem _ (N'.l_mem vl) z
  rw [smul_eq_mul] at mem
  have e : (J' : ZMod p) = (J : ZMod p) + ((z * l : ℤ) : ZMod p) := by
    have : (J' : ℤ) = (J : ℤ) + z * l := by
      rw [mul_comm z]
      omega
    have := congrArg (fun u : ℤ => (u : ZMod p)) this
    simpa only [Int.cast_add, Int.cast_natCast] using this
  rw [e]
  exact mem.2 _ ((Negative.regular_iff N'.gcd.dvd_p).1 reg)

/-- **The blank `(r+v, c]`** (`subsec:negative-ages`), read in the first exponent `I = r + z`,
`v < z ≤ η`, with `l ∤ r + z`: the profile entry `X_{r+z, m+v-z}` vanishes, and so does every
entry of its class modulo `l` in the window.  The entry at `j = -z` has a missing mate; the
equation at the first support site carries it into the window. -/
theorem blank_mate (D : Data X Y m n p q l r t M) {v z : ℕ} (v0 : 0 < v) (vl : v < l)
    (vz : v < z) (zM : m + r + z ≤ M) (lz : ¬l ∣ r + z) {J : ℕ} (rJ : r ≤ J)
    (fit : J + v ≤ m + r) (dJ : (l : ℤ) ∣ (J : ℤ) + z) :
    X (m + r - J) (J + v) = 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have mM := D.mM
  have tpos := D.qt
  have tn := D.tn
  have eta := D.eta
  have lq' := Nat.le_of_dvd q0 lq
  have lt' := Nat.le_of_dvd (by omega) lt
  have t0 : 0 < t := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = (r + z + t - 1) / t := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod (r + z + t - 1) t
  have h2 := Nat.mod_lt (r + z + t - 1) t0
  rw [← hk] at h1
  have hc : t * k = k * t := Nat.mul_comm _ _
  have k1 : r + z ≤ k * t := by omega
  have k2 : k * t < r + z + t := by omega
  have chain := D.blank_chain v0 vl vz zM lz k (by omega) (by omega)
  have lkt : l ∣ k * t := lt.mul_left k
  have lzv : ¬(l : ℤ) ∣ (z : ℤ) - v := fun d => by
    have := Int.le_of_dvd (by omega) d
    omega
  have := D.period (v := v) (J := J) (J' := k * t - z) vl rJ fit (by omega) (by omega) ?_ ?_ ?_
  · rw [← this]
    have e1 : m + r - (k * t - z) = m + r + z - k * t := by omega
    have e2 : k * t - z + v = m + r + v - (m + r + z - k * t) := by omega
    rw [e1, e2]
    exact chain
  · have : (l : ℤ) ∣ ((k * t : ℕ) : ℤ) := by exact_mod_cast lkt
    have lm' : (l : ℤ) ∣ (m : ℤ) := by exact_mod_cast lm
    have e : ((k * t - z : ℕ) : ℤ) - J = ((k * t : ℕ) : ℤ) - ((J : ℤ) + z) := by omega
    rw [e]
    exact dvd_sub this dJ
  · intro d
    apply lz
    have := dvd_sub dJ d
    rw [show (J : ℤ) + z - ((J : ℤ) - r) = ((r + z : ℕ) : ℤ) by push_cast; ring] at this
    exact_mod_cast this
  · intro d
    apply lzv
    have d' : (l : ℤ) ∣ ((J + v : ℕ) : ℤ) := by exact_mod_cast d
    have := dvd_sub d' dJ
    rw [show ((J + v : ℕ) : ℤ) - ((J : ℤ) + z) = -((z : ℤ) - v) by push_cast; ring] at this
    exact (dvd_neg).1 this

/-- **The blank `[v-η, -1]`**, the skew mirror of `blank_mate`: first exponents of the class
`v - z` modulo `l`.  The mirror `J ↦ m + r - v - J` of the window. -/
theorem blank_mirror (D : Data X Y m n p q l r t M) {v z : ℕ} (v0 : 0 < v) (vl : v < l)
    (vz : v < z) (zM : m + r + z ≤ M) (lz : ¬l ∣ r + z) {J : ℕ} (rJ : r ≤ J)
    (fit : J + v ≤ m) (dJ : (l : ℤ) ∣ (J : ℤ) + v - r - z) :
    X (m + r - J) (J + v) = 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have lm' : (l : ℤ) ∣ (m : ℤ) := by exact_mod_cast lm
  have := D.blank_mate v0 vl vz zM lz (J := m + r - v - J) (by omega) (by omega) (by
    have := dvd_sub lm' dJ
    rw [show (m : ℤ) - ((J : ℤ) + v - r - z) = ((m + r - v - J : ℕ) : ℤ) + z by omega] at this
    exact this)
  rw [show m + r - (m + r - v - J) = J + v by omega, show m + r - v - J + v = m + r - J by omega,
    D.guard.skX] at this
  exact neg_eq_zero.1 this

end Data

end SkewExistenceAyb.Induction
