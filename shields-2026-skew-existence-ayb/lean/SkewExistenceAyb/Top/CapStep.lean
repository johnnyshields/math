/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.LaterInduction
import SkewExistenceAyb.Algebra.CyclicProduct

/-!
# Mixed support at the divisor: the incoming cap errors

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:anchor-full`, «mixed support before the
singular tests» and `eq:two-cap-error`, when `q = p` and `d < p`.

* `gam`: the correction of `eq:gamma`.
* `AnchorStep`: the earlier grades used at a grade `r`.
* `AnchorStep.err_off`: no incoming error away from the windows.
* `AnchorStep.window`: at a window position, clean mirrored positions give no error and kill the
  current coefficient.
* `AnchorStep.two_cap`: `eq:two-cap-error` does not occur.
* `AnchorStep.xGrid`: the gridding of `x^r`.

**Differs from the paper's route.**  The contradiction for `eq:two-cap-error` and the vanishing of
the current coefficient are two instances of one statement (`window`): the partner lists are
periodic by `lem:product` at the mirrored positions, so the whole non-cap part is periodic and
equals minus the error on the representatives `1 ≤ j ≤ m`, where the error vanishes.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The correction `γ_m` of `eq:gamma`. -/
def gam (x y : ℕ → ℤ → K) (N p H : ℤ) : ℕ → K
  | m => -(diff y (H.toNat + m) p p
      + ∑ u ∈ (Ico 1 m).attach, x u.1 (N - 2 * p - m) * gam x y N p H (m - u.1)) / x 0 p
  termination_by m => m
  decreasing_by
    have := mem_Ico.1 u.2
    omega

omit [CharZero K] in
theorem gam_eq (x y : ℕ → ℤ → K) (N p H : ℤ) (m : ℕ) :
    gam x y N p H m = -(diff y (H.toNat + m) p p
      + ∑ u ∈ Ico 1 m, x u (N - 2 * p - m) * gam x y N p H (m - u)) / x 0 p := by
  rw [gam, sum_attach (Ico 1 m) (fun u => x u (N - 2 * p - m) * gam x y N p H (m - u))]

/-- `eq:gamma`: the difference of `y^v` at the exceptional positions. -/
def Gamma (x y : ℕ → ℤ → K) (N p d H : ℤ) (v : ℕ) : Prop :=
  ¬d ∣ (v : ℤ) - H → ∀ m : ℕ, d ∣ (m : ℤ) → 0 < m → (m : ℤ) < v - H →
    diff y v (N - 2 * p - m) p
      = x (v - H.toNat - m) (p - ((v - H.toNat - m : ℕ) : ℤ)) * gam x y N p H m

/-- The hypotheses of the step at a grade `r` when `q = p` and `d < p`: regular vanishing and the
regular period through `r`, and the gridding, singular period and `eq:gamma` below `r`. -/
structure AnchorStep (N p d H q : ℤ) (G : ℤ → K) (x y : ℕ → ℤ → K) (r : ℕ) : Prop where
  lists : TopData N p d H q G x y
  anchor : q = p
  lt : d < p
  le : (r : ℤ) < p
  regular : ∀ v : ℕ, 0 < v → v ≤ r → XRegular d x v
  period : ∀ v : ℕ, 0 < v → v ≤ r → YRegular N p d H y v
  grid : ∀ u : ℕ, 0 < u → u < r → XGrid N p d q x u
  singular : ∀ u : ℕ, 0 < u → u < r → YSingular N p d H q y u
  gamma : ∀ u : ℕ, 0 < u → u < r → Gamma x y N p d H u

/-- The sum of the two incoming cap terms at `(a, j, N + H - n - a - j)`. -/
def err (x y : ℕ → ℤ → K) (N p H q : ℤ) (n : ℕ) (a j : ℤ) : K :=
  capTerm p q x y n j (N + H - n - a - j) + capTerm p q x y n (N + H - n - a - j) a

namespace AnchorStep

variable {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K} {r : ℕ}

omit [CharZero K] in
theorem two_d (S : AnchorStep N p d H q G x y r) : 2 * d ≤ p := by
  have hd := S.lists.d_pos
  have := S.lt
  obtain ⟨c, hc⟩ := S.lists.d_dvd
  have : 1 < c := by
    by_contra h
    have : d * c ≤ d * 1 := mul_le_mul_of_nonneg_left (by omega) hd.le
    omega
  have : d * 2 ≤ d * c := mul_le_mul_of_nonneg_left (by omega) hd.le
  omega

omit [CharZero K] in
/-- A regular list is read modulo `p` on its whole fitted range, including the positions beyond
`N`. -/
theorem read (S : AnchorStep N p d H q G x y r) {np : ℕ} (hnp : (np : ℤ) = p) {v : ℕ}
    (hv0 : 0 < v) (hv : v ≤ r) {m : ℤ} (h1 : ¬d ∣ m) (h2 : ¬d ∣ H - v - m) (h0 : 0 ≤ m)
    (hm : m ≤ N + H - v) : y v m = y v ((m : ZMod np).val) := by
  have T := S.lists
  have hp := T.p_pos
  have : NeZero np := ⟨by omega⟩
  have hHd := T.H_lt
  have hdp := S.lt
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  rw [ZMod.val_intCast, hnp]
  by_cases hmN : m ≤ N
  · refine TopData.y_emod (N := N) (H := H) (y := y) (v := v) hp
      (fun j => ¬d ∣ j ∧ ¬d ∣ H - v - j) (fun j c => ?_)
      (fun j hj a b c => S.period v hv0 hv j hj.1 hj.2 a b c) ⟨h1, h2⟩ h0 hmN hm
    have h3 : d ∣ c * p := T.d_dvd.mul_left c
    rw [dvd_add_left h3, show H - (v : ℤ) - (j + c * p) = H - v - j - c * p by ring,
      dvd_sub_left h3]
  have e1 : y v m = 0 := by
    by_contra h
    have := (T.y_supp _ _ h).2.2.1
    omega
  have e2 : m % p = m - N := by
    obtain ⟨c, hc⟩ := T.p_dvd_N
    have := S.two_d
    have hH0 := T.H_nonneg
    rw [show m = (m - N) + p * c by omega, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have e3 : y v (m - N) = 0 := by
    by_contra h
    have := (T.y_supp _ _ h).2.1
    omega
  rw [e1, e2, e3]

omit [CharZero K] in
/-- A cap coefficient times a vanishing step. -/
private theorem capTerm_eq_zero {p q : ℤ} {x y : ℕ → ℤ → K} {n : ℕ} {c t : ℤ}
    (h : 0 < p - c → p - c < n → diff y (n - (p - c).toNat) t p = 0) :
    capTerm p q x y n c t = 0 := by
  unfold capTerm
  split_ifs with hc
  · rw [h hc.2.1 hc.2.2, mul_zero]
  · rfl

omit [CharZero K] in
/-- The singular step at an earlier grade, away from the two strips. -/
theorem step_zero (S : AnchorStep N p d H q G x y r) {v : ℕ} (hv0 : 0 < v) (hv : v < r)
    (hvH : ¬d ∣ (v : ℤ) - H) {i : ℤ} (hi0 : 0 ≤ i) (h1 : i + p ≤ N) (h2 : i + p ≤ N + H - v)
    (hs : ∀ m, d ∣ m → 0 < m → m < v - H → i ≠ N - 2 * p - m ∧
      N + H - v - p - i ≠ N - 2 * p - m) : diff y v i p = 0 := by
  have := S.singular v hv0 hv hvH i hi0 h1 h2
    (fun ⟨_, m, a, b, c, e⟩ => (hs m a b c).1 e) (fun ⟨_, m, a, b, c, e⟩ => (hs m a b c).2 e)
  rw [diff, this, sub_self]

/-- **No incoming error away from the windows.** -/
theorem err_off (S : AnchorStep N p d H q G x y r) {n : ℕ} (hn : n ≤ r) {a j : ℤ}
    (hda : d ∣ a) (haH : H < a) (haN : a ≤ N - p) (ha : a ≤ N - p - (n - H))
    (hw : ∀ m : ℤ, d ∣ m → 0 < m → m < n - H → a ≠ N - 2 * p - m)
    (hj1 : ¬d ∣ j) (hj2 : ¬d ∣ H - n - j) (_hj0 : 0 ≤ j) (hjp : j < p) :
    err x y N p H q n a j = 0 := by
  have T := S.lists
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hnp := S.le
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  unfold err
  set k : ℤ := N + H - n - a - j with hk
  have h1 : capTerm p q x y n j k = 0 := by
    refine capTerm_eq_zero fun hs0 hsn => ?_
    set v := n - (p - j).toNat with hv
    have hvz : (v : ℤ) = n - (p - j) := by omega
    have hvH : ¬d ∣ (v : ℤ) - H := fun c => hj2 (by
      have := (c.add hdpd).neg_right
      rwa [show -((v : ℤ) - H + p) = H - n - j by omega] at this)
    have hvk : d ∣ H - v - k := by
      have := (hda.add hdpd).sub hdN
      rwa [show a + p - N = H - (v : ℤ) - k by omega] at this
    refine S.step_zero (by omega) (by omega) hvH (by omega) (by omega) (by omega)
      fun m hm hm0 hmv => ⟨fun e => hvH ?_, fun e => ?_⟩
    · have := (hvk.add (hdN.sub (hdpd.mul_left 2))).sub hm
      rw [e] at this
      rw [show (v : ℤ) - H = -(H - v - (N - 2 * p - m) + (N - 2 * p) - m) by ring]
      exact this.neg_right
    · exact hw m hm hm0 (by omega) (by omega)
  have h2 : capTerm p q x y n k a = 0 := by
    refine capTerm_eq_zero fun hs0 hsn => ?_
    set v := n - (p - k).toNat with hv
    have hvz : (v : ℤ) = n - (p - k) := by omega
    have hvH : ¬d ∣ (v : ℤ) - H := fun c => hj1 (by
      have := (c.add hdpd).add (hda.sub hdN)
      rw [show (v : ℤ) - H + p + (a - N) = -j by omega] at this
      exact (dvd_neg.1 this))
    refine S.step_zero (by omega) (by omega) hvH (by omega) (by omega) (by omega)
      fun m hm hm0 hmv => ⟨fun e => hw m hm hm0 (by omega) e, fun e => hvH ?_⟩
    have := (hda.sub hm).sub (hdpd)
    rw [show (v : ℤ) - H = p - a - (-m) - 2 * p + p by omega] at *
    rw [show p - a - -m - 2 * p + p = -(a - m - 0) by ring]
    rw [sub_zero]
    exact (hda.sub hm).neg_right
  rw [h1, h2, add_zero]

/-- `eq:full-mixed` at a grid leg `a`, with the lists read modulo `p`. -/
theorem mixed_read (S : AnchorStep N p d H q G x y r) {np : ℕ} (hnp : (np : ℤ) = p) {n : ℕ}
    (hn0 : 0 < n) (hn : n ≤ r) {a j : ℤ} (hda : d ∣ a) (haH : H < a) (haN : a < N - p)
    (hj1 : ¬d ∣ j) (hj2 : ¬d ∣ H - n - j) (hj0 : 0 ≤ j) (hjp : j < p)
    (hk : 0 ≤ N + H - n - a - j) :
    ∑ u ∈ range n, x u a * (y (n - u) ((j : ZMod np).val)
        - y (n - u) (((j : ZMod np) + ((a + u : ℤ) : ZMod np)).val))
      + x n a * (G (j + n) - G j) + err x y N p H q n a j = 0 := by
  have T := S.lists
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdk : ¬d ∣ N + H - n - a - j := fun c => hj2 (by
    have := (c.add hda).sub hdN
    rwa [show N + H - n - a - j + a - N = H - n - j by ring] at this)
  have hm := T.mixed hn0 (by omega) (S.regular n hn0 hn)
    (fun u h0 h => S.grid u h0 (by omega)) hda hj1 hdk (by omega) (by omega) hj0 (by omega) hk
    (by omega) (by ring)
  have hsum : ∑ u ∈ range n, x u a * (y (n - u) ((j : ZMod np).val)
        - y (n - u) (((j : ZMod np) + ((a + u : ℤ) : ZMod np)).val))
      = x 0 a * diff y n j a + ∑ u ∈ Ico 1 n, x u a * diff y (n - u) j (a + u) := by
    have hterm : ∀ u ∈ range n, x u a * (y (n - u) ((j : ZMod np).val)
          - y (n - u) (((j : ZMod np) + ((a + u : ℤ) : ZMod np)).val))
        = x u a * diff y (n - u) j (a + u) := by
      intro u hu
      rw [mem_range] at hu
      by_cases hxu : x u a = 0
      · rw [hxu, zero_mul, zero_mul]
      have hdu : d ∣ (u : ℤ) := by
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · exact dvd_zero d
        rcases S.grid u hu0 (by omega) a hxu with ⟨-, h⟩ | ⟨-, h | h⟩
        · exact h
        · have := hda.sub T.d_dvd
          rw [h, show p - (u : ℤ) - p = -u by ring] at this
          exact dvd_neg.1 this
        · omega
      have hv : (((n - u : ℕ)) : ℤ) = n - u := by omega
      have r1 : ¬d ∣ H - ((n - u : ℕ) : ℤ) - j := fun c => hj2 (by
        have := c.sub hdu
        rwa [show H - ((n - u : ℕ) : ℤ) - j - u = H - n - j by omega] at this)
      have r2 : ¬d ∣ j + (a + u) := fun c => hj1 (by
        have := c.sub (hda.add hdu)
        rwa [add_sub_cancel_right] at this)
      have r3 : ¬d ∣ H - ((n - u : ℕ) : ℤ) - (j + (a + u)) := fun c => hj2 (by
        have := c.add hda
        rwa [show H - ((n - u : ℕ) : ℤ) - (j + (a + u)) + a = H - n - j by omega] at this)
      rw [diff, S.read hnp (v := n - u) (by omega) (by omega) hj1 r1 hj0 (by omega),
        S.read hnp (v := n - u) (by omega) (by omega) r2 r3 (by omega) (by omega),
        Int.cast_add j]
    rw [sum_congr rfl hterm, range_eq_Ico, sum_eq_sum_Ico_succ_bot hn0]
    simp only [zero_add, Nat.sub_zero, Nat.cast_zero, add_zero]
  rw [hsum]
  unfold err
  linear_combination hm

/-- **A window position with clean mirrors.**  Let `a = N - i p - m` with `i = 1, 2` and
`0 < m < n - H` on the grid, and let `c` be a regular class.  If the mirrored positions
`N - u - a` of all active earlier coefficients carry no incoming error on that class, at any total
`≤ n` congruent to `n`, then neither does `a`, and the current coefficient at `a` vanishes when
`G` changes under `n` on the class. -/
theorem window (S : AnchorStep N p d H q G x y r) {n : ℕ} (hn0 : 0 < n) (hn : n ≤ r) {i a m : ℤ}
    (hi : i = 1 ∨ i = 2) (ha : a = N - i * p - m) (hdm : d ∣ m) (hm0 : 0 < m) (hm : m < n - H)
    {c : ℤ} (hc1 : ¬d ∣ c) (hc2 : ¬d ∣ H - n - c)
    (clean : ∀ u : ℕ, u < n → x u a ≠ 0 → ∀ n' : ℕ, 0 < n' → n' ≤ n → d ∣ (n : ℤ) - n' →
      ∀ j, d ∣ j - c → 0 ≤ j → j < p → err x y N p H q n' (N - u - a) j = 0) :
    (∀ j, d ∣ j - c → 0 ≤ j → j < p → 0 ≤ N + H - n - a - j → N + H - n - a - j ≤ N →
        err x y N p H q n a j = 0) ∧
      (G (c + n) ≠ G c → x n a = 0) := by
  have T := S.lists
  have hd := T.d_pos
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have h2d := S.two_d
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  have hda : d ∣ a := by
    rw [ha]
    exact (hdN.sub (hdpd.mul_left i)).sub hdm
  have hip : p ≤ i * p ∧ i * p ≤ 2 * p := by rcases hi with h | h <;> subst h <;> omega
  have hmp : m < p := by omega
  have haN : a < N - p := by omega
  have haH : H < a := by omega
  obtain ⟨np, hnp⟩ : ∃ k : ℕ, (k : ℤ) = p := ⟨p.toNat, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ k : ℕ, (k : ℤ) = d := ⟨d.toNat, by omega⟩
  have : NeZero np := ⟨by omega⟩
  have : NeZero nd := ⟨by omega⟩
  have hdvd : nd ∣ np := by
    rw [← Int.natCast_dvd_natCast, hnd, hnp]
    exact hdpd
  obtain ⟨mm, hmm⟩ := hdvd
  have : NeZero mm := ⟨fun h => by
    rw [h, mul_zero] at hmm
    exact NeZero.ne np hmm⟩
  set π := ZMod.castHom (show nd ∣ np from ⟨mm, hmm⟩) (ZMod nd) with hπ
  have hπ0 : ∀ b : ℤ, π (b : ZMod np) = 0 ↔ d ∣ b := fun b => by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hnd]
  -- the cycle of the class of `c`
  have hφ0 : ((Int.castAddHom (ZMod np)).comp (AddMonoidHom.mulLeft d)) (mm : ℤ) = 0 := by
    change ((d * (mm : ℤ) : ℤ) : ZMod np) = 0
    rw [← hnd, ← Nat.cast_mul, ← hmm, Int.cast_natCast, ZMod.natCast_self]
  set φ : ZMod mm →+ ZMod np := ZMod.lift mm ⟨_, hφ0⟩ with hφdef
  have hφ : ∀ t : ℤ, φ (t : ZMod mm) = ((d * t : ℤ) : ZMod np) := fun t => by
    rw [hφdef, ZMod.lift_coe]
    rfl
  have hφπ : ∀ z, π (φ z) = 0 := fun z => by
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
    rw [hφ, hπ0]
    exact dvd_mul_right d t
  set Z : ℕ → ZMod np → K := fun v w => y v w.val with hZ
  -- a position of the class, as an integer representative
  have hrep : ∀ t : ZMod np, π t = π c → d ∣ (t.val : ℤ) - c ∧ (t.val : ℤ) < p := by
    intro t ht
    refine ⟨?_, by have := t.val_lt; omega⟩
    have h1 : (((t.val : ℤ)) : ZMod np) = t := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← h1, map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, hnd] at ht
    have := ht.neg_right
    rwa [neg_sub] at this
  have hreg : ∀ (n' : ℕ), d ∣ (n : ℤ) - n' → ∀ j, d ∣ j - c → ¬d ∣ j ∧ ¬d ∣ H - n' - j := by
    intro n' hn' j hj
    refine ⟨fun e => hc1 ?_, fun e => hc2 ?_⟩
    · have := e.sub hj
      rwa [sub_sub_cancel] at this
    · have := (e.add hj).sub hn'
      rwa [show H - (n' : ℤ) - j + (j - c) - (n - n') = H - n - c by ring] at this
  have hG : ∀ (n' : ℕ), d ∣ (n : ℤ) - n' → ∀ j, d ∣ j - c →
      G (j + n') - G j = G (c + n) - G c := by
    intro n' hn' j hj
    rw [T.G_congr (b := j + n') (c := c + n) (by
      have := hj.sub hn'
      rwa [show j - c - ((n : ℤ) - n') = j + n' - (c + n) by ring] at this), T.G_congr hj]
  -- the partner lists have period `m`
  have hper : ∀ u : ℕ, u < n → x u a ≠ 0 → d ∣ (u : ℤ) ∧
      ∀ t : ZMod np, π t = π c → Z (n - u) (t + (m : ZMod np)) = Z (n - u) t := by
    intro u hun hxu
    have hdu : d ∣ (u : ℤ) := by
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · exact dvd_zero d
      rcases S.grid u hu0 (by omega) a hxu with ⟨-, h⟩ | ⟨-, h | h⟩
      · exact h
      · have := hda.sub hdpd
        rw [h, show p - (u : ℤ) - p = -u by ring] at this
        exact dvd_neg.1 this
      · omega
    refine ⟨hdu, fun t ht => ?_⟩
    set a' : ℤ := N - u - a with ha'
    have hda' : d ∣ a' := (hdN.sub hdu).sub hda
    have ha'3 : a' < 3 * p ∧ 0 < a' := by omega
    have hda'd : d ≤ a' := Int.le_of_dvd ha'3.2 hda'
    have hxa' : x u a' ≠ 0 := by
      rw [ha', T.x_odd]
      exact neg_ne_zero.2 hxu
    -- the identity at the mirrored position, at every total congruent to `n`
    set v0 := n % nd with hv0
    set F : ℕ → ZMod mm → K := fun b z =>
      if v0 + nd * b = 0 then 0 else Z (v0 + nd * b) ((c : ZMod np) + φ z) with hF
    set sh : ℕ → ZMod mm := fun α => ((a' / d + α : ℤ) : ZMod mm) with hsh
    set cc : ℕ → K := fun α => x (nd * α) a' with hcc
    have hsum : ∀ t' ≤ n / nd, ∃ β, ∀ z, ∑ e ∈ antidiagonal t',
        cc e.1 * (F e.2 (z + sh e.1) - F e.2 z) = β := by
      intro t' ht'
      set n' := v0 + nd * t' with hn'
      have hn'n : n' ≤ n := by
        have h1 := Nat.mod_add_div n nd
        have h2 : nd * t' ≤ nd * (n / nd) := Nat.mul_le_mul_left _ ht'
        omega
      have hnn' : d ∣ (n : ℤ) - n' := by
        have e : n = n' + nd * (n / nd - t') := by
          have h1 := Nat.mod_add_div n nd
          have h2 : nd * t' ≤ nd * (n / nd) := Nat.mul_le_mul_left _ ht'
          rw [Nat.mul_sub]
          omega
        refine ⟨((n / nd - t' : ℕ) : ℤ), ?_⟩
        rw [← hnd]
        have e' := congrArg (fun k : ℕ => (k : ℤ)) e
        push_cast at e' ⊢
        omega
      rcases Nat.eq_zero_or_pos n' with h0 | h0
      · refine ⟨0, fun z => sum_eq_zero fun e he => ?_⟩
        rw [HasAntidiagonal.mem_antidiagonal] at he
        have : v0 + nd * e.2 = 0 := by
          have : nd * e.2 ≤ nd * t' := Nat.mul_le_mul_left _ (by omega)
          omega
        simp only [hF, ite_eq_left this, sub_self, mul_zero]
      refine ⟨x n' a' * (G (c + n) - G c), fun z => ?_⟩
      set j : ℤ := (((c : ZMod np) + φ z).val : ℤ) with hj
      have hcj : π ((c : ZMod np) + φ z) = π c := by rw [map_add, hφπ, add_zero]
      obtain ⟨hjc, hjp⟩ := hrep _ hcj
      have hj0 : 0 ≤ j := Int.natCast_nonneg _
      have hjz : (j : ZMod np) = (c : ZMod np) + φ z := by
        rw [hj, Int.cast_natCast, ZMod.natCast_zmod_val]
      obtain ⟨hj1, hj2⟩ := hreg n' hnn' j hjc
      have hk : 0 ≤ N + H - n' - a' - j := by omega
      have h := S.mixed_read hnp h0 (by omega) hda' (by omega) (by omega) hj1 hj2 hj0 hjp hk
      rw [clean u hun hxu n' h0 hn'n hnn' j hjc hj0 hjp, add_zero, hG n' hnn' j hjc] at h
      have key : ∑ w ∈ range n', x w a' * (y (n' - w) ((j : ZMod np).val)
            - y (n' - w) (((j : ZMod np) + ((a' + w : ℤ) : ZMod np)).val))
          = -∑ e ∈ antidiagonal t', cc e.1 * (F e.2 (z + sh e.1) - F e.2 z) := by
        set g : ℕ → K := fun w => if w < n' then x w a' * (y (n' - w) ((j : ZMod np).val)
          - y (n' - w) (((j : ZMod np) + ((a' + w : ℤ) : ZMod np)).val)) else 0 with hg
        have h1 : ∑ w ∈ range n', x w a' * (y (n' - w) ((j : ZMod np).val)
              - y (n' - w) (((j : ZMod np) + ((a' + w : ℤ) : ZMod np)).val))
            = ∑ w ∈ range (n' + 1), g w := by
          rw [sum_range_succ, show g n' = 0 from ite_eq_right (lt_irrefl _), add_zero]
          exact sum_congr rfl fun w hw => (ite_eq_left (mem_range.1 hw)).symm
        have h2 : ∑ w ∈ range (n' + 1), g w = ∑ α ∈ range (t' + 1), g (nd * α) := by
          rw [← sum_image (f := g) (g := fun α => nd * α) (s := range (t' + 1))
            fun a _ b _ e => Nat.eq_of_mul_eq_mul_left (NeZero.pos nd) e]
          symm
          refine sum_subset (fun w hw => ?_) fun w hw hw' => ?_
          · obtain ⟨α, hα, rfl⟩ := mem_image.1 hw
            rw [mem_range] at hα ⊢
            have : nd * α ≤ nd * t' := Nat.mul_le_mul_left _ (by omega)
            omega
          · rw [mem_range] at hw
            simp only [hg]
            split_ifs with hwn
            swap
            · rfl
            refine mul_eq_zero_of_left (by_contra fun hx => ?_) _
            have hdw : nd ∣ w := by
              rcases Nat.eq_zero_or_pos w with rfl | hw0
              · exact dvd_zero _
              rw [← Int.natCast_dvd_natCast, hnd]
              rcases S.grid w hw0 (by omega) a' hx with ⟨-, h⟩ | ⟨-, h | h⟩
              · exact h
              · have := hda'.sub hdpd
                rw [h, show p - (w : ℤ) - p = -w by ring] at this
                exact dvd_neg.1 this
              · omega
            obtain ⟨α, rfl⟩ := hdw
            refine hw' (mem_image.2 ⟨α, mem_range.2 ?_, rfl⟩)
            by_contra hα
            have h3 : nd * (t' + 1) ≤ nd * α := Nat.mul_le_mul_left _ (by omega)
            have h4 : v0 < nd := Nat.mod_lt _ (NeZero.pos nd)
            rw [Nat.mul_add] at h3
            omega
        rw [h1, h2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun α b => cc α * (F b (z + sh α) - F b z)), ← sum_neg_distrib]
        refine sum_congr rfl fun α hα => ?_
        rw [mem_range] at hα
        have hαt : nd * α ≤ nd * t' := Nat.mul_le_mul_left _ (by omega)
        have hv : n' - nd * α = v0 + nd * (t' - α) := by
          rw [Nat.mul_sub]
          omega
        simp only [hg]
        split_ifs with hwn
        swap
        · have : v0 + nd * (t' - α) = 0 := by omega
          simp only [hF, ite_eq_left this, sub_self, mul_zero, neg_zero]
        have hne : v0 + nd * (t' - α) ≠ 0 := by omega
        have hshift : φ (z + sh α) = φ z + ((a' + (nd * α : ℕ) : ℤ) : ZMod np) := by
          rw [map_add, hsh]
          simp only
          rw [hφ, mul_add, Int.mul_ediv_cancel' hda', ← hnd]
          push_cast
          ring
        simp only [hF, ite_eq_right hne, hcc, hZ]
        rw [hv, hshift, hjz, ← add_assoc]
        ring
      rw [key] at h
      linear_combination -h
    have hdiv : u / nd * nd = u := Nat.div_mul_cancel (by
      rw [← Int.natCast_dvd_natCast, hnd]
      exact hdu)
    have hun' : u / nd ≤ n / nd := Nat.div_le_div_right (by omega)
    have hαβ : u / nd + (n / nd - u / nd) = n / nd := by omega
    have hv : v0 + nd * (n / nd - u / nd) = n - u := by
      have h1 := Nat.mod_add_div n nd
      have h2 : nd * (u / nd) ≤ nd * (n / nd) := Nat.mul_le_mul_left _ hun'
      rw [mul_comm] at hdiv
      rw [Nat.mul_sub]
      omega
    -- the class as a translate of the cycle
    obtain ⟨z, hz⟩ : ∃ z : ZMod mm, t = (c : ZMod np) + φ z := by
      have h1 : (((t.val : ℤ)) : ZMod np) = t := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      obtain ⟨e, he⟩ := (hrep t ht).1
      refine ⟨(e : ZMod mm), ?_⟩
      rw [hφ, ← he, ← Int.cast_add, add_sub_cancel, h1]
    have := mul_diff_eq_zero cc sh F (n / nd) hsum hαβ.le z
    have hcc' : cc (u / nd) ≠ 0 := by
      simp only [hcc]
      rwa [mul_comm, hdiv]
    have hne : v0 + nd * (n / nd - u / nd) ≠ 0 := by omega
    have h2 := (mul_eq_zero.1 this).resolve_left hcc'
    simp only [hF, ite_eq_right hne, sub_eq_zero] at h2
    rw [hv] at h2
    have hshift : φ (z + sh (u / nd)) = φ z + (m : ZMod np) := by
      rw [map_add, hsh]
      simp only
      rw [hφ, mul_add, Int.mul_ediv_cancel' hda']
      have e : a' + d * ((u / nd : ℕ) : ℤ) = i * p + m := by
        rw [← hnd, ← Nat.cast_mul, mul_comm, hdiv]
        omega
      rw [e, Int.cast_add, Int.cast_mul, show (p : ZMod np) = 0 by
        rw [← hnp, Int.cast_natCast, ZMod.natCast_self], mul_zero, zero_add]
    rw [hz, add_assoc, ← hshift]
    exact h2
  -- the non-cap part
  set P : ZMod np → K := fun t => ∑ u ∈ range n, x u a * (Z (n - u) t - Z (n - u) (t + (u : ℤ)))
    + x n a * (G (c + n) - G c) with hP
  have hπm : π (m : ZMod np) = 0 := (hπ0 m).2 hdm
  have hPper : ∀ t, π t = π c → P (t + (m : ZMod np)) = P t := by
    intro t ht
    simp only [hP]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    by_cases hxu : x u a = 0
    · rw [hxu, zero_mul, zero_mul]
    obtain ⟨hdu, h⟩ := hper u (mem_range.1 hu) hxu
    rw [h t ht, add_right_comm, h _ (by rw [map_add, (hπ0 _).2 hdu, add_zero, ht])]
  have hPerr : ∀ j, d ∣ j - c → 0 ≤ j → j < p → 0 ≤ N + H - n - a - j →
      N + H - n - a - j ≤ N → P (j : ZMod np) = -err x y N p H q n a j := by
    intro j hj hj0 hjp hk _
    obtain ⟨hj1, hj2⟩ := hreg n (by rw [sub_self]; exact dvd_zero d) j hj
    have h := S.mixed_read hnp hn0 hn hda haH haN hj1 hj2 hj0 hjp hk
    rw [hG n (by rw [sub_self]; exact dvd_zero d) j hj] at h
    have e : ∑ u ∈ range n, x u a * (y (n - u) ((j : ZMod np).val)
          - y (n - u) (((j : ZMod np) + ((a + u : ℤ) : ZMod np)).val))
        = ∑ u ∈ range n, x u a * (Z (n - u) (j : ZMod np)
          - Z (n - u) ((j : ZMod np) + (u : ℤ))) := by
      refine sum_congr rfl fun u hu => ?_
      by_cases hxu : x u a = 0
      · rw [hxu, zero_mul, zero_mul]
      obtain ⟨hdu, hpm⟩ := hper u (mem_range.1 hu) hxu
      have hcl : π ((j : ZMod np) + ((a + u : ℤ) : ZMod np)) = π c := by
        rw [map_add, (hπ0 _).2 (hda.add hdu), add_zero, map_intCast, map_intCast,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hnd]
        have := hj.neg_right
        rwa [neg_sub] at this
      have e : (j : ZMod np) + ((a + u : ℤ) : ZMod np) + (m : ZMod np)
          = (j : ZMod np) + (u : ℤ) := by
        have h1 : ((a + u + m : ℤ) : ZMod np) = ((u : ℤ) : ZMod np) := by
          rw [show a + u + m = u + (N - i * p) by omega, Int.cast_add,
            (show (((N - i * p : ℤ)) : ZMod np) = 0 by
              rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hnp]
              exact T.p_dvd_N.sub (dvd_mul_left p i)), add_zero]
        rw [add_assoc, ← Int.cast_add, h1]
      change x u a * (Z (n - u) j - Z (n - u) ((j : ZMod np) + ((a + u : ℤ) : ZMod np))) = _
      rw [← e, hpm _ hcl]
    rw [e] at h
    simp only [hP]
    linear_combination h
  -- the error vanishes on the representatives `1 ≤ j ≤ m`
  have herr : ∀ j, d ∣ j - c → 0 ≤ j → j ≤ m → err x y N p H q n a j = 0 := by
    intro j hj hj0 hjm
    obtain ⟨hj1, hj2⟩ := hreg n (by rw [sub_self]; exact dvd_zero d) j hj
    have hj1' : 1 ≤ j := by
      rcases eq_or_lt_of_le hj0 with e | e
      · exact absurd (e ▸ dvd_zero d) hj1
      · omega
    unfold err
    set k : ℤ := N + H - n - a - j with hk
    have h1 : capTerm p q x y n j k = 0 := by
      refine capTerm_eq_zero fun hs0 hsn => ?_
      set v := n - (p - j).toNat with hv
      have hvz : (v : ℤ) = n - (p - j) := by omega
      have hvH : ¬d ∣ (v : ℤ) - H := fun e => hj2 (by
        have := (e.add hdpd).neg_right
        rwa [show -((v : ℤ) - H + p) = H - n - j by omega] at this)
      have hvk : d ∣ H - v - k := by
        have := (hda.add hdpd).sub hdN
        rwa [show a + p - N = H - (v : ℤ) - k by omega] at this
      refine S.step_zero (by omega) (by omega) hvH (by omega) (by omega) (by omega)
        fun m' hm' hm'0 hm'v => ⟨fun e => hvH ?_, fun e => by
          rcases hi with h | h <;> subst h <;> omega⟩
      have := (hvk.add (hdN.sub (hdpd.mul_left 2))).sub hm'
      rw [e] at this
      rw [show (v : ℤ) - H = -(H - v - (N - 2 * p - m') + (N - 2 * p) - m') by ring]
      exact this.neg_right
    have h2 : capTerm p q x y n k a = 0 := by
      refine capTerm_eq_zero fun hs0 hsn => ?_
      set v := n - (p - k).toNat with hv
      have hvz : (v : ℤ) = n - (p - k) := by omega
      have hvH : ¬d ∣ (v : ℤ) - H := fun e => hj1 (by
        have := (e.add hdpd).add (hda.sub hdN)
        rw [show (v : ℤ) - H + p + (a - N) = -j by omega] at this
        exact dvd_neg.1 this)
      have hi1 : i = 1 := by
        rcases hi with h | h
        · exact h
        · subst h
          omega
      subst hi1
      refine S.step_zero (by omega) (by omega) hvH (by omega) (by omega) (by omega)
        fun m' hm' hm'0 hm'v => ⟨fun e => by omega, fun e => hvH ?_⟩
      have := (hda.sub hm').sub hdpd
      rw [show (v : ℤ) - H = -(a - m' - p) by omega]
      exact this.neg_right
    rw [h1, h2, add_zero]
  -- hence the non-cap part vanishes on the whole class
  have hP0 : ∀ t, π t = π c → P t = 0 := by
    intro t ht
    obtain ⟨htc, htp⟩ := hrep t ht
    set mn := m.toNat with hmn
    have hmnz : (mn : ℤ) = m := by omega
    set g := Nat.gcd np mn with hg
    have hdg : nd ∣ g := Nat.dvd_gcd ⟨mm, hmm⟩ (by
      rw [← Int.natCast_dvd_natCast, hnd, hmnz]
      exact hdm)
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos np)
    set j0 := t.val % g with hj0
    have hjg : j0 < g := Nat.mod_lt _ hg0
    have hgm : g ≤ mn := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    have hjc : d ∣ (j0 : ℤ) - c := by
      have h1 : d ∣ (j0 : ℤ) - t.val := by
        have h2 : d ∣ (g : ℤ) := by
          rw [← hnd]
          exact_mod_cast hdg
        have h3 : (j0 : ℤ) - t.val = -((g : ℤ) * (t.val / g : ℕ)) := by
          have := Nat.mod_add_div t.val g
          have e := congrArg (fun k : ℕ => (k : ℤ)) this
          push_cast at e ⊢
          omega
        rw [h3]
        exact (h2.mul_right _).neg_right
      have := h1.add htc
      rwa [sub_add_sub_cancel] at this
    have hj0t : (((j0 : ℤ)) : ZMod np)
        = t + (-((t.val / g : ℕ) : ℤ) * Nat.gcdB np mn) • (m : ZMod np) := by
      have hb := Nat.gcd_eq_gcd_ab np mn
      rw [← hg] at hb
      have h1 := congrArg (fun k : ℤ => (k : ZMod np)) hb
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add] at h1
      have h2 := congrArg (fun k : ℕ => (k : ZMod np)) (Nat.mod_add_div t.val g)
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← hj0] at h2
      rw [h1] at h2
      have hmc : (m : ZMod np) = (mn : ZMod np) := by rw [← hmnz, Int.cast_natCast]
      rw [zsmul_eq_mul, hmc, Int.cast_natCast]
      generalize t.val / g = qq at h2 ⊢
      push_cast
      linear_combination h2
    have hzs : ∀ k : ℤ, P (t + k • (m : ZMod np)) = P t := by
      have hcl : ∀ k : ℤ, π (t + k • (m : ZMod np)) = π c := fun k => by
        rw [map_add, map_zsmul, hπm, smul_zero, add_zero, ht]
      intro k
      induction k using Int.induction_on with
      | zero => rw [zero_smul, add_zero]
      | succ k ih => rw [add_smul, one_smul, ← add_assoc, hPper _ (hcl _), ih]
      | pred k ih =>
        rw [← ih]
        have := hPper _ (hcl (-(k : ℤ) - 1))
        rw [add_assoc, ← add_one_zsmul, sub_add_cancel] at this
        exact this.symm
    rw [← hzs (-((t.val / g : ℕ) : ℤ) * Nat.gcdB np mn), ← hj0t,
      hPerr j0 hjc (Int.natCast_nonneg _) (by omega) (by omega) (by omega),
      herr j0 hjc (Int.natCast_nonneg _) (by omega), neg_zero]
  refine ⟨fun j hj hj0 hjp hk hkN => ?_, fun hGc => ?_⟩
  · have h1 : π (j : ZMod np) = π c := by
      rw [map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, hnd]
      have := hj.neg_right
      rwa [neg_sub] at this
    have := hPerr j hj hj0 hjp hk hkN
    rw [hP0 _ h1, eq_comm, neg_eq_zero] at this
    exact this
  · have hsum := sum_eq_zero fun (t : ZMod np) (ht : t ∈ univ.filter (fun t => π t = π c)) =>
      hP0 t (mem_filter.1 ht).2
    simp only [hP] at hsum
    rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul] at hsum
    have h0 : ∑ u ∈ range n, ∑ t ∈ univ.filter (fun t => π t = π c),
        x u a * (Z (n - u) t - Z (n - u) (t + (u : ℤ))) = 0 := by
      refine sum_eq_zero fun u hu => ?_
      by_cases hxu : x u a = 0
      · exact sum_eq_zero fun _ _ => by rw [hxu, zero_mul]
      rw [← mul_sum]
      refine mul_eq_zero_of_right _ (sum_fiber_sub_eq_zero π.toAddMonoidHom _ _ ?_)
      exact (hπ0 _).2 (hper u (mem_range.1 hu) hxu).1
    rw [h0, zero_add] at hsum
    have hcard : ((univ.filter (fun t => π t = π c)).card : K) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨(c : ZMod np), mem_filter.2 ⟨mem_univ _, rfl⟩⟩)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left hcard)).resolve_right
      (sub_ne_zero.2 hGc)

/-- The error at a window position `N - 2p - m`: the two cap terms are equal. -/
theorem err_window (S : AnchorStep N p d H q G x y r) {n : ℕ} (hn : n ≤ r) {m : ℕ}
    (hdm : d ∣ (m : ℤ)) (hm0 : 0 < m) (hm : (m : ℤ) < n - H) {j : ℤ} (hj1 : ¬d ∣ j)
    (hj2 : ¬d ∣ H - n - j) (hj0 : 0 ≤ j) (hjp : j < p) (s : ℕ) (hs : (s : ℤ) = p - j) :
    err x y N p H q n (N - 2 * p - m) j
      = if s + m + H.toNat < n then
          2 * x s (p - s) * x (n - H.toNat - m - s) (p - ((n - H.toNat - m - s : ℕ) : ℤ))
            * gam x y N p H m
        else 0 := by
  have T := S.lists
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have hq := S.anchor
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  have hmp : (m : ℤ) < p := by omega
  have hHn : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hH0
  have hj' : 0 < j := by
    rcases eq_or_lt_of_le hj0 with e | e
    · exact absurd (e ▸ dvd_zero d) hj1
    · exact e
  set a : ℤ := N - 2 * p - m with ha
  set k : ℤ := N + H - n - a - j with hk
  have hda : d ∣ a := (hdN.sub (hdpd.mul_left 2)).sub hdm
  -- the step from `k` is the step from `a`, by oddness
  have mirror : ∀ v : ℕ, (v : ℤ) = n - s → diff y v k p = diff y v a p := by
    intro v hv
    have e1 : y v k = -y v (a + p) := by
      rw [show k = N + H - v - (a + p) by omega, T.y_odd]
    have e2 : y v (k + p) = -y v a := by
      rw [show k + p = N + H - v - a by omega, T.y_odd]
    rw [diff, diff, e1, e2]
    ring
  have hvH : ∀ v : ℕ, (v : ℤ) = n - s → ¬d ∣ (v : ℤ) - H := fun v hv c => hj2 (by
    have := (c.add hdpd).neg_right
    rwa [show -((v : ℤ) - H + p) = H - n - j by omega] at this)
  unfold err
  rw [← hk]
  split_ifs with hw
  · set w := n - H.toNat - m - s with hwdef
    have hwz : (w : ℤ) = n - H - m - s := by omega
    have hw0 : 0 < w := by omega
    have c1 : capTerm p q x y n j k
        = x s (p - s) * (x w (p - w) * gam x y N p H m) := by
      have hc : q = p ∧ 0 < p - j ∧ p - j < n := ⟨hq, by omega, by omega⟩
      have hs' : (p - j).toNat = s := by omega
      have hv : (((n - s : ℕ)) : ℤ) = n - s := by omega
      rw [capTerm, ite_eq_left hc, hs', mirror _ hv,
        S.gamma (n - s) (by omega) (by omega) (hvH _ hv) m hdm hm0 (by omega),
        show n - s - H.toNat - m = w by omega, show j = p - s by omega]
    have c2 : capTerm p q x y n k a
        = x w (p - w) * (x s (p - s) * gam x y N p H m) := by
      have hc : q = p ∧ 0 < p - k ∧ p - k < n := ⟨hq, by omega, by omega⟩
      have hw' : (p - k).toNat = w := by omega
      have hv : (((n - w : ℕ)) : ℤ) = n - w := by omega
      have hv' : ¬d ∣ ((n - w : ℕ) : ℤ) - H := fun c => hj1 (by
        have := (hdpd.sub c).add hdm
        rwa [show p - (((n - w : ℕ) : ℤ) - H) + m = j by omega] at this)
      rw [capTerm, ite_eq_left hc, hw', S.gamma (n - w) (by omega) (by omega) hv' m hdm hm0
        (by omega), show n - w - H.toNat - m = s by omega, show k = p - w by omega]
    rw [c1, c2]
    ring
  · have c2 : capTerm p q x y n k a = 0 := by
      rw [capTerm, ite_eq_right]
      omega
    have c1 : capTerm p q x y n j k = 0 := by
      refine capTerm_eq_zero fun hs0 hsn => ?_
      have hs' : (p - j).toNat = s := by omega
      have hv : (((n - s : ℕ)) : ℤ) = n - s := by omega
      rw [hs', mirror _ hv]
      refine S.step_zero (by omega) (by omega) (hvH _ hv) (by omega) (by omega) (by omega)
        fun m' hm' hm'0 hm'v => ⟨fun e => by omega, fun e => hvH _ hv ?_⟩
      have := (hda.sub hm').sub hdpd
      rw [show ((n - s : ℕ) : ℤ) - H = -(a - m' - p) by omega]
      exact this.neg_right
    rw [c1, c2, add_zero]

/-- A mirrored position of a window is either off the windows or a window of the second kind. -/
theorem clean_of (S : AnchorStep N p d H q G x y r) {n' : ℕ} (hn : n' ≤ r) {a' j : ℤ}
    (hda : d ∣ a') (ha0 : 0 < a') (ha3 : a' < 3 * p) (hj1 : ¬d ∣ j) (hj2 : ¬d ∣ H - n' - j)
    (hj0 : 0 ≤ j) (hjp : j < p)
    (hw : ∀ m : ℤ, d ∣ m → 0 < m → m < n' - H → a' = N - 2 * p - m →
      err x y N p H q n' a' j = 0) : err x y N p H q n' a' j = 0 := by
  have T := S.lists
  have hHd := T.H_lt
  have hH0 := T.H_nonneg
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  by_cases h : ∃ m : ℤ, d ∣ m ∧ 0 < m ∧ m < n' - H ∧ a' = N - 2 * p - m
  · obtain ⟨m, h1, h2, h3, h4⟩ := h
    exact hw m h1 h2 h3 h4
  have := Int.le_of_dvd ha0 hda
  exact S.err_off hn hda (by omega) (by omega) (by omega)
    (fun m h1 h2 h3 h4 => h ⟨m, h1, h2, h3, h4⟩) hj1 hj2 hj0 hjp

/-- **`eq:two-cap-error` does not occur**: no incoming error at a window position of the second
kind. -/
theorem two_cap (S : AnchorStep N p d H q G x y r) {n : ℕ} (hn : n ≤ r) {m : ℕ}
    (hdm : d ∣ (m : ℤ)) (hm0 : 0 < m) (hm : (m : ℤ) < n - H) {j : ℤ} (hj1 : ¬d ∣ j)
    (hj2 : ¬d ∣ H - n - j) (hj0 : 0 ≤ j) (hjp : j < p) :
    err x y N p H q n (N - 2 * p - m) j = 0 := by
  classical
  have T := S.lists
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  have hHn : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hH0
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = p - j := ⟨(p - j).toNat, by omega⟩
  rw [S.err_window hn hdm hm0 hm hj1 hj2 hj0 hjp s hs]
  split_ifs with hw
  swap
  · rfl
  by_contra hne
  set α : ℕ → K := fun t => x t (p - t) with hα
  have hne' : 2 * α s * α (n - H.toNat - m - s) * gam x y N p H m ≠ 0 := hne
  have h1 : α s ≠ 0 := fun h => hne' (by rw [h]; ring)
  have h2 : α (n - H.toNat - m - s) ≠ 0 := fun h => hne' (by rw [h]; ring)
  have h3 : gam x y N p H m ≠ 0 := fun h => hne' (by rw [h]; ring)
  have hj' : 0 < j := by
    rcases eq_or_lt_of_le hj0 with e | e
    · exact absurd (e ▸ dvd_zero d) hj1
    · exact e
  -- the first active costs in the two classes and the first correction
  set w := n - H.toNat - m - s with hwdef
  have ex1 : ∃ t : ℕ, 0 < t ∧ d ∣ (t : ℤ) - s ∧ α t ≠ 0 :=
    ⟨s, by omega, by rw [sub_self]; exact dvd_zero d, h1⟩
  have ex2 : ∃ t : ℕ, 0 < t ∧ d ∣ (t : ℤ) - w ∧ α t ≠ 0 :=
    ⟨w, by omega, by rw [sub_self]; exact dvd_zero d, h2⟩
  have ex3 : ∃ t : ℕ, 0 < t ∧ d ∣ (t : ℤ) ∧ gam x y N p H t ≠ 0 := ⟨m, hm0, hdm, h3⟩
  obtain ⟨s00, s0d, s0ne⟩ := Nat.find_spec ex1
  obtain ⟨w00, w0d, w0ne⟩ := Nat.find_spec ex2
  obtain ⟨m00, m0d, m0ne⟩ := Nat.find_spec ex3
  have s0le : Nat.find ex1 ≤ s := Nat.find_min' ex1 ⟨by omega, by
    rw [sub_self]; exact dvd_zero d, h1⟩
  have w0le : Nat.find ex2 ≤ w := Nat.find_min' ex2 ⟨by omega, by
    rw [sub_self]; exact dvd_zero d, h2⟩
  have m0le : Nat.find ex3 ≤ m := Nat.find_min' ex3 ⟨hm0, hdm, h3⟩
  have s0min : ∀ t : ℕ, 0 < t → d ∣ (t : ℤ) - s → α t ≠ 0 → Nat.find ex1 ≤ t :=
    fun t a b c => Nat.find_min' ex1 ⟨a, b, c⟩
  have w0min : ∀ t : ℕ, 0 < t → d ∣ (t : ℤ) - w → α t ≠ 0 → Nat.find ex2 ≤ t :=
    fun t a b c => Nat.find_min' ex2 ⟨a, b, c⟩
  have m0min : ∀ t : ℕ, 0 < t → d ∣ (t : ℤ) → gam x y N p H t ≠ 0 → Nat.find ex3 ≤ t :=
    fun t a b c => Nat.find_min' ex3 ⟨a, b, c⟩
  generalize Nat.find ex1 = s0 at s00 s0d s0ne s0le s0min
  generalize Nat.find ex2 = w0 at w00 w0d w0ne w0le w0min
  generalize Nat.find ex3 = m0 at m00 m0d m0ne m0le m0min
  set n0 := s0 + w0 + m0 + H.toNat with hn0
  have hn0n : n0 ≤ n := by omega
  have hnn0 : d ∣ (n : ℤ) - n0 := by
    have := ((s0d.add w0d).add (m0d.sub hdm)).neg_right
    rwa [show -((s0 : ℤ) - s + ((w0 : ℤ) - w) + ((m0 : ℤ) - m)) = n - n0 by omega] at this
  set j0 : ℤ := p - s0 with hj0def
  have hj00 : 0 ≤ j0 := by omega
  have hj0p : j0 < p := by omega
  have hjj : d ∣ j0 - j := by
    have := s0d.neg_right
    rwa [show -((s0 : ℤ) - s) = j0 - j by omega] at this
  have c1 : ¬d ∣ j0 := fun e => hj1 (by
    have := e.sub hjj
    rwa [sub_sub_cancel] at this)
  have c2 : ¬d ∣ H - n0 - j0 := fun e => hj2 (by
    have := (e.add hjj).sub hnn0
    rwa [show H - (n0 : ℤ) - j0 + (j0 - j) - (n - n0) = H - n - j by ring] at this)
  have win := S.window (n := n0) (by omega) (by omega) (i := 2) (a := N - 2 * p - m0) (m := m0)
    (Or.inr rfl) rfl m0d (by omega) (by omega) c1 c2 fun u hu hxu n' hn'0 hn' hnn' j' hj' hj'0
      hj'p => by
    have hdu : d ∣ (u : ℤ) := by
      have hda0 : d ∣ N - 2 * p - (m0 : ℤ) := (hdN.sub (hdpd.mul_left 2)).sub m0d
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · exact dvd_zero d
      rcases S.grid u hu0 (by omega) _ hxu with ⟨-, h⟩ | ⟨-, h | h⟩
      · exact h
      · have := hda0.sub hdpd
        rw [h, show p - (u : ℤ) - p = -u by ring] at this
        exact dvd_neg.1 this
      · omega
    have d1 : ¬d ∣ j' := fun e => c1 (by
      have := e.sub hj'
      rwa [sub_sub_cancel] at this)
    have d2 : ¬d ∣ H - n' - j' := fun e => c2 (by
      have := (e.add hj').sub hnn'
      rwa [show H - (n' : ℤ) - j' + (j' - j0) - (n0 - n') = H - n0 - j0 by ring] at this)
    refine S.clean_of (by omega) ((hdN.sub hdu).sub ((hdN.sub (hdpd.mul_left 2)).sub m0d))
      (by omega) (by omega) d1 d2 hj'0 hj'p fun m'' hm'' hm''0 hm''n e => ?_
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm''0.le
    obtain ⟨s', hs'⟩ : ∃ s' : ℕ, (s' : ℤ) = p - j' := ⟨(p - j').toNat, by omega⟩
    rw [e, S.err_window (by omega) hm'' (by omega) hm''n d1 d2 hj'0 hj'p s' hs']
    split_ifs with hw'
    swap
    · rfl
    by_contra hz
    have hz' : 2 * α s' * α (n' - H.toNat - m' - s') * gam x y N p H m' ≠ 0 := hz
    have z1 : α s' ≠ 0 := fun h => hz' (by rw [h]; ring)
    have z2 : α (n' - H.toNat - m' - s') ≠ 0 := fun h => hz' (by rw [h]; ring)
    have z3 : gam x y N p H m' ≠ 0 := fun h => hz' (by rw [h]; ring)
    have hj'' : 0 < j' := by
      rcases eq_or_lt_of_le hj'0 with e' | e'
      · exact absurd (e' ▸ dvd_zero d) d1
      · exact e'
    have e1 : d ∣ (s' : ℤ) - s := by
      have := (hj'.add hjj).neg_right
      rwa [show -(j' - j0 + (j0 - j)) = (s' : ℤ) - s by omega] at this
    have e2 : d ∣ ((n' - H.toNat - m' - s' : ℕ) : ℤ) - w := by
      have := (((hnn'.add hnn0).neg_right.sub (hm''.sub hdm)).sub e1)
      rwa [show -((n0 : ℤ) - n' + (n - n0)) - ((m' : ℤ) - m) - ((s' : ℤ) - s)
          = ((n' - H.toNat - m' - s' : ℕ) : ℤ) - w by omega] at this
    have l1 := s0min s' (by omega) e1 z1
    have l2 := w0min _ (by omega) e2 z2
    have l3 := m0min m' (by omega) hm'' z3
    have hmm : m' = m0 := by omega
    have := T.x_odd u (N - 2 * p - m0)
    rw [show N - (u : ℤ) - (N - 2 * p - m0) = N - 2 * p - m0 by omega] at this
    exact hxu ((mul_eq_zero.1 (show (2 : K) * x u (N - 2 * p - m0) = 0 by
      linear_combination this)).resolve_left two_ne_zero)
  have hzero := win.1 j0 (by rw [sub_self]; exact dvd_zero d) hj00 hj0p (by omega) (by omega)
  rw [S.err_window (by omega) m0d (by omega) (by omega) c1 c2 hj00 hj0p s0 (by omega),
    ite_eq_left (by omega), show n0 - H.toNat - m0 - s0 = w0 by omega] at hzero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0ne) w0ne) m0ne hzero

/-- **The gridding of `x^r`** at the divisor, including the mixed support. -/
theorem xGrid (S : AnchorStep N p d H q G x y r) (hr0 : 0 < r)
    (hchange : ∀ t : ℤ, ¬d ∣ t → ∃ c : ℤ, ¬d ∣ c ∧ ¬d ∣ H - t - c ∧ G (c + t) ≠ G c) :
    XGrid N p d q x r := by
  have T := S.lists
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have hq := S.anchor
  have hd := T.d_pos
  have h2d := S.two_d
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  have hHn : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg hH0
  have hreg := S.regular r hr0 le_rfl
  have hmix : ¬d ∣ (r : ℤ) → ∀ a, d ∣ a → a ≠ N - p → x r a = 0 := by
    intro hdr a hda hne
    by_contra hxa
    have hs := T.x_supp r a hxa
    have ha0 : 0 < a := by omega
    have had := Int.le_of_dvd ha0 hda
    obtain ⟨c, c1, c2, c3⟩ : ∃ c : ℤ, ¬d ∣ c ∧ ¬d ∣ H - r - c ∧ G (c + r) ≠ G c :=
      hchange _ hdr
    by_cases hwin : ∃ i m : ℤ, (i = 1 ∨ i = 2) ∧ a = N - i * p - m ∧ d ∣ m ∧ 0 < m ∧ m < r - H
    · obtain ⟨i, m, hi, ha, hdm, hm0, hm⟩ := hwin
      have hmp : m < p := by omega
      have hip : p ≤ i * p ∧ i * p ≤ 2 * p := by rcases hi with h | h <;> subst h <;> omega
      refine hxa ((S.window hr0 le_rfl hi ha hdm hm0 hm c1 c2 fun u hu hxu n' hn'0 hn' hnn' j hj
        hj0 hjp => ?_).2 c3)
      have hdu : d ∣ (u : ℤ) := by
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · exact dvd_zero d
        rcases S.grid u hu0 hu a hxu with ⟨-, h⟩ | ⟨-, h | h⟩
        · exact h
        · have := hda.sub hdpd
          rw [h, show p - (u : ℤ) - p = -u by ring] at this
          exact dvd_neg.1 this
        · have := T.x_supp u a hxu
          omega
      have d1 : ¬d ∣ j := fun e => c1 (by
        have := e.sub hj
        rwa [sub_sub_cancel] at this)
      have d2 : ¬d ∣ H - n' - j := fun e => c2 (by
        have := (e.add hj).sub hnn'
        rwa [show H - (n' : ℤ) - j + (j - c) - (r - n') = H - r - c by ring] at this)
      refine S.clean_of (by omega) ((hdN.sub hdu).sub hda) (by omega) (by omega) d1 d2 hj0 hjp
        fun m'' hm'' hm''0 hm''n e => ?_
      obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm''0.le
      rw [e]
      exact S.two_cap (by omega) hm'' (by omega) hm''n d1 d2 hj0 hjp
    -- off the windows: average over the class
    have haN : a < N - p := by omega
    have haH : a ≤ N - p - (r - H) := by
      by_contra h
      refine hwin ⟨1, N - p - a, Or.inl rfl, by ring, (hdN.sub hdpd).sub hda, by omega, by omega⟩
    obtain ⟨np, hnp⟩ : ∃ k : ℕ, (k : ℤ) = p := ⟨p.toNat, by omega⟩
    obtain ⟨nd, hnd⟩ : ∃ k : ℕ, (k : ℤ) = d := ⟨d.toNat, by omega⟩
    have : NeZero np := ⟨by omega⟩
    have : NeZero nd := ⟨by omega⟩
    have hdvd : nd ∣ np := by
      rw [← Int.natCast_dvd_natCast, hnd, hnp]
      exact hdpd
    set π := ZMod.castHom hdvd (ZMod nd) with hπ
    have hπ0 : ∀ b : ℤ, π (b : ZMod np) = 0 ↔ d ∣ b := fun b => by
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hnd]
    set Z : ℕ → ZMod np → K := fun v w => y v w.val with hZ
    set Sc := univ.filter (fun t : ZMod np => π t = π c) with hSc
    have heq : ∀ t ∈ Sc, ∑ u ∈ range r, x u a * (Z (r - u) t
        - Z (r - u) (t + ((a + u : ℤ) : ZMod np))) + x r a * (G (c + r) - G c) = 0 := by
      intro t ht
      set j : ℤ := (t.val : ℤ) with hj
      have hjt : (j : ZMod np) = t := by rw [hj, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hjp : j < p := by
        have := t.val_lt
        omega
      have hj0 : 0 ≤ j := Int.natCast_nonneg _
      have hjc : d ∣ j - c := by
        have h1 := (mem_filter.1 ht).2
        rw [← hjt, map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, hnd] at h1
        have := h1.neg_right
        rwa [neg_sub] at this
      have d1 : ¬d ∣ j := fun e => c1 (by
        have := e.sub hjc
        rwa [sub_sub_cancel] at this)
      have d2 : ¬d ∣ H - r - j := fun e => c2 (by
        have := e.add hjc
        rwa [show H - (r : ℤ) - j + (j - c) = H - r - c by ring] at this)
      have h := S.mixed_read hnp hr0 le_rfl hda (by omega) haN d1 d2 hj0 hjp (by omega)
      have he : err x y N p H q r a j = 0 := S.err_off le_rfl hda (by omega) (by omega) haH
        (fun m h1 h2 h3 h4 => hwin ⟨2, m, Or.inr rfl, h4, h1, h2, h3⟩) d1 d2 hj0 hjp
      have hG : G (j + r) - G j = G (c + r) - G c := by
        rw [T.G_congr (b := j + r) (c := c + r) (by rwa [add_sub_add_right_eq_sub]),
          T.G_congr hjc]
      rw [he, add_zero, hG, hjt] at h
      exact h
    have hsum := sum_eq_zero heq
    rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul] at hsum
    have h0 : ∑ u ∈ range r, ∑ t ∈ Sc, x u a * (Z (r - u) t
        - Z (r - u) (t + ((a + u : ℤ) : ZMod np))) = 0 := by
      refine sum_eq_zero fun u hu => ?_
      by_cases hxu : x u a = 0
      · exact sum_eq_zero fun _ _ => by rw [hxu, zero_mul]
      have hdu : d ∣ (u : ℤ) := by
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · exact dvd_zero d
        rcases S.grid u hu0 (mem_range.1 hu) a hxu with ⟨-, h⟩ | ⟨-, h | h⟩
        · exact h
        · have := hda.sub hdpd
          rw [h, show p - (u : ℤ) - p = -u by ring] at this
          exact dvd_neg.1 this
        · omega
      rw [← mul_sum]
      exact mul_eq_zero_of_right _ (sum_fiber_sub_eq_zero π.toAddMonoidHom _ _
        ((hπ0 _).2 (hda.add hdu)))
    rw [h0, zero_add] at hsum
    have hcard : (Sc.card : K) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨(c : ZMod np), mem_filter.2 ⟨mem_univ _, rfl⟩⟩)
    exact hxa ((mul_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left hcard)).resolve_right
      (sub_ne_zero.2 c3))
  intro i hi
  by_cases hdr : d ∣ (r : ℤ)
  · refine Or.inl ⟨by_contra fun hdi => hi (hreg i hdi fun c => hdi ?_), hdr⟩
    have := c.sub hdr
    rwa [add_sub_cancel_right] at this
  refine Or.inr ⟨hq, ?_⟩
  by_cases hdi : d ∣ i
  · exact Or.inr (by_contra fun hne => hi (hmix hdr i hdi hne))
  by_cases hdir : d ∣ i + r
  swap
  · exact absurd (hreg i hdi hdir) hi
  refine Or.inl ?_
  have hda : d ∣ N - r - i := by
    have := hdN.sub hdir
    rwa [show N - (i + r) = N - r - i by ring] at this
  have : N - r - i = N - p := by
    by_contra hne
    have := hmix hdr _ hda hne
    rw [T.x_odd, neg_eq_zero] at this
    exact hi this
  omega

end AnchorStep

end SkewExistenceAyb.Top
