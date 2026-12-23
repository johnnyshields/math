/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Fold

/-!
# The combinatorial core of the profile word

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `lem:fold`, the successive-switch gcd reduction
(`foldCore : FoldCore`).

The data are an odd `{-1, 0, 1}`-word `τ` on `[1, N - 1]` that vanishes at the symmetric set `S`
of switches and satisfies `τ_i = -τ_j` for `i + j = s ∈ S`, `i, j ∉ S`, with first nonzero
index `p` below the least switch `q`.  `FoldInv L` says that the colors below `L` that are off the
`a`-grid are given by an odd word `c` of period `a`, where `a` divides the switches below `L` and
`a > p`.  It holds for `L ≤ q + 1` with `a = q`, and passes from `L` to `L + 1`: a position that
is not a switch takes the color of the position one `q` earlier (`advance`); a switch `s` with
`a ∤ s` makes `c` periodic modulo `s`, since the multiples of `s` are blank (they all agree and
the last is the reflection of the first), so `c` descends to modulo `gcd(a, s)`, which is still
above `p`.  At `L = N` the least period of `c` is the `d` of `lem:fold`.

Sorry-free.
-/

namespace SkewRibbonCuts

open Finset

/-- The hypotheses of `FoldCore`, bundled. -/
structure FoldData (N : ℕ) (S : Finset ℕ) (τ : ℕ → ℤ) (p : ℕ) : Prop where
  ne : S.Nonempty
  mem : ∀ s ∈ S, 0 < s ∧ s < N
  symm : ∀ s ∈ S, N - s ∈ S
  val : ∀ i, 0 < i → i < N → τ i = 0 ∨ τ i = 1 ∨ τ i = -1
  odd : ∀ i, 0 < i → i < N → τ (N - i) = - τ i
  zero : ∀ s ∈ S, τ s = 0
  fold : ∀ s ∈ S, ∀ i j, 0 < i → 0 < j → i + j = s → i ∉ S → j ∉ S → τ i = - τ j
  p_pos : 0 < p
  p_lt : p < N
  p_ne : τ p ≠ 0
  p_first : ∀ i, 0 < i → i < p → τ i = 0
  p_sw : ∀ s ∈ S, p < s

/-- Colors below `L` that are off the `a`-grid are given by an odd word `c` of period `a`, where `a`
divides the switches below `L` and exceeds `p`. -/
structure FoldWit (S : Finset ℕ) (τ : ℕ → ℤ) (p L a : ℕ) (c : ℤ → ℤ) : Prop where
  pos : 0 < a
  gt_p : p < a
  per : ∀ x, c (x + a) = c x
  odd : ∀ x, c (-x) = -c x
  val : ∀ x, c x = 0 ∨ c x = 1 ∨ c x = -1
  zero : ∀ r : ℕ, 0 < r → r < p → c r = 0
  dvd : ∀ s ∈ S, s < L → a ∣ s
  col : ∀ i : ℕ, 0 < i → i < L → ¬ a ∣ i → τ i = c i

/-- The invariant of the gcd reduction. -/
def FoldInv (S : Finset ℕ) (τ : ℕ → ℤ) (p L : ℕ) : Prop :=
  ∃ (a : ℕ) (c : ℤ → ℤ), FoldWit S τ p L a c

lemma period_mul {c : ℤ → ℤ} {a : ℕ} (h : ∀ x, c (x + a) = c x) (k : ℤ) (x : ℤ) :
    c (x + k * a) = c x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x + ((k : ℤ) + 1) * a = (x + k * a) + a by ring, h, ih]
  | pred k ih =>
    have := h (x + (-(k : ℤ) - 1) * a)
    rw [show x + (-(k : ℤ) - 1) * a + a = x + -(k : ℤ) * a by ring, ih] at this
    exact this.symm

lemma period_gcd {c : ℤ → ℤ} {a b : ℕ} (ha : ∀ x, c (x + a) = c x) (hb : ∀ x, c (x + b) = c x)
    (x : ℤ) : c (x + (Nat.gcd a b : ℕ)) = c x := by
  have h := Nat.gcd_eq_gcd_ab a b
  have : x + ((Nat.gcd a b : ℕ) : ℤ) = (x + (Nat.gcdB a b) * b) + (Nat.gcdA a b) * a := by
    rw [h]; ring
  rw [this, period_mul ha, period_mul hb]

/-- A position that is not a switch takes the color of the position `s` earlier, for a switch
`s`. -/
lemma FoldData.advance {N : ℕ} {S : Finset ℕ} {τ : ℕ → ℤ} {p : ℕ} (h : FoldData N S τ p)
    {s : ℕ} (hs : s ∈ S) {i : ℕ} (hi : 0 < i) (hiN : i + s < N) (hiS : i ∉ S)
    (his : i + s ∉ S) : τ (i + s) = τ i := by
  have hs' := h.symm s hs
  have hjS : N - s - i ∉ S := by
    intro hj
    have := h.symm _ hj
    rw [show N - (N - s - i) = i + s by omega] at this
    exact his this
  have h1 := h.fold (N - s) hs' i (N - s - i) hi (by omega) (by omega) hiS hjS
  have h2 := h.odd (i + s) (by omega) hiN
  rw [show N - (i + s) = N - s - i by omega] at h2
  omega

/-- The residues of `x` and `-x` modulo `q`, when `q ∤ x`. -/
lemma emod_pair {q : ℕ} (hq : 0 < q) {x : ℤ} (hx : ¬ (q : ℤ) ∣ x) :
    ∃ r : ℕ, 0 < r ∧ r < q ∧ x % q = r ∧ (-x) % q = ((q - r : ℕ) : ℤ) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have h0 : 0 < x % q := lt_of_le_of_ne (Int.emod_nonneg _ hq'.ne')
    (fun h => hx (Int.dvd_of_emod_eq_zero h.symm))
  have h1 : x % q < q := Int.emod_lt_of_pos _ hq'
  obtain ⟨r, hr⟩ : ∃ r : ℕ, x % q = r := ⟨(x % q).toNat, (Int.toNat_of_nonneg h0.le).symm⟩
  refine ⟨r, by omega, by omega, hr, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x = r + q * k := ⟨x / q, by
    have := Int.emod_add_mul_ediv x q
    rw [hr] at this; omega⟩
  have : -x = ((q - r : ℕ) : ℤ) + q * (-k - 1) := by
    push_cast [Nat.cast_sub (show r ≤ q by omega)]
    rw [hk]; ring
  rw [this, Int.add_mul_emod_self_left]
  apply Int.emod_eq_of_lt (by omega) (by omega)

/-- `FoldInv L` for `L ≤ q + 1`, with `a = q`, `q` the least switch. -/
lemma FoldData.base {N : ℕ} {S : Finset ℕ} {τ : ℕ → ℤ} {p : ℕ} (h : FoldData N S τ p) {L : ℕ}
    (hL : L ≤ S.min' h.ne + 1) : FoldInv S τ p L := by
  classical
  set q := S.min' h.ne with hqdef
  have hqS : q ∈ S := Finset.min'_mem S h.ne
  have hqle : ∀ s ∈ S, q ≤ s := fun s hs => Finset.min'_le S s hs
  have hq0 := (h.mem q hqS).1
  have hqN := (h.mem q hqS).2
  have hpq := h.p_sw q hqS
  have hnot : ∀ i, i < q → i ∉ S := fun i hi hiS => absurd (hqle i hiS) (by omega)
  refine ⟨q, fun x => if (q : ℤ) ∣ x then 0 else τ (x % q).toNat, hq0, hpq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have : (q : ℤ) ∣ x + q ↔ (q : ℤ) ∣ x := dvd_add_left (dvd_refl _)
    simp only [this, Int.add_emod_right]
  · intro x
    by_cases hx : (q : ℤ) ∣ x
    · have : (q : ℤ) ∣ -x := (dvd_neg).2 hx
      simp [hx, this]
    · have hx' : ¬ (q : ℤ) ∣ -x := fun h' => hx ((dvd_neg).1 h')
      obtain ⟨r, hr0, hrq, hr1, hr2⟩ := emod_pair hq0 hx
      simp only [hx, hx', ite_false, hr1, hr2, Int.toNat_natCast]
      have := h.fold q hqS r (q - r) hr0 (by omega) (by omega) (hnot r hrq) (hnot _ (by omega))
      exact this.symm ▸ by ring
  · intro x
    by_cases hx : (q : ℤ) ∣ x
    · simp [hx]
    · obtain ⟨r, hr0, hrq, hr1, -⟩ := emod_pair hq0 hx
      simp only [hx, ite_false, hr1, Int.toNat_natCast]
      exact h.val r hr0 (by omega)
  · intro r hr0 hrp
    have hrq : r < q := by omega
    have hdv : ¬ (q : ℤ) ∣ (r : ℤ) := by
      intro hd
      have := Int.le_of_dvd (by exact_mod_cast hr0) hd
      omega
    have hmod : ((r : ℤ) % q).toNat = r := by
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hrq)]; simp
    simp only [hdv, ite_false, hmod]
    exact h.p_first r hr0 hrp
  · intro s hs hsL
    have : s = q := le_antisymm (by omega) (hqle s hs)
    rw [this]
  · intro i hi hiL hdv
    have hiq : i < q := by
      by_contra hh
      have : i = q := by omega
      exact hdv (this ▸ dvd_refl _)
    have hdv' : ¬ (q : ℤ) ∣ (i : ℤ) := fun hd => hdv (by exact_mod_cast hd)
    have hmod : ((i : ℤ) % q).toNat = i := by
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hiq)]; simp
    simp only [hdv', ite_false, hmod]

lemma per_emod {c : ℤ → ℤ} {a : ℕ} (h : ∀ x, c (x + a) = c x) (x : ℤ) :
    c x = c (x % a) := by
  have := Int.emod_add_mul_ediv x a
  conv_lhs => rw [← this]
  rw [mul_comm, add_comm]
  have := period_mul h (x / a) (x % a)
  rw [add_comm (x % a), mul_comm] at this
  rw [← this]; ring_nf

/-- A switch divisible by `a` keeps the invariant. -/
lemma FoldWit.step_dvd {S : Finset ℕ} {τ : ℕ → ℤ} {p L a : ℕ} {c : ℤ → ℤ}
    (hw : FoldWit S τ p L a c) (hdv : a ∣ L) : FoldInv S τ p (L + 1) := by
  obtain ⟨ha0, hpa, hper, hodd, hval, hzero, hdiv, hJ⟩ := hw
  refine ⟨a, c, ha0, hpa, hper, hodd, hval, hzero, ?_, ?_⟩
  · intro s hs hsL
    by_cases hsl : s < L
    · exact hdiv s hs hsl
    · have : s = L := by omega
      rw [this]; exact hdv
  · intro i hi hiL hnd
    by_cases hil : i < L
    · exact hJ i hi hil hnd
    · have : i = L := by omega
      exact absurd (this ▸ hdv) hnd

/-- At a switch `L` not divisible by `a`, the colors satisfy `c x = c (x - L)` off the grid. -/
lemma FoldData.off_grid {N : ℕ} {S : Finset ℕ} {τ : ℕ → ℤ} {p : ℕ} (h : FoldData N S τ p)
    {L a : ℕ} {c : ℤ → ℤ} (hw : FoldWit S τ p L a c) (hS : L ∈ S) (haL : a ≤ L) :
    ∀ x : ℤ, ¬ (a : ℤ) ∣ x → ¬ (a : ℤ) ∣ (x - L) → c x = c (x - L) := by
  classical
  obtain ⟨ha0, -, hper, hodd, -, -, hdiv, hJ⟩ := hw
  intro x hx1 hx2
  obtain ⟨r, hr0, hra, hr1, -⟩ := emod_pair ha0 hx1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x = r + k * a := ⟨x / a, by
    have := Int.emod_add_mul_ediv x a
    rw [hr1] at this; linarith⟩
  have hrL : r < L := by omega
  have hrd : ¬ a ∣ r := fun hd => by have := Nat.le_of_dvd hr0 hd; omega
  have hjd : ¬ a ∣ (L - r) := by
    intro hd
    apply hx2
    obtain ⟨m, hm⟩ := hd
    refine ⟨k - m, ?_⟩
    have : ((L - r : ℕ) : ℤ) = a * m := by exact_mod_cast hm
    push_cast [Nat.cast_sub hrL.le] at this
    rw [hk]; linarith
  have hiS : r ∉ S := fun hr => hrd (hdiv r hr hrL)
  have hjS : L - r ∉ S := fun hr => hjd (hdiv _ hr (by omega))
  have hf := h.fold L hS r (L - r) hr0 (by omega) (by omega) hiS hjS
  rw [hJ r hr0 hrL hrd, hJ (L - r) (by omega) (by omega) hjd] at hf
  have e1 : c x = c r := by rw [hk]; exact period_mul hper k r
  have e2 : c (x - L) = c (r - L) := by
    rw [show x - L = (r - L) + k * a by rw [hk]; ring]
    exact period_mul hper k _
  have e3 : c ((r : ℤ) - L) = - c (((L - r : ℕ) : ℤ)) := by
    rw [← hodd]; congr 1; push_cast [Nat.cast_sub hrL.le]; ring
  rw [e1, e2, e3]
  exact hf

/-- An odd word of period `a` with `c x = c (x - L)` off the grid, `a ∤ L`, is periodic modulo `L`:
the multiples of `L` below the first one on the grid all agree, and the last is the reflection of
the first, so `c L = 0`. -/
lemma period_of_off_grid {a L : ℕ} {c : ℤ → ℤ} (ha0 : 0 < a) (hper : ∀ x, c (x + a) = c x)
    (hodd : ∀ x, c (-x) = -c x) (hdv : ¬ a ∣ L)
    (hD1 : ∀ x : ℤ, ¬ (a : ℤ) ∣ x → ¬ (a : ℤ) ∣ (x - L) → c x = c (x - L)) :
    ∀ x, c (x + L) = c x := by
  have hc0 : c 0 = 0 := by have := hodd 0; simp at this; omega
  have hex : ∃ m, 0 < m ∧ a ∣ m * L := ⟨a, ha0, dvd_mul_right a L⟩
  obtain ⟨hm0, hmdv⟩ := Nat.find_spec hex
  set m := Nat.find hex with hmdef
  have hmin : ∀ j, j < m → ¬ (0 < j ∧ a ∣ j * L) := fun j hj => Nat.find_min hex hj
  have hnd : ∀ j, 0 < j → j < m → ¬ (a : ℤ) ∣ ((j * L : ℕ) : ℤ) := by
    intro j hj0 hjm hd
    exact hmin j hjm ⟨hj0, by exact_mod_cast hd⟩
  have hm2 : 2 ≤ m := by
    by_contra hh
    have : m = 1 := by omega
    rw [this, one_mul] at hmdv
    exact hdv hmdv
  have chain : ∀ j, 1 ≤ j → j < m → c ((j * L : ℕ) : ℤ) = c (L : ℤ) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hjm
      have h1 := ih (by omega)
      have h2 := hD1 (((j + 1) * L : ℕ) : ℤ) (hnd (j + 1) (by omega) hjm) (by
        rw [show (((j + 1) * L : ℕ) : ℤ) - L = ((j * L : ℕ) : ℤ) by push_cast; ring]
        exact hnd j (by omega) (by omega))
      rw [h2, show (((j + 1) * L : ℕ) : ℤ) - L = ((j * L : ℕ) : ℤ) by push_cast; ring]
      exact h1
  have hu : c (L : ℤ) = 0 := by
    have h1 := chain (m - 1) (by omega) (by omega)
    obtain ⟨k, hk⟩ := hmdv
    have h2 : c (((m - 1) * L : ℕ) : ℤ) = c (-(L : ℤ)) := by
      have : (((m - 1) * L : ℕ) : ℤ) = -(L : ℤ) + k * a := by
        have hk' : (m : ℤ) * L = a * k := by exact_mod_cast hk
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
        linarith
      rw [this]; exact period_mul hper k _
    rw [h2, hodd] at h1
    omega
  have hD2 : ∀ x, c x = c (x - L) := by
    intro x
    by_cases h1 : (a : ℤ) ∣ x
    · obtain ⟨k, hk⟩ := h1
      have e1 : c x = 0 := by
        rw [hk, show (a : ℤ) * k = 0 + k * a by ring, period_mul hper k 0, hc0]
      have e2 : c (x - L) = 0 := by
        rw [show x - L = -(L : ℤ) + k * a by rw [hk]; ring, period_mul hper k, hodd, hu]; simp
      rw [e1, e2]
    · by_cases h2 : (a : ℤ) ∣ (x - L)
      · obtain ⟨k, hk⟩ := h2
        have e2 : c (x - L) = 0 := by
          rw [hk, show (a : ℤ) * k = 0 + k * a by ring, period_mul hper k 0, hc0]
        have e1 : c x = 0 := by
          rw [show x = (L : ℤ) + k * a by linarith, period_mul hper k, hu]
        rw [e1, e2]
      · exact hD1 x h1 h2
  intro x
  have := hD2 (x + L); rw [add_sub_cancel_right] at this; exact this

/-- A switch `L` not divisible by `a` descends the period to `gcd a L`, which is still above `p`. -/
lemma FoldData.step_descend {N : ℕ} {S : Finset ℕ} {τ : ℕ → ℤ} {p : ℕ} (h : FoldData N S τ p)
    {L a : ℕ} {c : ℤ → ℤ} (hL : S.min' h.ne + 1 ≤ L) (hw : FoldWit S τ p L a c) (hS : L ∈ S)
    (hdv : ¬ a ∣ L) : FoldInv S τ p (L + 1) := by
  classical
  have hqS : S.min' h.ne ∈ S := Finset.min'_mem S h.ne
  have hq0 := (h.mem _ hqS).1
  have hqL : S.min' h.ne < L := by omega
  have haqle : a ≤ S.min' h.ne := Nat.le_of_dvd hq0 (hw.dvd _ hqS hqL)
  have hD1 := h.off_grid hw hS (by omega)
  obtain ⟨ha0, hpa, hper, hodd, hval, hzero, hdiv, hJ⟩ := hw
  have hc0 : c 0 = 0 := by have := hodd 0; simp at this; omega
  have hperL := period_of_off_grid ha0 hper hodd hdv hD1
  have hper' : ∀ x, c (x + (Nat.gcd a L : ℕ)) = c x := period_gcd hper hperL
  have hg0 : 0 < Nat.gcd a L := Nat.gcd_pos_of_pos_left _ ha0
  have hpg : p < Nat.gcd a L := by
    by_contra hh
    have hgp : Nat.gcd a L ≤ p := by omega
    have hpL : p < L := by have := h.p_sw _ hqS; omega
    have hpd : ¬ a ∣ p := fun hd => by have := Nat.le_of_dvd h.p_pos hd; omega
    have hcp : c (p : ℤ) = τ p := (hJ p h.p_pos hpL hpd).symm
    obtain ⟨r0, k0, he, hr0def⟩ : ∃ r0 k0, p = r0 + Nat.gcd a L * k0 ∧ r0 = p % Nat.gcd a L :=
      ⟨p % Nat.gcd a L, p / Nat.gcd a L, (Nat.mod_add_div p _).symm, rfl⟩
    have hr0lt : r0 < Nat.gcd a L := by rw [hr0def]; exact Nat.mod_lt _ hg0
    have hmod : c (p : ℤ) = c (r0 : ℤ) := by
      have : (p : ℤ) = (r0 : ℤ) + (k0 : ℤ) * (Nat.gcd a L : ℕ) := by
        rw [he]; push_cast; ring
      rw [this]; exact period_mul hper' _ _
    rcases Nat.eq_zero_or_pos r0 with h0 | h0
    · rw [h0] at hmod; simp at hmod
      exact h.p_ne (by rw [← hcp, hmod, hc0])
    · have hlt : r0 < p := lt_of_lt_of_le hr0lt hgp
      have := hzero _ h0 hlt
      exact h.p_ne (by rw [← hcp, hmod, this])
  refine ⟨Nat.gcd a L, c, hg0, hpg, hper', hodd, hval, hzero, ?_, ?_⟩
  · intro s hs hsL
    by_cases hsl : s < L
    · exact (Nat.gcd_dvd_left a L).trans (hdiv s hs hsl)
    · have : s = L := by omega
      rw [this]; exact Nat.gcd_dvd_right a L
  · intro i hi hiL hnd'
    by_cases hil : i < L
    · exact hJ i hi hil (fun hd => hnd' ((Nat.gcd_dvd_left a L).trans hd))
    · have : i = L := by omega
      exact absurd (this ▸ Nat.gcd_dvd_right a L) hnd'

/-- A position `L` that is not a switch takes the color of the position one least switch earlier. -/
lemma FoldData.step_advance {N : ℕ} {S : Finset ℕ} {τ : ℕ → ℤ} {p : ℕ} (h : FoldData N S τ p)
    {L a : ℕ} {c : ℤ → ℤ} (hL : S.min' h.ne + 1 ≤ L) (hLN : L < N) (hw : FoldWit S τ p L a c)
    (hS : L ∉ S) : FoldInv S τ p (L + 1) := by
  classical
  obtain ⟨ha0, hpa, hper, hodd, hval, hzero, hdiv, hJ⟩ := hw
  set q := S.min' h.ne with hqdef
  have hqS : q ∈ S := Finset.min'_mem S h.ne
  have hq0 := (h.mem q hqS).1
  have hqL : q < L := by omega
  have haq : a ∣ q := hdiv q hqS hqL
  refine ⟨a, c, ha0, hpa, hper, hodd, hval, hzero, ?_, ?_⟩
  · intro s hs hsL
    have : s < L := by
      by_contra hh
      have : s = L := by omega
      exact hS (this ▸ hs)
    exact hdiv s hs this
  · intro i hi hiL hnd
    by_cases hil : i < L
    · exact hJ i hi hil hnd
    · have hiL' : i = L := by omega
      subst hiL'
      have hia : ¬ a ∣ i - q := fun hd => hnd (by
        have := Nat.dvd_add_right hd |>.2 haq
        rwa [Nat.sub_add_cancel (by omega)] at this)
      have hiS : i - q ∉ S := fun hmem => hia (hdiv _ hmem (by omega))
      have hadv := h.advance hqS (i := i - q) (by omega) (by omega) hiS
        (by rw [Nat.sub_add_cancel (by omega)]; exact hS)
      rw [Nat.sub_add_cancel (by omega)] at hadv
      rw [hadv, hJ (i - q) (by omega) (by omega) hia]
      obtain ⟨k, hk⟩ := haq
      have : (i : ℤ) = ((i - q : ℕ) : ℤ) + k * a := by
        push_cast [Nat.cast_sub (by omega : q ≤ i)]
        have : (q : ℤ) = a * k := by exact_mod_cast hk
        linarith
      rw [this, period_mul hper]

lemma FoldData.step {N : ℕ} {S : Finset ℕ} {τ : ℕ → ℤ} {p : ℕ} (h : FoldData N S τ p) {L : ℕ}
    (hL : S.min' h.ne + 1 ≤ L) (hLN : L < N) (hinv : FoldInv S τ p L) :
    FoldInv S τ p (L + 1) := by
  obtain ⟨a, c, hw⟩ := hinv
  by_cases hS : L ∈ S
  · by_cases hdv : a ∣ L
    · exact hw.step_dvd hdv
    · exact h.step_descend hL hw hS hdv
  · exact h.step_advance hL hLN hw hS

/-- The invariant holds for every `L ≤ N`. -/
lemma FoldData.inv_all {N : ℕ} {S : Finset ℕ} {τ : ℕ → ℤ} {p : ℕ} (h : FoldData N S τ p) :
    ∀ L, L ≤ N → FoldInv S τ p L := by
  intro L
  induction L with
  | zero => intro _; exact h.base (Nat.zero_le _)
  | succ L ih =>
    intro hL
    by_cases hq : L + 1 ≤ S.min' h.ne + 1
    · exact h.base hq
    · exact h.step (by omega) (by omega) (ih (by omega))

/-- `lem:fold`, the combinatorial core: the successive-switch gcd reduction. -/
theorem foldCore : FoldCore := by
  classical
  intro N S τ p hne hSN hSsym hval hodd hSτ hfold hp hpS
  obtain ⟨hp0, hpN, hτp, hpz⟩ := hp
  have h : FoldData N S τ p := ⟨hne, hSN, hSsym, hval, hodd, hSτ, hfold, hp0, hpN, hτp, hpz, hpS⟩
  obtain ⟨a, c, ha0, hpa, hper, hcodd, hcval, hzero, hdiv, hJ⟩ := h.inv_all N le_rfl
  have hc0 : c 0 = 0 := by have := hcodd 0; simp at this; omega
  have haN : a ∣ N := by
    obtain ⟨s, hs⟩ := hne
    have h1 := hdiv s hs (hSN s hs).2
    have h2 := hdiv _ (hSsym s hs) (by have := (hSN s hs).1; omega)
    have := Nat.dvd_add h1 h2
    rwa [Nat.add_sub_cancel' (hSN s hs).2.le] at this
  have hpd : ¬ a ∣ p := fun hd => by have := Nat.le_of_dvd hp0 hd; omega
  have hcp : c (p : ℤ) = τ p := (hJ p hp0 hpN hpd).symm
  -- the least period of `c`
  have hex : ∃ e : ℕ, 0 < e ∧ ∀ x : ℤ, c (x + (e : ℤ)) = c x := ⟨a, ha0, hper⟩
  obtain ⟨hd0, hdper⟩ := Nat.find_spec hex
  set d := Nat.find hex with hddef
  have hdmin : ∀ e : ℕ, e < d → ¬ (0 < e ∧ ∀ x : ℤ, c (x + (e : ℤ)) = c x) :=
    fun e he => Nat.find_min hex he
  have hda : d ∣ a := by
    have hg := period_gcd hper hdper
    have hgpos : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_left _ ha0
    have hle : d ≤ Nat.gcd a d := Nat.find_min' hex ⟨hgpos, hg⟩
    have : Nat.gcd a d = d := le_antisymm (Nat.gcd_le_right _ hd0) hle
    rw [← this]; exact Nat.gcd_dvd_left a d
  -- `c` repeats modulo `d`
  have hmodd : ∀ n : ℕ, ∃ r0 : ℕ, r0 < d ∧ c (n : ℤ) = c (r0 : ℤ) ∧ r0 = n % d := by
    intro n
    refine ⟨n % d, Nat.mod_lt _ hd0, ?_, rfl⟩
    have e := Nat.mod_add_div n d
    have : (n : ℤ) = ((n % d : ℕ) : ℤ) + ((n / d : ℕ) : ℤ) * (d : ℕ) := by
      conv_lhs => rw [← e]
      push_cast; ring
    rw [this]; exact period_mul hdper _ _
  -- `p < d`
  have hpd' : p < d := by
    by_contra hh
    obtain ⟨r0, hr0, hc, hr0e⟩ := hmodd p
    rcases Nat.eq_zero_or_pos r0 with h0 | h0
    · rw [h0] at hc; simp at hc
      exact hτp (by rw [← hcp, hc, hc0])
    · have := hzero r0 h0 (by omega)
      exact hτp (by rw [← hcp, hc, this])
  -- `2 p + 1 ≤ d`
  have h2p : 2 * p + 1 ≤ d := by
    have hneg : c ((d - p : ℕ) : ℤ) = - c (p : ℤ) := by
      have : ((d - p : ℕ) : ℤ) = -(p : ℤ) + (1 : ℤ) * d := by
        push_cast [Nat.cast_sub hpd'.le]; ring
      rw [this, period_mul hdper, hcodd]
    by_contra hh
    have hle : d - p ≤ p := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hzero (d - p) (by omega) hlt
      rw [this] at hneg
      exact hτp (by rw [← hcp]; omega)
    · rw [heq] at hneg
      exact hτp (by rw [← hcp]; omega)
  have : NeZero d := ⟨hd0.ne'⟩
  have hγ : ∀ x : ℤ, c (((x : ZMod d)).val : ℤ) = c x := by
    intro x
    rw [ZMod.val_intCast, ← per_emod hdper x]
  refine ⟨d, hda.trans haN, fun s hs => hda.trans (hdiv s hs (hSN s hs).2), h2p,
    fun r => c (r.val : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have hr : r = (((r.val : ℤ)) : ZMod d) := by simp
    have : -r = (((-(r.val : ℤ)) : ℤ) : ZMod d) := by
      conv_lhs => rw [hr]
      push_cast; ring
    simp only []
    rw [this, hγ, hcodd]
  · intro r; exact hcval _
  · simp [hc0]
  · intro e he0 hed
    have := hdmin e hed
    rw [not_and_or] at this
    rcases this with h1 | h1
    · exact absurd he0 h1
    · push Not at h1
      obtain ⟨x, hx⟩ := h1
      refine ⟨(x : ZMod d), ?_⟩
      have : (x : ZMod d) + (e : ZMod d) = ((x + e : ℤ) : ZMod d) := by push_cast; ring
      simp only []
      rw [this, hγ, hγ]
      exact hx
  · intro i hi hiN hdi
    have hai : ¬ a ∣ i := fun hd => hdi (hda.trans hd)
    rw [hJ i hi hiN hai]
    have := hγ (i : ℤ)
    simp only [Int.cast_natCast] at this
    exact this.symm

end SkewRibbonCuts
