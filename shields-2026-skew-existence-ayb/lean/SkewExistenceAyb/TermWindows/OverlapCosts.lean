/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.CoincidentBand

/-!
# The signed comparison at `H < t`

The paragraph "When `H < t`" of `subsec:later-measure`, in the signed case `a = -δ`, so that
`R = H - δ` and the cost is `s = R + γ`.  Here `C^z_i = tabC Y n z i`, `B^{s-z}_i =
tabX X n H (s - z) i` is `X'_{n-i, i+β-z}` with `β = s - H`, `a_{i-H} = tabX X n H 0 i`, and
`K = n - β = n + δ - γ`.

* `Signed` : the setting;
* `Signed.overlap_old` : `eq:overlap-old`;
* `Signed.earlier_shift` : the earlier partners form a `p`-periodic sum, endpoints included;
* `Signed.overlap_shift` : `eq:overlap-shift`;
* `Signed.singular_old` : `eq:singular-old`, from the regular steps of `B^β`;
* `signed_witness` : the setting with nonzero carriers and pulse.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

variable {K : Type*} [Field K]

/-- The setting of the signed comparison: the carriers `a_x = X (n - H - x) x` of period `p` and
`C = V^0` of period `p`, with `R = H - δ > e`, `H < t` and `H < L ∣ p ∣ n - H`. -/
structure Signed (X Y : ℕ → ℕ → K) (n e H δ d t p L : ℕ) (f : ZMod d → K) : Prop where
  band : Band X Y n e H δ d t f
  HL : H < L
  L_p : L ∣ p
  p_m : p ∣ n - H
  H_p : H + p ≤ n
  e_p : e < p
  Ht : H < t
  R_gt : δ + e < H
  below : ∀ x < t, ∀ y, Y x y = 0
  X_zero : ∀ a, X a 0 = 0
  old : ∀ a b, X a b ≠ 0 → a + b < n - δ → L ∣ a ∧ L ∣ b
  col_supp : ∀ u, X (n - H - u) u ≠ 0 → p ∣ u
  C_period : ∀ x : ℤ, -(e : ℤ) ≤ x → x + p ≤ n → tabC Y n 0 (x + p) = tabC Y n 0 x

/-- The earlier partners at the placement `(i, j, k)`: the costs `0 < z ≤ γ` of `eq:overlap-old`. -/
def earlier (X Y : ℕ → ℕ → K) (n H s γ : ℕ) (i j k : ℤ) : K :=
  cyc (fun i j k => ∑ z ∈ Ico 1 (γ + 1),
    tabC Y n z i * (tabX X n H (s - z) j + tabX X n H (s - z) k)) i j k

namespace Signed

variable {X Y : ℕ → ℕ → K} {n e H δ d t p L γ : ℕ} {f : ZMod d → K}

/-- No positive older cost precedes `R`. -/
theorem older_zero (S : Signed X Y n e H δ d t p L f) {y : ℕ} (y0 : 0 < y) (yR : y < H - δ)
    (W : ℤ) : tabX X n H y W = 0 := by
  unfold tabX zent
  split_ifs with c
  swap
  · rfl
  by_contra h
  have HL := S.HL
  have Lm : L ∣ n - H := S.L_p.trans S.p_m
  have Hp := S.H_p
  have sum : ((n : ℤ) - W).toNat + (W + y - H).toNat = n - H + y := by omega
  have Rn := S.R_gt
  obtain ⟨a, b⟩ := S.old _ _ h (by omega)
  have h1 := dvd_add a b
  rw [sum] at h1
  have h2 := (Nat.dvd_add_right Lm).1 h1
  have := Nat.le_of_dvd y0 h2
  omega

/-- **`eq:overlap-old`.**  At `i + j + k = K` the polarized identity at the cost `γ = s - R` reads
`∑_cyc (a_{i-H} (C^s_j - C^s_{j+i-H}) + ∑_{z ≤ γ} C^z_i (B^{s-z}_j + B^{s-z}_k)) = 0`. -/
theorem overlap_old (S : Signed X Y n e H δ d t p L f) {s : ℕ} (hs : s = H - δ + γ) {i j k : ℤ}
    (i0 : -(e : ℤ) ≤ i) (i1 : i ≤ n) (j0 : -(e : ℤ) ≤ j) (j1 : j ≤ n) (k0 : -(e : ℤ) ≤ k)
    (k1 : k ≤ n) (sum : i + j + k = n + δ - γ) :
    cyc (fun i j k => tabX X n H 0 i * (tabC Y n s j - tabC Y n s (j + i - H))
      + ∑ z ∈ range (γ + 1),
          tabC Y n z i * (tabX X n H (s - z) j + tabX X n H (s - z) k)) i j k = 0 := by
  have R := S.R_gt
  have P := projected_full (s := γ) (δ := δ) (H := H) (e := e) (n := n) S.band.X_skew
    S.band.Y_skew S.band.δ_le S.band.X_low S.band.Y_low S.band.pol (i := i) (j := j) (l := k)
    i0 i1 j0 j1 k0 k1 sum
  have shift : ∀ z ∈ range (γ + 1), ∀ W : ℤ, tabX X n δ (γ - z) W = tabX X n H (s - z) W := by
    intro z hz W
    have := mem_range.1 hz
    have := S.band.δ_le
    unfold tabX
    congr 1
    omega
  have one : ∀ i j k : ℤ, i + j + k = n + δ - γ →
      (∑ u ∈ range (γ + 1), tabC Y n u i * (tabX X n δ (γ - u) j + tabX X n δ (γ - u) k))
        + ∑ y ∈ range (H - δ),
            tabX X n H y i * (tabC Y n (H - δ + γ - y) j + tabC Y n (H - δ + γ - y) k)
      = tabX X n H 0 i * (tabC Y n s j - tabC Y n s (j + i - H))
        + ∑ z ∈ range (γ + 1),
            tabC Y n z i * (tabX X n H (s - z) j + tabX X n H (s - z) k) := by
    intro i j k h
    rw [add_comm (tabX X n H 0 i * _)]
    congr 1
    · exact sum_congr rfl fun z hz => by rw [shift z hz, shift z hz]
    rw [sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun y hy y0 => by
      rw [S.older_zero (Nat.pos_of_ne_zero y0) (mem_range.1 hy), zero_mul], Nat.sub_zero, ← hs,
      S.band.V_skew s k, show (n : ℤ) - s - k = j + i - H by have := S.band.δ_le; omega,
      ← sub_eq_add_neg]
  simp only [cyc] at P ⊢
  rw [one i j k sum, one j k i (by omega), one k i j (by omega)] at P
  exact P

omit [Field K] in
/-- A list with the period `p` on `[-e, M]`, and at the negative starts, is read off its
residue. -/
private theorem read_mod {g : ℤ → K} {p e : ℕ} {M : ℤ} (ep : e < p)
    (per : ∀ x : ℤ, -(e : ℤ) ≤ x → x < 0 ∨ x + p ≤ M → g (x + p) = g x) {x : ℤ}
    (x0 : -(e : ℤ) ≤ x) (x1 : x ≤ M) : g x = g (x % p) := by
  have p0 : (0 : ℤ) < p := by omega
  have r0 := Int.emod_nonneg x p0.ne'
  have rp := Int.emod_lt_of_pos x p0
  have up : ∀ k : ℕ, ∀ y : ℤ, -(e : ℤ) ≤ y → y + k * p ≤ M → g (y + k * p) = g y := by
    intro k
    induction k with
    | zero => intro y _ _; rw [Nat.cast_zero, zero_mul, add_zero]
    | succ k ih =>
      intro y y0 h
      have e1 : y + ((k + 1 : ℕ) : ℤ) * p = y + k * p + p := by push_cast; ring
      have k0 : 0 ≤ (k : ℤ) * p := by positivity
      rw [e1] at h ⊢
      rw [per _ (by omega) (Or.inr h), ih y y0 (by omega)]
  have ex := Int.emod_add_mul_ediv x p
  rcases lt_or_ge x 0 with neg | nonneg
  · have h : x % (p : ℤ) = x + p := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h, per x x0 (Or.inl neg)]
  · have q0 : 0 ≤ x / (p : ℤ) := Int.ediv_nonneg nonneg p0.le
    have e1 : x % (p : ℤ) + ((x / p).toNat : ℕ) * (p : ℤ) = x := by
      rw [Int.toNat_of_nonneg q0, mul_comm]
      exact ex
    conv_lhs => rw [← e1]
    exact up _ _ (by omega) (by rw [e1]; exact x1)

/-- **The earlier partners.**  Their sum depends only on the residues of the placement modulo `p`,
endpoints included.  The inputs are the earlier periods: of `C^z` on `[-e, n - z + e]` and at the
negative starts, and of `B^{s-z}` on its padded interval after completing its two possible axes
`z - β` and `n`, which is done only inside the sum.  Past `n - z + e` the factor of `C_i^z` is
zero by padding. -/
theorem earlier_shift (S : Signed X Y n e H δ d t p L f) {s : ℕ} (hs : s = H - δ + γ)
    (st : s ≤ t + e) (ih : ∀ z ≤ γ, BandAt Y n d t z)
    (Cper : ∀ z, 0 < z → z ≤ γ → d ∣ z → ∀ x : ℤ, -(e : ℤ) ≤ x → x + p ≤ n →
      x < 0 ∨ x + p + z ≤ (n : ℤ) + e → tabC Y n z (x + p) = tabC Y n z x)
    (Bper : ∀ z, 0 < z → z ≤ γ → d ∣ z → ∃ B : ℤ → K, Function.Periodic B p ∧
      ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ n → x ≤ (n : ℤ) + δ - γ + z + e → x ≠ z + δ - γ → x ≠ n →
        B x = tabX X n H (s - z) x)
    {i j k i' j' k' : ℤ}
    (i0 : -(e : ℤ) ≤ i) (i1 : i ≤ n) (j0 : -(e : ℤ) ≤ j) (j1 : j ≤ n) (k0 : -(e : ℤ) ≤ k)
    (k1 : k ≤ n) (sum : i + j + k = n + δ - γ)
    (i0' : -(e : ℤ) ≤ i') (i1' : i' ≤ n) (j0' : -(e : ℤ) ≤ j') (j1' : j' ≤ n)
    (k0' : -(e : ℤ) ≤ k') (k1' : k' ≤ n) (sum' : i' + j' + k' = n + δ - γ)
    (ci : i % (p : ℤ) = i' % p) (cj : j % (p : ℤ) = j' % p) (ck : k % (p : ℤ) = k' % p) :
    earlier X Y n H s γ i j k = earlier X Y n H s γ i' j' k' := by
  have R := S.R_gt
  have Ht := S.Ht
  have width := S.band.width
  have dt : d ≤ t := Nat.le_of_dvd (by omega) S.band.d_t
  have one : ∀ z ∈ Ico 1 (γ + 1),
      cyc (fun i j k => tabC Y n z i * (tabX X n H (s - z) j + tabX X n H (s - z) k)) i j k
        = cyc (fun i j k => tabC Y n z i * (tabX X n H (s - z) j + tabX X n H (s - z) k))
            i' j' k' := by
    intro z hz
    rw [mem_Ico] at hz
    have zt : z < t := by omega
    by_cases dz : d ∣ z
    swap
    · have zero : ∀ x : ℤ, tabC Y n z x = 0 := fun x => by
        by_contra c
        have h := (ih z (by omega)).1 zt.le x c
        exact dz (Int.natCast_dvd_natCast.1 (by simpa using h.2.sub h.1))
      simp only [cyc, zero, zero_mul]
    obtain ⟨B, per, agree⟩ := Bper z hz.1 (by omega) dz
    have ez : e < z := by
      have := Nat.le_of_dvd hz.1 dz
      omega
    set C : ℤ → K := tabC Y n z with hC
    set b : ℤ → K := tabX X n H (s - z) with hb
    have Cmod : ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ (n : ℤ) + e - z → C x = C (x % p) := fun x x0 x1 =>
      read_mod S.e_p (M := (n : ℤ) + e - z) (fun y y0 h => by
        have := S.H_p
        have := S.e_p
        exact Cper z hz.1 (by omega) dz y y0 (by omega) (h.imp_right fun h => by omega)) x0 x1
    have Bmod : ∀ x y : ℤ, x % (p : ℤ) = y % p → B x = B y := fun x y h => by
      have m : ∀ x : ℤ, B x = B (x % p) := fun x => by
        have h' := per.int_mul (x / p) (x % p)
        rw [Int.cast_eq, Int.emod_add_ediv_mul] at h'
        exact h'
      rw [m x, m y, h]
    -- the completion costs nothing at the two axes
    have axis : ∀ x y w : ℤ, -(e : ℤ) ≤ x → x ≤ n → -(e : ℤ) ≤ y → y ≤ n → -(e : ℤ) ≤ w → w ≤ n →
        x + y + w = n + δ - γ → (B x - b x) * (C y + C w) = 0 := by
      intro x y w x0 x1 y0 y1 w0 w1 h
      by_cases a1 : x = z + δ - γ
      · have e1 : C w = -C y := by
          rw [hC, S.band.V_skew z y, neg_neg]
          congr 1
          omega
        rw [e1, add_neg_cancel, mul_zero]
      by_cases a2 : x = n
      · have low : ∀ v : ℤ, -(e : ℤ) ≤ v → v + z < t → C v = 0 := by
          intro v _ vt
          rw [hC]
          unfold tabC zent
          split_ifs with c
          swap
          · rfl
          rw [S.band.Y_skew, S.below _ (by omega), neg_zero]
        rw [low y y0 (by omega), low w w0 (by omega), add_zero, mul_zero]
      rw [agree x x0 x1 (by omega) a1 a2, sub_self, zero_mul]
    -- past the end of the padded interval of `C^z` both partners are blank
    have blank : ∀ y : ℤ, -(e : ℤ) ≤ y → y ≤ n → y < z + δ - γ → B y = 0 := by
      intro y y0 y1 low
      have := S.H_p
      have := S.band.δ_le
      rw [agree y y0 y1 (by omega) (by omega) (by omega), hb]
      exact zent_neg_right X (by omega)
    have residue : ∀ i j k : ℤ, -(e : ℤ) ≤ i → -(e : ℤ) ≤ j → j ≤ n → -(e : ℤ) ≤ k →
        k ≤ n → i + j + k = n + δ - γ → C i * (B j + B k) = C (i % p) * (B j + B k) := by
      intro i j k i0 j0 j1 k0 k1 h
      rcases le_or_gt i ((n : ℤ) + e - z) with i1 | i1
      · rw [Cmod i i0 i1]
      · rw [blank j j0 j1 (by omega), blank k k0 k1 (by omega), add_zero, mul_zero, mul_zero]
    have complete : ∀ i j k : ℤ, -(e : ℤ) ≤ i → i ≤ n → -(e : ℤ) ≤ j → j ≤ n → -(e : ℤ) ≤ k →
        k ≤ n → i + j + k = n + δ - γ →
        cyc (fun i j k => C i * (b j + b k)) i j k
          = cyc (fun i j k => C (i % p) * (B j + B k)) i j k := by
      intro i j k i0 i1 j0 j1 k0 k1 h
      simp only [cyc]
      rw [← residue i j k i0 j0 j1 k0 k1 h, ← residue j k i j0 k0 k1 i0 i1 (by omega),
        ← residue k i j k0 i0 i1 j0 j1 (by omega)]
      linear_combination -(axis i j k i0 i1 j0 j1 k0 k1 h) - axis j k i j0 j1 k0 k1 i0 i1 (by omega)
        - axis k i j k0 k1 i0 i1 j0 j1 (by omega)
    rw [complete i j k i0 i1 j0 j1 k0 k1 sum, complete i' j' k' i0' i1' j0' j1' k0' k1' sum']
    simp only [cyc, ci, cj, ck, Bmod i i' ci, Bmod j j' cj, Bmod k k' ck]
  unfold earlier
  simp only [cyc] at one ⊢
  simp only [← sum_add_distrib]
  exact sum_congr rfl one

/-- The leading older value vanishes off the class of `H`. -/
theorem col_zero (S : Signed X Y n e H δ d t p L f) {y : ℤ} (y1 : y ≤ n)
    (off : ¬(p : ℤ) ∣ y - H) : tabX X n H 0 y = 0 := by
  unfold tabX zent
  split_ifs with c
  swap
  · rfl
  by_contra ne
  have HL := S.HL
  have R := S.R_gt
  have e1 : ((n : ℤ) - y).toNat = n - H - (y - H).toNat := by omega
  have e2 : (y + (0 : ℕ) - H).toNat = (y - H).toNat := by omega
  rw [e1, e2] at ne
  have := Int.natCast_dvd_natCast.2 (S.col_supp _ ne)
  rw [Int.toNat_of_nonneg (by omega)] at this
  exact off this

/-- `eq:overlap-old` with the current cost and the earlier partners separated. -/
private theorem split_eq (S : Signed X Y n e H δ d t p L f) {s : ℕ} (hs : s = H - δ + γ)
    {i j k : ℤ} (i0 : -(e : ℤ) ≤ i) (i1 : i ≤ n) (j0 : -(e : ℤ) ≤ j) (j1 : j ≤ n)
    (k0 : -(e : ℤ) ≤ k) (k1 : k ≤ n) (sum : i + j + k = n + δ - γ) :
    cyc (fun i j _ => tabX X n H 0 i * (tabC Y n s j - tabC Y n s (j + i - H))) i j k
      + cyc (fun i j k => tabC Y n 0 i * (tabX X n H s j + tabX X n H s k)) i j k
      + earlier X Y n H s γ i j k = 0 := by
  have E := S.overlap_old hs i0 i1 j0 j1 k0 k1 sum
  have split : ∀ g : ℕ → K, ∑ z ∈ range (γ + 1), g z = g 0 + ∑ z ∈ Ico 1 (γ + 1), g z :=
    fun g => by rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos γ)]
  unfold earlier
  simp only [cyc] at E ⊢
  simp only [split, Nat.sub_zero] at E
  linear_combination E

/-- **`eq:overlap-shift`.**  With `Δ_i = B^β_{i+p} - B^β_i`, at three positions off `H` modulo `p`
of sum `K - p`, `(C_j - C_{i+j+β}) Δ_i = (C_i - C_{i+j+β}) Δ_j`. -/
theorem overlap_shift (S : Signed X Y n e H δ d t p L f) {s : ℕ} (hs : s = H - δ + γ)
    (st : s ≤ t + e) (ih : ∀ z ≤ γ, BandAt Y n d t z)
    (Cper : ∀ z, 0 < z → z ≤ γ → d ∣ z → ∀ x : ℤ, -(e : ℤ) ≤ x → x + p ≤ n →
      x < 0 ∨ x + p + z ≤ (n : ℤ) + e → tabC Y n z (x + p) = tabC Y n z x)
    (Bper : ∀ z, 0 < z → z ≤ γ → d ∣ z → ∃ B : ℤ → K, Function.Periodic B p ∧
      ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ n → x ≤ (n : ℤ) + δ - γ + z + e → x ≠ z + δ - γ → x ≠ n →
        B x = tabX X n H (s - z) x)
    {i j k : ℤ} (i0 : -(e : ℤ) ≤ i) (i1 : i + p ≤ n) (j0 : -(e : ℤ) ≤ j) (j1 : j + p ≤ n)
    (k0 : -(e : ℤ) ≤ k) (k1 : k ≤ n) (sum : i + j + k = n + δ - γ - p)
    (land : -(e : ℤ) ≤ i + j + (γ - δ))
    (oi : ¬(p : ℤ) ∣ i - H) (oj : ¬(p : ℤ) ∣ j - H) (ok : ¬(p : ℤ) ∣ k - H) :
    (tabC Y n 0 j - tabC Y n 0 (i + j + (γ - δ))) * (tabX X n H s (i + p) - tabX X n H s i)
      = (tabC Y n 0 i - tabC Y n 0 (i + j + (γ - δ)))
          * (tabX X n H s (j + p) - tabX X n H s j) := by
  have pn : p ≤ n := by have := S.H_p; omega
  have ep := S.e_p
  have E1 := S.split_eq hs (i := i + p) (j := j) (k := k) (by omega) i1 j0 (by omega) k0 k1
    (by omega)
  have E2 := S.split_eq hs (i := i) (j := j + p) (k := k) i0 (by omega) (by omega) j1 k0 k1
    (by omega)
  have per := S.earlier_shift hs st ih Cper Bper (i := i + p) (j := j) (k := k) (i' := i)
    (j' := j + p) (k' := k) (by omega) i1 j0 (by omega) k0 k1 (by omega) i0 (by omega) (by omega)
    j1 k0 k1 (by omega) (Int.add_emod_right _ _) (Int.add_emod_right _ _).symm rfl
  have off : ∀ y : ℤ, ¬(p : ℤ) ∣ y - H → ¬(p : ℤ) ∣ y + p - H := fun y o h => o (by
    have := h.sub (dvd_refl (p : ℤ))
    rwa [show y + p - H - p = y - H by ring] at this)
  have c1 := S.col_zero (y := i + p) i1 (off i oi)
  have c2 := S.col_zero (y := j) (by omega) oj
  have c3 := S.col_zero (y := k) k1 ok
  have c4 := S.col_zero (y := i) (by omega) oi
  have c5 := S.col_zero (y := j + p) j1 (off j oj)
  have Ci := S.C_period i i0 i1
  have Cj := S.C_period j j0 j1
  have Ck : tabC Y n 0 k = -tabC Y n 0 (i + j + (γ - δ)) := by
    rcases le_or_gt 0 k with h | h
    · rw [S.band.V_skew 0 k, show (n : ℤ) - (0 : ℕ) - k = i + j + (γ - δ) + p by omega,
        S.C_period _ land (by omega)]
    · rw [← S.C_period k k0 (by omega), S.band.V_skew 0 (k + p),
        show (n : ℤ) - (0 : ℕ) - (k + p) = i + j + (γ - δ) by omega]
  simp only [cyc, c1, c2, c3, c4, c5, zero_mul, add_zero, zero_add] at E1 E2
  rw [Ci, per] at E1
  rw [Cj] at E2
  rw [Ck] at E1 E2
  linear_combination E1 - E2

/-- **`eq:singular-old`.**  For `x` a positive multiple of `p` and `j + k = n - H - β - x` with
`j`, `k` off `H` modulo `p`,
`a_x (C^s_j - C^s_{j+x}) + (C_j - C_{j+s}) (B^β_{H+x} - B^β_H) = 0`.
The regular steps of `B^β` are an input. -/
theorem singular_old (S : Signed X Y n e H δ d t p L f) {s : ℕ} (hs : s = H - δ + γ)
    (st : s ≤ t + e) (ih : ∀ z ≤ γ, BandAt Y n d t z)
    (Cper : ∀ z, 0 < z → z ≤ γ → d ∣ z → ∀ x : ℤ, -(e : ℤ) ≤ x → x + p ≤ n →
      x < 0 ∨ x + p + z ≤ (n : ℤ) + e → tabC Y n z (x + p) = tabC Y n z x)
    (Bper : ∀ z, 0 < z → z ≤ γ → d ∣ z → ∃ B : ℤ → K, Function.Periodic B p ∧
      ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ n → x ≤ (n : ℤ) + δ - γ + z + e → x ≠ z + δ - γ → x ≠ n →
        B x = tabX X n H (s - z) x)
    {x : ℕ} (x0 : 0 < x) (px : p ∣ x)
    (reg : ∀ y : ℤ, -(e : ℤ) ≤ y → y + x ≤ n → y + x ≤ (n : ℤ) + δ - γ + e →
      ¬(p : ℤ) ∣ y - H → ¬(p : ℤ) ∣ y + (γ - δ) →
      tabX X n H s (y + x) = tabX X n H s y)
    {j k : ℤ} (j0 : -(e : ℤ) ≤ j) (j1 : j + x ≤ n) (k0 : -(e : ℤ) ≤ k) (k1 : k ≤ n)
    (Hx : (H : ℤ) + x ≤ n) (sum : j + k = n - H - (γ - δ) - x)
    (oj : ¬(p : ℤ) ∣ j - H) (ok : ¬(p : ℤ) ∣ k - H) :
    tabX X n H 0 (H + x) * (tabC Y n s j - tabC Y n s (j + x))
      + (tabC Y n 0 j - tabC Y n 0 (j + s))
          * (tabX X n H s (H + x) - tabX X n H s H) = 0 := by
  have ep := S.e_p
  have Ht := S.Ht
  have R := S.R_gt
  have HL := S.HL
  have pn : p ≤ n := by have := S.H_p; omega
  have pZ : (p : ℤ) ∣ x := Int.natCast_dvd_natCast.2 px
  have p0 : 0 < p := by omega
  have Lp : L ≤ p := Nat.le_of_dvd p0 S.L_p
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by have := S.p_m; omega)] at this
  have δH := S.band.δ_le
  have E1 := S.split_eq hs (i := (H : ℤ) + x) (j := j) (k := k) (by omega) Hx j0 (by omega) k0 k1
    (by omega)
  have E2 := S.split_eq hs (i := (H : ℤ)) (j := j + x) (k := k) (by omega) (by omega) (by omega)
    j1 k0 k1 (by omega)
  have mx : ∀ y : ℤ, (y + x) % (p : ℤ) = y % p := fun y => by
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd pZ, add_zero, Int.emod_emod]
  have per := S.earlier_shift hs st ih Cper Bper (i := (H : ℤ) + x) (j := j) (k := k)
    (i' := (H : ℤ)) (j' := j + x) (k' := k) (by omega) Hx j0 (by omega) k0 k1 (by omega)
    (by omega) (by omega) (by omega) j1 k0 k1 (by omega) (mx _) (mx _).symm rfl
  -- the leading list at moves by `x`
  have Cmod : ∀ y : ℤ, -(e : ℤ) ≤ y → y ≤ n → tabC Y n 0 y = tabC Y n 0 (y % p) :=
    fun y y0 y1 => read_mod S.e_p (M := (n : ℤ))
      (fun w w0 h => S.C_period w w0 (h.elim (fun _ => by omega) id)) y0 y1
  have CH : tabC Y n 0 H = 0 := by
    unfold tabC zent
    split_ifs
    · rw [S.band.Y_skew, S.below _ (by omega), neg_zero]
    · rfl
  have C0 : tabC Y n 0 0 = 0 := by
    unfold tabC zent
    split_ifs
    · rw [S.band.Y_skew, S.below _ (by omega), neg_zero]
    · rfl
  have CHx : tabC Y n 0 ((H : ℤ) + x) = 0 := by
    rw [Cmod _ (by omega) Hx, mx, ← Cmod _ (by omega) (by omega), CH]
  have Cjx : tabC Y n 0 (j + x) = tabC Y n 0 j := by
    rw [Cmod _ (by omega) j1, mx, ← Cmod _ j0 (by omega)]
  have off : ∀ y : ℤ, ¬(p : ℤ) ∣ y - H → ¬(p : ℤ) ∣ y + x - H := fun y o h => o (by
    have := h.sub pZ
    rwa [show y + x - H - x = y - H by ring] at this)
  have c1 := S.col_zero (y := j) (by omega) oj
  have c2 := S.col_zero (y := k) k1 ok
  have c3 := S.col_zero (y := j + x) j1 (off j oj)
  have c4 : tabX X n H 0 (H : ℤ) = 0 := by
    unfold tabX zent
    split_ifs
    · rw [show ((H : ℤ) + (0 : ℕ) - H).toNat = 0 by omega]
      exact S.X_zero _
    · rfl
  -- at `j ≡ -β` the missing step multiplies `C_H + C_k = 0`
  have miss : tabC Y n 0 k * (tabX X n H s (j + x) - tabX X n H s j) = 0 := by
    by_cases c : (p : ℤ) ∣ j + (γ - δ)
    swap
    · rw [reg j j0 j1 (by omega) oj c, sub_self, mul_zero]
    have dk : (p : ℤ) ∣ k := by
      have h := (pm.sub pZ).sub c
      rwa [show (n : ℤ) - H - x - (j + (γ - δ)) = k by omega] at h
    have : tabC Y n 0 k = 0 := by
      rw [Cmod k k0 k1, Int.emod_eq_zero_of_dvd dk, C0]
    rw [this, zero_mul]
  have Ck : tabC Y n 0 k = -tabC Y n 0 (j + s) := by
    have kx : k + x ≤ n := by omega
    have eks : (n : ℤ) - (0 : ℕ) - (k + x) = j + s := by omega
    rw [show tabC Y n 0 k = tabC Y n 0 (k + x) by
      rw [Cmod _ (by omega) kx, mx, ← Cmod _ k0 k1], S.band.V_skew 0 (k + x), eks]
  have e1 : (j : ℤ) + ((H : ℤ) + x) - H = j + x := by ring
  have e2 : (j : ℤ) + x + (H : ℤ) - H = j + x := by ring
  simp only [cyc, c1, c2, c3, c4, zero_mul, add_zero, zero_add, e1] at E1 E2
  rw [CHx, per] at E1
  rw [CH, Cjx] at E2
  rw [Ck] at E1 E2 miss
  linear_combination E1 - E2 + miss

end Signed

/-! ### A nonzero instance -/

namespace SignedWitness

open LagWitness (tab tab_skew g g_odd term_g part)

/-- The column of the older carrier, on the total `60`. -/
def a (s : ℕ) : ℚ := if s = 20 then 1 else if s = 40 then -1 else 0

/-- The pulse, on the total `65`. -/
def h (s : ℕ) : ℚ := if 0 < s ∧ s < 65 then SkewExistenceAyb.Terminal.Witness.f s else 0

/-- The column of the leading carrier of `Y`, of period `20` and odd about `5`. -/
def c (s : ℕ) : ℚ :=
  if s < 65 ∧ s % 20 = 10 then 1 else if s < 65 ∧ s % 20 = 15 then -1 else 0

/-- The first table. -/
def X (i j : ℕ) : ℚ := tab 60 a i j + tab 65 h i j

/-- The second table. -/
def Y : ℕ → ℕ → ℚ := tab 65 c

theorem a_odd (s : ℕ) : a (60 - s) = -a s := by
  unfold a
  rcases eq_or_ne s 20 with h | h
  · subst h; norm_num
  rcases eq_or_ne s 40 with h' | h'
  · subst h'; norm_num
  rw [ite_eq_right h, ite_eq_right h', ite_eq_right (by omega : ¬60 - s = 20),
    ite_eq_right (by omega : ¬60 - s = 40), neg_zero]

theorem h_odd (s : ℕ) : h (65 - s) = -h s := by
  unfold h
  by_cases k : 0 < s ∧ s < 65
  · rw [ite_eq_left k, ite_eq_left (by omega), Nat.cast_sub k.2.le,
      show ((65 : ℕ) : ZMod 5) = 0 by decide, zero_sub, SkewExistenceAyb.Terminal.Witness.f_odd]
  · rw [ite_eq_right k, ite_eq_right (by omega), neg_zero]

theorem c_odd (s : ℕ) : c (65 - s) = -c s := by
  unfold c
  by_cases k : s ≤ 65
  swap
  · rw [show 65 - s = 0 by omega, ite_eq_right (show ¬(s < 65 ∧ s % 20 = 10) by omega),
      ite_eq_right (show ¬(s < 65 ∧ s % 20 = 15) by omega), neg_zero]
    rfl
  by_cases k1 : s < 65 ∧ s % 20 = 10
  · rw [ite_eq_left k1, ite_eq_right (by omega), ite_eq_left (by omega)]
  by_cases k2 : s < 65 ∧ s % 20 = 15
  · rw [ite_eq_right k1, ite_eq_left k2, ite_eq_left (by omega), neg_neg]
  rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]

theorem c_big (s : ℕ) (k : 65 < s) : c s = 0 := by
  unfold c
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Against the older carrier the cyclic sum vanishes: all three exponents are multiples of `5`,
which leaves a finite check. -/
theorem cyc_a {α β γ : ℕ} (hα : α ≤ 66) (hβ : β ≤ 66) (hγ : γ ≤ 66) (sum : α + β + γ = 125) :
    c γ * (a α + a β) + c α * (a β + a γ) + c β * (a γ + a α) = 0 := by
  have off : ∀ s, ¬5 ∣ s → a s = 0 ∧ c s = 0 := fun s k =>
    ⟨by unfold a; rw [ite_eq_right (by omega), ite_eq_right (by omega)],
      by unfold c; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  have grid : ∀ i < 14, ∀ j < 14, ∀ k < 14, i + j + k = 25 →
      c (5 * k) * (a (5 * i) + a (5 * j)) + c (5 * i) * (a (5 * j) + a (5 * k))
        + c (5 * j) * (a (5 * k) + a (5 * i)) = 0 := by
    decide +kernel
  by_cases k : 5 ∣ α ∧ 5 ∣ β ∧ 5 ∣ γ
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨l, rfl⟩⟩ := k
    exact grid i (by omega) j (by omega) l (by omega) (by omega)
  have two : ∀ x y z : ℕ, x + y + z = 125 → ¬5 ∣ x →
      c z * (a x + a y) + c x * (a y + a z) + c y * (a z + a x) = 0 := by
    intro x y z s hx
    obtain ⟨ax, cx⟩ := off x hx
    rw [ax, cx]
    by_cases hy : 5 ∣ y
    · obtain ⟨az, cz⟩ := off z (by omega)
      rw [az, cz]
      ring
    · obtain ⟨ay, cy⟩ := off y hy
      rw [ay, cy]
      ring
  by_cases h1 : 5 ∣ α
  swap
  · exact two α β γ sum h1
  by_cases h2 : 5 ∣ β
  swap
  · linear_combination two β γ α (by omega) h2
  have h3 : ¬5 ∣ γ := fun l => k ⟨h1, h2, l⟩
  linear_combination two γ α β (by omega) h3

/-- Against the pulse each term vanishes. -/
theorem term_h {α β γ : ℕ} (hα : α ≤ 66) (hβ : β ≤ 66) (sum : α + β + γ = 130) :
    c γ * (h α + h β) = 0 := by
  by_cases k : γ < 65 ∧ 5 ∣ γ ∧ 0 < γ
  swap
  · rw [show c γ = 0 by unfold c; rw [ite_eq_right (by omega), ite_eq_right (by omega)], zero_mul]
  have big : ∀ x y : ℕ, 65 ≤ x → x ≤ 66 → y ≤ 66 → x + y + γ = 130 → h x + h y = 0 := by
    intro x y x65 x66 y66 s
    rw [show h x = 0 from ite_eq_right (by omega), zero_add]
    unfold h
    split_ifs with l
    · rcases (by omega : 5 ∣ y ∨ y % 5 = 4) with k5 | k5
      · exact SkewExistenceAyb.Terminal.Witness.f_five y k5
      · have : (y : ZMod 5) = 4 := by
          rw [← ZMod.natCast_mod, k5]
          rfl
        rw [this]
        decide
    · rfl
  suffices h α + h β = 0 by rw [this, mul_zero]
  by_cases a65 : 65 ≤ α
  · exact big α β a65 hα hβ sum
  by_cases b65 : 65 ≤ β
  · rw [add_comm]
    exact big β α b65 hβ hα (by omega)
  have : (α : ZMod 5) = -(β : ZMod 5) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    omega
  unfold h
  rw [ite_eq_left (by omega), ite_eq_left (by omega), this,
    SkewExistenceAyb.Terminal.Witness.f_odd, neg_add_cancel]

theorem pol : ∀ α ≤ 65 + 1, ∀ β ≤ 65 + 1, ∀ γ ≤ 65 + 1,
    (∑ p ∈ range (β + 1), X α p * Y (β - p) γ + ∑ p ∈ range (α + 1), X p β * Y γ (α - p))
      + (∑ p ∈ range (γ + 1), X β p * Y (γ - p) α + ∑ p ∈ range (β + 1), X p γ * Y α (β - p))
      + (∑ p ∈ range (α + 1), X γ p * Y (α - p) β + ∑ p ∈ range (γ + 1), X p α * Y β (γ - p))
        = 0 := by
  intro α hα β hβ γ hγ
  have A := part c_odd rfl c_big (N := 60) (v := a) a_odd rfl
    (fun s k => by unfold a; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun _ h1 _ h2 _ h3 s => cyc_a h1 h2 h3 s) hα hβ hγ
  have G := part c_odd rfl c_big (N := 65) (v := h) h_odd rfl
    (fun s k => ite_eq_right (by omega))
    (fun α h1 β h2 γ h3 s => by
      rw [term_h h1 h2 (by omega), term_h h2 h3 (by omega), term_h h3 h1 (by omega),
        add_zero, add_zero]) hα hβ hγ
  simp only [X, Y, add_mul, sum_add_distrib] at A G ⊢
  linear_combination A + G

theorem X_skew (i j : ℕ) : X i j = -X j i := by
  unfold X
  rw [tab_skew a_odd i j, tab_skew h_odd i j, neg_add]

/-- Below the total `65` only the older carrier is present. -/
theorem X_below (i j : ℕ) (ne : X i j ≠ 0) (k : i + j < 65) : 20 ∣ i ∧ 20 ∣ j := by
  unfold X tab at ne
  rw [ite_eq_right (show i + j ≠ 65 by omega), add_zero] at ne
  split_ifs at ne with l
  · unfold a at ne
    split_ifs at ne <;> first | omega | exact absurd rfl ne
  · exact absurd rfl ne

theorem band : Band X Y 65 1 5 0 5 10 SkewExistenceAyb.Terminal.Witness.f where
  X_skew := X_skew
  Y_skew := tab_skew c_odd
  X_low i j k := by
    unfold X tab
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  Y_low i j k := ite_eq_right (by omega)
  pol := pol
  δ_le := by omega
  d_n := by omega
  d_t := by omega
  width := by omega
  odd x := by rw [Nat.cast_zero, zero_sub, SkewExistenceAyb.Terminal.Witness.f_odd]
  blank x h1 h2 := by
    have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  least i k := by
    have key : ∀ j : ZMod 5, (∀ x, SkewExistenceAyb.Terminal.Witness.f x
        = SkewExistenceAyb.Terminal.Witness.f (x - j)) → j = 0 := by decide +kernel
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd i 5).1 (key _ k)
  actual j j0 j1 off := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    have k5 : ¬5 ∣ k := fun l => off (by exact_mod_cast l)
    have kn : k ≤ 65 := by omega
    have k0 : k ≠ 0 := fun l => k5 (l ▸ dvd_zero 5)
    have k65 : k ≠ 65 := fun l => k5 (l ▸ by omega)
    have e : tabX X 65 0 0 k = X (65 - k) k := by
      unfold tabX zent
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    have h65 : 65 - k + k = 65 := by omega
    rw [e, Int.cast_natCast]
    unfold X tab h
    rw [h65, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), zero_add]
  old i j ne k := by
    obtain ⟨x, y⟩ := X_below i j ne (by omega)
    exact ⟨by omega, by omega⟩

end SignedWitness

open SignedWitness in
/-- **Non-vacuity**: every field of `Signed` holds with `n = 65`, `e = 1`, `H = 5 < t = 10`,
`δ = 0`, `d = 5`, `p = L = 20`, with nonzero carriers and pulse. -/
theorem signed_witness : Signed X Y 65 1 5 0 5 10 20 20 SkewExistenceAyb.Terminal.Witness.f ∧
    tabC Y 65 0 10 ≠ 0 ∧ tabX X 65 5 0 25 ≠ 0 := by
  have C : ∀ x : ℤ, -1 ≤ x → x ≤ 65 → tabC Y 65 0 x = if 0 ≤ x then c x.toNat else 0 := by
    intro x x0 x1
    unfold tabC zent
    by_cases k : 0 ≤ x
    · rw [ite_eq_left (by omega), ite_eq_left k,
        show ((65 : ℕ) - x).toNat = 65 - x.toNat by omega,
        show (x + (0 : ℕ)).toNat = x.toNat by omega]
      exact ite_eq_left (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right k]
  refine ⟨
    { band := band
      HL := by omega
      L_p := dvd_rfl
      p_m := by omega
      H_p := by omega
      e_p := by omega
      Ht := by omega
      R_gt := by omega
      below := fun x hx y => by
        unfold Y LagWitness.tab
        split_ifs with k
        swap
        · rfl
        unfold c
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      X_zero := fun i => by
        have a0 : a 0 = 0 := rfl
        have h0 : h 0 = 0 := rfl
        unfold X LagWitness.tab
        rw [a0, h0, ite_self, ite_self, add_zero]
      old := fun i j ne k => X_below i j ne (by omega)
      col_supp := fun u ne => by
        rcases le_or_gt u 60 with k | k
        swap
        · rw [show 65 - 5 - u = 0 by omega] at ne
          have a0 : a u = 0 := by
            unfold a
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have h65 : h 65 = 0 := rfl
          unfold X LagWitness.tab at ne
          rw [zero_add, a0, ite_self, zero_add] at ne
          split_ifs at ne with l
          · exact absurd (l ▸ h65) ne
          · exact absurd rfl ne
        unfold X LagWitness.tab at ne
        rw [ite_eq_right (show 65 - 5 - u + u ≠ 65 by omega), add_zero] at ne
        split_ifs at ne with l
        · unfold a at ne
          split_ifs at ne <;> first | omega | exact absurd rfl ne
        · exact absurd rfl ne
      C_period := fun x x0 xn => by
        rw [C _ (by omega) (by omega), C _ (by omega) (by omega)]
        by_cases k : 0 ≤ x
        · rw [ite_eq_left (by omega), ite_eq_left k]
          have e : (x + (20 : ℕ)).toNat = x.toNat + 20 := by omega
          have h2 : x.toNat < 65 := by omega
          rw [e]
          rcases (show x.toNat + 20 < 65 ∨ x.toNat = 45 by omega) with h1 | h1
          · unfold c
            simp only [h1, h2, true_and, Nat.add_mod_right]
          · rw [h1]
            decide
        · have : x = -1 := by omega
          subst this
          decide }, ?_, ?_⟩
  · rw [C 10 (by omega) (by omega)]
    decide
  · have e : tabX X 65 5 0 25 = X 40 20 := by
      unfold tabX zent
      rfl
    have h1 : X 40 20 = 1 := by
      have e1 : a 20 = 1 := rfl
      unfold X LagWitness.tab
      norm_num [e1]
    rw [e, h1]
    exact one_ne_zero

end SkewExistenceAyb.TermWindows
