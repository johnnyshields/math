-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/StairCaps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/StairCaps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/StairCaps.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.StairCoframe

/-!
# The highest pole of the clock trace when the caps carry the class pole

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Put `B_0 = B_L = B_*` ... At this prime the cap
contact coefficient at `τ` is `φ` divided by a nonzero cap minor, hence zero; the remaining cap
coframe is exactly the endpoint coframe of `B_*`."

In the bordered band matrix `stairBorder` of the coincident source (`chartMatV_eq`) the end column
`τ` and the end row `L g + τ` are borders, and the two cap blocks are the blocks of `B_*` itself,
so every diagonal block `0 ≤ a ≤ L` has determinant `φ` and one simple pole.  Every pair of bands
`a ≥ b + B` then has pole order `L + 2 - (a - b)`, reached at `R + 2`, `R = L - B`, exactly by the
pairs `a = b + B`, while the end-row terms (bands `b ≤ R`) and the end-column terms (bands
`a ≥ B`) have order at most `R + 1`.  So the border terms drop out of the highest pole without
any further input (`stairBorder_clock_caps`): the coefficient of `ε^{-(R+2)}` is
`(-y ρ)^R κ_R κ_L ∑_{a = b + B} V_a E_{a,b} U_b`, with `κ_R`, `κ_L` the residues of
`ε r M_L⁻¹ e_{j₀}` and `ε e_{k₀}ᵗ M_0⁻¹ c`.  These are `ρ` times the cap minors of `B_*` with the
port row, respectively the port column, replaced by the border, which are free of `h_u`.

The cap rows enter through the rank-one residue `Res (ε M⁻¹)_{p i} = ρ U(p) V(i)` of a cap block
(`res_row_rankOne`, `res_col_rankOne`).  The scripted check is `scripts/check_cap_poles.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod.PoleOrder

open Matrix Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ε : K}
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem bandWt_one (s t : ℕ) : bandWt (fun _ => 1) s t = t + 1 - s := by
  simp [bandWt]

variable {L : ℕ} {M : ℕ → Matrix n n K} {j0 k0 : n} {y ρ : F} {U V : ℕ → n → F}
variable (hε : Transcendental F ε)
include hε

omit [DecidableEq n] in
/-- A rank-one residue `Res (ε N)_{p i} = ρ U(p) V(i)` with `V(j₀) = 1` makes the residue of the
row `ε r N` proportional to `V`. -/
theorem res_row_rankOne {N : Matrix n n K} {Uc Vc : n → F}
    (hreg : ∀ p i, IsRegAt (F := F) ε (ε * N p i))
    (hrk : ∀ p i, resAt (F := F) ε (ε * N p i) = ρ * Uc p * Vc i) (hV : Vc j0 = 1)
    {r : n → K} (hr : ∀ p, IsRegAt (F := F) ε (r p)) (i : n) :
    resAt (F := F) ε (ε * ∑ p, r p * N p i) = resAt ε (ε * ∑ p, r p * N p j0) * Vc i := by
  have e : ∀ i, ε * ∑ p, r p * N p i = ∑ p, r p * (ε * N p i) := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  have hs : ∀ i, resAt (F := F) ε (∑ p, r p * (ε * N p i)) =
      ∑ p, resAt (F := F) ε (r p) * (ρ * Uc p * Vc i) := fun i => by
    rw [resAt_sum hε _ fun p _ => (hr p).mul (hreg p i)]
    exact Finset.sum_congr rfl fun p _ => by rw [resAt_mul hε (hr p) (hreg p i), hrk]
  rw [e, e, hs, hs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [hV]; ring

omit [DecidableEq n] in
/-- The column version of `res_row_rankOne`, with `U(k₀) = 1`. -/
theorem res_col_rankOne {N : Matrix n n K} {Uc Vc : n → F}
    (hreg : ∀ p i, IsRegAt (F := F) ε (ε * N p i))
    (hrk : ∀ p i, resAt (F := F) ε (ε * N p i) = ρ * Uc p * Vc i) (hU : Uc k0 = 1)
    {c : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (j : n) :
    resAt (F := F) ε (ε * ∑ q, N j q * c q) = resAt ε (ε * ∑ q, N k0 q * c q) * Uc j := by
  have e : ∀ j, ε * ∑ q, N j q * c q = ∑ q, (ε * N j q) * c q := fun j => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  have hs : ∀ j, resAt (F := F) ε (∑ q, (ε * N j q) * c q) =
      ∑ q, (ρ * Uc j * Vc q) * resAt (F := F) ε (c q) := fun j => by
    rw [resAt_sum hε _ fun q _ => (hreg j q).mul (hc q)]
    exact Finset.sum_congr rfl fun q _ => by rw [resAt_mul hε (hreg j q) (hc q), hrk]
  rw [e, e, hs, hs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by rw [hU]; ring

/-- **The highest pole of the clock trace with simple caps.**  Every block `0 ≤ a ≤ L` has a
simple pole with rank-one residue of port residue `ρ` (`SimpleRankOne`), the residues of the two
cap blocks are rank one, the couplings are adjacent, and the shifted matrix has its interior on the
band pairs `a ≥ b + B`, its end row on the bands `b ≤ R` and its end column on the bands `a ≥ B`,
`R = L - B ≥ 1`.  If the clock trace vanishes, then
`(-y ρ)^R κ_R κ_L ∑_{a = b + B} V_a E_{a,b} U_b = 0` on the residues: the end-row and end-column
terms do not reach the highest pole. -/
theorem stairBorder_clock_caps {B R : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) (hRL : R + B = L)
    (hMu : ∀ a ≤ L, IsUnit (M a).det)
    (hI : ∀ a ≤ L, SimpleRankOne ε (M a) j0 k0 ρ (U a) (V a))
    (hrk0 : ∀ p i, resAt (F := F) ε (ε * (M 0)⁻¹ p i) = ρ * U 0 p * V 0 i)
    (hrkL : ∀ p i, resAt (F := F) ε (ε * (M L)⁻¹ p i) = ρ * U L p * V L i)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) < q.1 + B → E p q = 0) (hEr : ∀ p q, IsRegAt (F := F) ε (E p q))
    {c r : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (hr : ∀ p, IsRegAt (F := F) ε (r p))
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hec : ∀ p, (p.1 : ℕ) < B → ec p () = 0) (her : ∀ q, R < (q.1 : ℕ) → er () q = 0)
    (hecr : ∀ p, IsRegAt (F := F) ε (ec p ())) (herr : ∀ q, IsRegAt (F := F) ε (er () q))
    (he00 : IsRegAt (F := F) ε e00)
    (hden : (stairEndRow L r *
      (stairMat L M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))))⁻¹ *
        stairEndCol L c) () () ≠ 0)
    (htr : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L M (adjX (algebraMap F K y)) j0 k0 c r)⁻¹ q p = 0) :
    (-y * ρ) ^ R *
      (resAt (F := F) ε (ε * ∑ p, r p * (M L)⁻¹ p j0) *
        resAt ε (ε * ∑ q, (M 0)⁻¹ k0 q * c q) *
          (∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
            if (a : ℕ) = b + B then V a i * resAt ε (E (a, i) (b, j)) * U b j else 0)) = 0 := by
  set κR := resAt (F := F) ε (ε * ∑ p, r p * (M L)⁻¹ p j0)
  set κL := resAt (F := F) ε (ε * ∑ q, (M 0)⁻¹ k0 q * c q)
  set C : ℕ → ℕ → Matrix n n K :=
    fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b)) with hCdef
  set d : ℕ → ℕ := fun _ => 1 with hd
  have hw : ∀ s t, bandWt d s t = t + 1 - s := bandWt_one
  have hM : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (ε ^ d a * (M a)⁻¹ i j) := fun a ha i j => by
    simpa [hd, pow_one] using (hI a ha).reg i j
  have hx : ∀ e, IsRegAt (F := F) ε (adjX (algebraMap F K y) e) := fun e => by
    unfold adjX; split_ifs
    · exact isRegAt_algebraMap _
    · exact isRegAt_zero
  have hEo : ∀ p q, R + 2 < bandWt d p.1 L + bandWt d 0 q.1 → E p q = 0 := fun p q h => by
    rw [hw, hw] at h
    have := Nat.lt_succ_iff.mp p.1.2
    exact hE p q (by omega)
  have hec' : ∀ p, R + 2 < bandWt d p.1 L → ec p () = 0 := fun p h => by
    rw [hw] at h
    exact hec p (by omega)
  have her' : ∀ q, R + 2 < bandWt d 0 q.1 → er () q = 0 := fun q h => by
    rw [hw] at h
    exact her q (by omega)
  have top := stairBorder_clock_top M (adjX (algebraMap F K y)) j0 k0 d hε hMu hM hx (R + 2) E
    (fun p q h => hE p q (by omega)) hEo hEr hc hr ec er e00 hec' her' hecr herr he00 hden htr
  rw [← hCdef] at top
  have hI' : ∀ a, 0 < a → a < L → SimpleRankOne ε (M a) j0 k0 ρ (U a) (V a) :=
    fun a _ ha => hI a ha.le
  -- the borders scaled by `ε`
  have hcapL : IsRegAt (F := F) ε (∑ p, (ε * r p) * (M L)⁻¹ p j0) :=
    isRegAt_sum _ fun p _ => by
      rw [mul_comm ε, mul_assoc]; exact (hr p).mul ((hI L le_rfl).reg p j0)
  have hcap0 : IsRegAt (F := F) ε (∑ q, (M 0)⁻¹ k0 q * (ε * c q)) :=
    isRegAt_sum _ fun q _ => by
      rw [mul_left_comm, ← mul_assoc]; exact ((hI 0 (Nat.zero_le _)).reg k0 q).mul (hc q)
  have eR : ∑ p, (ε * r p) * (M L)⁻¹ p j0 = ε * ∑ p, r p * (M L)⁻¹ p j0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  have e0 : ∑ q, (M 0)⁻¹ k0 q * (ε * c q) = ε * ∑ q, (M 0)⁻¹ k0 q * c q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  have hEndR : ∀ (a : ℕ), 0 < a → a ≤ L → ∀ i,
      resAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) =
        (-y * ρ) ^ (L - a) * κR * V a i := fun a ha0 ha i => by
    rw [hw]
    rcases ha.lt_or_eq with hlt | heq
    · have h := (endV_residue (y := y) hε hI' hcapL ha0 hlt i).2
      have ev : endV (L := L) M C (fun p => ε * r p) a i = ε * endV (L := L) M C r a i := by
        unfold endV; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      rw [← hCdef, ev, eR] at h
      rw [show L + 1 - a = (L - a) + 1 by omega, pow_succ, mul_assoc, h]
    · subst heq
      rw [show a + 1 - a = 1 by omega, pow_one, endV_last, Nat.sub_self, pow_zero, one_mul]
      exact res_row_rankOne hε (fun p i => (hI a le_rfl).reg p i) hrkL (hI a le_rfl).port_V hr i
  have hStR : ∀ (b : ℕ), b < L → ∀ j,
      resAt (F := F) ε (ε ^ bandWt d 0 b * startV M C c b j) = (-y * ρ) ^ b * κL * U b j :=
    fun b hb j => by
      rw [hw, Nat.sub_zero]
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h
        rw [zero_add, pow_one, startV_zero, pow_zero, one_mul]
        exact res_col_rankOne hε (fun p i => (hI 0 (Nat.zero_le _)).reg p i) hrk0
          (hI 0 (Nat.zero_le _)).port_U hc j
      · have h' := (startV_residue (y := y) hε hI' hcap0 h hb j).2
        have ev : startV M C (fun q => ε * c q) b j = ε * startV M C c b j := by
          unfold startV; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
        rw [← hCdef, ev, e0] at h'
        rw [pow_succ, mul_assoc, h']
  -- match the three sums term by term
  have s1 : ∀ (b a : Fin (L + 1)) (i j : n),
      (if bandWt d a L + bandWt d 0 b = R + 2 then
        resAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) *
          resAt ε (E (a, i) (b, j)) * resAt ε (ε ^ bandWt d 0 b * startV M C c b j) else 0) =
      (-y * ρ) ^ R * (κR * κL * (if (a : ℕ) = b + B then
        V a i * resAt ε (E (a, i) (b, j)) * U b j else 0)) := fun b a i j => by
    by_cases hab : (a : ℕ) < b + B
    · rw [hE (a, i) (b, j) hab, resAt_zero hε]
      simp only [mul_zero, zero_mul, ite_self]
    · have ha := Nat.lt_succ_iff.mp a.2
      by_cases he : (a : ℕ) = b + B
      · rw [if_pos (by rw [hw, hw]; omega), if_pos he, hEndR a (by omega) ha, hStR b (by omega)]
        have : R = (L - a) + b := by omega
        rw [this, pow_add]; ring
      · rw [if_neg (by rw [hw, hw]; omega), if_neg he]; ring
  have s2 : ∀ (b : Fin (L + 1)) (j : n),
      (if bandWt d 0 b = R + 2 then
        resAt (F := F) ε (er () (b, j)) * resAt ε (ε ^ bandWt d 0 b * startV M C c b j) else 0) =
      0 := fun b j => by
    by_cases hb : (b : ℕ) = R + 1
    · rw [her (b, j) (show R < (b : ℕ) by omega), resAt_zero hε]
      simp only [zero_mul, ite_self]
    · rw [if_neg (by rw [hw]; omega)]
  have s3 : ∀ (a : Fin (L + 1)) (i : n),
      (if bandWt d a L = R + 2 then
        resAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) *
          resAt ε (ec (a, i) ()) else 0) = 0 := fun a i => by
    by_cases ha : (a : ℕ) < B
    · rw [hec (a, i) ha, resAt_zero hε]
      simp only [mul_zero, ite_self]
    · have := Nat.lt_succ_iff.mp a.2
      rw [if_neg (by rw [hw]; omega)]
  simp only [s1, s2, s3, Finset.sum_const_zero, sub_zero, add_zero,
    if_neg (show R + 2 ≠ 0 by omega), ← Finset.mul_sum] at top
  exact top

end SkewRibbonPeriod.PoleOrder
