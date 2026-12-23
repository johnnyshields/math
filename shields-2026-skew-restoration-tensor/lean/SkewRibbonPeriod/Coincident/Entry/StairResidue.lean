-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/StairResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/StairResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/StairResidue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.PoleOrder

/-!
# The highest pole of the band-path sum

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "A surviving differentiated edge originally has length
`B` or `B + 1`, and every other edge has length one ... Hence the whole highest pole comes from
precisely the `r + 1` paths with a `B`-edge from `i` to `i + B`, `0 ≤ i ≤ r`."

Over a field `F` and an element `ε` of an `F`-field `K`, transcendental over `F`, let the diagonal
block `M_a` of a band-staircase matrix have a pole of order at most `d_a` at `ε = 0`
(`ε^{d_a} M_a⁻¹` regular), and every coupling `C_{a,c}` be regular.  Write
`w(s, t) = ∑_{s ≤ c ≤ t} d_c` (`bandWt`).

* `term_top`, `sum_top`: in a sum of terms of pole orders at most `R`, the coefficient of
  `ε^{-R}` is the sum of those of the terms of order exactly `R`.
* `stairInvBlock_reg`: `ε^{w(b, a)} X_{a,b}` is regular, one pole of order `d_c` for each block on
  the path.
* `stairBorder_clock_top`: if the clock trace of the bordered matrix vanishes, and every entry of
  the shifted interior `E`, end row `e_r` and end column `e_c` has pole order at most `R` against
  the end and start vectors, then the coefficient of `ε^{-R}` of the numerator vanishes: the sum
  over the pairs of bands with `w(a, L) + w(0, b) = R` of the residues of the end vector, the block
  `E_{a,b}` and the start vector, less the end-row and end-column terms of order exactly `R`.

For interior bands of simple pole and caps that are units, `d = 𝟙_{0 < a < L}`, a pair `a ≥ b + B`
has order `L - (a - b)`, so `R = L - B` is reached exactly by the `R + 1` pairs `a = b + B`
together with the end row at band `R` and the end column at band `B`
(`interiorWt_pair`).  The scripted check is `scripts/check_pole_order.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod.PoleOrder

open Matrix Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ε : K}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The residue of `ε^k x` for regular `x`: the residue of `x` at `k = 0`, and zero otherwise. -/
theorem resAt_pow_mul (hε : Transcendental F ε) {x : K} (hx : IsRegAt (F := F) ε x) (k : ℕ) :
    resAt (F := F) ε (ε ^ k * x) = if k = 0 then resAt ε x else 0 := by
  rw [resAt_mul hε (isRegAt_self.pow k) hx, resAt_pow hε isRegAt_self, resAt_self hε]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [zero_pow h, zero_mul]

theorem IsRegAt.pow_mul {x : K} (hx : IsRegAt (F := F) ε x) (k : ℕ) :
    IsRegAt (F := F) ε (ε ^ k * x) := (isRegAt_self.pow k).mul hx

/-- One term of top order: if `ε^o Y` is regular and `Y = 0` when `o > R`, then `ε^R Y` is regular
with the residue of `ε^o Y` at `o = R` and zero otherwise. -/
theorem term_top (hε : Transcendental F ε) {o R : ℕ} {Y : K} (hY : IsRegAt (F := F) ε (ε ^ o * Y))
    (h : R < o → Y = 0) :
    IsRegAt (F := F) ε (ε ^ R * Y) ∧
      resAt (F := F) ε (ε ^ R * Y) = if o = R then resAt ε (ε ^ o * Y) else 0 := by
  by_cases hR : o ≤ R
  · have e : ε ^ R * Y = ε ^ (R - o) * (ε ^ o * Y) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hR]
    rw [e]
    refine ⟨hY.pow_mul _, ?_⟩
    rw [resAt_pow_mul hε hY]
    by_cases h' : o = R
    · rw [if_pos (by omega), if_pos h']
    · rw [if_neg (by omega), if_neg h']
  · rw [h (by omega), mul_zero, if_neg (by omega)]
    exact ⟨isRegAt_zero, resAt_zero hε⟩

/-- Sums of top-order terms. -/
theorem sum_top (hε : Transcendental F ε) {ι : Type*} (s : Finset ι) (R : ℕ) (T : ι → K)
    (f : ι → F) (h : ∀ i ∈ s, IsRegAt (F := F) ε (ε ^ R * T i) ∧ resAt ε (ε ^ R * T i) = f i) :
    IsRegAt (F := F) ε (ε ^ R * ∑ i ∈ s, T i) ∧ resAt ε (ε ^ R * ∑ i ∈ s, T i) = ∑ i ∈ s, f i := by
  rw [Finset.mul_sum]
  refine ⟨isRegAt_sum _ fun i hi => (h i hi).1, ?_⟩
  rw [resAt_sum hε _ fun i hi => (h i hi).1]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

/-- The total pole order `w(s, t) = ∑_{s ≤ c ≤ t} d_c` of the bands from `s` to `t`. -/
def bandWt (d : ℕ → ℕ) (s t : ℕ) : ℕ := ∑ c ∈ Icc s t, d c

theorem bandWt_split (d : ℕ → ℕ) {s c t : ℕ} (h1 : s ≤ c) (h2 : c < t) :
    bandWt d s t = bandWt d s c + bandWt d (c + 1) t := by
  unfold bandWt
  rw [← Finset.sum_union]
  · congr 1; ext x; simp only [mem_union, mem_Icc]; omega
  · rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega

theorem bandWt_top (d : ℕ → ℕ) {s t : ℕ} (h : s ≤ t) : d t ≤ bandWt d s t :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨h, le_rfl⟩)

theorem bandWt_self (d : ℕ → ℕ) (a : ℕ) : bandWt d a a = d a := by simp [bandWt]

section Stair

variable {L : ℕ} (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) (d : ℕ → ℕ)

/-- **One pole of order `d_c` for each block on the path**: `ε^{w(b, a)} X_{a,b}` is regular. -/
theorem stairInvBlock_reg (hM : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (ε ^ d a * (M a)⁻¹ i j))
    (hC : ∀ a c i j, IsRegAt (F := F) ε (C a c i j)) :
    ∀ a ≤ L, ∀ b, b ≤ a → ∀ i j,
      IsRegAt (F := F) ε (ε ^ bandWt d b a * stairInvBlock M C a b i j) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro haL b hba i j
    rcases hba.lt_or_eq with hlt | heq
    · have hent : stairInvBlock M C a b i j = -∑ k, (M a)⁻¹ i k *
          ∑ c ∈ Ico b a, ∑ l, C a c k l * stairInvBlock M C c b l j := by
        rw [stairInvBlock_gt M C hlt, Matrix.neg_apply, Matrix.mul_apply]
        simp only [Matrix.sum_apply, Matrix.mul_apply]
      rw [hent, mul_neg, Finset.mul_sum]
      refine IsRegAt.neg (isRegAt_sum _ fun k _ => ?_)
      have e : ε ^ bandWt d b a * ((M a)⁻¹ i k *
          ∑ c ∈ Ico b a, ∑ l, C a c k l * stairInvBlock M C c b l j) =
          (ε ^ d a * (M a)⁻¹ i k) * ∑ c ∈ Ico b a, ∑ l, C a c k l *
            (ε ^ (bandWt d b a - d a - bandWt d b c) *
              (ε ^ bandWt d b c * stairInvBlock M C c b l j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc' := Finset.mem_Ico.mp hc
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 := bandWt_split d hc'.1 hc'.2
        have h2 := bandWt_top d (show c + 1 ≤ a by omega)
        have : bandWt d b a = d a + (bandWt d b a - d a - bandWt d b c) + bandWt d b c := by
          omega
        conv_lhs => rw [this, pow_add, pow_add]
        ring
      rw [e]
      refine (hM a haL i k).mul (isRegAt_sum _ fun c hc => isRegAt_sum _ fun l _ => ?_)
      have hc' := Finset.mem_Ico.mp hc
      exact (hC a c k l).mul ((ih c hc'.2 (by omega) b hc'.1 l j).pow_mul _)
    · subst heq
      rw [stairInvBlock_self, bandWt_self]
      exact hM b haL i j

/-- The end vector `r X_{L,a}` of band `a`. -/
noncomputable def endV (r : n → K) (a : ℕ) (i : n) : K :=
  ∑ p, r p * stairInvBlock M C L a p i

/-- The start vector `X_{b,0} c` of band `b`. -/
noncomputable def startV (c : n → K) (b : ℕ) (j : n) : K :=
  ∑ q, stairInvBlock M C b 0 j q * c q

variable {M C d}

theorem endV_reg (hM : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (ε ^ d a * (M a)⁻¹ i j))
    (hC : ∀ a c i j, IsRegAt (F := F) ε (C a c i j)) {r : n → K}
    (hr : ∀ p, IsRegAt (F := F) ε (r p)) {a : ℕ} (ha : a ≤ L) (i : n) :
    IsRegAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) := by
  unfold endV
  rw [Finset.mul_sum]
  exact isRegAt_sum _ fun p _ => by
    rw [mul_left_comm]
    exact (hr p).mul (stairInvBlock_reg M C d hM hC L le_rfl a ha p i)

theorem startV_reg (hM : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (ε ^ d a * (M a)⁻¹ i j))
    (hC : ∀ a c i j, IsRegAt (F := F) ε (C a c i j)) {c : n → K}
    (hc : ∀ q, IsRegAt (F := F) ε (c q)) {b : ℕ} (hb : b ≤ L) (j : n) :
    IsRegAt (F := F) ε (ε ^ bandWt d 0 b * startV M C c b j) := by
  unfold startV
  rw [Finset.mul_sum]
  exact isRegAt_sum _ fun q _ => by
    rw [← mul_assoc]
    exact (stairInvBlock_reg M C d hM hC b hb 0 (Nat.zero_le b) j q).mul (hc q)

end Stair

section Border

variable {L : ℕ} {M : ℕ → Matrix n n K} {C : ℕ → ℕ → Matrix n n K}

theorem endRow_inv_mul (hM : ∀ a ≤ L, IsUnit (M a).det) (r : n → K)
    (ec : Matrix (Fin (L + 1) × n) Unit K) :
    (stairEndRow L r * (stairMat L M C)⁻¹ * ec) () () =
      ∑ a : Fin (L + 1), ∑ i : n, endV (L := L) M C r a i * ec (a, i) () := by
  rw [stairMat_inv L M C hM]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stairEndRow, stairInv, Matrix.of_apply,
    endV]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single (Fin.last L)]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ L := fun h => hb (Fin.ext (by simpa using h))
    simp [this]
  · simp

theorem inv_endCol_mul (hM : ∀ a ≤ L, IsUnit (M a).det) (c : n → K)
    (er : Matrix Unit (Fin (L + 1) × n) K) :
    (er * (stairMat L M C)⁻¹ * stairEndCol L c) () () =
      ∑ b : Fin (L + 1), ∑ j : n, er () (b, j) * startV M C c b j := by
  rw [stairMat_inv L M C hM, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stairEndCol, stairInv, Matrix.of_apply,
    startV]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Finset.sum_eq_single (0 : Fin (L + 1))]
  · simp
  · intro b' _ hb
    have : (b' : ℕ) ≠ 0 := fun h => hb (Fin.ext (by simpa using h))
    simp [this]
  · simp

end Border

section Clock

variable {L : ℕ} (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n) (d : ℕ → ℕ)

/-- **The highest-pole identity of the clock trace.**  Let the blocks `M_a` have unit determinant
and pole order at most `d_a`, and the couplings `x` be regular.  If the clock trace of the
bordered band matrix vanishes, for a strictly band-lower shifted interior `E`, and every entry of
`E`, of the end row `e_r` and of the end column `e_c` has pole order at most `R` against the start
and end vectors, then the coefficient of `ε^{-R}` of the numerator `Σ - e_r A⁻¹ c - r A⁻¹ e_c +
e₀₀` of `bordered_trace` vanishes. -/
theorem stairBorder_clock_top (hε : Transcendental F ε) (hMu : ∀ a ≤ L, IsUnit (M a).det)
    (hM : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (ε ^ d a * (M a)⁻¹ i j))
    (hx : ∀ d, IsRegAt (F := F) ε (x d)) (R : ℕ)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) ≤ q.1 → E p q = 0)
    (hEo : ∀ p q, R < bandWt d p.1 L + bandWt d 0 q.1 → E p q = 0)
    (hEr : ∀ p q, IsRegAt (F := F) ε (E p q))
    {c r : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (hr : ∀ p, IsRegAt (F := F) ε (r p))
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hec : ∀ p, R < bandWt d p.1 L → ec p () = 0) (her : ∀ q, R < bandWt d 0 q.1 → er () q = 0)
    (hecr : ∀ p, IsRegAt (F := F) ε (ec p ())) (herr : ∀ q, IsRegAt (F := F) ε (er () q))
    (he00 : IsRegAt (F := F) ε e00)
    (hρ : (stairEndRow L r * (stairMat L M (fun a b => rankOne j0 k0 (x (a - b))))⁻¹ *
      stairEndCol L c) () () ≠ 0)
    (htr : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L M x j0 k0 c r)⁻¹ q p = 0) :
    (∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
      if bandWt d a L + bandWt d 0 b = R then
        resAt (F := F) ε (ε ^ bandWt d a L *
            endV (L := L) M (fun a b => rankOne j0 k0 (x (a - b))) r a i) *
          resAt ε (E (a, i) (b, j)) *
          resAt ε (ε ^ bandWt d 0 b * startV M (fun a b => rankOne j0 k0 (x (a - b))) c b j)
      else 0) -
    (∑ b : Fin (L + 1), ∑ j : n, if bandWt d 0 b = R then
        resAt (F := F) ε (er () (b, j)) *
          resAt ε (ε ^ bandWt d 0 b * startV M (fun a b => rankOne j0 k0 (x (a - b))) c b j)
      else 0) -
    (∑ a : Fin (L + 1), ∑ i : n, if bandWt d a L = R then
        resAt (F := F) ε (ε ^ bandWt d a L *
            endV (L := L) M (fun a b => rankOne j0 k0 (x (a - b))) r a i) *
          resAt ε (ec (a, i) ())
      else 0) +
    (if R = 0 then resAt (F := F) ε e00 else 0) = 0 := by
  have hC : ∀ a c i j, IsRegAt (F := F) ε
      ((fun a b => rankOne j0 k0 (x (a - b)) : ℕ → ℕ → Matrix n n K) a c i j) := fun a c i j => by
    simp only [rankOne, Matrix.of_apply]
    split_ifs
    · exact hx _
    · exact isRegAt_zero
  rw [stairBorder_clock_trace M x j0 k0 hMu E hE c r ec er e00 hρ, neg_div,
    neg_eq_zero, div_eq_zero_iff, or_iff_left hρ] at htr
  rw [inv_endCol_mul hMu c er, endRow_inv_mul hMu r ec] at htr
  set C : ℕ → ℕ → Matrix n n K := fun a b => rankOne j0 k0 (x (a - b)) with hCdef
  change (∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
      endV (L := L) M C r a i * E (a, i) (b, j) * startV M C c b j) -
      ∑ b : Fin (L + 1), ∑ j : n, er () (b, j) * startV M C c b j -
      ∑ a : Fin (L + 1), ∑ i : n, endV (L := L) M C r a i * ec (a, i) () + e00 = 0 at htr
  -- the four pieces, each in top-order form
  have hEnd : ∀ (a : Fin (L + 1)) i,
      IsRegAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) :=
    fun a i => endV_reg hM hC hr (Nat.lt_succ_iff.mp a.2) i
  have hSt : ∀ (b : Fin (L + 1)) j,
      IsRegAt (F := F) ε (ε ^ bandWt d 0 b * startV M C c b j) :=
    fun b j => startV_reg hM hC hc (Nat.lt_succ_iff.mp b.2) j
  -- the path sum
  have P1 : IsRegAt (F := F) ε (ε ^ R * ∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
        endV (L := L) M C r a i * E (a, i) (b, j) * startV M C c b j) ∧
      resAt (F := F) ε (ε ^ R * ∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
        endV (L := L) M C r a i * E (a, i) (b, j) * startV M C c b j) =
      ∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
        if bandWt d a L + bandWt d 0 b = R then
          resAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) *
            resAt ε (E (a, i) (b, j)) * resAt ε (ε ^ bandWt d 0 b * startV M C c b j)
        else 0 :=
    sum_top hε _ R _ _ fun b _ => sum_top hε _ R _ _ fun j _ => sum_top hε _ R _ _ fun a _ =>
      sum_top hε _ R _ _ fun i _ => by
        have e : ε ^ (bandWt d a L + bandWt d 0 b) *
            (endV (L := L) M C r a i * E (a, i) (b, j) * startV M C c b j) =
            (ε ^ bandWt d a L * endV (L := L) M C r a i) * E (a, i) (b, j) *
              (ε ^ bandWt d 0 b * startV M C c b j) := by rw [pow_add]; ring
        have hY := ((hEnd a i).mul (hEr (a, i) (b, j))).mul (hSt b j)
        rw [← e] at hY
        obtain ⟨h1, h2⟩ := term_top hε hY fun hlt => by rw [hEo (a, i) (b, j) hlt]; ring
        refine ⟨h1, ?_⟩
        rw [h2, e]
        split_ifs
        · rw [resAt_mul hε ((hEnd _ _).mul (hEr _ _)) (hSt _ _),
            resAt_mul hε (hEnd _ _) (hEr _ _)]
        · rfl
  -- the end-row term
  have P2 : IsRegAt (F := F) ε (ε ^ R * ∑ b : Fin (L + 1), ∑ j : n,
        er () (b, j) * startV M C c b j) ∧
      resAt (F := F) ε (ε ^ R * ∑ b : Fin (L + 1), ∑ j : n, er () (b, j) * startV M C c b j) =
      ∑ b : Fin (L + 1), ∑ j : n, if bandWt d 0 b = R then
        resAt (F := F) ε (er () (b, j)) * resAt ε (ε ^ bandWt d 0 b * startV M C c b j)
      else 0 :=
    sum_top hε _ R _ _ fun b _ => sum_top hε _ R _ _ fun j _ => by
      have e : ε ^ bandWt d 0 b * (er () (b, j) * startV M C c b j) =
          er () (b, j) * (ε ^ bandWt d 0 b * startV M C c b j) := by ring
      have hY := (herr (b, j)).mul (hSt b j)
      rw [← e] at hY
      obtain ⟨h1, h2⟩ := term_top hε hY fun hlt => by rw [her (b, j) hlt]; ring
      refine ⟨h1, ?_⟩
      rw [h2, e]
      split_ifs
      · rw [resAt_mul hε (herr _) (hSt _ _)]
      · rfl
  -- the end-column term
  have P3 : IsRegAt (F := F) ε (ε ^ R * ∑ a : Fin (L + 1), ∑ i : n,
        endV (L := L) M C r a i * ec (a, i) ()) ∧
      resAt (F := F) ε (ε ^ R * ∑ a : Fin (L + 1), ∑ i : n,
        endV (L := L) M C r a i * ec (a, i) ()) =
      ∑ a : Fin (L + 1), ∑ i : n, if bandWt d a L = R then
        resAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) * resAt ε (ec (a, i) ())
      else 0 :=
    sum_top hε _ R _ _ fun a _ => sum_top hε _ R _ _ fun i _ => by
      have e : ε ^ bandWt d a L * (endV (L := L) M C r a i * ec (a, i) ()) =
          (ε ^ bandWt d a L * endV (L := L) M C r a i) * ec (a, i) () := by ring
      have hY := (hEnd a i).mul (hecr (a, i))
      rw [← e] at hY
      obtain ⟨h1, h2⟩ := term_top hε hY fun hlt => by rw [hec (a, i) hlt]; ring
      refine ⟨h1, ?_⟩
      rw [h2, e]
      split_ifs
      · rw [resAt_mul hε (hEnd _ _) (hecr _)]
      · rfl
  have P4 : resAt (F := F) ε (ε ^ R * e00) = if R = 0 then resAt ε e00 else 0 :=
    resAt_pow_mul hε he00 R
  have hsum := congrArg (fun z => resAt (F := F) ε (ε ^ R * z)) htr
  simp only [mul_zero, resAt_zero hε] at hsum
  rw [mul_add, mul_sub, mul_sub] at hsum
  have r1 := P1.1.sub P2.1
  rw [resAt_add hε (r1.sub P3.1) (he00.pow_mul _), resAt_sub hε r1 P3.1,
    resAt_sub hε P1.1 P2.1, P1.2, P2.2, P3.2, P4] at hsum
  exact hsum

end Clock

/-! ### Interior simple poles and unit caps -/

/-- The pole orders of interior bands of simple pole between two unit caps. -/
def interiorWt (L : ℕ) (a : ℕ) : ℕ := if 0 < a ∧ a < L then 1 else 0

theorem bandWt_interior_end {L a : ℕ} (ha0 : 0 < a) :
    bandWt (interiorWt L) a L = L - a := by
  unfold bandWt interiorWt
  rw [Finset.sum_boole, Nat.cast_id]
  rw [show (Icc a L).filter (fun c => 0 < c ∧ c < L) = Ico a L by
    ext c; simp only [mem_filter, mem_Icc, mem_Ico]; omega]
  exact Nat.card_Ico a L

theorem bandWt_interior_start {L b : ℕ} (hb : b < L) : bandWt (interiorWt L) 0 b = b := by
  unfold bandWt interiorWt
  rw [Finset.sum_boole, Nat.cast_id]
  rw [show (Icc 0 b).filter (fun c => 0 < c ∧ c < L) = Icc 1 b by
    ext c; simp only [mem_filter, mem_Icc]; omega]
  simp

/-- **The pole order of a path through the pair `(a, b)`** with interior simple poles and unit
caps is `L - (a - b)`: a pair `a ≥ b + B` reaches `L - B` exactly when `a = b + B`. -/
theorem interiorWt_pair {L a b : ℕ} (hba : b < a) (ha : a ≤ L) :
    bandWt (interiorWt L) a L + bandWt (interiorWt L) 0 b = L - (a - b) := by
  rw [bandWt_interior_end (by omega), bandWt_interior_start (by omega)]
  omega

end SkewRibbonPeriod.PoleOrder
