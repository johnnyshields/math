/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.PolyaFrequency

/-!
# `thm:Hausdorff-Toeplitz`, `(1) ⟹ (2)` for infinitely many parameters

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.2 (`thm:Hausdorff-Toeplitz`)
on the full Schoenberg--Edrei class of `eq:SE-symbol`:

  `D(z) = e^{γ z} ∏_{i}(1 + α_i z) / ∏_{j}(1 - β_j z)`,   `γ ≥ 0`, `α, β ≥ 0` summable.

`PolyaFrequency` proves the Aissen--Schoenberg--Whitney half for **finitely** many
parameters.  The obstruction to the general case is not total nonnegativity but the symbol
itself: with infinitely many factors the coefficient `d_k` is an infinite sum, and it has
to be shown to converge before its Toeplitz matrix is an object at all.  That is what this
file supplies, and total nonnegativity then costs nothing -- `MinorsNonneg` is closed under
entrywise limits (`minorsNonneg_of_tendsto`), which is the same argument `PolyaFrequency`
already runs for `e^{γz}`.

Convergence is monotone-and-bounded, and both halves are elementary.

* **Monotone.**  Adding one factor convolves by a nonnegative sequence whose constant term
  is `1`, and the `m = k` term of that convolution is the old coefficient
  (`le_convCoeff_of_zero_eq_one`).  So `d_k` increases with each parameter admitted.
* **Bounded.**  `seSeq_le_pow`: `d_k ≤ B^k` with `B = 1 + γ + Σα + Σβ`, by induction on the
  parameters admitted.  The step is one binomial inequality: convolving by the geometric
  sequence of `y` takes the bound `B^k` to `(B + y)^k`, because
  `Σ_m y^{k-m}B^m ≤ Σ_m \binom{k}{m} B^m y^{k-m}`.  A root factor is dominated termwise by
  the geometric sequence of the same parameter (`rootSeq_le_geomSeq`), so one inequality
  covers numerator and denominator alike.  The bound does not depend on how many
  parameters have been admitted, only on the two sums, which is exactly what summability
  buys.

`seSeqInf` is the limit symbol, defined as the supremum of the truncations, and
`isTN_toeplitzMat_seSeqInf` is the theorem.  It specializes to a pure infinite product
(`isTN_toeplitzMat_numInf`) and to the two-sided case.

What is still absent is the converse.  The Edrei direction `(2) ⟹ (1)` -- that total
nonnegativity forces a Schoenberg--Edrei factorization -- is not proved anywhere in this
development, for finitely or for infinitely many parameters.

Sorry-free.
-/

open Filter Topology

namespace EdreiRecon

/-! ## Convolution is commutative

`convSeqList` folds the factors in list order; the symbol does not care about the order, and
`PowerSeries.mk` is the certificate.  This is what lets a new parameter be moved to the head
of the list, where the two bounds below read it off directly. -/

section Perm

variable {R : Type*} [CommRing R]

/-- Reordering the factors does not change the convolution. -/
theorem convSeqList_perm {l l' : List (ℕ → R)} (h : l.Perm l') :
    convSeqList l = convSeqList l' := by
  have hm : PowerSeries.mk (convSeqList l) = PowerSeries.mk (convSeqList l') := by
    rw [mk_convSeqList, mk_convSeqList]
    exact (h.map PowerSeries.mk).prod_eq
  funext n
  simpa using congrArg (PowerSeries.coeff n) hm

/-- The Cauchy convolution is commutative. -/
theorem convCoeff_comm (a b : ℕ → R) : convCoeff a b = convCoeff b a := by
  have hm : PowerSeries.mk (convCoeff a b) = PowerSeries.mk (convCoeff b a) := by
    rw [mk_convCoeff, mk_convCoeff, mul_comm]
  funext n
  simpa using congrArg (PowerSeries.coeff n) hm

/-- The symbol with no numerator and no denominator parameters is the exponential factor. -/
theorem seSeq_nil_nil (gam : ℝ) : seSeq gam [] [] = expSeq gam := by
  have hlist : seSeq gam [] [] = convCoeff (expSeq gam) (rootSeq (0 : ℝ)) := by
    simp only [seSeq, List.map_nil, List.append_nil, convSeqList_cons, convSeqList_nil]
  rw [hlist, convCoeff_comm, convCoeff_rootSeq_zero_left]

/-- Convolving by `δ₀` changes nothing. -/
theorem convCoeff_delta_left {a g : ℕ → R} (ha0 : a 0 = 1) (ha : ∀ m, m ≠ 0 → a m = 0) :
    convCoeff a g = g := by
  funext n
  rw [convCoeff, Finset.sum_eq_single n]
  · rw [Nat.sub_self, ha0, one_mul]
  · intro b hb hbn
    rw [Finset.mem_range] at hb
    rw [ha (n - b) (by omega), zero_mul]
  · intro h
    exact absurd (Finset.self_mem_range_succ n) h

/-- Admitting one numerator parameter convolves by its root factor. -/
theorem seSeq_cons_num (gam x : ℝ) (num den : List ℝ) :
    seSeq gam (x :: num) den = convCoeff (rootSeq x) (seSeq gam num den) := by
  rw [seSeq, seSeq, ← convSeqList_cons]
  exact convSeqList_perm (by
    simpa only [List.map_cons, List.cons_append] using
      List.Perm.swap (rootSeq x) (expSeq gam) (num.map rootSeq ++ den.map geomSeq))

/-- Admitting one denominator parameter convolves by its geometric factor. -/
theorem seSeq_cons_den (gam y : ℝ) (num den : List ℝ) :
    seSeq gam num (y :: den) = convCoeff (geomSeq y) (seSeq gam num den) := by
  rw [seSeq, seSeq, ← convSeqList_cons]
  refine convSeqList_perm ?_
  simp only [List.map_cons]
  exact ((List.perm_middle (a := geomSeq y) (l₁ := num.map rootSeq)
    (l₂ := den.map geomSeq)).cons (expSeq gam)).trans
      (List.Perm.swap (geomSeq y) (expSeq gam) (num.map rootSeq ++ den.map geomSeq))

end Perm

/-! ## Nonnegativity, monotonicity, and the uniform bound -/

section Bounds

/-- The convolution of nonnegative sequences is nonnegative. -/
theorem convCoeff_nonneg {a b : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m) (n : ℕ) :
    0 ≤ convCoeff a b n :=
  Finset.sum_nonneg fun m _ => mul_nonneg (ha _) (hb m)

theorem rootSeq_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 0 ≤ rootSeq x m := by
  rw [rootSeq]
  split_ifs <;> [exact zero_le_one; exact hx; exact le_rfl]

theorem geomSeq_nonneg {y : ℝ} (hy : 0 ≤ y) (m : ℕ) : 0 ≤ geomSeq y m := pow_nonneg hy m

theorem expSeq_nonneg {gam : ℝ} (hgam : 0 ≤ gam) (m : ℕ) : 0 ≤ expSeq gam m := by
  rw [expSeq]
  positivity

/-- Every coefficient of a finite Schoenberg--Edrei symbol is nonnegative. -/
theorem seSeq_nonneg {gam : ℝ} {num den : List ℝ} (hgam : 0 ≤ gam)
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) (k : ℕ) :
    0 ≤ seSeq gam num den k := by
  induction num generalizing k with
  | nil =>
      induction den generalizing k with
      | nil =>
          rw [seSeq_nil_nil]
          exact expSeq_nonneg hgam k
      | cons y ys ih =>
          rw [seSeq_cons_den]
          exact convCoeff_nonneg (geomSeq_nonneg (hden y (by simp)))
            (fun m => ih (fun z hz => hden z (by simp [hz])) m) k
  | cons x xs ih =>
      rw [seSeq_cons_num]
      exact convCoeff_nonneg (rootSeq_nonneg (hnum x (by simp)))
        (fun m => ih (fun z hz => hnum z (by simp [hz])) m) k

/-- Convolving by a nonnegative sequence with constant term `1` can only increase a
nonnegative sequence: the `m = k` term of the convolution is the old coefficient. -/
theorem le_convCoeff_of_zero_eq_one {a g : ℕ → ℝ} (ha0 : a 0 = 1) (ha : ∀ m, 0 ≤ a m)
    (hg : ∀ m, 0 ≤ g m) (k : ℕ) : g k ≤ convCoeff a g k := by
  rw [convCoeff]
  have hmem : k ∈ Finset.range (k + 1) := Finset.self_mem_range_succ k
  have hterm : a (k - k) * g k = g k := by rw [Nat.sub_self, ha0, one_mul]
  calc g k = a (k - k) * g k := hterm.symm
    _ ≤ ∑ m ∈ Finset.range (k + 1), a (k - m) * g m :=
        Finset.single_le_sum (f := fun m => a (k - m) * g m)
          (fun m _ => mul_nonneg (ha _) (hg m)) hmem

/-- A root factor is dominated termwise by the geometric factor of the same parameter, so
one bound covers the numerator and the denominator alike. -/
theorem rootSeq_le_geomSeq {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : rootSeq x m ≤ geomSeq x m := by
  match m with
  | 0 => simp [rootSeq, geomSeq]
  | 1 => simp [rootSeq, geomSeq]
  | (n + 2) =>
      rw [rootSeq_of_two_le (by omega), geomSeq_apply]
      positivity

theorem convCoeff_mono_left {a a' g : ℕ → ℝ} (h : ∀ m, a m ≤ a' m) (hg : ∀ m, 0 ≤ g m)
    (k : ℕ) : convCoeff a g k ≤ convCoeff a' g k :=
  Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (h _) (hg m)

/-- **The binomial step.**  If `g` is bounded by `B^·` then convolving by the geometric
sequence of `y` is bounded by `(B + y)^·`.  The convolution is `Σ_m y^{k-m}B^m` and the
binomial expansion of `(B + y)^k` is the same sum weighted by `\binom{k}{m} ≥ 1`. -/
theorem convCoeff_geomSeq_le_pow {g : ℕ → ℝ} {B y : ℝ} (hB : 0 ≤ B) (hy : 0 ≤ y)
    (_hg : ∀ m, 0 ≤ g m) (hbd : ∀ m, g m ≤ B ^ m) (k : ℕ) :
    convCoeff (geomSeq y) g k ≤ (B + y) ^ k := by
  have hstep : convCoeff (geomSeq y) g k
      ≤ ∑ m ∈ Finset.range (k + 1), y ^ (k - m) * B ^ m := by
    rw [convCoeff]
    exact Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (hbd m) (pow_nonneg hy _)
  refine hstep.trans ?_
  rw [add_pow]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hchoose : (1 : ℝ) ≤ (k.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ k)
  calc y ^ (k - m) * B ^ m = B ^ m * y ^ (k - m) * 1 := by ring
    _ ≤ B ^ m * y ^ (k - m) * (k.choose m : ℝ) :=
        mul_le_mul_of_nonneg_left hchoose
          (mul_nonneg (pow_nonneg hB m) (pow_nonneg hy _))

theorem convCoeff_rootSeq_le_pow {g : ℕ → ℝ} {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hg : ∀ m, 0 ≤ g m) (hbd : ∀ m, g m ≤ B ^ m) (k : ℕ) :
    convCoeff (rootSeq x) g k ≤ (B + x) ^ k :=
  (convCoeff_mono_left (rootSeq_le_geomSeq hx) hg k).trans
    (convCoeff_geomSeq_le_pow hB hx hg hbd k)

/-- `e^{γz}` has coefficients `γ^k/k! ≤ (1 + γ)^k`. -/
theorem expSeq_le_pow {gam : ℝ} (hgam : 0 ≤ gam) (k : ℕ) : expSeq gam k ≤ (1 + gam) ^ k := by
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  have h1 : expSeq gam k ≤ gam ^ k := by
    rw [expSeq, div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hgam k]
  exact h1.trans (pow_le_pow_left₀ hgam (by linarith) k)

/-- **The uniform bound.**  Every coefficient of a finite Schoenberg--Edrei symbol satisfies
`d_k ≤ B^k` with `B = 1 + γ + Σ num + Σ den`.  The bound reads only the two sums, not the
number of parameters, which is what makes it survive the passage to the limit. -/
theorem seSeq_le_pow {gam : ℝ} {num den : List ℝ} (hgam : 0 ≤ gam)
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) (k : ℕ) :
    seSeq gam num den k ≤ (1 + gam + num.sum + den.sum) ^ k := by
  induction num generalizing k with
  | nil =>
      induction den generalizing k with
      | nil => simpa [seSeq_nil_nil] using expSeq_le_pow hgam k
      | cons y ys ih =>
          have hys : ∀ z ∈ ys, 0 ≤ z := fun z hz => hden z (by simp [hz])
          have hy : 0 ≤ y := hden y (by simp)
          have hB : (0 : ℝ) ≤ 1 + gam + ([] : List ℝ).sum + ys.sum := by
            have : (0 : ℝ) ≤ ys.sum := List.sum_nonneg hys
            simp only [List.sum_nil, add_zero] at *
            linarith
          rw [seSeq_cons_den]
          have := convCoeff_geomSeq_le_pow (g := seSeq gam [] ys) hB hy
            (seSeq_nonneg hgam (by simp) hys) (fun m => ih hys m) k
          calc convCoeff (geomSeq y) (seSeq gam [] ys) k
              ≤ (1 + gam + ([] : List ℝ).sum + ys.sum + y) ^ k := this
            _ = (1 + gam + ([] : List ℝ).sum + (y :: ys).sum) ^ k := by
                rw [List.sum_cons]; ring_nf
  | cons x xs ih =>
      have hxs : ∀ z ∈ xs, 0 ≤ z := fun z hz => hnum z (by simp [hz])
      have hx : 0 ≤ x := hnum x (by simp)
      have hB : (0 : ℝ) ≤ 1 + gam + xs.sum + den.sum := by
        have h1 : (0 : ℝ) ≤ xs.sum := List.sum_nonneg hxs
        have h2 : (0 : ℝ) ≤ den.sum := List.sum_nonneg hden
        linarith
      rw [seSeq_cons_num]
      have := convCoeff_rootSeq_le_pow (g := seSeq gam xs den) hB hx
        (seSeq_nonneg hgam hxs hden) (fun m => ih hxs m) k
      calc convCoeff (rootSeq x) (seSeq gam xs den) k
          ≤ (1 + gam + xs.sum + den.sum + x) ^ k := this
        _ = (1 + gam + (x :: xs).sum + den.sum) ^ k := by rw [List.sum_cons]; ring_nf

end Bounds

/-! ## The truncations of an infinite parameter family -/

section Truncation

/-- The first `N` members of a parameter family, most recently admitted first.  The
reversal is what makes `paramList_succ` a `cons`, so that a new parameter is read off at the
head of the list where the convolution bounds apply. -/
def paramList (α : ℕ → ℝ) (N : ℕ) : List ℝ := ((List.range N).map α).reverse

@[simp] theorem paramList_zero (α : ℕ → ℝ) : paramList α 0 = [] := rfl

theorem paramList_succ (α : ℕ → ℝ) (N : ℕ) :
    paramList α (N + 1) = α N :: paramList α N := by
  rw [paramList, paramList, List.range_succ, List.map_append, List.reverse_append]
  rfl

theorem mem_paramList {α : ℕ → ℝ} {N : ℕ} {x : ℝ} (hx : x ∈ paramList α N) :
    ∃ i, i < N ∧ α i = x := by
  rw [paramList, List.mem_reverse, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem paramList_nonneg {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) (N : ℕ) :
    ∀ x ∈ paramList α N, 0 ≤ x := fun x hx => by
  obtain ⟨i, -, rfl⟩ := mem_paramList hx
  exact hα i

theorem sum_paramList (α : ℕ → ℝ) (N : ℕ) :
    (paramList α N).sum = ∑ i ∈ Finset.range N, α i := by
  rw [paramList, List.sum_reverse]
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
                 simp

/-- The truncated symbol: the first `N` parameters of each family. -/
noncomputable def seSeqTrunc (gam : ℝ) (α β : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  seSeq gam (paramList α N) (paramList β N)

theorem seSeqTrunc_nonneg {gam : ℝ} {α β : ℕ → ℝ} (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (N k : ℕ) : 0 ≤ seSeqTrunc gam α β N k :=
  seSeq_nonneg hgam (paramList_nonneg hα N) (paramList_nonneg hβ N) k

@[simp] theorem seSeqTrunc_zero_coeff (gam : ℝ) (α β : ℕ → ℝ) (N : ℕ) :
    seSeqTrunc gam α β N 0 = 1 := seSeq_zero _ _ _

/-- Admitting one more parameter of each family only increases the coefficients. -/
theorem seSeqTrunc_mono_succ {gam : ℝ} {α β : ℕ → ℝ} (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (N k : ℕ) :
    seSeqTrunc gam α β N k ≤ seSeqTrunc gam α β (N + 1) k := by
  have hmid : ∀ m, 0 ≤ seSeq gam (paramList α N) (paramList β (N + 1)) m := fun m =>
    seSeq_nonneg hgam (paramList_nonneg hα N) (paramList_nonneg hβ (N + 1)) m
  have hstep1 : seSeqTrunc gam α β N k
      ≤ seSeq gam (paramList α N) (paramList β (N + 1)) k := by
    rw [paramList_succ, seSeq_cons_den]
    exact le_convCoeff_of_zero_eq_one (by simp [geomSeq]) (geomSeq_nonneg (hβ N))
      (fun m => seSeqTrunc_nonneg hgam hα hβ N m) k
  refine hstep1.trans ?_
  rw [seSeqTrunc, paramList_succ (α := α), seSeq_cons_num]
  exact le_convCoeff_of_zero_eq_one (by simp [rootSeq]) (rootSeq_nonneg (hα N)) hmid k

theorem seSeqTrunc_mono {gam : ℝ} {α β : ℕ → ℝ} (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (k : ℕ) : Monotone fun N => seSeqTrunc gam α β N k := by
  refine monotone_nat_of_le_succ fun N => ?_
  exact seSeqTrunc_mono_succ hgam hα hβ N k

/-- The bound the truncations share.  It reads the two total masses, so it does not move
with `N`. -/
noncomputable def seBound (gam : ℝ) (α β : ℕ → ℝ) : ℝ := 1 + gam + ∑' i, α i + ∑' j, β j

theorem seSeqTrunc_le_pow {gam : ℝ} {α β : ℕ → ℝ} (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β) (N k : ℕ) :
    seSeqTrunc gam α β N k ≤ seBound gam α β ^ k := by
  refine (seSeq_le_pow hgam (paramList_nonneg hα N) (paramList_nonneg hβ N) k).trans ?_
  have hpα : ∑ i ∈ Finset.range N, α i ≤ ∑' i, α i := hsα.sum_le_tsum _ (fun i _ => hα i)
  have hpβ : ∑ j ∈ Finset.range N, β j ≤ ∑' j, β j := hsβ.sum_le_tsum _ (fun j _ => hβ j)
  have hnn : (0 : ℝ) ≤ 1 + gam + (paramList α N).sum + (paramList β N).sum := by
    have h1 : (0 : ℝ) ≤ (paramList α N).sum := List.sum_nonneg (paramList_nonneg hα N)
    have h2 : (0 : ℝ) ≤ (paramList β N).sum := List.sum_nonneg (paramList_nonneg hβ N)
    linarith
  refine pow_le_pow_left₀ hnn ?_ k
  rw [seBound, sum_paramList, sum_paramList]
  linarith

end Truncation

/-! ## The limit symbol -/

section Limit

variable {gam : ℝ} {α β : ℕ → ℝ}

/-- **The Schoenberg--Edrei symbol of `eq:SE-symbol` with infinitely many parameters.**  The
coefficient `d_k` is the limit of the truncated coefficients, which is their supremum
because the truncations increase. -/
noncomputable def seSeqInf (gam : ℝ) (α β : ℕ → ℝ) : ℕ → ℝ :=
  fun k => ⨆ N, seSeqTrunc gam α β N k

theorem bddAbove_seSeqTrunc (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) (k : ℕ) :
    BddAbove (Set.range fun N => seSeqTrunc gam α β N k) :=
  ⟨seBound gam α β ^ k, by
    rintro _ ⟨N, rfl⟩
    exact seSeqTrunc_le_pow hgam hα hβ hsα hsβ N k⟩

/-- **The truncated coefficients converge.**  Monotone and bounded above, so each `d_k` is a
genuine real number and the symbol exists. -/
theorem tendsto_seSeqTrunc (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) (k : ℕ) :
    Tendsto (fun N => seSeqTrunc gam α β N k) atTop (𝓝 (seSeqInf gam α β k)) :=
  tendsto_atTop_ciSup (seSeqTrunc_mono hgam hα hβ k)
    (bddAbove_seSeqTrunc hgam hα hβ hsα hsβ k)

@[simp] theorem seSeqInf_zero (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) : seSeqInf gam α β 0 = 1 :=
  tendsto_nhds_unique (tendsto_seSeqTrunc hgam hα hβ hsα hsβ 0)
    (by simp)

/-- Every minor of every truncation of the limit symbol's Toeplitz matrix is nonnegative:
each is the entrywise limit of the finite-parameter ones, and `MinorsNonneg` is closed. -/
theorem minorsNonneg_toeplitzLower_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β) (n r : ℕ) :
    Shields.MinorsNonneg r (toeplitzLower (seSeqInf gam α β) n) := by
  refine minorsNonneg_of_tendsto
    (A := fun N => toeplitzLower (seSeqTrunc gam α β N) n)
    (fun N => minorsNonneg_toeplitzLower_seSeq hgam (paramList_nonneg hα N)
      (paramList_nonneg hβ N) n r) ?_
  intro i j
  rw [toeplitzLower_apply]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · simp only [toeplitzLower_apply, ite_eq_left hji]
    exact tendsto_seSeqTrunc hgam hα hβ hsα hsβ _
  · simp only [toeplitzLower_apply, ite_eq_right hji]
    exact tendsto_const_nhds

/-- **`thm:Hausdorff-Toeplitz`, `(1) ⟹ (2)`, with no finiteness restriction.**  For
`D(z) = e^{γz}∏(1 + α_i z)/∏(1 - β_j z)` with `γ ≥ 0` and `α, β` nonnegative and summable,
the Toeplitz matrix of the coefficient sequence is totally nonnegative.

This is the Aissen--Schoenberg--Whitney half of the classification on the whole
Schoenberg--Edrei class.  Summability is what the paper's `eq:SE-symbol` asks of the
parameters and is exactly what the proof consumes: it bounds every coefficient of every
truncation by `B^k` with `B` independent of the truncation, and total nonnegativity then
passes to the limit for free.

The Edrei direction `(2) ⟹ (1)` is untouched; that is the classification the paper cites
to [Aissen1952]. -/
theorem isTN_toeplitzMat_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) :
    IsTN (toeplitzMat (extendZ (seSeqInf gam α β))) :=
  isTN_of_forall_minorsNonneg_toeplitzLower fun n r =>
    minorsNonneg_toeplitzLower_seSeqInf hgam hα hβ hsα hsβ n r

theorem isCoeffSeq_extendZ_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) :
    IsCoeffSeq (extendZ (seSeqInf gam α β)) :=
  isCoeffSeq_extendZ (seSeqInf_zero hgam hα hβ hsα hsβ)

/-- **Littlewood--Richardson positivity on the whole Schoenberg--Edrei class.**  Total
nonnegativity gives the skew tests directly, so `SkewNonnegOfStraight` -- the input the leg
`(3) ⟹ (2)` is conditional on -- is a theorem for infinitely many parameters too, and
`(2) ⟺ (3)` is unconditional there.  As on the finite class this reaches the conclusion
without the expansion `s_{λ/ν} = Σ_κ c^λ_{νκ} s_κ` rather than proving it. -/
theorem skewNonnegOfStraight_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β) :
    SkewNonnegOfStraight (extendZ (seSeqInf gam α β)) :=
  fun _ _ lam nu hlam hnu hle =>
    skewJacobiTrudi_nonneg_of_isTN (isTN_toeplitzMat_seSeqInf hgam hα hβ hsα hsβ)
      lam nu hlam hnu hle

/-- `(2) ⟺ (3)` unconditionally on the whole Schoenberg--Edrei class. -/
theorem isTN_iff_forall_jacobiTrudi_nonneg_seSeqInf (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β) :
    IsTN (toeplitzMat (extendZ (seSeqInf gam α β))) ↔
      ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam →
        0 ≤ jacobiTrudi (extendZ (seSeqInf gam α β)) fun i => (lam i : ℤ) :=
  isTN_iff_forall_jacobiTrudi_nonneg (isCoeffSeq_extendZ_seSeqInf hgam hα hβ hsα hsβ)
    (skewNonnegOfStraight_seSeqInf hgam hα hβ hsα hsβ)

/-! ### The limit symbol extends the finite one

A parameter equal to `0` contributes the unit factor, so a family with finitely many
nonzero members has eventually constant truncations and `seSeqInf` is the finite symbol
`seSeq` at those parameters.  This is the non-vacuity check on the definition: `seSeqInf`
is the same object the finite theory already names, not an unrelated supremum. -/

theorem seSeq_cons_num_zero (gam : ℝ) (num den : List ℝ) :
    seSeq gam (0 :: num) den = seSeq gam num den := by
  rw [seSeq_cons_num, convCoeff_delta_left rfl fun m hm => by
    rw [rootSeq, ite_eq_right hm]; split_ifs <;> rfl]

theorem seSeq_cons_den_zero (gam : ℝ) (num den : List ℝ) :
    seSeq gam num (0 :: den) = seSeq gam num den := by
  rw [seSeq_cons_den, convCoeff_delta_left (by simp [geomSeq]) fun m hm => by
    simp [geomSeq, zero_pow hm]]

theorem seSeqTrunc_of_eventually_zero {N₀ : ℕ} (hα0 : ∀ i, N₀ ≤ i → α i = 0)
    (hβ0 : ∀ j, N₀ ≤ j → β j = 0) {N : ℕ} (hN : N₀ ≤ N) :
    seSeqTrunc gam α β N = seSeqTrunc gam α β N₀ := by
  induction N with
  | zero => rw [Nat.le_zero.mp hN]
  | succ N ih =>
      rcases Nat.lt_or_ge N₀ (N + 1) with h | h
      · have hN₀N : N₀ ≤ N := by omega
        rw [seSeqTrunc, paramList_succ, paramList_succ, hα0 N hN₀N, hβ0 N hN₀N,
          seSeq_cons_num_zero, seSeq_cons_den_zero, ← seSeqTrunc, ih hN₀N]
      · rw [show N₀ = N + 1 by omega]

/-- **`seSeqInf` at a family with finitely many nonzero parameters is `seSeq`.** -/
theorem seSeqInf_of_eventually_zero (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsα : Summable α) (hsβ : Summable β) {N₀ : ℕ} (hα0 : ∀ i, N₀ ≤ i → α i = 0)
    (hβ0 : ∀ j, N₀ ≤ j → β j = 0) :
    seSeqInf gam α β = seSeq gam (paramList α N₀) (paramList β N₀) := by
  funext k
  refine tendsto_nhds_unique (tendsto_seSeqTrunc hgam hα hβ hsα hsβ k) ?_
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop N₀] with N hN
  exact congrFun (seSeqTrunc_of_eventually_zero hα0 hβ0 hN).symm k

/-- **A pure infinite product `∏(1 + α_i z)`** is a Pólya frequency sequence: the case
`γ = 0`, `β = 0`.  This is the classical Aissen--Schoenberg--Whitney statement for an entire
function of genus zero with negative real zeros. -/
theorem isTN_toeplitzMat_numInf (hα : ∀ i, 0 ≤ α i) (hsα : Summable α) :
    IsTN (toeplitzMat (extendZ (seSeqInf 0 α (fun _ => 0)))) :=
  isTN_toeplitzMat_seSeqInf le_rfl hα (fun _ => le_rfl) hsα summable_zero

end Limit

end EdreiRecon
