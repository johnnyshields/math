/-
# The reciprocal pencil and its coefficient recurrence

Formalizes the generating-function algebra behind the scalar level of
`../shields-2026-exterior-sinc-hierarchies.tex`:

* §1 `eq:GF-intro` and §3 `sec:toeplitz`: for a symbol `f` with `f(0)=1`, write
  `f(-t) = ∑_n d_n t^n` and `h = 1 - f`, so that `[t^0]h = 0` and
  `[t^j]h = (-1)^{j+1} d_j` for `j ≥ 1`.  The reciprocal pencil is
  `F_p(t) = 1/(1-p+pf(t)) = 1/(1-p h(t)) = ∑_n B_n(p) t^n`, and the denominator
  has coefficients `(-1)^n c_n(p)` with `c_0 = 1`, `c_n = p d_n`.
* §10 `sec:scalar`: comparing coefficients in `(1-p+pf)F_p = 1` gives
  `B_0(p) = 1` and `B_n(p) = p ∑_{j=1}^n (-1)^{j+1} d_j B_{n-j}(p)`.
* §10, proof of `lem:reversed-inverse`: the second, independent description
  `B_n(p) = ∑_{ℓ=1}^n p^ℓ [t^n]h(t)^ℓ` for `n ≥ 1`.  Both are proved for the same
  series, so `pencil_recurrence_eq_geometric` reconciles them.
* §10 `sec:scalar`: `B_n` has degree `n` in the spectral parameter with leading
  coefficient `d_1^n`.

Everything is formal algebra over a commutative ring, so the spectral parameter
may be a ring element or the indeterminate of `S[X]`; the degree statement uses
the latter.  Sorry-free and axiom-clean.
-/
import Mathlib

open scoped BigOperators
open PowerSeries

namespace EdreiClass


variable {R : Type*} [CommRing R]

/-
[COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/PencilRecurrence.lean, verbatim apart from
the namespace and import renaming.  Building block reused here; not new mathematics
of this paper.
-/

/-! ### The series `h = 1 - f` and the pencil denominator (§3 `sec:toeplitz`) -/

/-- Paper §3 `sec:toeplitz` — the series `h = 1 - f`, read off the coefficients
`d_n = [t^n]f(-t)` of the reflected symbol: `[t^0]h = 0` and
`[t^j]h = (-1)^{j+1} d_j` for `j ≥ 1`. -/
noncomputable def hSeries (d : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun j => if j = 0 then 0 else (-1) ^ (j + 1) * d j

@[simp]
theorem coeff_hSeries (d : ℕ → R) (j : ℕ) :
    coeff j (hSeries d) = if j = 0 then 0 else (-1) ^ (j + 1) * d j :=
  PowerSeries.coeff_mk j _

@[simp]
theorem constantCoeff_hSeries (d : ℕ → R) : constantCoeff (hSeries d) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hSeries, ite_eq_left rfl]

theorem coeff_one_hSeries (d : ℕ → R) : coeff 1 (hSeries d) = d 1 := by
  rw [coeff_hSeries, ite_eq_right Nat.one_ne_zero]
  norm_num

/-- Paper §1 `eq:GF-intro` — the pencil denominator `1 - p + p f(t) = 1 - p h(t)`. -/
noncomputable def pencilDenom (p : R) (d : ℕ → R) : PowerSeries R :=
  1 - PowerSeries.C p * hSeries d

@[simp]
theorem constantCoeff_pencilDenom (p : R) (d : ℕ → R) :
    constantCoeff (pencilDenom p d) = 1 := by
  rw [pencilDenom, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_hSeries, mul_zero, sub_zero]

/-- Paper §3 `sec:toeplitz` — the denominator has coefficients `(-1)^n c_n(p)`
with `c_0(p) = 1` and `c_n(p) = p d_n` for `n ≥ 1`. -/
theorem coeff_pencilDenom (p : R) (d : ℕ → R) (n : ℕ) (hn : 1 ≤ n) :
    coeff n (pencilDenom p d) = (-1) ^ n * (p * d n) := by
  rw [pencilDenom, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega : ¬ n = 0),
    coeff_C_mul, coeff_hSeries, ite_eq_right (by omega : ¬ n = 0), pow_succ]
  ring

/-- The reciprocal pencil `F_p` of `eq:GF-intro`, as the formal inverse of the
denominator; the constant coefficient of the denominator is the unit `1`. -/
noncomputable def pencilInv (p : R) (d : ℕ → R) : PowerSeries R :=
  PowerSeries.invOfUnit (pencilDenom p d) 1

theorem pencilDenom_mul_pencilInv (p : R) (d : ℕ → R) :
    pencilDenom p d * pencilInv p d = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by rw [constantCoeff_pencilDenom, Units.val_one])

/-! ### The coefficient recurrence (§10 `sec:scalar`) -/

/-- The convolution `[t^n](h F)` with the `j = 0` term dropped, `h` having zero
constant coefficient. -/
private theorem coeff_hSeries_mul (d : ℕ → R) (F : PowerSeries R) (n : ℕ) :
    coeff n (hSeries d * F)
      = ∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ (j + 1) * d j * coeff (n - j) F := by
  have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ j ∈ Finset.range (n + 1), j ∉ Finset.Icc 1 n →
      coeff j (hSeries d) * coeff (n - j) F = 0 := by
    intro j hj hj'
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    have hj0 : j = 0 := by
      by_contra hne
      exact hj' (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, by omega⟩)
    subst hj0
    rw [coeff_hSeries, ite_eq_left rfl, zero_mul]
  calc coeff n (hSeries d * F)
      = ∑ j ∈ Finset.range (n + 1), coeff j (hSeries d) * coeff (n - j) F := by
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => coeff a (hSeries d) * coeff b F) n]
    _ = ∑ j ∈ Finset.Icc 1 n, coeff j (hSeries d) * coeff (n - j) F :=
        (Finset.sum_subset hsub hzero).symm
    _ = ∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ (j + 1) * d j * coeff (n - j) F :=
        Finset.sum_congr rfl fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [coeff_hSeries, ite_eq_right (by omega : ¬ j = 0)]

/-- **Paper §10 `sec:scalar`.**  The base case `B_0(p) = 1`. -/
theorem pencil_coeff_zero (p : R) (d : ℕ → R) (F : PowerSeries R)
    (hF : pencilDenom p d * F = 1) : coeff 0 F = 1 := by
  have h : constantCoeff (pencilDenom p d * F) = constantCoeff (1 : PowerSeries R) := by
    rw [hF]
  rw [map_mul, map_one, constantCoeff_pencilDenom, one_mul] at h
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h

/-- **Paper §10 `sec:scalar`.**  Comparing coefficients in `(1-p+pf)F_p = 1`: for
`n ≥ 1`,
`B_n(p) = p ∑_{j=1}^n (-1)^{j+1} d_j B_{n-j}(p)`. -/
theorem pencil_recurrence (p : R) (d : ℕ → R) (F : PowerSeries R)
    (hF : pencilDenom p d * F = 1) (n : ℕ) (hn : 1 ≤ n) :
    coeff n F
      = p * ∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ (j + 1) * d j * coeff (n - j) F := by
  have h : coeff n (pencilDenom p d * F) = 0 := by
    rw [hF, PowerSeries.coeff_one, ite_eq_right (by omega : ¬ n = 0)]
  rw [pencilDenom, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul,
    coeff_hSeries_mul] at h
  exact sub_eq_zero.mp h

/-! ### The geometric route (§10, proof of `lem:reversed-inverse`) -/

/-- Truncated geometric expansion of an inverse: if `(1-x)F = 1` then
`∑_{i<N} x^i = F - x^N F`. -/
private theorem geom_trunc {x F : PowerSeries R} (hF : (1 - x) * F = 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, x ^ i = F - x ^ N * F := by
  calc ∑ i ∈ Finset.range N, x ^ i
      = (∑ i ∈ Finset.range N, x ^ i) * ((1 - x) * F) := by rw [hF, mul_one]
    _ = ((∑ i ∈ Finset.range N, x ^ i) * (1 - x)) * F := (mul_assoc _ _ _).symm
    _ = (1 - x ^ N) * F := by rw [geom_sum_mul_neg]
    _ = F - x ^ N * F := by rw [sub_mul, one_mul]

/-- **Paper §10, proof of `lem:reversed-inverse`.**  The second description of the
pencil coefficients: since `(1-p+pf)^{-1} = (1-ph)^{-1}`, for `n ≥ 1`
`B_n(p) = ∑_{ℓ=1}^n p^ℓ [t^n]h(t)^ℓ`. -/
theorem pencil_geometric (p : R) (d : ℕ → R) (F : PowerSeries R)
    (hF : pencilDenom p d * F = 1) (n : ℕ) (hn : 1 ≤ n) :
    coeff n F = ∑ ℓ ∈ Finset.Icc 1 n, p ^ ℓ * coeff n (hSeries d ^ ℓ) := by
  have hF' : ((1 : PowerSeries R) - PowerSeries.C p * hSeries d) * F = 1 := hF
  have hgeom := geom_trunc hF' (n + 1)
  -- `X^{n+1}` divides `(p h)^{n+1} F`, so its `t^n` coefficient vanishes.
  have hvanish : coeff n ((PowerSeries.C p * hSeries d) ^ (n + 1) * F) = 0 := by
    -- Name the divisibility first: leaving it as `?_` keeps the exponent a
    -- metavariable, and the side goal `n < ?m` is then not decidable by `omega`.
    have hdvd : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
        (PowerSeries.C p * hSeries d) ^ (n + 1) * F :=
      dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd
          (dvd_mul_of_dvd_right
            (PowerSeries.X_dvd_iff.mpr (constantCoeff_hSeries d)) _) (n + 1)) F
    exact PowerSeries.X_pow_dvd_iff.mp hdvd n (by omega)
  have hsumcoeff :
      coeff n (∑ i ∈ Finset.range (n + 1), (PowerSeries.C p * hSeries d) ^ i)
        = ∑ i ∈ Finset.range (n + 1), coeff n ((PowerSeries.C p * hSeries d) ^ i) :=
    map_sum (PowerSeries.coeff n) _ _
  have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ i ∈ Finset.range (n + 1), i ∉ Finset.Icc 1 n →
      p ^ i * coeff n (hSeries d ^ i) = 0 := by
    intro i hi hi'
    have hin : i < n + 1 := Finset.mem_range.mp hi
    have hi0 : i = 0 := by
      by_contra hne
      exact hi' (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, by omega⟩)
    subst hi0
    rw [pow_zero, pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega : ¬ n = 0),
      mul_zero]
  calc coeff n F
      = coeff n (∑ i ∈ Finset.range (n + 1), (PowerSeries.C p * hSeries d) ^ i) := by
        rw [hgeom, map_sub, hvanish, sub_zero]
    _ = ∑ i ∈ Finset.range (n + 1), coeff n ((PowerSeries.C p * hSeries d) ^ i) :=
        hsumcoeff
    _ = ∑ i ∈ Finset.range (n + 1), p ^ i * coeff n (hSeries d ^ i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [mul_pow, ← map_pow, coeff_C_mul]
    _ = ∑ ℓ ∈ Finset.Icc 1 n, p ^ ℓ * coeff n (hSeries d ^ ℓ) :=
        (Finset.sum_subset hsub hzero).symm

/-- **Paper §10 `sec:scalar`.**  The two descriptions of `B_n(p)` agree: the value
delivered by the reciprocal recurrence equals the geometric sum
`∑_{ℓ=1}^n p^ℓ [t^n]h^ℓ`. -/
theorem pencil_recurrence_eq_geometric (p : R) (d : ℕ → R) (n : ℕ) (hn : 1 ≤ n) :
    (p * ∑ j ∈ Finset.Icc 1 n,
        (-1 : R) ^ (j + 1) * d j * coeff (n - j) (pencilInv p d))
      = ∑ ℓ ∈ Finset.Icc 1 n, p ^ ℓ * coeff n (hSeries d ^ ℓ) := by
  rw [← pencil_recurrence p d _ (pencilDenom_mul_pencilInv p d) n hn]
  exact pencil_geometric p d _ (pencilDenom_mul_pencilInv p d) n hn

/-! ### Degree in the spectral parameter (§10 `sec:scalar`) -/

/-- `[t^n]h^n = ([t^1]h)^n` when `h` has zero constant coefficient: writing
`h = X g`, the `t^n` coefficient of `h^n = X^n g^n` is the constant coefficient
of `g^n`. -/
theorem coeff_self_pow (h : PowerSeries R) (h0 : constantCoeff h = 0) (n : ℕ) :
    coeff n (h ^ n) = (coeff 1 h) ^ n := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hone : coeff 1 ((PowerSeries.X : PowerSeries R) * g) = coeff 0 g := by
    have hx := PowerSeries.coeff_X_pow_mul g 1 0
    rwa [zero_add, pow_one] at hx
  have hn : coeff n ((PowerSeries.X : PowerSeries R) ^ n * g ^ n) = coeff 0 (g ^ n) := by
    have hx := PowerSeries.coeff_X_pow_mul (g ^ n) n 0
    rwa [zero_add] at hx
  rw [mul_pow, hn, hone, PowerSeries.coeff_zero_eq_constantCoeff_apply (g ^ n),
    PowerSeries.coeff_zero_eq_constantCoeff_apply g, map_pow]

/-- Paper §10 `sec:scalar` — `[t^n]h^n = d_1^n`. -/
theorem coeff_self_pow_hSeries (d : ℕ → R) (n : ℕ) :
    coeff n (hSeries d ^ n) = (d 1) ^ n := by
  rw [coeff_self_pow _ (constantCoeff_hSeries d), coeff_one_hSeries]

/-- Coefficientwise base change of `h`. -/
theorem map_hSeries {R' : Type*} [CommRing R'] (f : R →+* R') (d : ℕ → R) :
    PowerSeries.map f (hSeries d) = hSeries (fun j => f (d j)) := by
  refine PowerSeries.ext fun j => ?_
  rw [PowerSeries.coeff_map, coeff_hSeries, coeff_hSeries]
  split_ifs with hj
  · exact map_zero f
  · rw [map_mul, map_pow, map_neg, map_one]

section Degree

variable {S : Type*} [CommRing S]

/-- Paper §10 `sec:scalar` — the pencil coefficient `B_n` as a polynomial in the
spectral parameter: the pencil is formed over `S[X]` with `p` the indeterminate. -/
noncomputable def pencilPoly (d : ℕ → S) (n : ℕ) : Polynomial S :=
  coeff n (pencilInv (Polynomial.X : Polynomial S) fun j => Polynomial.C (d j))

private theorem pencilPoly_eq (d : ℕ → S) (n : ℕ) (hn : 1 ≤ n) :
    pencilPoly d n
      = ∑ ℓ ∈ Finset.Icc 1 n, Polynomial.monomial ℓ (coeff n (hSeries d ^ ℓ)) := by
  have hmap : ∀ ℓ : ℕ,
      coeff n (hSeries (fun j => Polynomial.C (d j)) ^ ℓ)
        = Polynomial.C (coeff n (hSeries d ^ ℓ)) := by
    intro ℓ
    rw [← map_hSeries (Polynomial.C : S →+* Polynomial S) d, ← map_pow,
      PowerSeries.coeff_map]
  rw [pencilPoly,
    pencil_geometric (Polynomial.X : Polynomial S) (fun j => Polynomial.C (d j))
      (pencilInv (Polynomial.X : Polynomial S) fun j => Polynomial.C (d j))
      (pencilDenom_mul_pencilInv _ _) n hn]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hmap ℓ, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

/-- **Paper §10 `sec:scalar`.**  `B_n` has degree at most `n` in the spectral
parameter. -/
theorem pencilPoly_natDegree_le (d : ℕ → S) (n : ℕ) (hn : 1 ≤ n) :
    (pencilPoly d n).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [pencilPoly_eq d n hn, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun ℓ hℓ => ?_
  have hℓn : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
  rw [Polynomial.coeff_monomial, ite_eq_right (by omega : ¬ ℓ = N)]

/-- **Paper §10 `sec:scalar`.**  The `p^n` coefficient of `B_n` is `d_1^n`. -/
theorem pencilPoly_coeff_self (d : ℕ → S) (n : ℕ) (hn : 1 ≤ n) :
    (pencilPoly d n).coeff n = (d 1) ^ n := by
  have hsingle : ∀ ℓ ∈ Finset.Icc 1 n, ℓ ≠ n →
      (Polynomial.monomial ℓ (coeff n (hSeries d ^ ℓ)) : Polynomial S).coeff n = 0 := by
    intro ℓ _ hℓ
    rw [Polynomial.coeff_monomial, ite_eq_right hℓ]
  rw [pencilPoly_eq d n hn, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hsingle,
    Polynomial.coeff_monomial, ite_eq_left rfl, coeff_self_pow_hSeries]

/-- **Paper §10 `sec:scalar`.**  `B_n` has degree exactly `n` in the spectral
parameter once `d_1^n ≠ 0`, which holds in the paper's setting where `d_1 > 0`. -/
theorem pencilPoly_natDegree (d : ℕ → S) (n : ℕ) (hn : 1 ≤ n) (hd : (d 1) ^ n ≠ 0) :
    (pencilPoly d n).natDegree = n :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (pencilPoly_natDegree_le d n hn)
    (by rw [pencilPoly_coeff_self d n hn]; exact hd)

/-- **Paper §10 `sec:scalar`.**  "The leading coefficient of `B_n` is `d_1^n`." -/
theorem pencilPoly_leadingCoeff (d : ℕ → S) (n : ℕ) (hn : 1 ≤ n)
    (hd : (d 1) ^ n ≠ 0) :
    (pencilPoly d n).leadingCoeff = (d 1) ^ n := by
  change (pencilPoly d n).coeff (pencilPoly d n).natDegree = (d 1) ^ n
  rw [pencilPoly_natDegree d n hn hd, pencilPoly_coeff_self d n hn]

end Degree



end EdreiClass
