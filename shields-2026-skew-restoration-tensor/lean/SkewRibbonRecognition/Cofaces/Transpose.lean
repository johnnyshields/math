-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/Transpose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/Transpose.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/Transpose.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeFold
import SkewRibbonRecognition.Comparison.SourceChart
import SkewGluing.OrdinaryFold.Antitranspose
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The antitranspose of the coframe solve

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:transpose`), the coframe part.

For a ring endomorphism `ι` of the coefficient field put `𝓘(f)(z) = ι(f(-z))`, a ring endomorphism
of the power series.  When `𝓘(H) H = 1`, applying `𝓘` to `P ≡ H G (mod z^N)` gives
`H 𝓘(P) ≡ 𝓘(G) (mod z^N)`.  The flags of the antitransposed diagram are the complements
`X† = (0, N] \ Y`, `Y† = [0, N) \ X`, so `𝓘(P)` has the support of a denominator of `J†`, constant
one, and `H 𝓘(P)` vanishes at the proper rows of `J†`.  Uniqueness of the proper-corner solve then
gives `G† = 𝓘(P)` and `P† ≡ 𝓘(G)`; the coordinates read `G†_a = (-1)^a ι(P_a)`.

On `Λ`, with `ι(h_j) = e_j` extended to the fraction field, `𝓘(H) H = 1` is the relation
`∑_k (-1)^k e_k h_{n-k} = 0`, `n ≥ 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison

section Series

variable {K : Type*} [Field K]

/-- The involution `𝓘(f)(z) = ι(f(-z))` on power series. -/
noncomputable def invol (ι : K →+* K) : PowerSeries K →+* PowerSeries K :=
  (rescale (-1 : K)).comp (PowerSeries.map ι)

theorem coeff_invol (ι : K →+* K) (f : PowerSeries K) (n : ℕ) :
    coeff n (invol ι f) = (-1) ^ n * ι (coeff n f) := by
  simp [invol, coeff_rescale]

/-- Two series agreeing below `N` have images under `𝓘` agreeing below `N`. -/
theorem invol_trunc_eq (ι : K →+* K) {f g : PowerSeries K} {N : ℕ}
    (h : ∀ n < N, coeff n f = coeff n g) : ∀ n < N, coeff n (invol ι f) = coeff n (invol ι g) :=
  fun n hn => by rw [coeff_invol, coeff_invol, h n hn]

theorem coeff_mul_eq_of_trunc {f f' g : PowerSeries K} {N : ℕ}
    (h : ∀ n < N, coeff n f = coeff n f') : ∀ n < N, coeff n (g * f) = coeff n (g * f') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h p.2 (by omega)]

/-- **The transported coframe relation.**  If `𝓘(H) H = 1` and `P ≡ H G (mod z^N)`, then
`H 𝓘(P) ≡ 𝓘(G) (mod z^N)`. -/
theorem transpose_relation (ι : K →+* K) {H G P : PowerSeries K} {N : ℕ}
    (hIH : invol ι H * H = 1) (hP : ∀ n < N, coeff n P = coeff n (H * G)) :
    ∀ n < N, coeff n (H * invol ι P) = coeff n (invol ι G) := by
  have h1 := invol_trunc_eq ι hP
  rw [map_mul] at h1
  have h2 := coeff_mul_eq_of_trunc (g := H) h1
  intro n hn
  rw [h2 n hn, ← mul_assoc, mul_comm H, hIH, one_mul]

/-- **`ph:transpose`, the coframe part.**  Let `G† = denomWith G₀ c g†` be the denominator of the
antitransposed solve: its numerator `H G†` vanishes at the proper rows `x` of `J†`, all below `N`.
If `𝓘(P)` has the same seed and unknown columns, and `𝓘(G)` vanishes at the rows `x`, then with an
invertible proper corner `G† = 𝓘(P)` and `H G† ≡ 𝓘(G) (mod z^N)`. -/
theorem transpose_coframe (ι : K →+* K) {H G P : PowerSeries K} {N k : ℕ}
    (hIH : invol ι H * H = 1) (hP : ∀ n < N, coeff n P = coeff n (H * G))
    (G₀ : PowerSeries K) (x c : Fin k → ℕ) (hx : ∀ a, x a < N)
    (hdet : IsUnit (fixedMatrix H x c).det) (g g' : Fin k → K)
    (hIP : invol ι P = denomWith G₀ c g) (hIG : ∀ a, coeff (x a) (invol ι G) = 0)
    (hnull' : ∀ a, coeff (x a) (denomWith G₀ c g' * H) = 0) :
    denomWith G₀ c g' = invol ι P ∧
      ∀ n < N, coeff n (H * denomWith G₀ c g') = coeff n (invol ι G) := by
  have hrel := transpose_relation ι hIH hP
  have hnull : ∀ a, coeff (x a) (denomWith G₀ c g * H) = 0 := fun a => by
    rw [← hIP, mul_comm, hrel _ (hx a), hIG a]
  obtain ⟨hg, -⟩ := fixedWord_unique G₀ H x c g g' hdet hnull hnull'
  have heq : denomWith G₀ c g' = invol ι P := by rw [hIP, hg]
  exact ⟨heq, fun n hn => by rw [heq, hrel n hn]⟩

end Series

/-! ### The involution on `Λ` -/

section Lambda

/-- The involution `ι` of `Λ`, `ι(h_j) = e_j`, on the fraction field. -/
noncomputable def lambdaInvol : FractionRing Lambda →+* FractionRing Lambda :=
  IsFractionRing.lift (A := Lambda) (L := FractionRing Lambda)
    (g := (algebraMap Lambda (FractionRing Lambda)).comp schurInvolution.toRingHom)
    ((IsFractionRing.injective Lambda (FractionRing Lambda)).comp
      schurInvolution_involutive.injective)

theorem lambdaInvol_algebraMap (f : Lambda) :
    lambdaInvol (algebraMap Lambda (FractionRing Lambda) f) =
      algebraMap Lambda (FractionRing Lambda) (schurInvolution f) :=
  IsFractionRing.lift_algebraMap _ _

/-- The letter series `H = ∑ h_k z^k` over the fraction field of `Λ`. -/
noncomputable def lambdaSeries : PowerSeries (FractionRing Lambda) :=
  PowerSeries.mk fun k => algebraMap Lambda (FractionRing Lambda) (hPos k)

/-- **`𝓘(H) = 1/H` on `Λ`.** -/
theorem invol_lambdaSeries_mul : invol lambdaInvol lambdaSeries * lambdaSeries = 1 := by
  ext n
  rw [coeff_mul, coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum : ∑ k ∈ Finset.range n.succ, coeff k (invol lambdaInvol lambdaSeries) *
      coeff (n - k) lambdaSeries =
        algebraMap Lambda (FractionRing Lambda) (altConv elem hPos n) := by
    rw [altConv, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [coeff_invol, lambdaSeries, coeff_mk, lambdaInvol_algebraMap,
      schurInvolution_hPos, map_mul, map_pow, map_neg, map_one]
  rw [hsum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [altConv, elem, hPos]
  · rw [altConv_elem_hPos n hn, map_zero, ite_eq_right (by omega)]

end Lambda

/-! ### The antitransposed flags -/

/-- **The flags of the antitranspose.**  On `(0, N)`, the rows of `J†` are the absent columns of
`J`, and the columns of `J†` are the absent rows of `J`. -/
theorem betaX_antitranspose_iff {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < (span D : ℤ)) : k ∈ betaX (antitranspose D) ↔ k ∉ betaY D := by
  have hD' := isConnectedSkew_antitranspose hD
  have hsp : (span (antitranspose D) : ℤ) = span D := by rw [span_antitranspose]
  rw [mem_betaX_iff_wordB hD' h1 (by omega), ordFold_wordB_antitranspose hD h1 h2]
  have := Endpoints.wordA_eq_betaY hD h1 h2
  classical
  split_ifs at this with hm
  · constructor
    · intro h; omega
    · intro h; exact absurd hm h
  · constructor
    · intro _; exact hm
    · intro _; omega

theorem betaY_antitranspose_iff {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < (span D : ℤ)) : k ∈ betaY (antitranspose D) ↔ k ∉ betaX D := by
  have hD' := isConnectedSkew_antitranspose hD
  have hsp : (span (antitranspose D) : ℤ) = span D := by rw [span_antitranspose]
  rw [mem_betaY_iff_wordA hD' h1 (by omega), ordFold_wordA_antitranspose hD h1 h2]
  have := Endpoints.wordB_eq_betaX hD h1 h2
  classical
  split_ifs at this with hm
  · constructor
    · intro h; omega
    · intro h; exact absurd hm h
  · constructor
    · intro _; exact hm
    · intro _; omega

end SkewRibbonRecognition
