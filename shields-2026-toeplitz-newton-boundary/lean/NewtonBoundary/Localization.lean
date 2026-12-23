import NewtonBoundary.RoucheAnalytic
import NewtonBoundary.NewtonFace
import Mathlib.Topology.Order.Compact

/-!
# Uniform localization of a zero packet

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), the Rouché step of `lem:appNF-localization`.

The appendix argues: on `Γ` the face polynomial `P_λ` is uniformly bounded away from zero,
`n^rW(z/n, u_n) = P_λ(z) + O_K(n^{-δ_D})` by `lem:appNF-face-expansion`, and so Rouché's
theorem shows the deformed contour encloses exactly the `r` zeros of the face, *uniformly for
`λ` in a compact set*.  The uniformity is the whole content — Rouché at a single `λ` is
`zeroCount_add_eq`, and Hurwitz along a sequence at a single `λ` is
`eventually_zeroCount_eq`; neither gives one threshold `N` serving every `λ`
at once.

Proved here:

* `exists_pos_le_norm_of_isCompact` — the lower bound the argument runs on.  A family
  `P_λ` jointly continuous and zero-free on `K × Γ`, with `K` compact, is bounded below by a
  single `m > 0` on the whole of `K × Γ`.  This is "the face polynomial is uniformly bounded
  away from zero there", and it is where compactness of the parameter set enters.
* `eventually_forall_zeroCount_eq` — **the Rouché step.**  If the approximating family
  converges to `P` uniformly over `K × Γ` together, then for all large `n`, *simultaneously
  for every `λ ∈ K`*, `Q_n(λ, ·)` has exactly as many zeros inside `Γ` as `P_λ` does,
  counted with multiplicity.
* `eventually_forall_zeroCount_eq_of_face` — the same conclusion in the form the appendix
  uses it: when every face has exactly `r` zeros inside, every approximant eventually does.

The parameter set is a compact set of complex numbers, matching the appendix's `λ ∈ K ⊆ ℂ^d`
at `d = 1`; nothing in the proof uses the dimension, and the statement transposes verbatim to
a compact set in any metric space once the family is indexed by it.

**Scope.**  The hypotheses are what the appendix supplies, not what it derives.  That
`Q_n(λ, ·)` is analytic and converges uniformly is `lem:appNF-face-expansion` composed with
the substitution, and neither is formalized here; that `P_λ` has exactly `r` zeros inside `Γ`
and none on it is `hyp:appNF-packet`.  What is proved is that those inputs give the uniform
count, which is the step the appendix calls Rouché.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Filter Metric Set

/-! ### The uniform lower bound on the contour -/

/-- **The face polynomial is uniformly bounded away from zero on the contour.**  A family
`P : ℂ → ℂ → ℂ` jointly continuous on `K × Γ` and vanishing nowhere there, with `K` compact
and `Γ` the circle `|z| = R`, admits one `m > 0` with `‖P λ z‖ ≥ m` for every `λ ∈ K` and
every `z ∈ Γ`.

The two compactness facts are used together: a continuous positive function on the compact
product attains its minimum, and that minimum is positive.  Without compactness of `K` the
infimum over `λ` could be zero with no `λ` attaining it, and the Rouché threshold below would
depend on `λ`. -/
theorem exists_pos_le_norm_of_isCompact {K : Set ℂ} {R : ℝ} (hR : 0 < R) (hK : IsCompact K)
    {P : ℂ → ℂ → ℂ} (hcont : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (K ×ˢ sphere (0 : ℂ) R))
    (hne : ∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, P l z ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, m ≤ ‖P l z‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, by simp⟩
  have hsph : (sphere (0 : ℂ) R).Nonempty := ⟨(R : ℂ), by
    rw [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]⟩
  have hprod : IsCompact (K ×ˢ sphere (0 : ℂ) R) := hK.prod (isCompact_sphere 0 R)
  obtain ⟨p₀, hp₀, hmin⟩ := hprod.exists_isMinOn (hKne.prod hsph) hcont.norm
  refine ⟨‖P p₀.1 p₀.2‖, ?_, ?_⟩
  · exact norm_pos_iff.mpr (hne p₀.1 hp₀.1 p₀.2 hp₀.2)
  · intro l hl z hz
    exact isMinOn_iff.mp hmin (l, z) ⟨hl, hz⟩

/-! ### The Rouché step -/

/-- **`lem:appNF-localization`, the Rouché step, uniform on a compact parameter set.**
For all large `n`, and simultaneously for every `λ ∈ K`, the approximant `Q_n(λ, ·)` has
exactly as many zeros in the open disc as the face `P_λ`, counted with multiplicity.

The threshold `n` does not depend on `λ`, which is the point: it comes from the single
constant `m` of `exists_pos_le_norm_of_isCompact` together with the uniform convergence,
and Rouché is then applied at each `λ` separately against the same `m`. -/
theorem eventually_forall_zeroCount_eq {K : Set ℂ} {R : ℝ} (hR : 0 < R) (hK : IsCompact K)
    {Q : ℕ → ℂ → ℂ → ℂ} {P : ℂ → ℂ → ℂ}
    (hQ : ∀ n, ∀ l ∈ K, AnalyticOnNhd ℂ (Q n l) (closedBall (0 : ℂ) R))
    (hP : ∀ l ∈ K, AnalyticOnNhd ℂ (P l) (closedBall (0 : ℂ) R))
    (hcont : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (K ×ˢ sphere (0 : ℂ) R))
    (hne : ∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, P l z ≠ 0)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, ‖Q n l z - P l z‖ < ε) :
    ∀ᶠ n in atTop, ∀ l ∈ K,
      zeroCount (Q n l) 0 R = zeroCount (P l) 0 R := by
  obtain ⟨m, hm, hlow⟩ := exists_pos_le_norm_of_isCompact hR hK hcont hne
  filter_upwards [hunif m hm] with n hn l hl
  have hlt : ∀ z ∈ sphere (0 : ℂ) R, ‖(Q n l - P l) z‖ < ‖P l z‖ := by
    intro z hz
    calc ‖(Q n l - P l) z‖ = ‖Q n l z - P l z‖ := by rw [Pi.sub_apply]
      _ < m := hn l hl z hz
      _ ≤ ‖P l z‖ := hlow l hl z hz
  have h := zeroCount_add_eq hR (hP l hl) ((hQ n l hl).sub (hP l hl)) hlt
  have hsum : P l + (Q n l - P l) = Q n l := by funext z; simp
  rwa [hsum] at h

/-- **`lem:appNF-localization` in the form the appendix uses it.**  Every face has exactly
`r` zeros inside `Γ`, so for all large `n` every approximant does too, simultaneously for
every `λ` in the compact parameter set.  This is "uniformly for `λ ∈ K`, the contour `C_n`
encloses exactly the `r` zeros", with the identification of those zeros as *all* the zeros
in `V` left to `hyp:appNF-packet`. -/
theorem eventually_forall_zeroCount_eq_of_face {K : Set ℂ} {R : ℝ} {r : ℕ}
    (hR : 0 < R) (hK : IsCompact K) {Q : ℕ → ℂ → ℂ → ℂ} {P : ℂ → ℂ → ℂ}
    (hQ : ∀ n, ∀ l ∈ K, AnalyticOnNhd ℂ (Q n l) (closedBall (0 : ℂ) R))
    (hP : ∀ l ∈ K, AnalyticOnNhd ℂ (P l) (closedBall (0 : ℂ) R))
    (hcont : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (K ×ˢ sphere (0 : ℂ) R))
    (hne : ∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, P l z ≠ 0)
    (hface : ∀ l ∈ K, zeroCount (P l) 0 R = r)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, ‖Q n l z - P l z‖ < ε) :
    ∀ᶠ n in atTop, ∀ l ∈ K, zeroCount (Q n l) 0 R = r := by
  filter_upwards [eventually_forall_zeroCount_eq hR hK hQ hP hcont hne hunif] with n hn l hl
  rw [hn l hl, hface l hl]

/-! ### `eq:appNF-F-expand`

The lemma's second half.  `lem:appNF-face-expansion` gives the two normalized limits

    n^r W(z/n, u_n) = P_λ(z) + O_K(n^{-δ}),      n^ν B(z/n, u_n) = H_λ(z) + O_K(n^{-δ}),

and `F = B/W`, so dividing them gives `F` its local form.  `NewtonFace.ratio_expansion` is the
division step at one point; what makes it *uniform* is that the face is bounded away from zero
by one constant over the whole of `K × Γ`, which is `exists_pos_le_norm_of_isCompact` again.
The error stays additive, so it survives at zeros of the numerator. -/

/-- **`eq:appNF-F-expand`, uniformly.**  With both expansions accurate to `Cn^{-δ}` on
`K × Γ`, the face bounded below by `c` there and the numerator face bounded above by `M`, the
quotient is within `2(c+M)c^{-2}Cn^{-δ}` of the local profile — one constant for every
parameter and every point of the contour. -/
theorem ratio_expansion_uniform {ι κ : Type*} {K : Set ι} {Γ : Set κ}
    {A B P H : ι → κ → ℂ} {c C M δ n : ℝ} (hc : 0 < c)
    (hA : ∀ l ∈ K, ∀ z ∈ Γ, ‖A l z - P l z‖ ≤ C * n ^ (-δ))
    (hB : ∀ l ∈ K, ∀ z ∈ Γ, ‖B l z - H l z‖ ≤ C * n ^ (-δ))
    (hP : ∀ l ∈ K, ∀ z ∈ Γ, c ≤ ‖P l z‖)
    (hH : ∀ l ∈ K, ∀ z ∈ Γ, ‖H l z‖ ≤ M)
    (hsmall : C * n ^ (-δ) ≤ c / 2) :
    ∀ l ∈ K, ∀ z ∈ Γ,
      ‖B l z / A l z - H l z / P l z‖ ≤ 2 * (c + M) / c ^ 2 * C * n ^ (-δ) := by
  intro l hl z hz
  have hbase := ratio_expansion (hA l hl z hz) (hB l hl z hz) hc (hP l hl z hz) hsmall
  refine hbase.trans ?_
  have hCn : 0 ≤ C * n ^ (-δ) := le_trans (norm_nonneg _) (hA l hl z hz)
  have hMnn : ‖H l z‖ ≤ M := hH l hl z hz
  have hmono : 2 * (c + ‖H l z‖) / c ^ 2 ≤ 2 * (c + M) / c ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity) |>.trans_eq rfl
    linarith
  calc 2 * (c + ‖H l z‖) / c ^ 2 * C * n ^ (-δ)
      = (2 * (c + ‖H l z‖) / c ^ 2) * (C * n ^ (-δ)) := by ring
    _ ≤ (2 * (c + M) / c ^ 2) * (C * n ^ (-δ)) := mul_le_mul_of_nonneg_right hmono hCn
    _ = 2 * (c + M) / c ^ 2 * C * n ^ (-δ) := by ring

/-- **`eq:appNF-F-expand` with the lower bound supplied by compactness.**  The constant `c` of
`ratio_expansion_uniform` need not be assumed: a face jointly continuous and zero-free on
`K × Γ` with `K` compact admits one, which is `exists_pos_le_norm_of_isCompact`. -/
theorem exists_ratio_expansion_uniform {K : Set ℂ} {R : ℝ} (hR : 0 < R) (hK : IsCompact K)
    {P : ℂ → ℂ → ℂ}
    (hcont : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (K ×ˢ sphere (0 : ℂ) R))
    (hne : ∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, P l z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A B H : ℂ → ℂ → ℂ) (C M δ n : ℝ),
      (∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, ‖A l z - P l z‖ ≤ C * n ^ (-δ)) →
      (∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, ‖B l z - H l z‖ ≤ C * n ^ (-δ)) →
      (∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R, ‖H l z‖ ≤ M) →
      C * n ^ (-δ) ≤ c / 2 →
      ∀ l ∈ K, ∀ z ∈ sphere (0 : ℂ) R,
        ‖B l z / A l z - H l z / P l z‖ ≤ 2 * (c + M) / c ^ 2 * C * n ^ (-δ) := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_le_norm_of_isCompact hR hK hcont hne
  exact ⟨c, hc, fun A B H C M δ n hA hB hH hsmall =>
    ratio_expansion_uniform hc hA hB hlow hH hsmall⟩

end NewtonBoundary
