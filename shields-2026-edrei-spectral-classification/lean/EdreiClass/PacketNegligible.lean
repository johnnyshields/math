/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.TwoCluster
import EdreiClass.MixedRatio

/-!
# The mixed remainder is negligible against the head

`tendsto_edgeRatio_of_twoCluster` consumes `hr` and `hs`, that the two-cluster remainders are
`o(n · 𝔯_+^{-n})`, and `tendsto_rem_of_geometric` is the engine that produces such a
statement from a geometric bound `‖r n‖ ≤ K qⁿ ‖E n‖`.  What stood between them was a shape
mismatch, not an absence: `MixedRatio.norm_mixed_le_gap_mul_rootTerm` bounds the mixed term by

`K · q^{ℓ(n+k)} · (∏_ν ‖ζ_{v(ν)}‖)^{m}`,  `m = -n-k`,

with the exponent `ℓ(n+k)` rather than `n` and the scale carrying the extra `-k`.  Both are
bookkeeping: `ℓ(n+k) ≥ n` for `ℓ ≥ 1`, so `q^{ℓ(n+k)} ≤ qⁿ` when `q ≤ 1`, and the `-k` factors
out of the scale as a constant.  `norm_le_geometric_of_packet` performs that conversion, and
`tendsto_packet_rem` composes it with the engine.

What remains after this module is the **scale identification** `‖E n‖ = S^{-n}` — that the
head's exponential factor `exp(-n·Lg 0)` has modulus the packet root product to the `-n`.  That
is one definitional link between the edge parametrization and the packet, and it is the `hE`
hypothesis below.  It is named rather than assumed silently.

Sorry-free.
-/

open Filter Topology

namespace EdreiClass

/-- **The shape bridge.**  A bound with exponent `ℓ(n+k)` against the scale `S^{-n-k}` is a
bound with exponent `n` against `S^{-n}`, which is the shape
`tendsto_rem_of_geometric` consumes. -/
theorem norm_le_geometric_of_packet {r E : ℕ → ℂ} {K q S : ℝ} {k ℓ : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hS : 0 < S)
    (hE : ∀ n, ‖E n‖ = S ^ (-(n : ℤ)))
    (hbd : ∀ n, ‖r n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ))) :
    ∀ n, ‖r n‖ ≤ (K * S ^ (-(k : ℤ))) * q ^ n * ‖E n‖ := by
  intro n
  have hSne : S ≠ 0 := ne_of_gt hS
  have hqn : q ^ (ℓ * (n + k)) ≤ q ^ n := by
    refine pow_le_pow_of_le_one hq0 hq1 ?_
    calc n = 1 * n := (one_mul n).symm
      _ ≤ ℓ * n := Nat.mul_le_mul_right n hℓ
      _ ≤ ℓ * (n + k) := Nat.mul_le_mul_left ℓ (Nat.le_add_right n k)
  have hsplit : S ^ (-(n : ℤ) - (k : ℤ)) = S ^ (-(n : ℤ)) * S ^ (-(k : ℤ)) := by
    rw [← zpow_add₀ hSne]
    ring_nf
  have hpos : (0 : ℝ) < S ^ (-(k : ℤ)) := zpow_pos hS _
  calc ‖r n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ)) := hbd n
    _ = (K * S ^ (-(k : ℤ))) * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ)) := by
        rw [hsplit]; ring
    _ ≤ (K * S ^ (-(k : ℤ))) * q ^ n * S ^ (-(n : ℤ)) := by
        have h1 : (0 : ℝ) ≤ K * S ^ (-(k : ℤ)) := by positivity
        have h2 : (0 : ℝ) ≤ S ^ (-(n : ℤ)) := le_of_lt (zpow_pos hS _)
        have := mul_le_mul_of_nonneg_left hqn h1
        exact mul_le_mul_of_nonneg_right this h2
    _ = (K * S ^ (-(k : ℤ))) * q ^ n * ‖E n‖ := by rw [hE n]

/-- **The mixed remainder is negligible.**  With the packet bound in its own shape and the
scale identification, the remainder is `o(n · E n)` — exactly the `hr`/`hs` of
`tendsto_edgeRatio_of_twoCluster`. -/
theorem tendsto_packet_rem {r E : ℕ → ℂ} {K q S : ℝ} {k ℓ : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hS : 0 < S)
    (hEne : ∀ n, E n ≠ 0) (hE : ∀ n, ‖E n‖ = S ^ (-(n : ℤ)))
    (hbd : ∀ n, ‖r n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ))) :
    Tendsto (fun n : ℕ => r n / ((n : ℂ) * E n)) atTop (𝓝 0) :=
  tendsto_rem_of_geometric hq0 hq1 hEne
    (norm_le_geometric_of_packet hq0 hq1.le hℓ hK hS hE hbd)

/-- The scale identification, in the form the edge parametrization supplies it: the head's
exponential factor has modulus the packet root product to the `-n`. -/
theorem norm_exp_neg_nat_mul {Lg : ℂ → ℂ} {S : ℝ}
    (hbase : ‖Complex.exp (Lg 0)‖ = S) (n : ℕ) :
    ‖Complex.exp (-((n : ℂ) * Lg 0))‖ = S ^ (-(n : ℤ)) := by
  have h1 : Complex.exp (-((n : ℂ) * Lg 0)) = (Complex.exp (Lg 0)) ^ (-(n : ℤ)) := by
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [h1, norm_zpow, hbase]

/-- **The remainder hypotheses of `tendsto_edgeRatio_of_twoCluster`, discharged** from the
packet bound and the base identification. -/
theorem tendsto_packet_rem_exp {r : ℕ → ℂ} {Lg : ℂ → ℂ} {K q S : ℝ} {k ℓ : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hS : 0 < S)
    (hbase : ‖Complex.exp (Lg 0)‖ = S)
    (hbd : ∀ n, ‖r n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ))) :
    Tendsto (fun n : ℕ => r n / ((n : ℂ) * Complex.exp (-((n : ℂ) * Lg 0)))) atTop (𝓝 0) :=
  tendsto_packet_rem hq0 hq1 hℓ hK hS (fun _ => Complex.exp_ne_zero _)
    (norm_exp_neg_nat_mul hbase) hbd

/-! ### The chain closed

`tendsto_edgeRatio_of_twoCluster` took four hypotheses about `𝒟_{n,k}`: the two-cluster
representation `hDθ`/`hD0`, which is an identity, and the negligibility `hr`/`hs`, which is the
estimate.  With the estimate produced from the packet bound, only the representation is left. -/

/-- **`eq:sinc-upper` with the remainders discharged.**  The two-cluster limit for `𝒟_{n,k}`
from the representation and the packet bound, with no negligibility hypothesis. -/
theorem tendsto_edgeRatio_of_packet {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0)
    {Dnk : ℕ → ℂ → ℂ} {r s θ : ℕ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hθ : Tendsto (fun n : ℕ => (n : ℂ) * θ n) atTop (𝓝 L))
    (hDθ : ∀ n, Dnk n (θ n) = divSine (edgeProfileFn A Lg n) (θ n) + r n)
    (hD0 : ∀ n, Dnk n 0 = divSine (edgeProfileFn A Lg n) 0 + s n)
    {K q S : ℝ} {k ℓ : ℕ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hS : 0 < S)
    (hbase : ‖Complex.exp (Lg 0)‖ = S)
    (hrbd : ∀ n, ‖r n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ)))
    (hsbd : ∀ n, ‖s n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ))) :
    Tendsto (fun n : ℕ => Dnk n (θ n) / Dnk n 0) atTop (𝓝 (csinc L)) :=
  tendsto_edgeRatio_of_twoCluster hA hA0 hLg hL hθ hDθ hD0
    (tendsto_packet_rem_exp hq0 hq1 hℓ hK hS hbase hrbd)
    (tendsto_packet_rem_exp hq0 hq1 hℓ hK hS hbase hsbd)

/-- **The packet bound in the shape the negligibility consumes.**
`MixedRatio.norm_mixed_le_gap_mul_rootTerm` states its exponent as `ℓ * (n + k).toNat` with `n`
an integer; at a natural `n` that is `ℓ * (n + k)`.  The conversion is the only difference
between its conclusion and `tendsto_packet_rem`'s hypothesis. -/
theorem packet_bound_of_mixed {K q S : ℝ} {k ℓ : ℕ} {r : ℕ → ℂ}
    (hbd : ∀ n : ℕ, ‖r n‖ ≤ K * q ^ (ℓ * ((n : ℤ) + (k : ℤ)).toNat) * S ^ (-(n : ℤ) - (k : ℤ))) :
    ∀ n : ℕ, ‖r n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ)) := by
  intro n
  have hcast : ((n : ℤ) + (k : ℤ)).toNat = n + k := by omega
  simpa [hcast] using hbd n

/-! ### The two-cluster representation

`hDθ` and `hD0` say the paper's `𝒟_{n,k}` is the two-cluster head plus a remainder.  The head is
a two-branch sum, and `TwoCluster.two_cluster_eq_divSine` turns exactly that sum into the
`divSine` the model is written with — so once the profile is identified as `Φ(z) = iz·𝒜(z)·P(z)`,
which is `amplitude_mul_eq`'s `A = iθ𝒜_+` together with `P = e^{-n Lg}`, the representation is
a rewrite of the expansion rather than a new statement.

At the edge the two branches coincide and the sum degenerates, so `hD0` is the derivative form
`divSine Φ 0 = -2i Φ'(0)` instead; that is `divSine_zero`. -/

/-- **The two-cluster representation off the edge.** -/
theorem twoCluster_repr {A Lg Amp P : ℂ → ℂ} {Dnk : ℕ → ℂ → ℂ} {r : ℕ → ℂ} {θ : ℕ → ℂ} {n : ℕ}
    (hθ : θ n ≠ 0)
    (hprof : ∀ z, edgeProfileFn A Lg n z = Complex.I * z * Amp z * P z)
    (hexp : Dnk n (θ n) = Amp (θ n) * P (θ n) + Amp (-(θ n)) * P (-(θ n)) + r n) :
    Dnk n (θ n) = divSine (edgeProfileFn A Lg n) (θ n) + r n := by
  have hfun : (fun z => Complex.I * z * Amp z * P z) = edgeProfileFn A Lg n :=
    (funext hprof).symm
  rw [hexp, two_cluster_eq_divSine Amp P hθ, hfun]

/-- **The two-cluster representation at the edge**, where the two branches coincide and the
head is the derivative form. -/
theorem twoCluster_repr_zero {A Lg : ℂ → ℂ} {Dnk : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {n : ℕ}
    (h0 : Dnk n 0 = -2 * Complex.I * deriv (edgeProfileFn A Lg n) 0 + s n) :
    Dnk n 0 = divSine (edgeProfileFn A Lg n) 0 + s n := by
  rw [h0, divSine_zero]

/-- **`eq:sinc-upper` for `𝒟_{n,k}` from the expansion and the packet bound.**  Both the
representation and the estimate are now produced: the representation from the two-cluster
expansion through `two_cluster_eq_divSine`, the estimate from the packet bound.  What the
statement asks for is the expansion itself and the profile identification. -/
theorem tendsto_edgeRatio_of_expansion {A Lg Amp P : ℂ → ℂ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0)
    {Dnk : ℕ → ℂ → ℂ} {r s θ : ℕ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hθne : ∀ n, θ n ≠ 0)
    (hθ : Tendsto (fun n : ℕ => (n : ℂ) * θ n) atTop (𝓝 L))
    (hprof : ∀ n z, edgeProfileFn A Lg n z = Complex.I * z * Amp z * P z)
    (hexp : ∀ n, Dnk n (θ n) = Amp (θ n) * P (θ n) + Amp (-(θ n)) * P (-(θ n)) + r n)
    (hexp0 : ∀ n, Dnk n 0 = -2 * Complex.I * deriv (edgeProfileFn A Lg n) 0 + s n)
    {K q S : ℝ} {k ℓ : ℕ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hS : 0 < S)
    (hbase : ‖Complex.exp (Lg 0)‖ = S)
    (hrbd : ∀ n, ‖r n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ)))
    (hsbd : ∀ n, ‖s n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ))) :
    Tendsto (fun n : ℕ => Dnk n (θ n) / Dnk n 0) atTop (𝓝 (csinc L)) :=
  tendsto_edgeRatio_of_packet hA hA0 hLg hL hθ
    (fun n => twoCluster_repr (hθne n) (hprof n) (hexp n))
    (fun n => twoCluster_repr_zero (hexp0 n))
    hq0 hq1 hℓ hK hS hbase hrbd hsbd

/-! ### Non-vacuity

The hypotheses are satisfiable: a remainder that is identically zero satisfies the bound for
any admissible constants, and the base identification holds for `Lg 0 = 0` with `S = 1`. -/

theorem tendsto_packet_rem_zero {Lg : ℂ → ℂ} (hbase : ‖Complex.exp (Lg 0)‖ = 1) :
    Tendsto (fun n : ℕ => (0 : ℂ) / ((n : ℂ) * Complex.exp (-((n : ℂ) * Lg 0)))) atTop (𝓝 0) :=
  tendsto_packet_rem_exp (q := 1 / 2) (K := 1) (k := 0) (ℓ := 1) (by norm_num) (by norm_num)
    le_rfl (by norm_num) one_pos hbase (fun _ => by simp)

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.norm_le_geometric_of_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_le_geometric_of_packet

/-- info: 'EdreiClass.tendsto_packet_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_packet_rem

/-- info: 'EdreiClass.tendsto_packet_rem_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_packet_rem_exp

/-- info: 'EdreiClass.tendsto_edgeRatio_of_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_edgeRatio_of_packet

/-- info: 'EdreiClass.twoCluster_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoCluster_repr

/-- info: 'EdreiClass.packet_bound_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packet_bound_of_mixed

/-- info: 'EdreiClass.tendsto_edgeRatio_of_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_edgeRatio_of_expansion

end EdreiClass
