/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PacketExtraction

/-!
# The bridge from the root-subset representation to the edge parametrization

`PacketExtraction.head_eq_two_add_rem` left one hypothesis, `hdom`: that the two dominant
`rootTerm`s are the two-branch values `𝒜_±(θ)·P(±θ)`.  That is the link between the root-subset
representation — where a term is a constant times the packet root product to the `-n-k` — and
the edge parametrization, where the model is an amplitude times `𝔯_+^{-n}`.

The link is an identity once the amplitude and the profile are read off the branch, which is how
`eq:edge-analytic` defines them: `Φ(θ) = A(θ)·𝔯_+(θ)^{-n}` with `A = iθ𝒜_+`.  Writing `Lg` for
the branch of `log 𝔯_+`, the packet root product **is** `e^{Lg θ}`, so

`c(θ)·(e^{Lg θ})^{-n-k} = (c(θ)·e^{-k·Lg θ})·e^{-n·Lg θ}`

splits the exponent into the amplitude and the profile.  That is `rootTerm_eq_amp_mul_profile`,
and it is `hdom`.  The `-θ` branch is the same identity at `-θ`, which is the sheet exchange
`𝔯_-(u) = 𝔯_+(-u)` written in the branch — the relation `edgeTheta` is built on.

`edgeProfileFn_eq` then discharges `hprof` on the same definitions, and
`head_eq_two_add_rem_of_branch` is `head_eq_two_add_rem` with `hdom` supplied rather than assumed.

Sorry-free.
-/

open Filter Topology

namespace EdreiClass

/-- The packet root product along the branch: `𝔯_+(θ) = e^{Lg θ}`. -/
noncomputable def branchProduct (Lg : ℂ → ℂ) (θ : ℂ) : ℂ := Complex.exp (Lg θ)

/-- The profile of `eq:edge-analytic`: `𝔯_+(θ)^{-n}`. -/
noncomputable def packetProfile (Lg : ℂ → ℂ) (n : ℕ) (θ : ℂ) : ℂ :=
  Complex.exp (-((n : ℂ) * Lg θ))

/-- The amplitude the root-subset factor induces: `𝒜(θ) = c(θ)·𝔯_+(θ)^{-k}`.

The factor `c` is a *function*, not a constant, and it carries a simple pole at the edge: the
root-subset constant of `MixedRatio.norm_rootTerm_eq` involves `symbolDeriv` at the packet
roots, and at the edge two roots collide so that derivative vanishes.  `amplitude_mul_eq` is the
statement that the pole cancels the zero of `iθ`, leaving `A = iθ𝒜` regular and nonvanishing —
which is what `tendsto_edgeRatio`'s `A 0 ≠ 0` needs.  A constant `c` would make `A 0 = 0` and the
whole instantiation vacuous. -/
noncomputable def packetAmp (c : ℂ → ℂ) (Lg : ℂ → ℂ) (k : ℕ) (θ : ℂ) : ℂ :=
  c θ * Complex.exp (-((k : ℂ) * Lg θ))

theorem branchProduct_ne_zero (Lg : ℂ → ℂ) (θ : ℂ) : branchProduct Lg θ ≠ 0 :=
  Complex.exp_ne_zero _

/-- The exponent splits: `(e^{Lg θ})^{-n-k} = e^{-k Lg θ}·e^{-n Lg θ}`. -/
theorem branchProduct_zpow (Lg : ℂ → ℂ) (n k : ℕ) (θ : ℂ) :
    branchProduct Lg θ ^ (-(n : ℤ) - (k : ℤ))
      = Complex.exp (-((k : ℂ) * Lg θ)) * Complex.exp (-((n : ℂ) * Lg θ)) := by
  rw [branchProduct, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **`hdom`.**  A root term whose packet product is the branch value is the two-branch value:
constant times `𝔯_+^{-n-k}` is amplitude times profile. -/
theorem rootTerm_eq_amp_mul_profile {c : ℂ → ℂ} {Lg : ℂ → ℂ} {n k : ℕ} {θ w : ℂ}
    (hw : w = c θ * branchProduct Lg θ ^ (-(n : ℤ) - (k : ℤ))) :
    w = packetAmp c Lg k θ * packetProfile Lg n θ := by
  rw [hw, branchProduct_zpow, packetAmp, packetProfile]
  ring

/-- **`hprof`, off the edge.**  The identity `A = iθ𝒜` holds only for `θ ≠ 0`: `𝒜` carries a
simple pole there, so `iθ𝒜` is the regular function `A` away from the edge and `A(0)` is its
continuation.  Stating it at all `z` would force `A 0 = i·0·𝒜(0) = 0` and make
`tendsto_edgeRatio`'s `A 0 ≠ 0` unsatisfiable — the instantiation would be vacuous. -/
theorem edgeProfileFn_eq_of_ne_zero {A : ℂ → ℂ} (c : ℂ → ℂ) (Lg : ℂ → ℂ) (n k : ℕ) {z : ℂ}
    (hz : z ≠ 0) (hA : ∀ w : ℂ, w ≠ 0 → A w = Complex.I * w * packetAmp c Lg k w) :
    edgeProfileFn A Lg n z
      = Complex.I * z * packetAmp c Lg k z * packetProfile Lg n z := by
  rw [edgeProfileFn, hA z hz, packetProfile]

/-- `divSine` at a nonzero argument reads the profile only at `±θ`, so agreement there suffices. -/
theorem divSine_congr_of_ne_zero {Φ Ψ : ℂ → ℂ} {θ : ℂ} (hθ : θ ≠ 0)
    (h1 : Φ θ = Ψ θ) (h2 : Φ (-θ) = Ψ (-θ)) : divSine Φ θ = divSine Ψ θ := by
  rw [divSine_of_ne_zero hθ, divSine_of_ne_zero hθ, h1, h2]

/-- **The head, with `hdom` discharged.**  Both dominant terms are given by the branch — the
second at `-θ`, which is the sheet exchange — so the two-branch form is produced rather than
assumed. -/
theorem head_eq_two_add_rem_of_branch {ι : Type*} [DecidableEq ι] (Sel : Finset ι) (f : ι → ℂ)
    {s₁ s₂ : ι} (h1 : s₁ ∈ Sel) (h2 : s₂ ∈ Sel) (hne : s₁ ≠ s₂)
    {c : ℂ → ℂ} {Lg : ℂ → ℂ} {n k : ℕ} {θ : ℂ}
    (hdom₁ : f s₁ = c θ * branchProduct Lg θ ^ (-(n : ℤ) - (k : ℤ)))
    (hdom₂ : f s₂ = c (-θ) * branchProduct Lg (-θ) ^ (-(n : ℤ) - (k : ℤ)))
    {K q S : ℝ} {m : ℕ}
    (hbd : ∀ s ∈ (Sel.erase s₁).erase s₂, ‖f s‖ ≤ K * q ^ m * S ^ (-(m : ℤ))) :
    ∃ rem : ℂ, (∑ s ∈ Sel, f s)
        = packetAmp c Lg k θ * packetProfile Lg n θ
          + packetAmp c Lg k (-θ) * packetProfile Lg n (-θ) + rem ∧
      ‖rem‖ ≤ (((Sel.erase s₁).erase s₂).card * K) * q ^ m * S ^ (-(m : ℤ)) :=
  head_eq_two_add_rem Sel f h1 h2 hne
    ⟨rootTerm_eq_amp_mul_profile hdom₁, rootTerm_eq_amp_mul_profile hdom₂⟩ hbd

/-- **The two-cluster representation, with `hdom` and `hprof` both discharged.**  What remains
in the type is the split of the Andréief integral into head and tail, which is
`Closures.torusIntegral_deform_split`, and the packet bound on the tail. -/
theorem twoCluster_repr_of_branch {A : ℂ → ℂ} {c : ℂ → ℂ} {Lg : ℂ → ℂ} {n k : ℕ}
    {Dnk : ℕ → ℂ → ℂ} {r : ℕ → ℂ} {θ : ℕ → ℂ}
    (hθ : θ n ≠ 0) (hA : ∀ w : ℂ, w ≠ 0 → A w = Complex.I * w * packetAmp c Lg k w)
    (hexp : Dnk n (θ n)
      = packetAmp c Lg k (θ n) * packetProfile Lg n (θ n)
        + packetAmp c Lg k (-(θ n)) * packetProfile Lg n (-(θ n)) + r n) :
    Dnk n (θ n) = divSine (edgeProfileFn A Lg n) (θ n) + r n := by
  have hfun : divSine (fun z => Complex.I * z * packetAmp c Lg k z * packetProfile Lg n z)
      (θ n) = divSine (edgeProfileFn A Lg n) (θ n) :=
    divSine_congr_of_ne_zero hθ
      (edgeProfileFn_eq_of_ne_zero c Lg n k hθ hA).symm
      (edgeProfileFn_eq_of_ne_zero c Lg n k (neg_ne_zero.mpr hθ) hA).symm
  rw [hexp, ← hfun, ← two_cluster_eq_divSine _ _ hθ]

/-! ### The chain, end to end

Everything `tendsto_edgeRatio_of_twoCluster` originally asked about `𝒟_{n,k}` is now produced:
the representation from the branch identity, the negligibility from the packet bound.  What the
statement takes is the Andréief data — the two dominant terms in branch form, the edge value, and
the packet bound on the remainders — and the derivative data of `A` and `Lg`. -/

/-- **`eq:sinc-upper` for `𝒟_{n,k}`, with the representation and the estimate both produced.** -/
theorem tendsto_edgeRatio_of_branch {A c Lg : ℂ → ℂ} {k : ℕ} {a' : ℂ}
    (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLg : HasDerivAt Lg Complex.I 0)
    (hAid : ∀ w : ℂ, w ≠ 0 → A w = Complex.I * w * packetAmp c Lg k w)
    {Dnk : ℕ → ℂ → ℂ} {r s θ : ℕ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hθne : ∀ n, θ n ≠ 0)
    (hθ : Tendsto (fun n : ℕ => (n : ℂ) * θ n) atTop (𝓝 L))
    (hexp : ∀ n, Dnk n (θ n)
      = packetAmp c Lg k (θ n) * packetProfile Lg n (θ n)
        + packetAmp c Lg k (-(θ n)) * packetProfile Lg n (-(θ n)) + r n)
    (hexp0 : ∀ n, Dnk n 0 = -2 * Complex.I * deriv (edgeProfileFn A Lg n) 0 + s n)
    {K q S : ℝ} {ℓ : ℕ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hS : 0 < S)
    (hbase : ‖Complex.exp (Lg 0)‖ = S)
    (hrbd : ∀ n, ‖r n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ)))
    (hsbd : ∀ n, ‖s n‖ ≤ K * q ^ (ℓ * (n + k)) * S ^ (-(n : ℤ) - (k : ℤ))) :
    Tendsto (fun n : ℕ => Dnk n (θ n) / Dnk n 0) atTop (𝓝 (csinc L)) :=
  tendsto_edgeRatio_of_packet hA hA0 hLg hL hθ
    (fun n => twoCluster_repr_of_branch (hθne n) hAid (hexp n))
    (fun n => twoCluster_repr_zero (hexp0 n))
    hq0 hq1 hℓ hK hS hbase hrbd hsbd

/-! ### Non-vacuity

The branch data is inhabited: `Lg = 0` gives `𝔯_+ ≡ 1`, amplitude `c` and profile `1`, and the
identity reads `c 0 = c 0 · 1`. -/

theorem rootTerm_eq_amp_mul_profile_trivial (c : ℂ → ℂ) (n k : ℕ) :
    c 0 = packetAmp c (fun _ => 0) k 0 * packetProfile (fun _ => 0) n 0 :=
  rootTerm_eq_amp_mul_profile (by simp [branchProduct])

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.branchProduct_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms branchProduct_zpow

/-- info: 'EdreiClass.rootTerm_eq_amp_mul_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rootTerm_eq_amp_mul_profile

/-- info: 'EdreiClass.edgeProfileFn_eq_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edgeProfileFn_eq_of_ne_zero

/-- info: 'EdreiClass.head_eq_two_add_rem_of_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms head_eq_two_add_rem_of_branch

/-- info: 'EdreiClass.twoCluster_repr_of_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoCluster_repr_of_branch

/-- info: 'EdreiClass.tendsto_edgeRatio_of_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_edgeRatio_of_branch

end EdreiClass
