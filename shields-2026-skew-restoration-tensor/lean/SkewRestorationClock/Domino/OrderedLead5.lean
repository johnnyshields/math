/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedLead5.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedLead4

/-!
# The leading system of `lem:ordered-step` as a statement about lists

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`).  At the reach `T` only the list `c = C_{-T}` is unknown; the leading term of
`eq:ordered-terms` (`s = h`, `t = T`) is `leadExpr`, in the lists `Θ = Z_{-h}`, `z = Z_{-T}`,
`bl = (B₀)_{-T}`, `c`.

* `sixTerm_lead`: the summand of `eq:ordered-terms` at `s = h`, `t = T` equals `leadExpr`.
* `LeadRegular`: **the abstract regularity statement** for such a system: lists on `ℤ` repeating
  modulo `p`, with the regularity, reflection and missing-end properties of the red and blue
  levels, the leading equations `leadExpr = G_n` at every input `0 ≤ j < p` (below the diagonal
  `j + n < T` both sides vanish), with `G_n` of period `p` repeating under `j ↦ j + q` off the
  excluded inputs, the active shifts generating `q ℤ/pℤ` and every active shift except possibly
  `p - q` at most `nmax`, force `c` to repeat under `j ↦ j + q` off the simultaneous class.
  It is stated as a `Prop`; the persistence arguments of `lem:ordered-step` (the one-ended class,
  the two-private classes, the diagonal class) prove it.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p q w : ℕ}

/-- The leading term of `eq:ordered-terms` (`s = h`, `t = T`) at `ℓ` and `j`, in the lists
`Θ = Z_{-h}`, `z = Z_{-T}`, `bl = (B₀)_{-T}` and `c = C_{-T}`, with `C̃ = C - Z`,
`C' = C - Z - B₀`. -/
def leadExpr {K : Type*} [CommRing K] (Θ z bl c : ℤ → K) (h T ℓ j : ℤ) : K :=
  Θ ℓ * c j + (c ℓ - z ℓ) * Θ j + Θ (j + ℓ - T) * (c ℓ - z ℓ - bl ℓ)
    - Θ ℓ * (c (j + ℓ - h) - z (j + ℓ - h)) - Θ (j + ℓ - T) * c j
    - (c (j + ℓ - h) - z (j + ℓ - h)) * Θ j

theorem sixTerm_lead (hp : 0 < p) (w : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0)
    (h T : ℕ) (ℓ j : ℤ) :
    sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂)
        (h : ℤ) (T : ℤ) ℓ j =
      leadExpr (Lv p (redMat S₁ S₂ S₃) h) (Lv p (redMat S₁ S₂ S₃) T)
        (Lv p (blueMat S₁ S₂ S₄) T) (Lv p (indOp S₁ S₁ S₂) T) h T ℓ j := by
  unfold sixTerm leadExpr
  rw [Lv_ct S₁ S₂ S₃ (T : ℤ) ℓ, Lv_ct S₁ S₂ S₃ (T : ℤ) (j + ℓ - h),
    Lv_cp hp w S₁ S₂ S₃ S₄ hPS (t := (T : ℤ)) (by positivity) ℓ]

/-- **The data of the leading system of `lem:ordered-step`**: lists on `ℤ` of period `p` (the
leading row list `Θ = Z_{-h}`, the levels `z = Z_{-T}`, `bl = (B₀)_{-T}`, the unknown `c = C_{-T}`),
their regularity, reflection and low zeros, the leading equations `leadExpr = G_n` at every input
`0 ≤ j < p` for the shifts `n ≤ nmax` with `h + n < p` (`G_n` of period `p`, repeating under
`j ↦ j + q` at the good inputs), and the shift data: the active shifts `x ≤ nmax` generate
`q ℤ/pℤ` together with `p`, every active shift has `x + h < p`, every active shift above `nmax`
is `p - q`, `h + q < p`, and the auxiliary shifts `n < q` satisfy `n ≤ nmax`.

This list-level system replaces the paragraphs of `lem:ordered-step` from "Take `ℓ = h + n`" to
"This proves the descending step": the paper works with the levels of `Z`, `C`, `C̃`, `C'` and the
sums `eq:ordered-terms`; here `Θ`, `z`, `bl`, `c` are the lists of `Z_{-h}`, `Z_{-T}`, `(B₀)_{-T}`,
`C_{-T}`, and the higher-reach terms are absorbed in `G_n`.  Facts the paper's argument uses and
the structure does not list (the least period of `β`, the disjoint Fourier supports of `α` and `β`,
the reflection law `θ_x = -θ_{w-h-x}`) are not needed: `LeadData.classA`, `classB`, `classC` prove
the regularity of `c` from the fields above, and `leadData_witness_nontrivial` is a satisfying
instance with `c ≠ 0`. -/
structure LeadData (K : Type*) [Field K] (p q w h T nmax : ℕ) (Θ z bl c : ℤ → K) : Prop where
  hp : 0 < p
  hqp : q ∣ p
  hq2 : 2 < q
  hqlt : q < p
  hh : h < p
  hT : T < p
  hw : w < p
  hhw : (h : ℤ) ≡ w [ZMOD q]
  hΘp : ∀ y, Θ (y + p) = Θ y
  hzp : ∀ y, z (y + p) = z y
  hblp : ∀ y, bl (y + p) = bl y
  hcp : ∀ y, c (y + p) = c y
  hΘreg : ∀ y : ℤ, ¬ y ≡ (w : ℤ) [ZMOD q] → Θ (y + q) = Θ y
  hzreg : ∀ y : ℤ, ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ T [ZMOD q]) → z (y + q) = z y
  hblreg : ∀ y : ℤ, ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ T [ZMOD q]) → bl (y + q) = bl y
  hΘrefl : ∀ a b : ℤ, a + b ≡ (w : ℤ) + h [ZMOD p] → Θ a = - Θ b
  hzrefl : ∀ a b : ℤ, a + b ≡ (w : ℤ) + T [ZMOD p] → z a = - z b
  hblrefl : ∀ a b : ℤ, a + b ≡ (w : ℤ) + T [ZMOD p] → bl a = - bl b
  hΘlow : ∀ y : ℤ, y % (p : ℤ) < h → Θ y = 0
  hzlow : ∀ y : ℤ, y % (p : ℤ) < T → z y = 0
  hbllow : ∀ y : ℤ, y % (p : ℤ) < T → bl y = 0
  hclow : ∀ y : ℤ, y % (p : ℤ) < T → c y = 0
  hhq : h + q < p
  hqn : q ≤ nmax
  eq : ∀ n : ℕ, n ≤ nmax → h + n < p →
    ∃ G : ℤ → K, (∀ y, G (y + p) = G y) ∧
      (∀ j : ℕ, j < p → leadExpr Θ z bl c (h : ℤ) (T : ℤ) ((h : ℤ) + n) (j : ℤ) = G j) ∧
      (∀ j : ℤ, ¬ ((j : ZMod q) = w ∧ (T : ZMod q) = w) →
        ¬ ((j : ZMod q) = w ∧ ((j + n - T : ℤ) : ZMod q) = 0) → G (j + q) = G j)
  gen : (open Classical in
      (insert p ((Finset.Ioo 0 p).filter fun x =>
        x ≤ nmax ∧ q ∣ x ∧ Θ ((h : ℤ) + x) ≠ 0)).gcd id = q)
  shift : ∀ x : ℕ, 0 < x → x < p → q ∣ x → Θ ((h : ℤ) + x) ≠ 0 → x + h < p
  unav : ∀ x : ℕ, 0 < x → x < p → q ∣ x → Θ ((h : ℤ) + x) ≠ 0 → x ≤ nmax ∨ x + q = p

/-- **The abstract regularity statement of `lem:ordered-step`**: the unknown list `c` repeats under
`j ↦ j + q` off the simultaneous class. -/
def LeadRegular : Prop :=
  ∀ (p q w h T nmax : ℕ) (Θ z bl c : ℤ → LambdaField),
    LeadData LambdaField p q w h T nmax Θ z bl c →
    ∀ y : ℤ, ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ T [ZMOD q]) → c (y + q) = c y

end SkewRestorationClock.Domino
