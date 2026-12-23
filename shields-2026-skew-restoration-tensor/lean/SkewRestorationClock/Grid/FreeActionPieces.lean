/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionPieces.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionLine
import SkewRestorationClock.Strip.Terminal
import SkewRestorationClock.Compensation.Comp2Caps
import SkewRestorationClock.Compensation.Comp2WeakSquare

/-!
# Pieces of the line condition at a free head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`) and «Calibration on the pitch grid» (`eq:two-frames`).

* `dlog_terminal_of_monic_zero`: the logarithmic derivative of the strip signal on the last head
  (`Strip.dlog_terminal`, "even at its terminal by the vanishing correction and fixed monic") is that of the
  trial `T = γ l(z^p)` when the monic `χ_A(c) = [z^M] c l` vanishes.
* `eqTwoFrames_of_incl`: `eq:two-frames` (`A + B - A' - B' = α E_0`) from the four inclusions of `lem:include`
  between the initial heads of the two originals and the neutral heads, the common initial sums and the star
  duality of the neutral choices (`Compensation.two_frames_of_caps`, `initialCap_of_include`).
* `exists_padded_of_lists`: a padded inverse of `mulMat w jtSeries` with the flags given by two lists of `ℕ`
  below `w + 1` of equal cardinality with `rows ≤ cols` at every prefix (`exists_padded_of_counts`).
* `scalar_ne_zero_of_flags_ne`: two padded inverses of one matrix with different flags whose gauged
  projections differ by `d • E` have `d ≠ 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Compensation
  SkewRestorationClock.Strip SkewRestorationClock.Words PowerSeries

/-- **With a vanishing monic the logarithmic derivative on the last head is that of the trial.** -/
theorem dlog_terminal_of_monic_zero {ω : MarkedInner} {s t p : ℕ} {A R : Diagram} {M N : ℕ}
    {l c : LambdaField⟦X⟧} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s)
        (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0)
    (D : Ribbon.DerOn LambdaField) {f : LambdaField⟦X⟧}
    (hDσ : D (coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) = 0)
    (hDχ : D (coeff M (c * l)) = 0)
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hfs : ∀ n, n < p → coeff n f = 0) (hmon : coeff M (c * l) = 0) :
    ∀ n, n ≤ M * p + ω.width →
      coeff n ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
        coeff n ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
            serD D (diagU (ω.compose R) * gridExpand p l)) := by
  intro n hn
  have h := Strip.dlog_terminal hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM D hDσ
    hDχ hDH hfs n hn
  rw [h, hmon]
  simp

/-- **`eq:two-frames` from the inclusions of `lem:include`.**  `LA`, `LJ` are the initial head boards of the
two reads of one original, `LA'`, `LJ'` those of the other; `LB`, `LC` the neutral choice and its turn through
`K`, `LB'`, `LC'` through `E`; the heads are the projections with the gauge of the initial board. -/
theorem eqTwoFrames_of_incl {K : Type*} [Field K] {w : ℕ} {H W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    {LA LJ LA' LJ' LB LC LB' LC' : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {CA IA CJ IJ CA' IA' CJ' IJ' CB IB CC IC CB' IB' CC' IC' : Finset (Fin (w + 1))}
    (hA : IsPaddedInverse (mulMat w H) LA CA IA) (hJ : IsPaddedInverse (mulMat w H) LJ CJ IJ)
    (hA' : IsPaddedInverse (mulMat w H) LA' CA' IA') (hJ' : IsPaddedInverse (mulMat w H) LJ' CJ' IJ')
    (hB : IsPaddedInverse (mulMat w H) LB CB IB) (hC : IsPaddedInverse (mulMat w H) LC CC IC)
    (hB' : IsPaddedInverse (mulMat w H) LB' CB' IB') (hC' : IsPaddedInverse (mulMat w H) LC' CC' IC')
    (iA : IA ⊆ IB ∧ CB ⊆ insert 0 CA) (iJ : IJ ⊆ IC ∧ CC ⊆ insert 0 CJ)
    (iA' : IA' ⊆ IB' ∧ CB' ⊆ insert 0 CA') (iJ' : IJ' ⊆ IC' ∧ CC' ⊆ insert 0 CJ')
    (h0A : 0 ∉ CA) (h0J : 0 ∉ CJ) (h0A' : 0 ∉ CA') (h0J' : 0 ∉ CJ')
    (hsum : projOpOf LA H (unitU w LA H) + projOpOf LJ H (unitU w LJ H) =
      projOpOf LA' H (unitU w LA' H) + projOpOf LJ' H (unitU w LJ' H))
    (hBA : projOpOf LC H (unitU w LJ H) = adj (gram w W) (projOpOf LB H (unitU w LA H)))
    (hBA' : projOpOf LC' H (unitU w LJ' H) = adj (gram w W) (projOpOf LB' H (unitU w LA' H))) :
    ∃ α : K, projOpOf LB H (unitU w LA H) + projOpOf LC H (unitU w LJ H) -
      projOpOf LB' H (unitU w LA' H) - projOpOf LC' H (unitU w LJ' H) = α • E0 w W :=
  two_frames_of_caps hW _ _ _ _ _ _ _ _ hBA hBA' hsum
    (initialCap_of_include hA hB iA.1 iA.2 h0A) (initialCap_of_include hJ hC iJ.1 iJ.2 h0J)
    (initialCap_of_include hA' hB' iA'.1 iA'.2 h0A') (initialCap_of_include hJ' hC' iJ'.1 iJ'.2 h0J')

/-- **A padded inverse of `mulMat w jtSeries` with prescribed flag lists.**  `R` (rows), `C` (columns) are
subsets of `[0, w]` of equal cardinality with `#(R ∩ [0, x]) ≤ #(C ∩ [0, x])` for every `x`. -/
theorem exists_padded_of_lists {w : ℕ} {R C : Finset ℕ} (hR : ∀ r ∈ R, r < w + 1)
    (hC : ∀ c ∈ C, c < w + 1) (hcard : C.card = R.card)
    (hfeas : ∀ x : ℕ, (R.filter fun r => r ≤ x).card ≤ (C.filter fun c => c ≤ x).card) :
    ∃ L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ C)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ R) := by
  have e : ∀ S : Finset ℕ, (∀ s ∈ S, s < w + 1) →
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ S).map Fin.valEmbedding = S := by
    intro S hS
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, hS x hx⟩, hx, rfl⟩
  have ec : ∀ (S : Finset ℕ) (hS : ∀ s ∈ S, s < w + 1) (x : ℕ),
      (((Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ S).filter
        fun c : Fin (w + 1) => (c : ℕ) ≤ x).card) = (S.filter fun c => c ≤ x).card := by
    intro S hS x
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ⟨ha, hax⟩, rfl⟩; exact ⟨ha, hax⟩
    · rintro ⟨hy, hyx⟩; exact ⟨⟨y, hS y hy⟩, ⟨hy, hyx⟩, rfl⟩
  refine exists_padded_of_counts _ _ ?_ ?_
  · rw [← Finset.card_map Fin.valEmbedding, ← Finset.card_map Fin.valEmbedding (s := Finset.univ.filter
      fun r : Fin (w + 1) => (r : ℕ) ∈ R), e C hC, e R hR]; exact hcard
  · intro x
    rw [ec R hR x, ec C hC x]
    exact hfeas x

/-- **The scalar between two natives is nonzero when their flags differ.** -/
theorem scalar_ne_zero_of_flags_ne {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {M L₀ L₁ Gl Gr Gl' Gr' E : Matrix n n K} {C₀ I₀ C₁ I₁ : Finset n} {d : K}
    (hGl : Gl' * Gl = 1) (hGr : Gr * Gr' = 1) (h₀ : IsPaddedInverse M L₀ C₀ I₀)
    (h₁ : IsPaddedInverse M L₁ C₁ I₁) (hne : C₀ ≠ C₁ ∨ I₀ ≠ I₁)
    (h10 : Gl * L₁ * Gr - Gl * L₀ * Gr = d • E) (hE : E ≠ 0) : d ≠ 0 := by
  intro hd
  subst hd
  rw [zero_smul, sub_eq_zero] at h10
  have e : ∀ Q : Matrix n n K, Gl' * (Gl * Q * Gr) * Gr' = Q := by
    intro Q
    calc Gl' * (Gl * Q * Gr) * Gr' = (Gl' * Gl) * Q * (Gr * Gr') := by
          simp only [Matrix.mul_assoc]
      _ = Q := by rw [hGl, hGr, Matrix.one_mul, Matrix.mul_one]
  have hL : L₁ = L₀ := by
    have := congrArg (fun Q => Gl' * Q * Gr') h10
    simp only [e] at this
    exact this
  subst hL
  rcases hne with h | h
  · apply h
    ext j
    have a := h₀.flags_left j
    have b := h₁.flags_left j
    rw [a] at b
    exact iff_of_ite_one b
  · apply h
    ext j
    have a := h₀.flags_right j
    have b := h₁.flags_right j
    rw [a] at b
    exact iff_of_ite_one b

end SkewRestorationClock.Grid
