/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateUnalignedPhase
import SkewGluing.RowInner

/-! The two actual head ports and the first unmatched solved coefficient. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Coefficient SkewExistenceAyb.ForceInputs SkewExistenceAyb.Forces
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- The support bit in a labelled residue; `X` uses `1-wordX`. -/
abbrev headPortBit (A : Diagram) := SkewRestorationClock.Words.support (wordX A) (wordY A)

private theorem headBit_reflect {A : Diagram} (hA : IsConnectedSkew A) (l : Label)
    {k : ℕ} (fit : k ≤ span A) :
    headPortBit (rotate A) l.swap k = 1 - headPortBit A l (span A - k) := by
  cases l <;> simp only [headPortBit, Label.swap, SkewRestorationClock.Words.support,
    wordY_rotate hA fit, wordX_rotate hA fit, sub_sub_cancel]

/-- Actual initial head versus the turn of the actual terminal head.
Exactly two labelled slots change relative to complement-swap. In the
following private piece there are no port slots, and the coordinates
reflect inside that piece. -/
theorem final_unaligned_head_actual_ports {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) :
    let c := χ.ω.width
    ∃ pY pX : Label × ℕ, pY ≠ pX ∧ pY.2 ≤ c ∧ pX.2 ≤ c ∧
      (∀ (l : Label) (k : ℕ), k ≤ c →
        headPortBit P l k + headPortBit Zs l.swap (c - k) =
          1 + if (l, k) = pY ∨ (l, k) = pX then 1 else 0) ∧
      (∀ k, c < k → k < f → wordX Zs k = wordY P (f + c - k) ∧
        wordY Zs k = wordX P (f + c - k)) ∧
      (χ.ω.case = .a → pY.1 = .Y ∧ pX.1 = .X) ∧
      (wordX P c = 1 ↔ (Label.X, c) ≠ pY ∧ (Label.X, c) ≠ pX) ∧
      (wordX Zs c = 1 ↔ (Label.Y, 0) ≠ pY ∧ (Label.Y, 0) ≠ pX) := by
  classical
  dsimp only
  let c := χ.ω.width
  let J := span χ.D
  let Z := rotate Zs
  let hZ := isConnectedSkew_rotate C.right
  let H : Coequal P Z D := (cap_input C).1
  obtain ⟨v, pY, pX, vf, _, J2, _, wc, Fr, ca, _⟩ := exists_frame pitch data.legalLeft data.leftChart data.pitch
  have cv : c = v := wc
  subst v
  have ds : D = J * f + c := data.capSpan
  have Jf : 2 * f ≤ J * f := Nat.mul_le_mul_right f J2
  have hf : 0 < f := by omega
  obtain ⟨spP, hP, pp, fixP⟩ := Fr.comp χ.D data.legalLeft.1 rfl
  obtain ⟨spZ, hT, zp, fixZ⟩ := Fr.comp χ'.D data.legalRight.1 data.outerSpan
  change span (χ.ω.compose χ.D) = J * f + c at spP
  change span (χ.ω.compose χ'.D) = J * f + c at spZ
  have J' : J = span χ'.D := data.outerSpan.symm
  have direct : IsTranslate (χ.ω.compose χ'.D) Z := by rw [← data.sameInner]; exact data.rightChart
  have pbit (l : Label) (k : ℕ) (fit : k ≤ D) :
      headPortBit P l k = headPortBit (χ.ω.compose χ.D) l k := by
    have vk : k ≤ span (χ.ω.compose χ.D) := by omega
    obtain ⟨a, b⟩ := words_of_isTranslate hP data.leftChart vk
    cases l <;> simp only [headPortBit, SkewRestorationClock.Words.support, a, b]
  have zbit (l : Label) (k : ℕ) (fit : k ≤ D) :
      headPortBit Z l k = headPortBit (χ.ω.compose χ'.D) l k := by
    have vk : k ≤ span (χ.ω.compose χ'.D) := by omega
    obtain ⟨a, b⟩ := words_of_isTranslate hT direct vk
    cases l <;> simp only [headPortBit, SkewRestorationClock.Words.support, a, b]
  have head (l : Label) (k : ℕ) (kc : k ≤ c) :
      headPortBit P l k = headPortBit Z l (J * f + k) +
        if (l, k) = pY ∨ (l, k) = pX then 1 else 0 := by
    have kf : k < f := kc.trans_lt vf
    rw [pbit l k (by omega), zbit l _ (by omega)]
    have p0 := pp 0 (Nat.zero_le _)
    have pend := zp J le_rfl
    by_cases hy : (l, k) = pY
    · rw [ite_eq_left (Or.inl hy)]
      subst pY
      have e₁ : headPortBit (χ.ω.compose χ.D) l k = 1 := by
        have yy : headPortBit χ.D .Y 0 = 1 := wordY_zero _
        simpa only [Nat.zero_mul, zero_add] using p0.1.trans yy
      have e₂ : headPortBit (χ.ω.compose χ'.D) l (J * f + k) = 0 := by
        exact pend.1.trans (by change wordY χ'.D J = 0; rw [J']; exact wordY_span data.legalRight.1)
      rw [e₁, e₂, zero_add]
    · by_cases hx : (l, k) = pX
      · rw [ite_eq_left (Or.inr hx)]
        subst pX
        have e₁ : headPortBit (χ.ω.compose χ.D) l k = 1 := by
          simpa only [Nat.zero_mul, zero_add, SkewRestorationClock.Words.support, wordX_zero, sub_zero] using p0.2
        have e₂ : headPortBit (χ.ω.compose χ'.D) l (J * f + k) = 0 := by
          exact pend.2.trans (by
            change 1 - wordX χ'.D J = 0
            rw [J', wordX_span data.legalRight.1, sub_self])
        rw [e₁, e₂, zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨hy,hx⟩), add_zero]
        have kmod : k % f = k := Nat.mod_eq_of_lt kf
        have km : (J * f + k) % f = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, kmod]
        have fk : J * f + k ≤ span χ.D * f + χ.ω.width := by change J * f + k ≤ J * f + c; omega
        have kk : k ≤ span χ.D * f + χ.ω.width := by change k ≤ J * f + c; omega
        exact (fixP l k kf hy hx k kk kmod).1.trans (fixZ l k kf hy hx _ fk km).1.symm
  have turn (l : Label) (k : ℕ) (fit : k ≤ D) :
      headPortBit Zs l.swap k = 1 - headPortBit Z l (D - k) := by
    have e := headBit_reflect hZ l (show k ≤ span Z by rwa [H.span_right])
    have sz : span (rotate Zs) = D := H.span_right
    rw [rotate_rotate, sz] at e
    exact e
  have heads (l : Label) (k : ℕ) (kc : k ≤ c) :
      headPortBit P l k + headPortBit Zs l.swap (c - k) =
        1 + if (l, k) = pY ∨ (l, k) = pX then 1 else 0 := by
    rw [turn l _ (by omega), show D - (c - k) = J * f + k by omega, head l k kc]
    ring
  refine ⟨pY, pX, Fr.ne, Fr.leY, Fr.leX, heads, ?_, ca, ?_, ?_⟩
  · intro k kc kf
    let r := f + c - k
    have rf : r < f := by dsimp [r]; omega
    have rc : c < r := by dsimp [r]; omega
    have privateEq (l : Label) : headPortBit Z l (D - k) = headPortBit P l r := by
      have offY : (l, r) ≠ pY := fun e => by have h := congrArg Prod.snd e; have := Fr.leY; omega
      have offX : (l, r) ≠ pX := fun e => by have h := congrArg Prod.snd e; have := Fr.leX; omega
      have dk : D - k = (J - 1) * f + r := by
        rw [Nat.sub_mul, Nat.one_mul]
        dsimp [r]
        omega
      have dkmod : (D - k) % f = r := by
        rw [dk, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rf]
      have dkfit : D - k ≤ span χ.D * f + χ.ω.width := by change D - k ≤ J * f + c; omega
      exact (zbit l _ (by omega)).trans (fixZ l r rf offY offX _ dkfit dkmod).1
    have e1 := turn .Y k (by omega)
    have e2 := turn .X k (by omega)
    rw [privateEq] at e1 e2
    change 1 - wordX Zs k = 1 - wordY P r at e1
    change wordY Zs k = 1 - (1 - wordX P r) at e2
    change wordX Zs k = wordY P r ∧ wordY Zs k = wordX P r
    exact ⟨by omega, by omega⟩
  · change wordX P c = 1 ↔ (Label.X, c) ≠ pY ∧ (Label.X, c) ≠ pX
    have e := heads .X c le_rfl
    change (1 - wordX P c) + wordY Zs (c - c) = _ at e
    rw [Nat.sub_self, wordY_zero] at e
    by_cases h : (Label.X, c) = pY ∨ (Label.X, c) = pX
    · rw [ite_eq_left h] at e
      rw [← not_or]
      simp [h, show wordX P c = 0 by omega]
    · rw [ite_eq_right h] at e
      rw [← not_or]
      simp [h, show wordX P c = 1 by omega]
  · change wordX Zs c = 1 ↔ (Label.Y, 0) ≠ pY ∧ (Label.Y, 0) ≠ pX
    have e := heads .Y 0 (Nat.zero_le _)
    change wordY P 0 + (1 - wordX Zs (c - 0)) = _ at e
    rw [wordY_zero, Nat.sub_zero] at e
    by_cases h : (Label.Y, 0) = pY ∨ (Label.Y, 0) = pX
    · rw [ite_eq_left h] at e
      rw [← not_or]
      simp [h, show wordX Zs c = 0 by omega]
    · rw [ite_eq_right h] at e
      rw [← not_or]
      simp [h, show wordX Zs c = 1 by omega]

private theorem weak_inverse_column_zero {n : ℕ} (M : WeakMask n) (j : Fin (n + 1)) :
    (fun x => M.inverse x j) = 0 ↔ j ∉ M.P := by
  constructor
  · intro e jp
    have right := M.isPaddedInverse.right j jp j jp
    rw [ite_eq_left rfl, Matrix.mul_apply, sum_eq_zero] at right
    · exact zero_ne_one right
    · intro x _
      have h := congrFun e x
      change M.inverse x j = 0 at h
      rw [h, mul_zero]
  · intro jp
    funext x
    change M.inverse x j = 0
    by_contra h
    exact jp (M.isPaddedInverse.support _ _ h).2

private theorem private_reverse_inverse {m : ℕ} (B B' : WeakMask m)
    (input : ∀ k, k ∈ B'.S ↔ k.rev ∈ B.P) (test : ∀ k, k ∈ B'.P ↔ k.rev ∈ B.S) :
    ∀ x y, B'.inverse x y = B.inverse y.rev x.rev := by
  classical
  let K := B.inverseᵀ.submatrix Fin.rev Fin.rev
  have heat (x y : Fin (m + 1)) : heatSquare m x.rev y.rev = heatSquare m y x := by
    rw [heatSquare_apply, heatSquare_apply, Fin.val_rev, Fin.val_rev]
    have := x.isLt
    have := y.isLt
    congr 2
    omega
  have KL (x y : Fin (m + 1)) : (K * heatSquare m) x y =
      (heatSquare m * B.inverse) y.rev x.rev := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun q => ?_
    change B.inverse q.rev x.rev * heatSquare m q y = heatSquare m y.rev q.rev * B.inverse q.rev x.rev
    rw [heat, mul_comm]
  have KR (x y : Fin (m + 1)) : (heatSquare m * K) x y =
      (B.inverse * heatSquare m) y.rev x.rev := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun q => ?_
    change heatSquare m x q * B.inverse y.rev q.rev = B.inverse y.rev q.rev * heatSquare m q.rev x.rev
    rw [heat, mul_comm]
  have ih : IsPaddedInverse (heatSquare m) B'.S B'.P K := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y nz
      have s := B.isPaddedInverse.support _ _ nz
      exact ⟨(input x).mpr s.2, (test y).mpr s.1⟩
    · intro x hx y hy
      rw [KL, B.isPaddedInverse.right _ ((input y).mp hy) _ ((input x).mp hx)]
      simp only [Fin.rev_inj, eq_comm]
    · intro x hx y hy
      rw [KR, B.isPaddedInverse.left _ ((test y).mp hy) _ ((test x).mp hx)]
      simp only [Fin.rev_inj, eq_comm]
  intro x y
  have e := B'.eq_inverse ih
  exact (congrFun (congrFun e x) y).symm

private theorem private_seats {P Zs : Diagram} {f c m : ℕ}
    (B B' : WeakMask m) (em : m = f - c - 2)
    (cfit : c + 2 ≤ f) (fP : f - 1 ≤ span P) (fZ : f - 1 ≤ span Zs)
    (BS : B.S = gapS P (c + 1) m) (BP : B.P = gapP P (c + 1) m)
    (QS : B'.S = gapS Zs (c + 1) m) (QP : B'.P = gapP Zs (c + 1) m)
    (priv : ∀ k, c < k → k < f → wordX Zs k = wordY P (f + c - k) ∧
      wordY Zs k = wordX P (f + c - k)) :
    (∀ x, x ∈ B'.S ↔ x.rev ∈ B.P) ∧ (∀ x, x ∈ B'.P ↔ x.rev ∈ B.S) := by
  constructor <;> intro x
  all_goals
    have xx := x.isLt
    have xr := x.rev.isLt
    have vf : c + 1 + x.val < f := by omega
    have rf : c + 1 + x.rev.val < f := by omega
    have er : f + c - (c + 1 + x.val) = c + 1 + x.rev.val := by rw [Fin.val_rev]; omega
    obtain ⟨p, q⟩ := priv (c + 1 + x.val) (by omega) vf
    rw [er] at p q
    simp only [BS, BP, QS, QP, gapS, gapP, boundaryX, boundaryY, mem_filter, mem_univ, true_and,
      mem_range, p, q, show c + 1 + x.val < span Zs + 1 by omega,
      show c + 1 + x.rev.val < span P + 1 by omega]

/-- On the real cap masks the head's incident column is present exactly
at the indicated boundary port locations. The private inverse on the
opposed heading is an antidiagonal transpose, so its first column
reads the original *last row*, not the original first column. -/
theorem final_unaligned_head_inverse_ports {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z) :
    let c := χ.ω.width
    let w := c - 1
    let m := f - c - 2
    ∀ (M M' : WeakMask w) (B B' : WeakMask m),
      M.P = gapP P 1 w → M'.P = gapP Zs 1 w →
      B.S = gapS P (c + 1) m → B.P = gapP P (c + 1) m →
      B'.S = gapS Zs (c + 1) m → B'.P = gapP Zs (c + 1) m →
      ∃ pY pX : Label × ℕ, pY ≠ pX ∧ pY.2 ≤ c ∧ pX.2 ≤ c ∧
        ((fun x => M.inverse x (Fin.last w)) = 0 ↔ (Label.X, c) = pY ∨ (Label.X, c) = pX) ∧
        ((fun x => M'.inverse x (Fin.last w)) = 0 ↔ (Label.Y, 0) = pY ∨ (Label.Y, 0) = pX) ∧
        (∀ x y, B'.inverse x y = B.inverse y.rev x.rev) ∧
        (∀ x, B'.inverse x 0 = B.inverse (Fin.last m) x.rev) ∧
        ((fun x => B.inverse x 0) = 0 ↔ wordX P (c + 1) ≠ 1) ∧
        ((fun x => B'.inverse x 0) = 0 ↔ wordY P (f - 1) ≠ 1) := by
  classical
  dsimp only
  intro M M' B B' MP MQ BS BP QS QP
  let c := χ.ω.width
  let w := c - 1
  let m := f - c - 2
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have big := Nat.mul_le_mul_right f j2
  have fp : f - 1 ≤ span P := H.span_left.symm ▸ (by omega)
  have fz : f - 1 ≤ span Zs := H.span_right.symm ▸ (by omega)
  have cw : 1 + w = c := by have := data.headRoom; dsimp [w, c]; omega
  obtain ⟨pY, pX, ne, py, px, _, priv, _, pEnd, zEnd⟩ := final_unaligned_head_actual_ports C pitch data
  obtain ⟨si, se⟩ := private_seats B B' (rfl : m = f - c - 2) (by omega) fp fz BS BP QS QP priv
  have eq := private_reverse_inverse B B' si se
  have lastP : Fin.last w ∈ M.P ↔ wordX P c = 1 := by
    rw [MP]
    simp [gapP, boundaryX, cw, show c ≤ span P by omega]
  have lastZ : Fin.last w ∈ M'.P ↔ wordX Zs c = 1 := by
    rw [MQ]
    simp [gapP, boundaryX, cw, show c ≤ span Zs by omega]
  refine ⟨pY, pX, ne, py, px, ?_, ?_, eq, ?_, ?_, ?_⟩
  · rw [weak_inverse_column_zero, lastP, pEnd]
    by_cases h : (Label.X, χ.ω.width) = pY <;> simp [h]
  · rw [weak_inverse_column_zero, lastZ, zEnd]
    by_cases h : (Label.Y, 0) = pY <;> simp [h]
  · intro x
    rw [eq, Fin.rev_zero]
  · rw [weak_inverse_column_zero, BP]
    simp only [gapP, boundaryX, mem_filter, mem_univ, true_and, mem_range, Fin.val_zero, add_zero]
    simp only [show χ.ω.width + 1 < span P + 1 by omega, true_and]
  · rw [weak_inverse_column_zero, QP]
    have x := (priv (c + 1) (by omega) (by omega)).1
    rw [show f + c - (c + 1) = f - 1 by omega] at x
    change wordX Zs (χ.ω.width + 1) = wordY P (f - 1) at x
    simp only [gapP, boundaryX, mem_filter, mem_univ, true_and, mem_range, Fin.val_zero, add_zero]
    simp only [show χ.ω.width + 1 < span Zs + 1 by omega, true_and, x]

/-- The earlier weighted zero rows remove the final left normalization
from the first unresolved comparison. The term on the other heading is
the *actual* private solve transported by the ratio of the two left
units, not its turned row. Earlier rows do not evaluate the new solved
entry at `k`. -/
theorem final_unaligned_head_first_unmatched {w m : ℕ} (M M' : WeakMask w) (B B' : WeakMask m)
    {U U' : PowerSeries HField} (u0 : constantCoeff U' = 1) (k : Fin (m + 1))
    (older : ∀ q : Fin (m + 1), q < k → phaseHeadResponse M' B' U' q = phaseHeadResponse M B U q) :
    let past (M : WeakMask w) (U : PowerSeries HField) (q : Fin (m + 1)) :=
      ∑ x : Fin (w + 1), coeff (q.val + (w + 1 - x.val)) U⁻¹ * M.inverse x (Fin.last w)
    let x := B.inverse *ᵥ phaseHeadLoad M U
    let y := B'.inverse *ᵥ phaseHeadLoad M' U'
    phaseHeadResponse M' B' U' k - phaseHeadResponse M B U k =
      (toep m U' *ᵥ (past M U - past M' U')) k + (toep m (U' * U⁻¹) *ᵥ x) k - y k := by
  dsimp only
  let past (M : WeakMask w) (V : PowerSeries HField) (q : Fin (m + 1)) :=
    ∑ x : Fin (w + 1), coeff (q.val + (w + 1 - x.val)) V⁻¹ * M.inverse x (Fin.last w)
  let x := B.inverse *ᵥ phaseHeadLoad M U
  let y := B'.inverse *ᵥ phaseHeadLoad M' U'
  let ε := past M U - past M' U' + (toep m U⁻¹ *ᵥ x) - (toep m U'⁻¹ *ᵥ y)
  have read (q : Fin (m + 1)) : ε q = phaseHeadResponse M' B' U' q - phaseHeadResponse M B U q := by
    unfold phaseHeadResponse
    change _ = 0 - past M' U' q - (toep m U'⁻¹ *ᵥ y) q -
      (0 - past M U q - (toep m U⁻¹ *ᵥ x) q)
    simp only [ε, Pi.sub_apply, Pi.add_apply]
    ring
  have normalize : (toep m U' *ᵥ ε) k = ε k := by
    change (∑ q : Fin (m + 1), toep m U' k q * ε q) = ε k
    rw [sum_eq_single k]
    · rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, u0, one_mul]
    · intro q _ h
      rcases lt_or_gt_of_ne h with lo | hi
      · rw [read, older q lo, sub_self, mul_zero]
      · rw [toep, of_apply, ite_eq_right (not_le.mpr hi), zero_mul]
    · simp
  rw [← read, ← normalize]
  unfold ε
  have dx : toep m U' *ᵥ (toep m U⁻¹ *ᵥ x) = toep m (U' * U⁻¹) *ᵥ x := by
    rw [mulVec_mulVec, toep_mul]
  have dy : toep m U' *ᵥ (toep m U'⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, toep_mul, PowerSeries.mul_inv_cancel _ (u0 ▸ one_ne_zero), toep_one, one_mulVec]
  rw [mulVec_sub, mulVec_add, dx, dy, Pi.sub_apply, Pi.add_apply]

/-- When both head endpoints are non-tests the two head loads are no
longer independent unknowns: the head tapes are zero. The only first
unmatched value is the transported private solve at the measured row. -/
theorem final_unaligned_head_first_unmatched_without_head_tests {w m : ℕ}
    (M M' : WeakMask w) (B B' : WeakMask m) {U U' : PowerSeries HField}
    (u0 : constantCoeff U' = 1) (k : Fin (m + 1))
    (head : Fin.last w ∉ M.P) (head' : Fin.last w ∉ M'.P)
    (older : ∀ q : Fin (m + 1), q < k → phaseHeadResponse M' B' U' q = phaseHeadResponse M B U q) :
    let x := B.inverse *ᵥ phaseHeadLoad M U
    let y := B'.inverse *ᵥ phaseHeadLoad M' U'
    phaseHeadResponse M' B' U' k = phaseHeadResponse M B U k ↔
      y k = (toep m (U' * U⁻¹) *ᵥ x) k := by
  dsimp only
  have e := final_unaligned_head_first_unmatched M M' B B' u0 k older
  have zero (Q : WeakMask w) (h : Fin.last w ∉ Q.P) (V : PowerSeries HField) (q : Fin (m + 1)) :
      (∑ j : Fin (w + 1), coeff (q.val + (w + 1 - j.val)) V⁻¹ * Q.inverse j (Fin.last w)) = 0 := by
    exact sum_eq_zero fun j _ => by
      have z := congrFun ((weak_inverse_column_zero Q _).mpr h) j
      change Q.inverse j (Fin.last w) = 0 at z
      rw [z, mul_zero]
  have a : (fun q : Fin (m + 1) => ∑ j : Fin (w + 1),
      coeff (q.val + (w + 1 - j.val)) U⁻¹ * M.inverse j (Fin.last w)) = 0 :=
    funext (zero M head U)
  have b : (fun q : Fin (m + 1) => ∑ j : Fin (w + 1),
      coeff (q.val + (w + 1 - j.val)) U'⁻¹ * M'.inverse j (Fin.last w)) = 0 :=
    funext (zero M' head' U')
  dsimp only at e
  rw [a, b, sub_self, mulVec_zero, Pi.zero_apply, zero_add] at e
  rw [← sub_eq_zero, e, sub_eq_zero, eq_comm]

/-- No Euler response reaches a measured row if the head has no last
test and the following private block has no inputs through that row.
Later input and test sets can still differ. -/
private theorem no_head_no_prefix_inputs {w m : ℕ} (M : WeakMask w) (B : WeakMask m)
    (U : PowerSeries HField) (k : Fin (m + 1))
    (head : Fin.last w ∉ M.P) (inputs : ∀ q ≤ k, q ∉ B.S) :
    phaseHeadResponse M B U k = 0 := by
  have headZero := (weak_inverse_column_zero M (Fin.last w)).mpr head
  let x := B.inverse *ᵥ phaseHeadLoad M U
  have x0 (q : Fin (m + 1)) (qb : q ≤ k) : x q = 0 := by
    change (∑ j, B.inverse q j * phaseHeadLoad M U j) = 0
    apply sum_eq_zero
    intro j _
    have eq : B.inverse q j = 0 := by by_contra nz; exact inputs q qb (B.isPaddedInverse.support _ _ nz).1
    rw [eq, zero_mul]
  have after : (toep m U⁻¹ *ᵥ x) k = 0 := by
    change (∑ q, toep m U⁻¹ k q * x q) = 0
    apply sum_eq_zero
    intro q _
    by_cases h : q ≤ k
    · rw [x0 q h, mul_zero]
    · rw [toep, of_apply, ite_eq_right h, zero_mul]
  have before : (∑ q : Fin (w + 1), coeff (k.val + (w + 1 - q.val)) U⁻¹ * M.inverse q (Fin.last w)) = 0 :=
    sum_eq_zero fun q _ => by
      have h := congrFun headZero q
      change M.inverse q (Fin.last w) = 0 at h
      rw [h, mul_zero]
  unfold phaseHeadResponse
  rw [before, after, sub_zero, sub_zero]

/-- A genuine port-location subcase: neither head has its terminal test,
and the first `z` solves of the private block have no input on either
reading. The right absence is checked on the *last tests* of the
measured left private block. No equality of the two masks is used. -/
theorem final_unaligned_head_sparse_boundary {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (older : ∀ v < z, ∀ a, 0 < a → a + v < D → ent C.pair.turn.xM (a + v) (N - a) = -W v a)
    (pEnd : wordX P χ.ω.width = 0) (zEnd : wordX Zs χ.ω.width = 0)
    (privateBits : ∀ a < z, wordY P (χ.ω.width + 1 + a) = 0 ∧ wordX P (f - 1 - a) = 0) :
    ent C.pair.turn.xM z N = ent C.pair.turn.xM (χ.ω.width + z) (N - χ.ω.width) := by
  obtain ⟨M, M', B, B', k, kv, _, MP, _, MQ, BS, _, QS, _, response⟩ :=
    final_unaligned_phase_actual_responses C data z0 u0 below units older
  obtain ⟨_, _, _, _, _, _, priv, _, _, _⟩ := final_unaligned_head_actual_ports C pitch data
  have pp := data.privateRoom
  have gr := data.growth
  have sp := data.capSpan
  have jf := Nat.mul_le_mul_right f (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have hc := data.headRoom
  have Pno : Fin.last (χ.ω.width - 1) ∉ M.P := by
    rw [MP]
    have e : 1 + (χ.ω.width - 1) = χ.ω.width := by omega
    simp [gapP, boundaryX, e, pEnd]
  have Zno : Fin.last (χ.ω.width - 1) ∉ M'.P := by
    rw [MQ]
    have e : 1 + (χ.ω.width - 1) = χ.ω.width := by omega
    simp [gapP, boundaryX, e, zEnd]
  have a := no_head_no_prefix_inputs M B (uS C.left) k Pno
    (fun q h => by
      have qz : q.val < z := by have := Fin.le_def.mp h; omega
      rw [BS]
      simp [gapS, boundaryY, (privateBits q.val qz).1])
  have b := no_head_no_prefix_inputs M' B' (uS C.right) k Zno
    (fun q h => by
      have qz : q.val < z := by have := Fin.le_def.mp h; omega
      have ql := q.isLt
      have e := (priv (χ.ω.width + 1 + q.val) (by omega) (by omega)).2
      rw [show f + χ.ω.width - (χ.ω.width + 1 + q.val) = f - 1 - q.val by omega,
        (privateBits q.val qz).2] at e
      rw [QS]
      simp [gapS, boundaryY, e])
  rw [a, b, sub_self] at response
  exact (sub_eq_zero.mp response).symm

private theorem rowCells_private_bits {l k : ℕ} (k0 : 0 < k) (kl : k < l) :
    wordX (rowCells 0 (l : ℤ)) k = 0 ∧ wordY (rowCells 0 (l : ℤ)) k = 0 := by
  let A := rowCells 0 (l : ℤ)
  have sp : span A = l := by simp [A, span_rowCells]
  change wordX A k = 0 ∧ wordY A k = 0
  have lo : minContent A = 0 := minContent_rowCells (by omega)
  have dlo (b : ℤ) (b0 : 0 ≤ b) (bl : b < l) : diagLo A b = 0 := diagLo_rowCells b0 bl
  have dhi (b : ℤ) (b0 : 0 ≤ b) (bl : b < l) : diagHi A b = 0 := by
    have hb : b ∈ contents A := by
      change b ∈ contents (rowCells 0 (l : ℤ))
      rw [contents_rowCells]
      exact mem_Ico.mpr ⟨b0, bl⟩
    exact (mem_rowCells.mp (diagHi_mem hb)).1
  rw [wordX_internal (by omega) (by omega), wordY_internal (by omega) (by omega), lo, zero_add, bitA, bitB,
    dhi _ (by omega) (by omega), dhi _ (by omega) (by omega), dlo _ (by omega) (by omega), dlo _ (by omega) (by omega),
    sub_self]
  exact ⟨rfl, rfl⟩

/-- For the genuine horizontal row mark, the boundary-port subcase is
paid: both last-test columns vanish, and the actual private copies have
no supported inputs. This is a statement about a legal marked inner,
not an example fabricated from two equal masks. -/
theorem final_unaligned_head_row_mark_phase {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (R : RowShift)
    (rowMarkEq : χ.ω = rowMark R) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (older : ∀ v < z, ∀ a, 0 < a → a + v < D → ent C.pair.turn.xM (a + v) (N - a) = -W v a) :
    ent C.pair.turn.xM z N = ent C.pair.turn.xM (χ.ω.width + z) (N - χ.ω.width) := by
  let c := χ.ω.width
  have qeq : (R.q : ℤ) = f := by rw [← rowMark_period, ← rowMarkEq]; exact data.pitch
  have qf : R.q = f := by exact_mod_cast qeq
  have wc : R.w = c := by change R.w = χ.ω.width; rw [rowMarkEq, rowMark_width]
  have c0 : 0 < c := by have := data.headRoom; have := data.growth; omega
  have cf : c + z < f := by have := data.privateRoom; have := data.growth; omega
  have einner : χ.ω.E = rowCells 0 ((f + c : ℕ) : ℤ) := by
    rw [rowMarkEq]
    change rowCells 0 ((R.q : ℤ) + R.w) = _
    rw [qf, wc, Nat.cast_add]
  have ih : ∀ k, 0 < k → k < f + c → wordX χ.ω.E k = 0 ∧ wordY χ.ω.E k = 0 := by
    intro k hk kf
    rw [einner]
    exact rowCells_private_bits hk kf
  have pword (k : ℕ) (k0 : 0 < k) (kf : k < f) : wordX P k = 0 ∧ wordY P k = 0 := by
    obtain ⟨wx, wy⟩ := compose_first_words data.legalLeft.2.2.2 data.pitch data.legalLeft.1
      (by omega : 1 ≤ k) kf
    obtain ⟨x, y⟩ := words_of_isTranslate (data.legalLeft.2.2.2.isConnectedSkew_compose data.legalLeft.1)
      data.leftChart (show k ≤ span (χ.ω.compose χ.D) by
        rw [span_compose_nat data.legalLeft.2.2.2 data.pitch data.legalLeft.1]
        have le : f ≤ span χ.D * f := by
          have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
          have h := Nat.mul_le_mul_right f (show 1 ≤ span χ.D by omega)
          simpa only [one_mul] using h
        omega)
    exact ⟨x.trans (wx.trans (ih k k0 (by omega)).1), y.trans (wy.trans (ih k k0 (by omega)).2)⟩
  obtain ⟨pY, pX, _, py, _, heads, _, kind, _, _⟩ := final_unaligned_head_actual_ports C pitch data
  have side : pY.1 = .Y := (kind (by rw [rowMarkEq]; rfl)).1
  have pY0 : pY.2 = 0 := by
    by_contra ne
    have q0 : 0 < pY.2 := Nat.pos_of_ne_zero ne
    have h := heads .Y pY.2 py
    have eq : (Label.Y, pY.2) = pY := Prod.ext side.symm rfl
    rw [ite_eq_left (Or.inl eq)] at h
    change wordY P pY.2 + (1 - wordX Zs (c - pY.2)) = 1 + 1 at h
    rw [(pword _ q0 (by omega)).2] at h
    let H : Coequal P Zs D := Induction.CapRead.capPair C
    have ff : c - pY.2 ≤ span Zs := by rw [H.span_right, data.capSpan]; omega
    have bits := (closedWord_wordX_wordY C.right).binary_le ff
    rcases bits.1 with e | e <;> rw [e] at h <;> omega
  have zEnd : wordX Zs c = 0 := by
    have h := heads .Y 0 (Nat.zero_le _)
    have eq : (Label.Y, 0) = pY := Prod.ext side.symm pY0.symm
    rw [ite_eq_left (Or.inl eq)] at h
    change wordY P 0 + (1 - wordX Zs (c - 0)) = 1 + 1 at h
    rw [wordY_zero, Nat.sub_zero] at h
    omega
  exact final_unaligned_head_sparse_boundary C pitch data z0 u0 below units older
    (pword c c0 (by omega)).1 zEnd
    (fun k hk => ⟨(pword _ (by omega) (by omega)).2, (pword _ (by omega) (by omega)).1⟩)

private theorem head_cap_earlier_zero {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (zero : W 0 0 = 0)
    (read : ∀ v < z, ∀ a, a + v < D → (v = 0 → 0 < a) →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a)
    {v : ℕ} (vz : v < z) (cfit : χ.ω.width + v < D) :
    phaseHeatColumn (Induction.CapRead.capPair C) ⟨χ.ω.width + v, by omega⟩
      ⟨χ.ω.width, by omega⟩ = 0 := by
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  let c := χ.ω.width
  have DN : D ≤ N := by have := C.room; omega
  have hw := data.headRoom
  have gr := data.growth
  have rp := data.privateRoom
  have fU := Nat.le_of_dvd u0 data.pitchCost
  have zs : z < s := by rw [data.firstCost]; omega
  have low (a b : ℕ) (ab : a + b < D) : ent H.xM a b = 0 := by
    change ent (Induction.CapRead.capPair C).xM a b = 0
    rw [show b = D - (D - b) by omega,
      final_large_lag_opposite_entry C (s := s) (by omega) (Nat.sub_le _ _) (by omega) below units]
    exact below _ _ (by omega)
  have raw (k : ℕ) (kz : k < z) (a : ℕ) (af : a + k < D) :
      ent H.xM (a + k) (D - a) = -W k a := by
    by_cases trivial : k = 0 ∧ a = 0
    · obtain ⟨rfl, rfl⟩ := trivial
      rw [zero_add, Nat.sub_zero, zero, neg_zero, H.ent_skew, LagMarker.ent_column_zero H D, neg_zero]
    · change ent (Induction.CapRead.capPair C).xM (a + k) (D - a) = _
      rw [final_large_lag_opposite_entry C (s := s) af (by omega) (by omega) below units]
      exact read k kz a af (by omega)
  have per (k : ℕ) (kz : k < z) (a : ℕ) : W k (a + c) = W k a :=
    periodic_of_dvd (listPeriod_periodic (W k)) ((period_dvd_periodLCM _ kz).trans data.earlierWidth) a
  have older (k : ℕ) (kv : k < v) :
      ent H.xM (c + v) (D - (c + v - k)) = ent H.xM v (D - (v - k)) := by
    have l := raw k (kv.trans vz) (c + v - k) (by omega)
    have r := raw k (kv.trans vz) (v - k) (by omega)
    rw [show c + v - k + k = c + v by omega] at l
    rw [show v - k + k = v by omega] at r
    rw [l, r, show c + v - k = v - k + c by omega, per _ (kv.trans vz)]
  have at0 := raw v vz 0 (by omega)
  rw [zero_add, Nat.sub_zero] at at0
  have atc := raw v vz c cfit
  have ep := per v vz 0
  rw [zero_add] at ep
  rw [← final_unaligned_phase_euler_defect H cfit.le low older, at0, atc, ep, sub_self]

private theorem cut_from_measured_head {A : Diagram} {a m : ℕ}
    (hA : IsConnectedSkew A) (a0 : 0 < a) (before : IsCut A (a - 1)) (fit : a + m < span A)
    (B : WeakMask m) (bs : B.S = gapS A a m) (bp : B.P = gapP A a m) : IsCut A (a + m) := by
  have e := gap_excess hA a0 before (Fin.last m) (by simpa using fit.le)
  simp only [Fin.val_last, ← bs, ← bp, filter_true_of_mem fun p _ => Fin.le_last p,
    B.card_eq, sub_self] at e
  exact ⟨fit, by omega⟩

private theorem measured_response_row {A : Diagram} {N w m : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (fit : 1 + w + 1 + m < N)
    (M : WeakMask w) (B : WeakMask m)
    (ms : M.S = gapS A 1 w) (mp : M.P = gapP A 1 w)
    (bs : B.S = gapS A (1 + w + 1) m) (bp : B.P = gapP A (1 + w + 1) m)
    (q : Fin (m + 1)) :
    phaseHeadResponse M B (uS hA) q =
      (qM hA hN * toep N hS) ⟨1 + w + 1 + q.val, by have := q.isLt; omega⟩ ⟨1 + w, by omega⟩ := by
  have zero : IsCut A (1 - 1) := ⟨by rw [hN]; omega, heightB_zero _⟩
  have head := cut_from_measured_head hA (by decide : 0 < 1) zero
    (show 1 + w < span A by omega) M ms mp
  have post := cut_from_measured_head hA (show 0 < 1 + w + 1 by omega)
    (show IsCut A (1 + w + 1 - 1) by simpa using head) (show 1 + w + 1 + m < span A by omega) B bs bp
  let M' := gapMask hA (by decide : 0 < 1) zero head
  let B' := gapMask hA (show 0 < 1 + w + 1 by omega) (by simpa using head) post
  have em : M.inverse = M'.inverse := inverse_congr ms mp
  have eb : B.inverse = B'.inverse := inverse_congr bs bp
  have e := final_unaligned_phase_head_response hA hN (by decide : 0 < 1) zero head post fit q
  change _ = phaseHeadResponse M' B' (uS hA) q at e
  rw [e]
  unfold phaseHeadResponse phaseHeadLoad
  rw [em, eb]

/-- On the same genuine head and private masks, the earlier weighted
zeros pay every outgoing row before `z-1`. The tight row is their
first possible mismatch, with the same sign as the raw phase comparison. -/
theorem final_unaligned_head_actual_rows {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (zero : W 0 0 = 0)
    (older : ∀ v < z, ∀ a, a + v < D → (v = 0 → 0 < a) →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a) :
    let c := χ.ω.width
    let w := c - 1
    let m := f - c - 2
    ∃ (M M' : WeakMask w) (B B' : WeakMask m) (k : Fin (m + 1)),
      k.val = z - 1 ∧
      M.S = gapS P 1 w ∧ M.P = gapP P 1 w ∧ M'.S = gapS Zs 1 w ∧ M'.P = gapP Zs 1 w ∧
      B.S = gapS P (c + 1) m ∧ B.P = gapP P (c + 1) m ∧
      B'.S = gapS Zs (c + 1) m ∧ B'.P = gapP Zs (c + 1) m ∧
      (∀ q < k, phaseHeadResponse M' B' (uS C.right) q = phaseHeadResponse M B (uS C.left) q) ∧
      ent C.pair.turn.xM (c + z) (N - c) - ent C.pair.turn.xM z N =
        phaseHeadResponse M' B' (uS C.right) k - phaseHeadResponse M B (uS C.left) k := by
  dsimp only
  let c := χ.ω.width
  let w := c - 1
  let m := f - c - 2
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have big := Nat.mul_le_mul_right f j2
  have c0 : 0 < c := by have := data.headRoom; omega
  have cw : 1 + w = c := by dsimp [w]; omega
  have fs : 1 + w + 1 + m < D := by dsimp [m,w]; omega
  obtain ⟨M, M', B, B', k, kv, ms, mp, m's, m'p, bs, bp, b's, b'p, eq⟩ :=
    final_unaligned_phase_actual_responses C data z0 u0 below units (fun v vz a a0 af =>
      older v vz a af (fun _ => a0))
  refine ⟨M, M', B, B', k, kv, ms, mp, m's, m'p, bs, bp, b's, b'p, ?_, eq⟩
  intro q qk
  let v := 1 + q.val
  have vz : v < z := by have h := Fin.lt_def.mp qk; dsimp [v]; omega
  have cf : c + v < D := by omega
  have zrow := head_cap_earlier_zero C data u0 below units zero older vz cf
  have wp : phaseHeadResponse M B (uS C.left) q = (qM C.left H.span_left * toep D hS)
      ⟨c + v, by omega⟩ ⟨c, by omega⟩ := by
    have e := measured_response_row C.left H.span_left fs M B ms mp
      (by rw [cw]; exact bs) (by rw [cw]; exact bp) q
    have er : (⟨1 + w + 1 + q.val, by have := q.isLt; omega⟩ : Fin (D + 1)) = ⟨c + v, by omega⟩ :=
      Fin.ext (by change 1 + w + 1 + q.val = c + v; dsimp [v]; omega)
    have ec : (⟨1 + w, by omega⟩ : Fin (D + 1)) = ⟨c, by omega⟩ := Fin.ext cw
    rwa [er, ec] at e
  have wz : phaseHeadResponse M' B' (uS C.right) q = (qM C.right H.span_right * toep D hS)
      ⟨c + v, by omega⟩ ⟨c, by omega⟩ := by
    have e := measured_response_row C.right H.span_right fs M' B' m's m'p
      (by rw [cw]; exact b's) (by rw [cw]; exact b'p) q
    have er : (⟨1 + w + 1 + q.val, by have := q.isLt; omega⟩ : Fin (D + 1)) = ⟨c + v, by omega⟩ :=
      Fin.ext (by change 1 + w + 1 + q.val = c + v; dsimp [v]; omega)
    have ec : (⟨1 + w, by omega⟩ : Fin (D + 1)) = ⟨c, by omega⟩ := Fin.ext cw
    rwa [er, ec] at e
  rw [wz, wp, ← sub_eq_zero, ← Matrix.sub_apply, ← Matrix.sub_mul]
  change ((H.dQ * toep D hS) ⟨c + v, by omega⟩ ⟨c, by omega⟩) = 0
  rw [← H.xM_mul_hankelW, Matrix.mul_assoc]
  exact zrow

/-- Scoped obstruction to identifying the two genuine head tapes.
When just one of the end tests is present, one incident column is
zero and the other is not. This is not a claim that the resulting
normalized responses differ. -/
theorem final_unaligned_head_one_test_no_tape_match {w : ℕ} (M M' : WeakMask w)
    (only : (Fin.last w ∈ M.P ∧ Fin.last w ∉ M'.P) ∨
      (Fin.last w ∉ M.P ∧ Fin.last w ∈ M'.P)) :
    (fun x => M.inverse x (Fin.last w)) ≠ (fun x => M'.inverse x (Fin.last w)) := by
  intro eq
  rcases only with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (weak_inverse_column_zero M _).mp (eq.trans ((weak_inverse_column_zero M' _).mpr h')) h
  · exact (weak_inverse_column_zero M' _).mp (eq.symm.trans ((weak_inverse_column_zero M _).mpr h)) h'

end SkewExistenceAyb.CyclicPass
