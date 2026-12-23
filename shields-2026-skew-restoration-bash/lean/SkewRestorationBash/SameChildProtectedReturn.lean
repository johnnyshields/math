/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildAlignedAuxiliary
import SkewRestorationBash.SameChildWindowGauges
import SkewRestorationBash.SameChildReferenceAction
import SkewRestorationBash.NativeSpectatorShift

/-!
# Protected return across a complete smaller high child

The two true exterior cuts truncate the full inverse, whereas an internal
native cut is only a support statement about tested spectator columns.
The reflected maximum is taken over actual low crossings only.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

private theorem protected_cut_action {K : Type*} [CommRing K] {N L : ℕ}
    (Q : Matrix (Fin N) (Fin N) K) (hQ : HasPhysicalInverseCut Q L)
    (v : Fin N → K) (hv : ∀ j, j.val < L → v j = 0) (i : Fin N) (hi : i.val < L) :
    (Q *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < L
  · rw [hv j hj, mul_zero]
  · rw [hQ i j hi (le_of_not_gt hj), zero_mul]

/-- Read the actual directional factor and all tested actions from one
original auxiliary profile and its literal same-span probe. The only
derivative hypothesis is constancy of the actual coarse quotient cells;
these tests never assert equality of the two full matrices. -/
theorem protected_native_profile_reference
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a)
    (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m n n₀ d : ℕ} (hm : 0 < m) (hd : (d : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (P : CornerGluing.Profile n) (P₀ : CornerGluing.Profile n₀)
    (hP : NativeForwardWordReceipt ω P.cells m ω.widthZ 0)
    (hP₀ : ∃ u, P₀.cells = SkewGluing.translate u (nativeRowProbe ω m))
    (r s : Fin n ↪ Fin (d + 1)) (r₀ s₀ : Fin n₀ ↪ Fin (d + 1))
    (hr : ∀ i, ((r i).val : ℤ) = P.xi i.succ) (hs : ∀ i, ((s i).val : ℤ) = P.zeta i.castSucc)
    (hr₀ : ∀ i, ((r₀ i).val : ℤ) = P₀.xi i.succ) (hs₀ : ∀ i, ((s₀ i).val : ℤ) = P₀.zeta i.castSucc)
    (h0 : 0 ∉ Set.range s) (h0₀ : 0 ∉ Set.range s₀)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (B₀ : Matrix (Fin n₀) (Fin n₀) (OtherField c.top)) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let A := embeddedNegativeInverse r s B
    let A₀ := embeddedNegativeInverse r₀ s₀ B₀
    let G := physicalCapGauge H r s B h0
    let G₀ := physicalCapGauge H r₀ s₀ B₀ h0₀
    let grid := nativeProfileGrid s ω.period.toNat
    let g := creationColumn A H (Pi.single 0 1)
    let b := nativeGridQuotientCoeffs grid (g ∘ grid)
    H.submatrix r s * B = 1 → B * H.submatrix r s = 1 →
    H.submatrix r₀ s₀ * B₀ = 1 → B₀ * H.submatrix r₀ s₀ = 1 →
    ∃ hb : b 0 = 1, NativeGridSupported ω.period.toNat b ∧
      G = G₀ * toeplitzGaugeUnit (d + 1) hb ∧
      ∀ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
        (∀ j, δ (g (grid j)) = 0) →
        normalizedInverse G A *ᵥ (fun i => δ (residuePhysicalLetters c i.val)) =
          normalizedInverse G₀ A₀ *ᵥ (fun i => δ (residuePhysicalLetters c i.val)) := by
  intro H A A₀ G G₀ grid g b hAB hBA hAB₀ hBA₀
  have hg0 : 0 ∉ Set.range grid := by
    rintro ⟨j, hj⟩
    exact h0 ⟨j.val, hj⟩
  have hf := original_native_profile_factorization hω ha hw hp hm hd P P₀ hP hP₀
    (residuePhysicalLetters c) r s r₀ s₀ hr hs hr₀ hs₀ B B₀ hAB hAB₀ hBA₀
  refine ⟨native_grid_quotient_coeff_zero grid _ hg0, ?_, ?_, ?_⟩
  · exact native_grid_quotient_coeff_supported grid _ (fun j => j.property)
  · exact native_grid_vector_factorization_to_gauge G G₀ g
      (creationColumn A₀ H (Pi.single 0 1)) grid (g ∘ grid) hg0 rfl rfl hf
  · intro δ hfix
    exact native_profile_reference_action_in_residue c hω ha hw hp hm hd P P₀ hP hP₀
      r s r₀ s₀ hr hs hr₀ hs₀ B B₀ δ hAB hBA hAB₀ hBA₀ hfix

/-- The complete regular high action through its tested central or head band.
The incoming factorization is at the original prefix precision, not at the
late location of the child. The auxiliary tests are ambient derivations;
the closed-window shift is deduced from their pivot equations. -/
theorem same_child_protected_stencil
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {N M d p w lo driver cut : ℕ} {I I₀ J : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [DecidableEq I] [DecidableEq I₀] [DecidableEq J]
    (r s : J ↪ Fin (d + 1))
    (W : ResidueChildWindow c N (d + 1) I J r s)
    (U : ResidueChildWindow c M (d + 1) I₀ J r s)
    (G : (Matrix (Fin N) (Fin N) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin N) (Fin N) (OtherField c.top)).IsLowerTriangular)
    (hR : (↑Gref : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (g gamma a b μ : ℕ → OtherField c.top) (hgamma : gamma 0 = 1)
    (ha : a 0 = 1) (hb : b 0 = 1) (hμ : μ 0 = 1)
    (hag : NativeGridSupported p a) (hbg : NativeGridSupported p b)
    (hg : (G : Matrix (Fin N) (Fin N) (OtherField c.top)) = Shields.toeplitzLower g N)
    (hprefix : ∀ k < d + 1, g k = Shields.convCoeff gamma a k)
    (href : Gref = toeplitzGaugeUnit M hgamma * toeplitzGaugeUnit M hb)
    (Qprobe : Matrix (Fin M) (Fin M) (OtherField c.top))
    (hpost : HasPhysicalInverseCut Qprobe (U.start + (d + 1)))
    (hpre : HasPhysicalInverseCut Qprobe (U.start + lo))
    (hnext : HasPhysicalInverseCut Qprobe (U.start + cut))
    (hwidth : cut ≤ lo + p) (hlo : lo ≤ driver) (hloc : lo ≤ cut) (hdriver : driver ≤ d)
    (v : Fin N → OtherField c.top) (hinput : ∀ j, j.val < W.start + driver → v j = 0)
    (δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top)) :
    let vref := fun q (i : Fin M) => δ q (residuePhysicalLetters c i.val)
    let x := v ∘ strideWindow W.fits
    let y := fun q => vref q ∘ strideWindow U.fits
    let Qloc := Qprobe.submatrix (strideWindow U.fits) (strideWindow U.fits)
    let A := normalizedInverse G W.negative
    let R := normalizedInverse Gref U.negative
    y 0 = x →
    (∀ q, 0 < q → p ∣ q → ∀ j, j.val < U.start → vref q j = 0) →
    (∀ j, j.val < U.start → vref 0 j = 0) →
    (∀ i : Fin (d + 1), i.val % p = w → (Shields.toeplitzLower μ (d + 1) *ᵥ x) i = 0) →
    (∀ i : Fin (d + 1), i.val % p ≠ w → x i = if i.val = driver then 1 else 0) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val % p = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ y q) i = 0) →
    (∀ q, 0 < q → p ∣ q → ∀ i : Fin (d + 1), i.val % p ≠ w →
      y q i = if i.val = driver + q then 1 else 0) →
    R *ᵥ vref 0 = Qprobe *ᵥ vref 0 →
    (∀ q, 0 < q → p ∣ q → R *ᵥ vref q = Qprobe *ᵥ vref q) →
    (∀ i : Fin N, i.val < W.start + lo → (A *ᵥ v) i = 0) ∧
      ∀ i : Fin (d + 1), i.val < cut → (A *ᵥ v) (strideWindow W.fits i) = (Qloc *ᵥ x) i := by
  intro vref x y Qloc A R hfirst hzero hzero₀ hx hxoff hy hyoff htest htests
  have hshift (q : ℕ) (hq : 0 < q) (hgrid : p ∣ q) :
      y q = ordinaryStrideShift (OtherField c.top) (d + 1) q *ᵥ y 0 := by
    rw [hfirst]
    exact (native_grid_shift_identifies_pivot_tangents μ hμ x (y q) driver q hgrid hx
      (hy q hq hgrid) hxoff (hyoff q hq hgrid)).symm
  obtain ⟨ht₀, ht⟩ := residue_reference_test_family_restricts c U Gref hR Qprobe hpost
    (vref 0) vref hzero₀ hzero hshift (fun i => congrFun htest _) (fun q hq hgrid i =>
      congrFun (htests q hq hgrid) _)
  have hlocal (L : ℕ) (hL : HasPhysicalInverseCut Qprobe (U.start + L)) :
      HasPhysicalInverseCut Qloc L := by
    intro i j hi hj
    exact hL (strideWindow U.fits i) (strideWindow U.fits j)
      (Nat.add_lt_add_left hi _) (Nat.add_le_add_left hj _)
  have hx₀ (j : Fin (d + 1)) (hj : j.val < driver) : x j = 0 :=
    hinput (strideWindow W.fits j) (Nat.add_lt_add_left hj _)
  obtain ⟨hbefore, hthrough⟩ := whole_same_child_native_stencil c r s W U G Gref hG hR
    (toeplitzGaugeUnit (d + 1) hgamma) a b ha hb hag hbg
    (native_prefix_gauge_on_whole_child W.fits G hG g gamma a hg hgamma ha hprefix)
    (native_factored_gauge_on_whole_child U.fits Gref hR gamma b hgamma hb href)
    Qloc v (fun j hj => hinput j (by omega))
    hwidth hlo hloc (hlocal lo hpre) (hlocal cut hnext) hx₀
    (fun i _ => by
      have he := congrFun ht₀ i
      change (R.submatrix (strideWindow U.fits) (strideWindow U.fits) *ᵥ y 0) i =
        (Qloc *ᵥ y 0) i at he
      rw [hfirst] at he
      exact he)
    (fun q hq hgrid i _ => by
      have he := congrFun (ht q hq hgrid) i
      let S := ordinaryStrideShift (OtherField c.top) (d + 1) q
      change (R.submatrix (strideWindow U.fits) (strideWindow U.fits) *ᵥ (S *ᵥ y 0)) i =
        (Qloc *ᵥ (S *ᵥ y 0)) i at he
      rw [hfirst] at he
      exact he)
  refine ⟨?_, hthrough⟩
  intro i hi
  by_cases hs : i.val < W.start
  · exact hbefore i hs
  let j : Fin (d + 1) := ⟨i.val - W.start, by omega⟩
  have hval : (strideWindow W.fits j).val = i.val := by
    change W.start + (i.val - W.start) = i.val
    omega
  have hj : j.val < lo := by dsimp [j]; omega
  have he : strideWindow W.fits j = i := Fin.ext hval
  rw [← he, hthrough j (hj.trans_le hloc)]
  exact protected_cut_action Qloc (hlocal lo hpre) x (fun l hl => hx₀ l (hl.trans_le hlo)) j hj

/-- A high projection from its native cut, or the genuine cut before a later
whole component, excludes its contribution to the chosen earlier output. -/
theorem protected_spectator_zero_before_cut {K : Type*} [CommRing K] {N L C d : ℕ}
    (Q : Matrix (Fin N) (Fin N) K) (v : Fin N → K)
    (hv : ∀ j, j.val < d → v j = 0) (i : Fin N) (hi : i.val < L)
    (hC : L ≤ C)
    (h : (HasPhysicalInverseCut Q C ∧ C ≤ d) ∨ (∀ j, j.val < C → (Q *ᵥ v) j = 0)) :
    (Q *ᵥ v) i = 0 := by
  rcases h with ⟨hcut, hdriver⟩ | hhigh
  · exact protected_cut_action Q hcut v (fun j hj => hv j (hj.trans_le hdriver)) i (hi.trans_le hC)
  · exact hhigh i (hi.trans_le hC)

/-- With the native end phase, a low component cannot straddle a native cut
if both of its directed terminals are pivots. This includes the width-zero
case, where the two pivot conditions admit no positive low span at all. -/
theorem protected_low_crossing_has_spectator {K p w L a d : ℕ}
    (hw : w < p) (hK : K % p = w) (hdK : d ≤ K)
    (ha : a < L) (hd : L ≤ d) (hLow : d - a < p)
    (hNative : L % p = 0 ∨ L % p = (w + 1) % p) :
    d % p ≠ w ∨ (K - a) % p ≠ w := by
  by_contra! h
  have h₁ : (K - a) ≡ K [MOD p] := h.2.trans hK.symm
  have h₂ : (K - a) + a ≡ K + 0 [MOD p] := by
    rw [Nat.sub_add_cancel (by omega : a ≤ K), add_zero]
  have h₃ : a % p = 0 := by
    simpa only [Nat.ModEq, Nat.zero_mod] using Nat.ModEq.add_left_cancel h₁ h₂
  have hspan : (a + (d - a)) % p = (d - a) := by
    rw [Nat.add_mod, h₃, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hLow]
  rw [Nat.add_sub_of_le (by omega : a ≤ d), h.1] at hspan
  have hphase : L % p = L - a := calc
    L % p = (a + (L - a)) % p := by rw [Nat.add_sub_of_le (by omega : a ≤ L)]
    _ = L - a := by
      rw [Nat.add_mod, h₃, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : L - a < p)]
  rcases hNative with hz | hz
  · omega
  · rcases eq_or_lt_of_le (show w + 1 ≤ p by omega) with he | he
    · rw [he, Nat.mod_self] at hz
      omega
    · rw [Nat.mod_eq_of_lt he] at hz
      omega

/-- Maximize over actual low crossings in the whole two-reading family.
If the maximum ends at a pivot, move to the reflected cutoff and reflected
copy of that same component. No ordering of the high occurrences is used.
The elimination premise is a test only at an actual maximal spectator. -/
theorem protected_reflection_family_no_low_crossing {K p w : ℕ}
    (F : Bool → ℕ → Prop) (B : Bool → ℕ → ℕ → Prop)
    (hw : w < p) (hK : K % p = w)
    (hrefF : ∀ b L, F b L → F (!b) (K + 1 - L))
    (hrefB : ∀ b a d, B b a d → B (!b) (K - d) (K - a))
    (hB : ∀ b a d, B b a d → a < d ∧ d ≤ K ∧ d - a < p)
    (hnative : ∀ b L, F b L → L % p = 0 ∨ L % p = (w + 1) % p)
    (hexclude : ∀ b L a d, F b L → B b a d → a < L → L ≤ d → d % p ≠ w →
      (∀ b' L' a' d', F b' L' → B b' a' d' → a' < L' → L' ≤ d' → d' - a' ≤ d - a) →
      False) :
    ∀ b L, F b L → ∀ a d, B b a d → a < L → L ≤ d → False := by
  classical
  intro b L hF a d hb ha hd
  let E := (Finset.range (K + 1)).filter fun m =>
    ∃ b L a d, F b L ∧ B b a d ∧ a < L ∧ L ≤ d ∧ d - a = m
  have hmem (b L a d) (hf : F b L) (hb : B b a d) (ha : a < L) (hd : L ≤ d) :
      d - a ∈ E := by
    have hk := (hB b a d hb).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), b, L, a, d, hf, hb, ha, hd, rfl⟩
  let hm : E.Nonempty := ⟨d - a, hmem b L a d hF hb ha hd⟩
  obtain ⟨b', L', a', d', hf, hb', ha', hd', hspan⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem E hm)).2
  have hmax : ∀ b'' L'' a'' d'', F b'' L'' → B b'' a'' d'' → a'' < L'' → L'' ≤ d'' →
      d'' - a'' ≤ d' - a' := by
    intro b'' L'' a'' d'' hf' hb'' ha'' hd''
    rw [hspan]
    exact Finset.le_max' E _ (hmem b'' L'' a'' d'' hf' hb'' ha'' hd'')
  obtain ⟨_, hdk, hlow⟩ := hB b' a' d' hb'
  rcases protected_low_crossing_has_spectator hw hK hdk ha' hd' hlow (hnative b' L' hf) with hs | hs
  · exact hexclude b' L' a' d' hf hb' ha' hd' hs hmax
  · apply hexclude (!b') (K + 1 - L') (K - d') (K - a')
      (hrefF b' L' hf) (hrefB b' a' d' hb') (by omega) (by omega) hs
    intro b'' L'' a'' d'' hf' hb'' ha'' hd''
    have hh := hmax b'' L'' a'' d'' hf' hb'' ha'' hd''
    omega

section CrossingReadout

variable {A : Type*} [Field A] {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) A
local notation "Vec" => Fin N → A

private theorem protected_toeplitz_corner (P : Mat) (g : ℕ → A) (hg : g 0 = 1)
    (a d : Fin N)
    (hMax : ∀ i j : Fin N, i ≤ a → d ≤ j → (i < a ∨ d < j) → P i j = 0) :
    normalizedInverse (toeplitzGaugeUnit N hg) P a d = P a d := by
  let H := Shields.toeplitzLower (Shields.recipCoeff g) N
  let G := Shields.toeplitzLower g N
  change (H * P * G) a d = _
  have hp (j : Fin N) (hj : d ≤ j) : (H * P) a j = P a j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [H]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [hMax i j hlt.le hj (Or.inl hlt), mul_zero]
      · have hn : ¬ i.val ≤ a.val := not_le_of_gt (Fin.lt_def.mp hgt)
        simp [H, hn]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single d]
  · simp [G, hg, hp d le_rfl]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hn : ¬ d.val ≤ j.val := not_le_of_gt (Fin.lt_def.mp hlt)
      simp [G, hn]
    · rw [hp j hgt.le, hMax a j le_rfl hgt.le (Or.inr hgt), zero_mul]
  · simp

/-- At a greatest low crossing the actual compensated column reads its
unconjugated corner. A farther compensator cannot feed this row, regardless
of its coefficient. -/
theorem protected_maximal_spectator_corner (P : Mat) (g : ℕ → A) (hg : g 0 = 1)
    (a d : Fin N) (v : Vec) (hv : ∀ j, j < d → v j = 0) (hd : v d = 1)
    (hMax : ∀ i j : Fin N, i ≤ a → d ≤ j → (i < a ∨ d < j) → P i j = 0) :
    (normalizedInverse (toeplitzGaugeUnit N hg) P *ᵥ v) a = P a d := by
  let Q := normalizedInverse (toeplitzGaugeUnit N hg) P
  change (Q *ᵥ v) a = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single d]
  · rw [hd, mul_one]
    exact protected_toeplitz_corner P g hg a d hMax
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [hv j hlt, mul_zero]
    have hz := protected_toeplitz_corner P g hg a j
      (fun i k hi hk _ => hMax i k hi (hgt.le.trans hk) (Or.inr (hgt.trans_le hk)))
    rw [show Q a j = P a j from hz, hMax a j le_rfl hgt.le (Or.inr hgt), zero_mul]
  · simp

/-- Every nonzero entry beyond the selected northeast corner would lie in
a strictly wider actual low component crossing the same cutoff. -/
theorem protected_low_rectangle_of_maximal_width (P : Mat) {L : ℕ} (a d : Fin N)
    (ha : a.val < L) (hd : L ≤ d.val) (B : ℕ → ℕ → Prop)
    (hSupport : ∀ i j : Fin N, i.val < L → L ≤ j.val → P i j ≠ 0 →
      ∃ x y, B x y ∧ x ≤ i.val ∧ j.val ≤ y)
    (hMax : ∀ x y, B x y → x < L → L ≤ y → y - x ≤ d.val - a.val) :
    ∀ i j : Fin N, i ≤ a → d ≤ j → (i < a ∨ d < j) → P i j = 0 := by
  intro i j hi hj hstrict
  by_contra hn
  have hi' : i.val ≤ a.val := hi
  have hj' : d.val ≤ j.val := hj
  obtain ⟨x, y, hb, hxi, hjy⟩ := hSupport i j (hi'.trans_lt ha) (hd.trans hj') hn
  have hle := hMax x y hb (hxi.trans_lt (hi'.trans_lt ha)) (hd.trans (hj'.trans hjy))
  rcases hstrict with h | h
  · have hh : i.val < a.val := h
    omega
  · have hh : d.val < j.val := h
    omega

/-- The matched physical observer is evaluated at the original, compensated
spectator. A low opposite side reads another (possibly zero) monic corner;
a regular high opposite side contributes zero at this tested native cut. -/
theorem protected_maximum_test_contradiction (P : Mat) (g : ℕ → A) (hg : g 0 = 1)
    (Qother Qprobe QotherProbe : Mat) (a d : Fin N) {L : ℕ}
    (ha : a.val < L) (hd : L ≤ d.val)
    (v : Vec) (hv : ∀ j, j < d → v j = 0) (hdrive : v d = 1)
    (hQprobe : HasPhysicalInverseCut Qprobe L) (hQother : HasPhysicalInverseCut QotherProbe L)
    (hMax : ∀ i j : Fin N, i ≤ a → d ≤ j → (i < a ∨ d < j) → P i j = 0)
    (hObs : (normalizedInverse (toeplitzGaugeUnit N hg) P *ᵥ v) a + (Qother *ᵥ v) a =
      (Qprobe *ᵥ v) a + (QotherProbe *ᵥ v) a)
    (hne : P a d + (Qother *ᵥ v) a ≠ 0) : False := by
  have hs (j : Fin N) (hj : j.val < L) : v j = 0 := hv j (hj.trans_le hd)
  rw [protected_maximal_spectator_corner P g hg a d v hv hdrive hMax,
    protected_cut_action Qprobe hQprobe v hs a ha,
    protected_cut_action QotherProbe hQother v hs a ha, zero_add] at hObs
  exact hne hObs

end CrossingReadout

private theorem opposite_reciprocals_force_zero_sum {A : Type*} [Field A] {x y : A}
    (hx : x ≠ 0) (hy : y ≠ 0) (he : -x⁻¹ + -y⁻¹ = 0) : x + y = 0 := by
  have hh := congrArg (fun z => z * (x * y)) he
  field_simp [hx, hy] at hh
  linear_combination -hh

set_option maxHeartbeats 800000 in
/-- Negative reciprocal poles in the surviving low alphabet have nonzero
paired sum. This uses differentiation in the pole's own original low raw,
not differentiation in the selected high normal. -/
theorem protected_low_monic_corners_ne_zero
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (j : ℕ+) (hj : j < c.top)
    (x y : OtherField c.top)
    (hx : x ∈ residueLowerField c.top j) (hy : y ∈ residueLowerField c.top j)
    (hx₀ : residueGenerator c.top ⟨j, ne_of_lt hj⟩ + x ≠ 0)
    (hy₀ : residueGenerator c.top ⟨j, ne_of_lt hj⟩ + y ≠ 0) :
    -(residueGenerator c.top ⟨j, ne_of_lt hj⟩ + x)⁻¹ +
        -(residueGenerator c.top ⟨j, ne_of_lt hj⟩ + y)⁻¹ ≠ 0 := by
  intro h
  let t := residueGenerator c.top ⟨j, ne_of_lt hj⟩
  change -(t + x)⁻¹ + -(t + y)⁻¹ = 0 at h
  have he := opposite_reciprocals_force_zero_sum hx₀ hy₀ h
  change (t + x) + (t + y) = 0 at he
  let δ := residueGeneratorDeriv c.top ⟨j, ne_of_lt hj⟩
  have ht : δ t = 1 := by
    change residueGeneratorDeriv c.top ⟨j, ne_of_lt hj⟩
      (residueGenerator c.top ⟨j, ne_of_lt hj⟩) = 1
    rw [residueGeneratorDeriv_generator, if_pos rfl]
  have hn := congrArg (fun z => δ z) he
  change δ ((t + x) + (t + y)) = δ 0 at hn
  simp only [map_add, map_zero, ht, show δ x = 0 from residueGeneratorDeriv_lower _ _ hx,
    show δ y = 0 from residueGeneratorDeriv_lower _ _ hy, add_zero] at hn
  exact (two_ne_zero : (2 : OtherField c.top) ≠ 0) (by simpa only [one_add_one_eq_two] using hn)

/-- The protected family contradiction at one original selected prime.
`eligible` designates the readings with no high crossing at the tested cut.
The opposite reading need not be eligible, provided its actual projected
spectator has the earlier-zero support of the whole-child stencil. -/
theorem original_protected_low_family_cuts
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {N K p w : ℕ} (hKN : K < N) (hw : w < p) (hK : K % p = w)
    (hp : p ≤ (c.top : ℕ))
    (eligible : Bool → ℕ → Prop) (block : Bool → ℕ → ℕ → Prop)
    (actualCut : Bool → ℕ → Prop)
    (P probe : Bool → Matrix (Fin N) (Fin N) (OtherField c.top))
    (g : Bool → ℕ → OtherField c.top) (hg : ∀ b, g b 0 = 1)
    (v : Fin N → Fin N → OtherField c.top)
    (hrefF : ∀ b L, eligible b L → eligible (!b) (K + 1 - L))
    (hrefB : ∀ b a d, block b a d → block (!b) (K - d) (K - a))
    (hB : ∀ b a d, block b a d → a < d ∧ d ≤ K ∧ d - a < p)
    (hnative : ∀ b L, eligible b L → L % p = 0 ∨ L % p = (w + 1) % p)
    (hcut : ∀ b L, eligible b L → (c.top : ℕ) < L → L + (c.top : ℕ) ≤ K)
    (habove : ∀ b L, eligible b L → (c.top : ℕ) < L)
    (hFailure : ∀ b L, eligible b L → ¬ actualCut b L →
      ∃ a d, block b a d ∧ a < L ∧ L ≤ d)
    (hSupport : ∀ b L, eligible b L → ∀ i j : Fin N,
      i.val < L → L ≤ j.val → P b i j ≠ 0 →
        ∃ a d, block b a d ∧ a ≤ i.val ∧ j.val ≤ d) :
    let Q := fun b => normalizedInverse (toeplitzGaugeUnit N (hg b)) (P b)
    (∀ d : Fin N, (c.top : ℕ) < d.val → d.val % p ≠ w →
      v d d = 1 ∧ ∀ i : Fin N, i < d → v d i = 0) →
    (∀ b L, eligible b L → HasPhysicalInverseCut (probe b) L ∧
      HasPhysicalInverseCut (probe (!b)) L) →
    (∀ b (a d : Fin N), a.val + (c.top : ℕ) < K → (c.top : ℕ) < d.val → d.val % p ≠ w →
      (Q b *ᵥ v d) a + (Q (!b) *ᵥ v d) a =
        (probe b *ᵥ v d) a + (probe (!b) *ᵥ v d) a) →
    (∀ b L (a d : Fin N), eligible b L → block b a.val d.val →
      a.val < L → L ≤ d.val → d.val % p ≠ w →
      (∀ e L' x y, eligible e L' → block e x y → x < L' → L' ≤ y → y - x ≤ d.val - a.val) →
      (Q (!b) *ᵥ v d) a = 0 ∨ eligible (!b) L) →
    (∀ b L (a d : Fin N), eligible b L → a.val < L → L ≤ d.val →
      ∀ (j : ℕ+) (hj : j < c.top), (j : ℕ) = d.val - a.val →
      (∀ e L' x y, eligible e L' → block e x y → x < L' → L' ≤ y → y - x ≤ d.val - a.val) →
      (P b a d = 0 ∧ ¬ block b a.val d.val) ∨
        ∃ x ∈ residueLowerField c.top j, residueGenerator c.top ⟨j, ne_of_lt hj⟩ + x ≠ 0 ∧
          P b a d = -(residueGenerator c.top ⟨j, ne_of_lt hj⟩ + x)⁻¹) →
    ∀ b L, eligible b L → actualCut b L := by
  intro Q hV hProbe hObs hOther hPole b L hf
  by_contra hnc
  obtain ⟨a₀, d₀, hb, ha₀, hd₀⟩ := hFailure b L hf hnc
  apply protected_reflection_family_no_low_crossing eligible block hw hK hrefF hrefB hB hnative
    _ b L hf a₀ d₀ hb ha₀ hd₀
  intro b' L' a' d' hf' hb' ha' hd' hs hMax
  obtain ⟨hLt, hEnd, hLow⟩ := hB b' a' d' hb'
  let a : Fin N := ⟨a', by omega⟩
  let d : Fin N := ⟨d', by omega⟩
  let j : ℕ+ := ⟨d' - a', by omega⟩
  have hj : j < c.top := hLow.trans_le hp
  have hdn : (c.top : ℕ) < d.val := (habove b' L' hf').trans_le hd'
  have han : a.val + (c.top : ℕ) < K := by
    change a' + (c.top : ℕ) < K
    have := hcut b' L' hf' (habove b' L' hf')
    omega
  obtain ⟨hdrive, hv⟩ := hV d hdn hs
  obtain ⟨hp₁, hp₂⟩ := hProbe b' L' hf'
  have hrect (e : Bool) (he : eligible e L') :=
    protected_low_rectangle_of_maximal_width (P e) a d (L := L') ha' hd' (block e)
      (hSupport e L' he) (fun x y hxy hx hy => hMax e L' x y he hxy hx hy)
  rcases hPole b' L' a d hf' ha' hd' j hj rfl hMax with hbad | ⟨x, hx, hxn, hxe⟩
  · exact hbad.2 hb'
  apply protected_maximum_test_contradiction (P b') (g b') (hg b')
    (Q (!b')) (probe b') (probe (!b')) a d ha' hd' (v d) hv hdrive hp₁ hp₂
    (hrect b' hf') (hObs b' a d han hdn hs)
  rcases hOther b' L' a d hf' hb' ha' hd' hs hMax with hz | hfo
  · rw [hz, add_zero, hxe]
    exact neg_ne_zero.mpr (inv_ne_zero hxn)
  change P b' a d + (normalizedInverse (toeplitzGaugeUnit N (hg (!b'))) (P (!b')) *ᵥ v d) a ≠ 0
  rw [protected_maximal_spectator_corner (P (!b')) (g (!b')) (hg (!b')) a d
    (v d) hv hdrive (hrect (!b') hfo), hxe]
  rcases hPole (!b') L' a d hfo ha' hd' j hj rfl hMax with hz | ⟨y, hy, hyn, hye⟩
  · rw [hz.1, add_zero]
    exact neg_ne_zero.mpr (inv_ne_zero hxn)
  · rw [hye]
    exact protected_low_monic_corners_ne_zero c j hj x y hx hy hxn hyn

section CentralRuns

variable {ι A : Type*} [Fintype ι] [CommRing A]
local notation "Mat" => Matrix ι ι A

/-- A projected high side has no defect. A paired central inverse identity
then returns the full opposite low matrix, without matching physical flags
inside the high child. -/
theorem protected_one_low_central_return (actual opposite native oppositeNative : Mat)
    (hPair : actual + opposite = native + oppositeNative)
    (hHigh : opposite = oppositeNative) : actual = native := by
  rw [hHigh] at hPair
  exact add_right_cancel hPair

/-- The reflected run's first observed edge supplies the otherwise
unobserved edge into the final virtual seed. The reflected run is allowed
to be a different run. The same-index equation at that seed is automatic. -/
theorem protected_seeded_interval_matrix_energy (T U V : Mat) (X : ℕ → Mat) (L : ℕ)
    (hTwo : Function.Injective fun x : A => x + x)
    (hStart : X 0 = 0) (hEnd : X (L + 1) = 0)
    (hEdge : ∀ i < L, X (i + 1) * U + V * X i + 2 • (X (i + 1) * T * X i) = 0)
    (hSelf : ∀ i < L, X (i + 1) * U + V * X (i + 1) + 2 • (X (i + 1) * T * X (i + 1)) = 0)
    (ψ : Mat →+ Mat) (hψ : ∀ B C, ψ (B * C) = ψ C * ψ B)
    (reflectedFirst : Mat) (hReflectedFirst : reflectedFirst * U = 0)
    (hU : ψ U = -V) (hFirst : ψ reflectedFirst = -X L) :
    (∑ i ∈ Finset.range (L + 1), X (i + 1) * T * (X (i + 1) - X i)) = 0 := by
  have hLast : V * X L = 0 := by
    have h := congrArg ψ hReflectedFirst
    rwa [hψ, hU, hFirst, map_zero, neg_mul_neg] at h
  apply matrix_path_energy T U V X (L + 1) hTwo (hEnd.trans hStart.symm)
  · intro i hi
    by_cases hlt : i < L
    · exact hEdge i hlt
    have he : i = L := by omega
    subst i
    simp [hEnd, hLast]
  · intro i hi
    by_cases hlt : i < L
    · exact hSelf i hlt
    have he : i = L := by omega
    subst i
    simp [hEnd]

end CentralRuns

end SkewRestorationBash
