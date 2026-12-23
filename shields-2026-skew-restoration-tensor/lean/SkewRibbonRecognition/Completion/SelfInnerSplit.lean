-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfInnerSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfInnerSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfInnerSplit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfInner
import SkewRibbonRecognition.Completion.Branches
import SkewRibbonRecognition.Completion.WholeAntitranspose
import SkewRibbonRecognition.Completion.NativeCycles
import SkewRibbonRecognition.BoundaryApp.EndpointDvd
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# The case analysis of a self-rotational finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint scalars and ordinary reflection"
(`app:endpoints`, `rt:self-inner`, `rt:endpoint-product`, `rt:principal-star`).

`SelfInnerCoarse` is assembled from four statements of the paper (`selfInnerCoarse_of_split`):

* `SelfInnerActivation` (`ph:activation` reapplied on the self-rotational finer): the whole global
  contractions `𝒢_Q` of `E` and `U` agree;
* `PrincipalStar` (`rt:principal-star`): in the principal range `w < v`, equal `𝒢_Q` give
  `V' = V` or `V' = V*`;
* `SelfInnerReader` (`rt:self-inner`, the reader case): at an empty finer or at `v < w`, when the
  residue conditions of the no-reader case fail, the scalar comparisons
  `rt:self-empty-scalar`, `rt:self-positive-scalar` give the entire endpoint product
  `L_V R_V = L_{V'} R_{V'}`;
* `EndpointProductRecovery` (`rt:endpoint-product`): the span and `L_D R_D` determine `{D, D*}`.

The endpoint polynomials are `P_L = ∑ᵢ C_{i,m} z^{N - xᵢ}` and `P_R = ∑ⱼ C_{1,j} z^{yⱼ}` with the
signed cofactors of the Jacobi--Trudi matrix and `a = C_{1,m}`; the product equality of the
normalized `L_D = P_L / a`, `R_D = P_R / a` is stated with the denominators cleared
(`EndpointProductEq`).

Proved here: a self-rotational finer is not mixed (`not_mixed_of_reflection`); a vertical finer is
carried to a horizontal one by whole antitransposition (`LandingData.anti`); and the no-reader
case (`SelfInnerNoReader`) is impossible at the minimum held on `E`.  At an empty finer with
`k = r - w` a row, a coprime `k` fills every row of `J`, so `J` is a column, excluded by the
nonline landing, and `gcd(r, w) ≥ 2` gives the empty fold of `rt:empty-cycles`.  At a positive
finer the full shift closure of `𝓑 ∋ s` forbids `gcd(r, δ) = 1`, since the orbit of `s` would
reach the absent phase zero, and `g ≥ 2` gives the ordinary residue fold.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison Polynomial

/-! ### The endpoint polynomials -/

/-- The left endpoint polynomial `P_L(D; z) = ∑ᵢ C_{i,m} z^{N - xᵢ}`. -/
noncomputable def endpointLeft (D : Diagram) : Polynomial Lambda :=
  ∑ x ∈ betaX D, Polynomial.C (diagramAdj D x 0) * X ^ ((span D : ℤ) - x).toNat

/-- The right endpoint polynomial `P_R(D; z) = ∑ⱼ C_{1,j} z^{yⱼ}`. -/
noncomputable def endpointRight (D : Diagram) : Polynomial Lambda :=
  ∑ y ∈ betaY D, Polynomial.C (diagramAdj D (span D) y) * X ^ y.toNat

/-- The corner `a = C_{1,m}`. -/
noncomputable def endpointCorner (D : Diagram) : Lambda := diagramAdj D (span D) 0

/-- `L_D R_D = L_{D'} R_{D'}`, with `L = P_L / a`, `R = P_R / a`, denominators cleared. -/
def EndpointProductEq (D D' : Diagram) : Prop :=
  endpointLeft D * endpointRight D * Polynomial.C (endpointCorner D' ^ 2) =
    endpointLeft D' * endpointRight D' * Polynomial.C (endpointCorner D ^ 2)

/-- **`rt:endpoint-product`.**  For connected diagrams of one span, the product `L_D R_D` determines
the unordered pair `{D, D*}` up to translation. -/
def EndpointProductRecovery : Prop :=
  ∀ D D' : Diagram, IsConnectedSkew D → IsConnectedSkew D' → span D = span D' →
    EndpointProductEq D D' →
      (∃ t, D' = translate t D) ∨ ∃ t, D' = translate t (SkewGluing.rotate D)

/-- **`rt:principal-star`.**  Two compositions `E = V ∘_μ J`, `U = V' ∘_μ J` through the same
positive ordinary case-(a) mark, with common coarse and source functions, in the principal range
`0 ≤ w < v`: equal whole global contractions `𝒢_Q` give `V' = V` or `V' = V*`. -/
def PrincipalStar : Prop :=
  ∀ L : LandingData, L.μ.W.Nonempty → L.μ.case = .a → L.w < L.μ.width →
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q →
      (∃ t, L.V' = translate t L.V) ∨ ∃ t, L.V' = translate t (SkewGluing.rotate L.V)

/-- **`ph:activation`, reapplied on a self-rotational horizontal finer** (`rt:self-inner`: "the two
complete global contractions are earned afresh in the horizontal finer field"). -/
def SelfInnerActivation : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    Reflection L → (L.μ.W = ∅ ∨ L.μ.case = .a) →
      diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q

/-- The full shift closure of the no-reader case at a positive finer: the completed native row set
is closed under `+ δ` and the completed native column set under `- δ`, modulo `r`. -/
def FullShift (L : LandingData) (s : ℤ) : Prop :=
  (∀ b ∈ toZMod L.μ.period.toNat (nativeRowSet L.μ.E L.μ.period.toNat s.toNat),
      b + shiftNat L ∈ toZMod L.μ.period.toNat (nativeRowSet L.μ.E L.μ.period.toNat s.toNat)) ∧
    ∀ c ∈ toZMod L.μ.period.toNat (nativeColSet L.μ.E L.μ.period.toNat),
      c - shiftNat L ∈ toZMod L.μ.period.toNat (nativeColSet L.μ.E L.μ.period.toNat)

/-- **`rt:self-inner`, no reader.**  At an empty finer: `k = r - w` is a row and `i + k mod r` is a
row or zero for every row `i`, with the reflected column condition (`EmptyCyclesData`).  At a
positive finer: the full shift closure. -/
def SelfInnerNoReader (L : LandingData) : Prop :=
  (L.μ.W = ∅ ∧ EmptyCycles.EmptyCyclesData L.μ.E L.μ.period.toNat L.w ∧
      wordB L.μ.E ((L.μ.period.toNat - L.w : ℕ) : ℤ) = 1) ∨
    (L.μ.W.Nonempty ∧ ∃ s t : ℤ, L.μ.IsPhases s t ∧ FullShift L s)

/-- **`rt:self-inner`, the reader case.**  At a self-rotational empty finer, or a positive case-(a)
finer at `v < w`, equal global contractions give the entire endpoint product unless the residue
conditions of the no-reader case hold. -/
def SelfInnerReader : Prop :=
  ∀ L : LandingData, Reflection L → (L.μ.W = ∅ ∨ (L.μ.case = .a ∧ L.μ.width < L.w)) →
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q → ¬ SelfInnerNoReader L →
      EndpointProductEq L.V L.V'

/-! ### A self-rotational finer is not mixed -/

theorem not_mixed_of_reflection {L : LandingData} (hR : Reflection L) : ¬ L.μ.case.IsMixed := by
  obtain ⟨t, ht⟩ := hR
  have hc := congrArg MarkedInner.case ht
  rw [← MarkedInner.translate_eq_translateBy, MarkedInner.translate_case, MarkedInner.rotate_case]
    at hc
  rintro (h | h) <;> rw [h] at hc <;> exact absurd hc (by decide)

/-! ### The no-reader case -/

/-- At an empty finer, a row `k = r - w` coprime to `r` with the no-reader closure fills every
row. -/
theorem empty_all_rows {J : Diagram} {r w : ℕ} (hd : EmptyCycles.EmptyCyclesData J r w)
    (hk : wordB J ((r - w : ℕ) : ℤ) = 1) (hg : Nat.gcd r w = 1) :
    ∀ x : ℕ, 0 < x → x < r → wordB J x = 1 := by
  have hw0 := hd.w_pos
  have hwr := hd.w_lt
  set k := r - w with hkdef
  have hcop : Nat.Coprime k r := by
    rw [Nat.coprime_comm, Nat.Coprime, hkdef]
    have : Nat.gcd r (r - w) = Nat.gcd r w := by
      rw [Nat.gcd_comm r (r - w), Nat.gcd_comm r w]
      conv_rhs => rw [show w = r - (r - w) by omega]
      exact (Nat.gcd_self_sub_left (by omega)).symm
    rw [this, hg]
  have hnz : ∀ j, 1 ≤ j → j < r → (j * k) % r ≠ 0 := by
    intro j hj1 hjr h0
    have hd' : r ∣ j * k := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_comm.mp hcop) hd')
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have orbit : ∀ j, 1 ≤ j → j < r → wordB J (((j * k) % r : ℕ) : ℤ) = 1 := by
    intro j hj1 hjr
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [zero_add, one_mul, Nat.mod_eq_of_lt (by omega)]; exact hk
      · have hx := ih hjpos (by omega)
        have hx0 := hnz j hjpos (by omega)
        have hxr := Nat.mod_lt (j * k) (show 0 < r by omega)
        have e : (j + 1) * k % r = ((j * k) % r + r - w) % r := by
          rw [show (j * k) % r + r - w = (j * k) % r + k by omega, Nat.add_mul, one_mul]
          simp [Nat.add_mod]
        rcases hd.rows ((j * k) % r) (by omega) hxr hx with h | ⟨h, -⟩
        · exact absurd (by rw [e]; exact h) (hnz (j + 1) (by omega) hjr)
        · rw [e]; exact h
  intro x hx0 hxr
  have : NeZero r := ⟨by omega⟩
  have hu : IsUnit (k : ZMod r) := (ZMod.unitOfCoprime k hcop).isUnit
  set j := ((x : ZMod r) * hu.unit⁻¹).val with hjdef
  have hjr : j < r := ZMod.val_lt _
  have hjk : (j * k) % r = x := by
    have e : ((j * k : ℕ) : ZMod r) = (x : ZMod r) := by
      push_cast
      rw [hjdef, ZMod.natCast_zmod_val, mul_assoc]
      rw [show ((hu.unit⁻¹ : (ZMod r)ˣ) : ZMod r) * (k : ZMod r) = 1 from hu.val_inv_mul, mul_one]
    have := (ZMod.natCast_eq_natCast_iff' (j * k) x r).1 e
    rw [this, Nat.mod_eq_of_lt hxr]
  have hj1 : 1 ≤ j := by
    by_contra h
    have : j = 0 := by omega
    rw [this, zero_mul, Nat.zero_mod] at hjk
    omega
  have := orbit j hj1 hjr
  rwa [hjk] at this

/-- **The no-reader case is impossible** at the minimum held on `E`: an empty finer is a column or
folds, and a positive finer folds. -/
theorem not_selfInnerNoReader {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hc : BranchCtx n F H χ ψ L) (hca : L.μ.W = ∅ ∨ L.μ.case = .a) : ¬ SelfInnerNoReader L := by
  have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
    Int.toNat_of_nonneg L.legal.period_pos.le
  rintro (⟨hW, hd, hk⟩ | ⟨hW, s, t, hph, hrow, hcol⟩)
  · rcases Nat.lt_or_ge (Nat.gcd L.μ.period.toNat L.w) 2 with hg1 | hg2
    · have hg : Nat.gcd L.μ.period.toNat L.w = 1 := by
        have := Nat.gcd_pos_of_pos_right L.μ.period.toNat hd.w_pos; omega
      have hall := empty_all_rows hd hk hg
      have hJ := hd.conn
      have hsp := hd.span_eq
      have hline := line_of_const hJ (by have := hd.w_pos; have := hd.w_lt; omega) (b := 1)
        (Or.inr rfl) (Or.inl fun j hj => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
          rw [closedX_interior (by omega) h2]
          exact hall j (by omega) (by omega))
      exact hc.2.2.2.1 hline
    · obtain ⟨K, A, u, hK, hA', hspK, -, hJ, hA2, hK2, -, -⟩ := hd.exists_chart hg2
      have hKl : (emptyMarkH K).IsLegal := emptyMarkH_isLegal hK
      have hper : (emptyMarkH K).period = (Nat.gcd L.μ.period.toNat L.w : ℤ) := by
        rw [OrdinaryFold.emptyMarkH_period hK, hspK]
      refine (not_improvingChart L) ⟨⟨A, emptyMarkH K⟩, ⟨hA', hA2, hK2, hKl⟩, ⟨u, hJ⟩, ?_, ?_⟩
      · change (emptyMarkH K).period ∣ _
        rw [hper, ← hrc]; exact_mod_cast Nat.gcd_dvd_left _ _
      · change (emptyMarkH K).period < _
        rw [hper, ← hrc]; exact_mod_cast hd.gcd_lt
  · have hca' : L.μ.case = .a := by
      rcases hca with h | h
      · exact absurd h (Finset.nonempty_iff_ne_empty.mp hW)
      · exact h
    have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
    obtain ⟨hpos, hlt⟩ := shiftNat_pos_lt L hl
    set r := L.μ.period.toNat with hrdef
    set d := shiftNat L with hddef
    set g := Nat.gcd d r with hg
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
    have hs1 := hph.1
    have hs2 := hph.2.1
    have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
    have hvr := hl.width_lt_period
    rcases Nat.lt_or_ge g 2 with hg1 | hg2
    · -- the orbit of `s` reaches the absent phase zero
      have hcop : Nat.Coprime d r := by unfold Nat.Coprime; omega
      have : NeZero r := ⟨by omega⟩
      set T := toZMod r (nativeRowSet L.μ.E r s.toNat) with hT
      have hsT : (s.toNat : ZMod r) ∈ T :=
        Finset.mem_image.2 ⟨s.toNat, Finset.mem_insert_self _ _, rfl⟩
      have orbit : ∀ j : ℕ, (s.toNat : ZMod r) + j * (d : ZMod r) ∈ T := by
        intro j
        induction j with
        | zero => simpa using hsT
        | succ j ih =>
          have := hrow _ ih
          push_cast
          rwa [add_one_mul, ← add_assoc]
      have hu : IsUnit (d : ZMod r) := (ZMod.unitOfCoprime d hcop).isUnit
      have h0 := orbit ((-(s.toNat : ZMod r)) * hu.unit⁻¹).val
      rw [ZMod.natCast_zmod_val, mul_assoc,
        show ((hu.unit⁻¹ : (ZMod r)ˣ) : ZMod r) * (d : ZMod r) = 1 from hu.val_inv_mul, mul_one,
        add_neg_cancel] at h0
      obtain ⟨k, hk, hk0⟩ := Finset.mem_image.1 h0
      have hkr : k < r := by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · omega
        · exact Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      have : k = 0 := by
        have := (ZMod.natCast_eq_natCast_iff' k 0 r).1 (by rw [hk0]; simp)
        rwa [Nat.mod_eq_of_lt hkr, Nat.zero_mod] at this
      subst this
      rcases Finset.mem_insert.1 hk with h | h
      · omega
      · exact absurd (Finset.mem_filter.1 h).2.1 (by norm_num)
    · have hsh : NativeShift L s t :=
        ⟨fun b hb _ => hrow b hb, fun c hc' _ => hcol c hc'⟩
      obtain ⟨hB', hC'⟩ := nativeCycles L s t L.legal hW hca' hph hsh hg2
      have hgr : g ∣ r := Nat.gcd_dvd_right _ _
      have hglt : g < r := lt_of_le_of_lt (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hlt
      obtain ⟨χ', h1, h2, h3, -⟩ := ordinary_fold L.legal hW hca' hph hg2 hgr hglt hB' hC'
      refine (not_improvingChart L) ⟨χ', h1, h2, ?_, ?_⟩
      · rw [h3, ← hrc]; exact_mod_cast hgr
      · rw [h3, ← hrc]; exact_mod_cast hglt

/-! ### Assembly -/

/-- `SelfInnerCoarse` at an empty or horizontal positive finer. -/
theorem selfInnerCoarse_horizontal (hA : SelfInnerActivation) (hP : PrincipalStar)
    (hX : SelfInnerReader) (hR : EndpointProductRecovery) {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hc : BranchCtx n F H χ ψ L) (hRef : Reflection L)
    (hca : L.μ.W = ∅ ∨ L.μ.case = .a) :
    (∃ t, L.V' = translate t L.V) ∨ ∃ t, L.V' = translate t (SkewGluing.rotate L.V) := by
  have hG := hA n F H χ ψ L hc hRef hca
  have hne := L.w_ne
  by_cases hW : L.μ.W = ∅
  · by_cases hN : SelfInnerNoReader L
    · exact absurd hN (not_selfInnerNoReader hc hca)
    · exact hR _ _ L.connV L.connV' L.span_eq (hX L hRef (Or.inl hW) hG hN)
  · have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    have hcaA : L.μ.case = .a := hca.resolve_left hW
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hP L hWn hcaA hlt hG
    · by_cases hN : SelfInnerNoReader L
      · exact absurd hN (not_selfInnerNoReader hc hca)
      · exact hR _ _ L.connV L.connV' L.span_eq (hX L hRef (Or.inr ⟨hcaA, hgt⟩) hG hN)

/-- **`SelfInnerCoarse`**, from `ph:activation` on the self-rotational finer, `rt:principal-star`,
the reader case of `rt:self-inner` and `rt:endpoint-product`.  A vertical finer is carried to a
horizontal one by whole antitransposition. -/
theorem selfInnerCoarse_of_split (hA : SelfInnerActivation) (hP : PrincipalStar)
    (hX : SelfInnerReader) (hR : EndpointProductRecovery) : SelfInnerCoarse := by
  intro n F H χ ψ L hc hRef
  have hnm := not_mixed_of_reflection hRef
  have lift : ((∃ t, L.V' = translate t L.V) ∨ ∃ t, L.V' = translate t (SkewGluing.rotate L.V)) →
      (∃ t, L.V' = translate t L.V) ∨ (∃ t, L.V' = translate t (SkewGluing.rotate L.V)) ∨
        ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf L.E ∧
          χ'.score < (⟨L.V, L.μ⟩ : Chart).score := by
    rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases hW : L.μ.W = ∅
  · exact lift (selfInnerCoarse_horizontal hA hP hX hR hc hRef (Or.inl hW))
  have hWn : L.μ.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  cases hcase : L.μ.case with
  | a => exact lift (selfInnerCoarse_horizontal hA hP hX hR hc hRef (Or.inr hcase))
  | b =>
    apply lift
    have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWn⟩
    have hRa : Reflection (L.anti hWn) := by
      change L.μ.anti.rotate.EquivTranslate L.μ.anti
      refine rotate_equivTranslate_of_anti (anti_isLegalNonempty hl) ?_ ?_
      · rw [MarkedInner.anti_case, AttachCase.isMixed_anti]; exact hnm
      · rw [MarkedInner.anti_anti]; exact hRef
    have hca : (L.anti hWn).μ.W = ∅ ∨ (L.anti hWn).μ.case = .a := by
      right; change L.μ.case.anti = .a; rw [hcase]; rfl
    have := selfInnerCoarse_horizontal hA hP hX hR (branchCtx_at hc hWn) hRa hca
    exact this
  | c => exact absurd (by rw [hcase]; exact Or.inl rfl) hnm
  | d => exact absurd (by rw [hcase]; exact Or.inr rfl) hnm

end SkewRibbonRecognition
