-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimData.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimSrc

/-!
# The enumerations of the fixed-block elimination, and the formula on the actual source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the formulas `rt:mixed-source-normalization` and
`rt:mixed-terminal-reader`.

* `exists_elim_data`: the fixed row phases `(X_W \ {v}) ∪ B₋`, the fixed column phases
  `(Ŷ \ {s}) ∪ C₋`, the lower rows `X_V \ {M}` and the returned columns `Y_V` have injective
  enumerations, and the low and high fixed phases correspond because `|X_W| = |Ŷ|` and
  `|B₋| = |C₋|`.
* `mixed_elim_source`: the Jacobi--Trudi determinant of the actual source `E = V ∘_μ J` of a legal
  mixed (d) finer with `v ∈ X_W`, in the increasing order with its top row replaced by the row of
  a readable replacement `r (M - d) + β`, is `ε K_J G_0^M τ^n` times the Jacobi--Trudi
  determinant of `V` in `T` with its top row replaced by the residual row, over every field of
  letters at which `det D_0`, `G_0`, `A_0` are nonzero.  The special case `β = v`, `d = 0` is
  `rt:mixed-source-normalization`, with the replaced row the top row itself.
* `mixed_terminal_reader`: the same identity in cofactors, `∑_y R_y h_{a - y}` on the left, with
  `R_y` the signed top-row cofactors of `E`, and `∑_y ρ_y C_y(T)` on the right, with `C_y(T)` the
  signed top-row cofactors of `V` in `T`; this is `rt:mixed-terminal-reader`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

section Enum

/-- A finite set of integers is enumerated by an injective family. -/
theorem exists_enum_int (S : Finset ℤ) :
    ∃ f : Fin S.card → ℤ, Function.Injective f ∧ ∀ x, (∃ i, f i = x) ↔ x ∈ S :=
  ⟨S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).injective, fun x => by
    constructor
    · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem rfl i
    · intro hx
      have := S.range_orderEmbOfFin rfl
      have hx' : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [this]; exact hx
      exact hx'⟩

/-- The same, with a prescribed cardinality. -/
theorem exists_enum_int' (S : Finset ℤ) (q : ℕ) (hq : S.card = q) :
    ∃ f : Fin q → ℤ, Function.Injective f ∧ ∀ x, (∃ i, f i = x) ↔ x ∈ S :=
  ⟨S.orderEmbOfFin hq, (S.orderEmbOfFin hq).injective, fun x => by
    constructor
    · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem hq i
    · intro hx
      have := S.range_orderEmbOfFin hq
      have hx' : x ∈ Set.range (S.orderEmbOfFin hq) := by rw [this]; exact hx
      exact hx'⟩

/-- A set of integers in `[0, M)` is enumerated by an injective family into `Fin M`. -/
theorem exists_enum_fin (M : ℕ) (S : Finset ℤ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < M) (q : ℕ)
    (hq : S.card = q) :
    ∃ f : Fin q → Fin M, Function.Injective f ∧ ∀ x : ℤ, (∃ i, (f i : ℤ) = x) ↔ x ∈ S := by
  obtain ⟨g, hg, hg'⟩ := exists_enum_int' S q hq
  have hmem : ∀ i, 0 ≤ g i ∧ g i < M := fun i => hS _ ((hg' _).mp ⟨i, rfl⟩)
  refine ⟨fun i => ⟨(g i).toNat, by have := hmem i; omega⟩, fun i j hij => hg ?_, fun x => ?_⟩
  · have := congrArg Fin.val hij
    simp only at this
    have h1 := hmem i; have h2 := hmem j
    omega
  · constructor
    · rintro ⟨i, rfl⟩
      apply (hg' _).mp
      refine ⟨i, ?_⟩
      have := hmem i
      simp only
      omega
    · intro hx
      obtain ⟨i, hi⟩ := (hg' x).mpr hx
      refine ⟨i, ?_⟩
      have := hS x hx
      simp only
      omega

/-- The cardinality of a subtype cut out of an enumeration. -/
theorem card_enum_subtype (S : Finset ℤ) {q : ℕ} (f : Fin q → ℤ) (hf : Function.Injective f)
    (hS : ∀ x, (∃ i, f i = x) ↔ x ∈ S) (P : ℤ → Prop) [DecidablePred P] :
    Fintype.card {i // P (f i)} = (S.filter P).card := by
  classical
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun i => P (f i)).image f = S.filter P := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(hS _).mp ⟨i, rfl⟩, hi⟩
    · rintro ⟨hx, hp⟩
      obtain ⟨i, rfl⟩ := (hS x).mpr hx
      exact ⟨i, hp, rfl⟩
  rw [← this, Finset.card_image_of_injective _ hf]

end Enum
section Data

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hV

open scoped Classical in
/-- **The enumerations of the elimination exist.**  The fixed row phases are
`(X_W \ {v}) ∪ B₋`, the fixed column phases are `(Ŷ \ {s}) ∪ C₋`, the lower rows of `V` are
`X_V \ {M}`, and the returned columns are `Y_V`; the low and high phases correspond because
`|X_W| = |Ŷ|` and `|B₋| = |C₋|`. -/
theorem exists_elim_data (hv : (μ.width : ℤ) ∈ markRows μ) :
    ∃ (n q : ℕ) (bph cph : Fin q → ℤ) (xlow : Fin n → Fin (span V))
      (ycol : Fin (n + 1) → Fin (span V))
      (σ : (Fin (span V) ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow))
      (αkD : {i // bph i ≤ (μ.width : ℤ)} ≃ {j // cph j ≤ (μ.width : ℤ)})
      (αrD : {i // ¬ bph i ≤ (μ.width : ℤ)} ≃ {j // ¬ cph j ≤ (μ.width : ℤ)}),
      Function.Injective bph ∧ Function.Injective cph ∧
      (∀ x, (∃ i, bph i = x) ↔ ((x ∈ markRows μ ∧ x ≠ μ.width) ∨ x ∈ privRows μ)) ∧
      (∀ x, (∃ i, cph i = x) ↔ ((x ∈ markCols μ t ∧ x ≠ s) ∨ x ∈ privCols μ)) ∧
      Function.Injective xlow ∧
      (∀ x : ℤ, (∃ i, (xlow i : ℤ) = x) ↔ (x ∈ betaX V ∧ x ≠ (span V : ℤ))) ∧
      Function.Injective ycol ∧ (∀ y : ℤ, (∃ i, (ycol i : ℤ) = y) ↔ y ∈ betaY V) := by
  classical
  have hM := span_pos hV
  have hMmem : ((span V : ℕ) : ℤ) ∈ betaX V :=
    (mem_betaX_iff_Xw hV _).mpr ⟨by omega, le_rfl, Xw_span hM⟩
  set low : Finset ℤ := (betaX V).erase ((span V : ℕ) : ℤ) with hlowdef
  have hlow : ∀ x ∈ low, 0 ≤ x ∧ x < (span V : ℕ) := by
    intro x hx
    rw [hlowdef, Finset.mem_erase] at hx
    have := (mem_betaX_iff_Xw hV x).mp hx.2
    omega
  have hcardX : (betaX V).card = low.card + 1 := (Finset.card_erase_add_one hMmem).symm
  have hcardY : (betaY V).card = low.card + 1 := by
    rw [card_betaY_eq_numRows hV, ← card_betaX_eq_numRows hV, hcardX]
  obtain ⟨xlow, hxi, hxl⟩ := exists_enum_fin (span V) low hlow low.card rfl
  obtain ⟨ycol, hyi, hyc⟩ := exists_enum_fin (span V) (betaY V)
    (fun y hy => by have := (mem_betaY_iff_Yw hV y).mp hy; omega) (low.card + 1) hcardY
  have hLcard : Fintype.card (LSet xlow) = span V - low.card := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin (span V) => x ∈ Set.range xlow)
    have h2 : Fintype.card {x : Fin (span V) // x ∈ Set.range xlow} = low.card := by
      rw [Fintype.card_congr (Equiv.ofInjective xlow hxi).symm, Fintype.card_fin]
    have h3 : Fintype.card {x : Fin (span V) // ¬ x ∈ Set.range xlow} = span V - low.card := by
      rw [h1, h2, Fintype.card_fin]
    exact h3
  have hnM : low.card ≤ span V := by
    have := Fintype.card_le_of_injective xlow hxi
    simpa using this
  let σ : (Fin (span V) ⊕ Unit) ≃ (Fin (low.card + 1) ⊕ LSet xlow) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum, hLcard]; omega)
  -- the fixed phases
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hsC : s ∈ markCols μ t := by
    have := (mixed_slots hl hc hph).1
    simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨by omega, ⟨by omega, hsv⟩, this⟩
  set SB : Finset ℤ := (markRows μ).erase (μ.width : ℤ) ∪ privRows μ with hSB
  set SC : Finset ℤ := (markCols μ t).erase s ∪ privCols μ with hSC
  have hdisjB : Disjoint ((markRows μ).erase (μ.width : ℤ)) (privRows μ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := (markRows_bounds (μ := μ) x (Finset.mem_of_mem_erase hx)).2
    have := (privRows_bounds (μ := μ) x hx').1
    omega
  have hdisjC : Disjoint ((markCols μ t).erase s) (privCols μ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := (markCols_bounds (μ := μ) (t := t) x (Finset.mem_of_mem_erase hx)).2
    have := (privCols_bounds (μ := μ) x hx').1
    omega
  have hcardE : ((markCols μ t).erase s).card = ((markRows μ).erase (μ.width : ℤ)).card := by
    rw [Finset.card_erase_of_mem hsC, Finset.card_erase_of_mem hv, markCols_card hl hc hph]
  have hcardSC : SC.card = SB.card := by
    rw [hSC, hSB, Finset.card_union_of_disjoint hdisjC, Finset.card_union_of_disjoint hdisjB,
      hcardE, privCols_card hl]
  obtain ⟨bph, hbi, hbp⟩ := exists_enum_int SB
  obtain ⟨cph, hci, hcp⟩ := exists_enum_int' SC SB.card hcardSC
  have hfiltB : SB.filter (· ≤ (μ.width : ℤ)) = (markRows μ).erase (μ.width : ℤ) := by
    ext x
    simp only [hSB, Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · have := (privRows_bounds (μ := μ) x h1).1; omega
    · intro h; exact ⟨Or.inl h, (markRows_bounds (μ := μ) x h.2).2⟩
  have hfiltC : SC.filter (· ≤ (μ.width : ℤ)) = (markCols μ t).erase s := by
    ext x
    simp only [hSC, Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · have := (privCols_bounds (μ := μ) x h1).1; omega
    · intro h; exact ⟨Or.inl h, (markCols_bounds (μ := μ) (t := t) x h.2).2⟩
  have hfiltB' : SB.filter (fun x => ¬ x ≤ (μ.width : ℤ)) = privRows μ := by
    ext x
    simp only [hSB, Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · have := (markRows_bounds (μ := μ) x h1.2).2; omega
      · exact h1
    · intro h; exact ⟨Or.inr h, by have := (privRows_bounds (μ := μ) x h).1; omega⟩
  have hfiltC' : SC.filter (fun x => ¬ x ≤ (μ.width : ℤ)) = privCols μ := by
    ext x
    simp only [hSC, Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · have := (markCols_bounds (μ := μ) (t := t) x h1.2).2; omega
      · exact h1
    · intro h; exact ⟨Or.inr h, by have := (privCols_bounds (μ := μ) x h).1; omega⟩
  have hk1 := card_enum_subtype SB bph hbi hbp (fun x => x ≤ (μ.width : ℤ))
  have hk2 := card_enum_subtype SC cph hci hcp (fun x => x ≤ (μ.width : ℤ))
  have hk3 := card_enum_subtype SB bph hbi hbp (fun x => ¬ x ≤ (μ.width : ℤ))
  have hk4 := card_enum_subtype SC cph hci hcp (fun x => ¬ x ≤ (μ.width : ℤ))
  rw [hfiltB] at hk1
  rw [hfiltC] at hk2
  rw [hfiltB'] at hk3
  rw [hfiltC'] at hk4
  let αkD : {i // bph i ≤ (μ.width : ℤ)} ≃ {j // cph j ≤ (μ.width : ℤ)} :=
    Fintype.equivOfCardEq (by rw [hk1, hk2, hcardE])
  let αrD : {i // ¬ bph i ≤ (μ.width : ℤ)} ≃ {j // ¬ cph j ≤ (μ.width : ℤ)} :=
    Fintype.equivOfCardEq (by rw [hk3, hk4, privCols_card hl])
  refine ⟨low.card, SB.card, bph, cph, xlow, ycol, σ, αkD, αrD, hbi, hci, ?_, ?_, hxi, ?_, hyi, hyc⟩
  · intro x
    rw [hbp x, hSB]
    simp only [Finset.mem_union, Finset.mem_erase]
    exact or_congr and_comm Iff.rfl
  · intro x
    rw [hcp x, hSC]
    simp only [Finset.mem_union, Finset.mem_erase]
    exact or_congr and_comm Iff.rfl
  · intro x
    rw [hxl x, hlowdef, Finset.mem_erase]
    exact and_comm

end Data

section Source

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hV

open scoped Classical in
/-- **`rt:mixed-source-normalization` and `rt:mixed-terminal-reader`.**  For the actual source
`E = V ∘_μ J` of a legal mixed (d) finer with `v ∈ X_W`, there are enumerations of the fixed
phases `bph`, `cph`, of the lower rows `xlow` and the columns `ycol` of `V`, and a sign `ε`, such
that for every field `K` of letters `h` with `h_m = 0` for `m < 0` and `det D_0`, `G_0`, `A_0`
nonzero, the Jacobi--Trudi determinant of `E` in the increasing order with its top row replaced by
the row of the readable replacement `r (M - d) + β` is `ε K_J G_0^M τ^n` times the Jacobi--Trudi
determinant of `V` in `T` with its top row replaced by the residual row.  Here `K_J` is
`(det D_0)^M det D_cap`, and `D_0 = (h_{b - c})`, `G`, `A`, `W`, `Z`, `τ`, `T` are as in
`elimSchur`, `tauOf`, `tOf`. -/
theorem mixed_elim_source (hv : (μ.width : ℤ) ∈ markRows μ) {K : Type*} [Field K] :
    ∃ (n q : ℕ) (bph cph : Fin q → ℤ) (xlow : Fin n → Fin (span V))
      (ycol : Fin (n + 1) → Fin (span V)) (αkD : {i // bph i ≤ (μ.width : ℤ)} ≃
        {j // cph j ≤ (μ.width : ℤ)}) (ε : ℤˣ) (top : Fin (betaX (μ.compose V)).card),
      (betaX (μ.compose V)).orderEmbOfFin rfl top = μ.period * ((span V : ℕ) : ℤ) + μ.width ∧
      ∀ (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) (β : ℤ) (d : ℕ) (hβ : β < μ.period)
        (hdβ : d = 0 → β ≤ μ.width) (hD : (constBlock h bph cph).det ≠ 0)
        (hG : coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 1) ≠ 0)
        (hA : coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 0) ≠ 0),
      (Matrix.updateRow
          (Matrix.of fun p p' : Fin (betaX (μ.compose V)).card =>
            h ((betaX (μ.compose V)).orderEmbOfFin rfl p -
              (betaY (μ.compose V)).orderEmbOfFin (card_eq_src hl hV) p')) top
          (fun p' => h (μ.period * (((span V : ℕ) : ℤ) - d) + β -
            (betaY (μ.compose V)).orderEmbOfFin (card_eq_src hl hV) p'))).det =
      (ε : K) * ((constBlock h bph cph).det ^ (span V) *
          (capBlock h μ.width bph cph αkD).det) *
        (coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 1)) ^ (span V) *
        (tauOf (elimSchur h μ.period bph cph μ.width t s β d)) ^ n *
        (Matrix.updateRow (jmat (tOf (elimSchur h μ.period bph cph μ.width t s β d))
            (xiV (span V) xlow) (fun j => (ycol j : ℤ))) 0
          (fun i => coeff (span V - (ycol i : ℕ))
            (elimSchur h μ.period bph cph μ.width t s β d 1 0 -
              C (tauOf (elimSchur h μ.period bph cph μ.width t s β d)) *
                (elimSchur h μ.period bph cph μ.width t s β d 1 1 *
                  tOf (elimSchur h μ.period bph cph μ.width t s β d)) +
              C (tauOf (elimSchur h μ.period bph cph μ.width t s β d) *
                coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 1 1)) *
                tOf (elimSchur h μ.period bph cph μ.width t s β d)))).det := by
  obtain ⟨n, q, bph, cph, xlow, ycol, σ, αkD, αrD, hbi, hci, hbph, hcph, hx, hxlow, hyi, hycol⟩ :=
    exists_elim_data hl hc hph hV hv
  obtain ⟨ε, top, htop, hmain⟩ := mixed_elim_actual (K := K) hl hc hph hV (M := span V) rfl bph cph
    hbi hci hbph hcph hv xlow hx hxlow ycol hyi hycol σ αkD αrD
  exact ⟨n, q, bph, cph, xlow, ycol, αkD, ε, top, htop, hmain⟩

end Source

section Reader

/-- The residual coefficients `[u^{M - y}] (W - τ Z T + τ Z_0 T)` of a Schur complement. -/
noncomputable def residual {K : Type*} [Field K] (S : Matrix (Fin 2) (Fin 2) K⟦X⟧) (M y : ℕ) : K :=
  coeff (M - y) (S 1 0 - C (tauOf S) * (S 1 1 * tOf S) + C (tauOf S * coeff 0 (S 1 1)) * tOf S)

theorem det_updateRow_eq_adjugate {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (i0 : n) (w : n → R) :
    (A.updateRow i0 w).det = ∑ j, w j * adjugate A j i0 := by
  have h := congrFun (cramer_eq_adjugate_mulVec Aᵀ w) i0
  rw [cramer_transpose_apply] at h
  rw [h, mulVec, dotProduct, ← adjugate_transpose]
  simp [mul_comm]

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hV

open scoped Classical in
/-- **`rt:mixed-terminal-reader`, in cofactors.**  The replaced-row determinant of
`mixed_elim_source` is the cofactor expansion `Φ(a) = ∑_y R_y h_{a - y}` along the top row on the
left, with `R_y` the signed top-row cofactors of `E`, and the cofactor expansion of the residual
row against the signed top-row cofactors `C_y(T)` of `V` on the right. -/
theorem mixed_terminal_reader (hv : (μ.width : ℤ) ∈ markRows μ) {K : Type*} [Field K] :
    ∃ (n q : ℕ) (bph cph : Fin q → ℤ) (xlow : Fin n → Fin (span V))
      (ycol : Fin (n + 1) → Fin (span V)) (αkD : {i // bph i ≤ (μ.width : ℤ)} ≃
        {j // cph j ≤ (μ.width : ℤ)}) (ε : ℤˣ) (top : Fin (betaX (μ.compose V)).card),
      (betaX (μ.compose V)).orderEmbOfFin rfl top = μ.period * ((span V : ℕ) : ℤ) + μ.width ∧
      ∀ (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) (β : ℤ) (d : ℕ) (hβ : β < μ.period)
        (hdβ : d = 0 → β ≤ μ.width) (hD : (constBlock h bph cph).det ≠ 0)
        (hG : coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 1) ≠ 0)
        (hA : coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 0) ≠ 0),
      ∑ p' : Fin (betaX (μ.compose V)).card,
        h (μ.period * (((span V : ℕ) : ℤ) - d) + β -
          (betaY (μ.compose V)).orderEmbOfFin (card_eq_src hl hV) p') *
        adjugate (Matrix.of fun p p' : Fin (betaX (μ.compose V)).card =>
            h ((betaX (μ.compose V)).orderEmbOfFin rfl p -
              (betaY (μ.compose V)).orderEmbOfFin (card_eq_src hl hV) p')) p' top =
      (ε : K) * ((constBlock h bph cph).det ^ (span V) *
          (capBlock h μ.width bph cph αkD).det) *
        (coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 1)) ^ (span V) *
        (tauOf (elimSchur h μ.period bph cph μ.width t s β d)) ^ n *
        ∑ i : Fin (n + 1),
          residual (elimSchur h μ.period bph cph μ.width t s β d) (span V) (ycol i) *
            adjugate (jmat (tOf (elimSchur h μ.period bph cph μ.width t s β d))
              (xiV (span V) xlow) (fun j => (ycol j : ℤ))) i 0 := by
  obtain ⟨n, q, bph, cph, xlow, ycol, αkD, ε, top, htop, hmain⟩ :=
    mixed_elim_source (K := K) hl hc hph hV hv
  refine ⟨n, q, bph, cph, xlow, ycol, αkD, ε, top, htop, fun h hneg β d hβ hdβ hD hG hA => ?_⟩
  have := hmain h hneg β d hβ hdβ hD hG hA
  rw [det_updateRow_eq_adjugate, det_updateRow_eq_adjugate] at this
  exact this

end Reader

end SkewRibbonRecognition
