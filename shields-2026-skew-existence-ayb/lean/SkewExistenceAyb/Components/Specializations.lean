/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.Localization.FractionRing
import SkewExistenceAyb.Components.Orders

/-!
# Generic specializations: Macdonald, Hall--Littlewood and Jack

`cor:generic-specialization`.  The skew Macdonald functions `P_{λ/μ}(x; q, t)` and
`Q_{λ/μ}(x; q, t)`, the skew Hall--Littlewood functions and the skew Jack functions are defined
by their tableau formulas: the coefficient of a semistandard tableau is the product over its
horizontal strips of the factors `ψ` (for `P`) or `φ` (for `Q`), which are built from the hook
weights `b_λ(s)`.  Every weight is regular at the specialization point with value one, so
proportionality over the rational function field forces `s_F = s_G`.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing MvPolynomial SkewExistenceAyb.Classification

variable {N : ℕ}

/-! ### Regularity at a point -/

section Regular

variable {A L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
  (ev : A →+* ℚ)

/-- `f` is regular at the point `ev`, with value `v`. -/
def IsReg (f : L) (v : ℚ) : Prop :=
  ∃ a b : A, ev b ≠ 0 ∧ ev a = v * ev b ∧ f * algebraMap A L b = algebraMap A L a

variable {ev} {f g : L} {v w : ℚ}

theorem isReg_natCast (k : ℕ) : IsReg ev (k : L) k :=
  ⟨k, 1, by simp, by simp, by simp⟩

theorem isReg_one : IsReg ev (1 : L) 1 := ⟨1, 1, by simp, by simp, by simp⟩

theorem IsReg.mul (h : IsReg ev f v) (h' : IsReg ev g w) : IsReg ev (f * g) (v * w) := by
  obtain ⟨a, b, nb, e, q⟩ := h
  obtain ⟨c, d, nd, e', q'⟩ := h'
  refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero nb nd, ?_, ?_⟩
  · rw [map_mul, map_mul, e, e']
    ring
  · rw [map_mul, map_mul, ← q, ← q']
    ring

theorem IsReg.add (h : IsReg ev f v) (h' : IsReg ev g w) : IsReg ev (f + g) (v + w) := by
  obtain ⟨a, b, nb, e, q⟩ := h
  obtain ⟨c, d, nd, e', q'⟩ := h'
  refine ⟨a * d + c * b, b * d, by rw [map_mul]; exact mul_ne_zero nb nd, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, e, e']
    ring
  · rw [map_add, map_mul, map_mul, map_mul, ← q, ← q']
    ring

theorem isReg_sum {ι : Type*} (s : Finset ι) (f : ι → L) (v : ι → ℚ)
    (h : ∀ i ∈ s, IsReg ev (f i) (v i)) : IsReg ev (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, by simp, by simp, by simp⟩
  | cons a s ha ih =>
    rw [sum_cons, sum_cons]
    exact (h a (mem_cons_self _ _)).add (ih fun i hi => h i (mem_cons_of_mem hi))

theorem isReg_prod_one {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, IsReg ev (f i) 1) :
    IsReg ev (∏ i ∈ s, f i) 1 := by
  induction s using Finset.cons_induction with
  | empty => exact isReg_one
  | cons a s ha ih =>
    rw [prod_cons, ← one_mul (1 : ℚ)]
    exact (h a (mem_cons_self _ _)).mul (ih fun i hi => h i (mem_cons_of_mem hi))

theorem IsReg.unique (h : IsReg ev f v) (h' : IsReg ev f w) : v = w := by
  obtain ⟨a, b, nb, e, q⟩ := h
  obtain ⟨c, d, nd, e', q'⟩ := h'
  have : a * d = c * b := by
    refine IsFractionRing.injective A L ?_
    rw [map_mul, map_mul, ← q, ← q']
    ring
  have := congrArg ev this
  rw [map_mul, map_mul, e, e', mul_assoc, mul_assoc, mul_comm (ev d)] at this
  exact mul_right_cancel₀ (mul_ne_zero nb nd) this

theorem IsReg.ne_zero (h : IsReg ev f v) (hv : v ≠ 0) : f ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, nb, e, q⟩ := h
  rw [zero_mul] at q
  have : a = 0 := IsFractionRing.injective A L (by rw [map_zero, ← q])
  rw [this, map_zero] at e
  exact mul_ne_zero hv nb e.symm

theorem IsReg.inv (h : IsReg ev f v) (hv : v ≠ 0) : IsReg ev f⁻¹ v⁻¹ := by
  have f0 := h.ne_zero hv
  obtain ⟨a, b, nb, e, q⟩ := h
  refine ⟨b, a, by rw [e]; exact mul_ne_zero hv nb, ?_, ?_⟩
  · rw [e, inv_mul_cancel_left₀ hv]
  · rw [← q, inv_mul_cancel_left₀ f0]

theorem IsReg.div_one (h : IsReg ev f 1) (h' : IsReg ev g 1) : IsReg ev (f / g) 1 := by
  rw [div_eq_mul_inv]
  have := h.mul (h'.inv one_ne_zero)
  rwa [inv_one, mul_one] at this

end Regular

/-! ### Tableau formulas -/

/-- The arm length of `s` in the diagram `κ`. -/
def arm (κ : Diagram) (s : ℤ × ℤ) : ℕ := #{x ∈ κ | x.1 = s.1 ∧ s.2 < x.2}

/-- The leg length of `s` in the diagram `κ`. -/
def leg (κ : Diagram) (s : ℤ × ℤ) : ℕ := #{x ∈ κ | x.2 = s.2 ∧ s.1 < x.1}

variable {L : Type*} [Field L]

/-- The hook weight `b_κ(s)` built from a value for each arm and leg: `1` outside `κ`. -/
def hookWeight (b : ℕ → ℕ → L) (κ : Diagram) (s : ℤ × ℤ) : L :=
  if s ∈ κ then b (arm κ s) (leg κ s) else 1

/-- The cells of `κ` in a row of the strip `κ / ν` and in no column of it. -/
def rowOnly (κ ν : Diagram) : Diagram :=
  {s ∈ κ | (∃ x ∈ κ \ ν, x.1 = s.1) ∧ ¬ ∃ x ∈ κ \ ν, x.2 = s.2}

/-- The cells of `κ` in a column of the strip `κ / ν`. -/
def colCells (κ ν : Diagram) : Diagram := {s ∈ κ | ∃ x ∈ κ \ ν, x.2 = s.2}

/-- The factor `ψ_{κ/ν}` of the `P`-functions. -/
def psiStrip (b : ℕ → ℕ → L) (κ ν : Diagram) : L :=
  ∏ s ∈ rowOnly κ ν, hookWeight b ν s / hookWeight b κ s

/-- The factor `φ_{κ/ν}` of the `Q`-functions. -/
def phiStrip (b : ℕ → ℕ → L) (κ ν : Diagram) : L :=
  ∏ s ∈ colCells κ ν, hookWeight b κ s / hookWeight b ν s

/-- The straight diagram of a Young diagram. -/
def youngCells (lam : YoungDiagram) : Diagram := skewDiagram lam ⊥

/-- The shape after the letters below `i` of a tableau of shape `λ / μ`. -/
def shapeAt (lam mu : YoungDiagram) (T : SSYT (skewDiagram lam mu) N) (i : ℕ) : Diagram :=
  youngCells mu ∪ (univ.filter fun x : skewDiagram lam mu => (T.1 x : ℕ) < i).image Subtype.val

/-- The coefficient of the monomial of content `γ` given by a tableau formula. -/
noncomputable def tableauCoeff (strip : Diagram → Diagram → L) (lam mu : YoungDiagram)
    (γ : Fin N → ℕ) : L := by
  classical
  exact ∑ T ∈ univ.filter (fun T : SSYT (skewDiagram lam mu) N => ∀ i, content T.1 i = γ i),
    ∏ i ∈ range N, strip (shapeAt lam mu T (i + 1)) (shapeAt lam mu T i)

/-- Two skew functions given by the tableau formula are proportional over `L`, in every number of
variables. -/
def Proportional (strip : Diagram → Diagram → L) (lam mu lam' mu' : YoungDiagram) : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (N : ℕ) (γ : Fin N → ℕ),
    tableauCoeff strip lam mu γ = c * tableauCoeff strip lam' mu' γ

/-- **The specialization principle**: if every strip factor is regular at a point with value one,
proportional skew functions have equal skew Schur functions. -/
theorem cellSchur_eq_of_proportional {A : Type*} [CommRing A] [IsDomain A] [Algebra A L]
    [IsFractionRing A L] (ev : A →+* ℚ) (strip : Diagram → Diagram → L)
    (hstrip : ∀ κ ν, IsReg ev (strip κ ν) 1) {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam)
    (hmu' : mu' ≤ lam') (h : Proportional strip lam mu lam' mu') :
    cellSchur (skewDiagram lam mu) = cellSchur (skewDiagram lam' mu') := by
  classical
  obtain ⟨c, -, h⟩ := h
  set F := skewDiagram lam mu with hF
  set G := skewDiagram lam' mu' with hG
  have Fs : IsSkew F := isSkew_skewDiagram lam mu
  have Gs : IsSkew G := isSkew_skewDiagram lam' mu'
  have reg : ∀ (lam mu : YoungDiagram) (N : ℕ) (γ : Fin N → ℕ),
      IsReg ev (tableauCoeff strip lam mu γ) (kostka (skewDiagram lam mu) γ) := by
    intro lam mu N γ
    have e : (kostka (skewDiagram lam mu) γ : ℚ)
        = ∑ _T ∈ univ.filter (fun T : SSYT (skewDiagram lam mu) N => ∀ i, content T.1 i = γ i),
          (1 : ℚ) := by
      rw [sum_const, nsmul_eq_mul, mul_one, kostka, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    unfold tableauCoeff
    rw [e]
    exact isReg_sum _ _ _ fun T _ => isReg_prod_one _ _ fun i _ => hstrip _ _
  set M := G.card with hM
  set γ0 := content (columnFill (D := G) (le_refl M)) with hγ0
  have g0 : IsReg ev (tableauCoeff strip lam' mu' γ0) 1 := by
    have := reg lam' mu' M γ0
    rwa [← hG, hγ0, kostka_columnFill Gs, Nat.cast_one] at this
  have creg : IsReg ev c (kostka F γ0) := by
    have e : c = tableauCoeff strip lam mu γ0 / tableauCoeff strip lam' mu' γ0 := by
      rw [h, mul_div_cancel_right₀ _ (g0.ne_zero one_ne_zero)]
    have := (reg lam mu M γ0).mul (g0.inv one_ne_zero)
    rwa [inv_one, mul_one, ← div_eq_mul_inv, ← e] at this
  have key : ∀ (N : ℕ) (γ : Fin N → ℕ),
      (kostka F γ : ℚ) = (kostka F γ0 : ℚ) * kostka G γ := by
    intro N γ
    have h1 := reg lam mu N γ
    rw [h] at h1
    exact h1.unique (creg.mul (reg lam' mu' N γ))
  have hsmul : cellSchur F = (kostka F γ0 : ℚ) • cellSchur G := by
    refine eq_of_evalComplete_eq fun N => ?_
    rw [map_smul]
    ext d
    have : d = expOf (Finsupp.equivFunOnFinite d) := by simp [expOf]
    rw [this, coeff_smul, coeff_evalComplete Fs, coeff_evalComplete Gs, smul_eq_mul]
    exact key N _
  rw [hsmul, (eq_and_colCount_eq_of_smul Fs Gs hsmul).1, one_smul]

theorem isReg_hookWeight {A : Type*} [CommRing A] [IsDomain A] [Algebra A L] [IsFractionRing A L]
    (ev : A →+* ℚ) (b : ℕ → ℕ → L) (hb : ∀ a l, IsReg ev (b a l) 1) (κ : Diagram) (s : ℤ × ℤ) :
    IsReg ev (hookWeight b κ s) 1 := by
  unfold hookWeight
  split_ifs
  · exact hb _ _
  · exact isReg_one

theorem isReg_psiStrip {A : Type*} [CommRing A] [IsDomain A] [Algebra A L] [IsFractionRing A L]
    (ev : A →+* ℚ) (b : ℕ → ℕ → L) (hb : ∀ a l, IsReg ev (b a l) 1) (κ ν : Diagram) :
    IsReg ev (psiStrip b κ ν) 1 :=
  isReg_prod_one _ _ fun s _ =>
    (isReg_hookWeight ev b hb ν s).div_one (isReg_hookWeight ev b hb κ s)

theorem isReg_phiStrip {A : Type*} [CommRing A] [IsDomain A] [Algebra A L] [IsFractionRing A L]
    (ev : A →+* ℚ) (b : ℕ → ℕ → L) (hb : ∀ a l, IsReg ev (b a l) 1) (κ ν : Diagram) :
    IsReg ev (phiStrip b κ ν) 1 :=
  isReg_prod_one _ _ fun s _ =>
    (isReg_hookWeight ev b hb κ s).div_one (isReg_hookWeight ev b hb ν s)

/-! ### Macdonald -/

/-- The field `ℚ(q, t)`. -/
abbrev QtField : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- `b_λ(s) = (1 - q^a t^{l+1}) / (1 - q^{a+1} t^l)`. -/
noncomputable def macdonaldWeight (a l : ℕ) : QtField :=
  algebraMap (MvPolynomial (Fin 2) ℚ) QtField (1 - X 0 ^ a * X 1 ^ (l + 1))
    / algebraMap (MvPolynomial (Fin 2) ℚ) QtField (1 - X 0 ^ (a + 1) * X 1 ^ l)

theorem isReg_macdonaldWeight (a l : ℕ) :
    IsReg (L := QtField) (constantCoeff (σ := Fin 2) (R := ℚ)) (macdonaldWeight a l) 1 := by
  have n : constantCoeff (σ := Fin 2) (R := ℚ) (1 - X 0 ^ a * X 1 ^ (l + 1)) = 1 := by
    simp
  have d : constantCoeff (σ := Fin 2) (R := ℚ) (1 - X 0 ^ (a + 1) * X 1 ^ l) = 1 := by
    simp
  have d0 : algebraMap (MvPolynomial (Fin 2) ℚ) QtField (1 - X 0 ^ (a + 1) * X 1 ^ l) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h
    rw [h, map_zero] at d
    exact zero_ne_one d
  refine ⟨_, _, by rw [d]; exact one_ne_zero, by rw [n, d, mul_one], ?_⟩
  exact div_mul_cancel₀ _ d0

/-! ### Hall--Littlewood and Jack -/

/-- The field `ℚ(t)`, and `ℚ(α)`. -/
abbrev RatField : Type := FractionRing (Polynomial ℚ)

/-- The Hall--Littlewood weight: the Macdonald weight at `q = 0`. -/
noncomputable def hallLittlewoodWeight (a l : ℕ) : RatField :=
  algebraMap (Polynomial ℚ) RatField (if a = 0 then 1 - Polynomial.X ^ (l + 1) else 1)

theorem isReg_hallLittlewoodWeight (a l : ℕ) :
    IsReg (L := RatField) (Polynomial.evalRingHom (0 : ℚ)) (hallLittlewoodWeight a l) 1 := by
  unfold hallLittlewoodWeight
  refine ⟨if a = 0 then 1 - Polynomial.X ^ (l + 1) else 1, 1, by simp, ?_,
    by rw [map_one (algebraMap (Polynomial ℚ) RatField), mul_one]⟩
  split_ifs <;> simp

/-- The Jack weight `(α a + l + 1) / (α a + l + α)`. -/
noncomputable def jackWeight (a l : ℕ) : RatField :=
  algebraMap (Polynomial ℚ) RatField (Polynomial.X * (a : Polynomial ℚ) + (l : Polynomial ℚ) + 1)
    / algebraMap (Polynomial ℚ) RatField
      (Polynomial.X * (a : Polynomial ℚ) + (l : Polynomial ℚ) + Polynomial.X)

theorem isReg_jackWeight (a l : ℕ) :
    IsReg (L := RatField) (Polynomial.evalRingHom (1 : ℚ)) (jackWeight a l) 1 := by
  set num : Polynomial ℚ := Polynomial.X * (a : Polynomial ℚ) + (l : Polynomial ℚ) + 1 with hnum
  set den : Polynomial ℚ := Polynomial.X * (a : Polynomial ℚ) + (l : Polynomial ℚ) + Polynomial.X
    with hden
  have n : Polynomial.evalRingHom (1 : ℚ) num = (a + l + 1 : ℕ) := by
    simp [hnum]
  have d : Polynomial.evalRingHom (1 : ℚ) den = (a + l + 1 : ℕ) := by
    simp [hden]
  have pos : ((a + l + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have d0 : algebraMap (Polynomial ℚ) RatField den ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h
    rw [h, map_zero] at d
    exact pos d.symm
  refine ⟨num, den, by rw [d]; exact pos, by rw [n, d, one_mul], ?_⟩
  exact div_mul_cancel₀ _ d0

/-! ### The corollary -/

/-- **`cor:generic-specialization`, Macdonald `P`**. -/
theorem cellSchur_eq_of_macdonaldP {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam)
    (hmu' : mu' ≤ lam') (h : Proportional (psiStrip macdonaldWeight) lam mu lam' mu') :
    cellSchur (skewDiagram lam mu) = cellSchur (skewDiagram lam' mu') :=
  cellSchur_eq_of_proportional (constantCoeff (σ := Fin 2) (R := ℚ)) _
    (isReg_psiStrip _ _ isReg_macdonaldWeight) hmu hmu' h

/-- **`cor:generic-specialization`, Macdonald `Q`**. -/
theorem cellSchur_eq_of_macdonaldQ {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam)
    (hmu' : mu' ≤ lam') (h : Proportional (phiStrip macdonaldWeight) lam mu lam' mu') :
    cellSchur (skewDiagram lam mu) = cellSchur (skewDiagram lam' mu') :=
  cellSchur_eq_of_proportional (constantCoeff (σ := Fin 2) (R := ℚ)) _
    (isReg_phiStrip _ _ isReg_macdonaldWeight) hmu hmu' h

/-- **`cor:generic-specialization`, Hall--Littlewood `P`**. -/
theorem cellSchur_eq_of_hallLittlewoodP {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam)
    (hmu' : mu' ≤ lam') (h : Proportional (psiStrip hallLittlewoodWeight) lam mu lam' mu') :
    cellSchur (skewDiagram lam mu) = cellSchur (skewDiagram lam' mu') :=
  cellSchur_eq_of_proportional (Polynomial.evalRingHom (0 : ℚ)) _
    (isReg_psiStrip _ _ isReg_hallLittlewoodWeight) hmu hmu' h

/-- **`cor:generic-specialization`, Hall--Littlewood `Q`**. -/
theorem cellSchur_eq_of_hallLittlewoodQ {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam)
    (hmu' : mu' ≤ lam') (h : Proportional (phiStrip hallLittlewoodWeight) lam mu lam' mu') :
    cellSchur (skewDiagram lam mu) = cellSchur (skewDiagram lam' mu') :=
  cellSchur_eq_of_proportional (Polynomial.evalRingHom (0 : ℚ)) _
    (isReg_phiStrip _ _ isReg_hallLittlewoodWeight) hmu hmu' h

/-- **`cor:generic-specialization`, Jack `P`**. -/
theorem cellSchur_eq_of_jackP {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam)
    (hmu' : mu' ≤ lam') (h : Proportional (psiStrip jackWeight) lam mu lam' mu') :
    cellSchur (skewDiagram lam mu) = cellSchur (skewDiagram lam' mu') :=
  cellSchur_eq_of_proportional (Polynomial.evalRingHom (1 : ℚ)) _
    (isReg_psiStrip _ _ isReg_jackWeight) hmu hmu' h

/-- **`cor:generic-specialization`, Jack `Q`**. -/
theorem cellSchur_eq_of_jackQ {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam)
    (hmu' : mu' ≤ lam') (h : Proportional (phiStrip jackWeight) lam mu lam' mu') :
    cellSchur (skewDiagram lam mu) = cellSchur (skewDiagram lam' mu') :=
  cellSchur_eq_of_proportional (Polynomial.evalRingHom (1 : ℚ)) _
    (isReg_phiStrip _ _ isReg_jackWeight) hmu hmu' h

/-! ### The consequences for connected diagrams

Each of the six theorems above gives `s_F = s_G`; the two statements below then bound the mates
of a connected diagram. -/

/-- At most `2 ^ r` connected diagrams up to translation have the function of a connected `F`.
Conditional on `thm:connected`(ii). -/
theorem ncard_normalizedSchurClass_eq (h : ConnectedCountStatement) {F : Diagram}
    {P : Presentation} (hP : IsIrreducibleFactorization P.first P.marks) (hPF : P.Presents F) :
    (normalizedSchurClass F).ncard = 2 ^ P.asymmetryCount :=
  h F P hP hPF

/-- If a connected `F` admits no proper chart, a connected diagram with the same function is a
translate of `F` or of `F*`.  Conditional on `thm:first-mark`. -/
theorem isTranslate_or_rotate_of_not_hasProperChart (h : FirstMarkStatement) {F G : Diagram}
    (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (hFG : cellSchur G = cellSchur F)
    (hc : ¬ HasProperChart F) : IsTranslate F G ∨ IsTranslate (rotate F) G := by
  by_contra hcon
  push Not at hcon
  exact hc (h F hF ⟨G, hG, hFG, hcon.1, hcon.2⟩)

end SkewExistenceAyb.Components
