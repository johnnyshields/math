/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.SlabRows

/-!
# Placements in two domains of different lengths

`lem:short-slab` compares a placement of a test in one slab with a placement in another, whose
domains need not have the same length.

* `boards_difference`: the difference of `eq:ordered` at two placements in two domains.
* `RowPlacementTwo.row`: `eq:positioned-row` from two such placements;
  `subtractedRows_of_two_domains` gives `Slab.SubtractedRows`.
* `two_domain_identity`, `rowPlacementTwo_of_words`: the two domains of two coequal pairs.  The
  derivative and the quadratic terms are discharged; the fixed terms are asked for only when the
  adjusted length `t` reaches `T + u`.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words Finset

/-- **The difference of `eq:ordered` at placements in two domains.**  The lists agree at the row,
the column and the derivative column; the derivatives and quadratic parts agree; the fixed
entries agree wherever their multipliers do not vanish. -/
theorem boards_difference {K : Type*} [CommRing K] (B₁ B₂ : Board K) {x₁ x₂ : ℤ}
    {T t I₁ I₂ J₁ J₂ U : ℕ} (he : B₂.e = B₁.e) (hI₁ : (I₁ : ℤ) = x₁ + t - B₁.e)
    (hI₂ : (I₂ : ℤ) = x₂ + t - B₁.e) (hJ₁ : (J₁ : ℤ) = x₁ + T) (hJ₂ : (J₂ : ℤ) = x₂ + T)
    (hIl₁ : I₁ ≤ B₁.l) (hIl₂ : I₂ ≤ B₂.l) (hJl₁ : J₁ ≤ B₁.l) (hJl₂ : J₂ ≤ B₂.l) (ht : 0 < t)
    (htl₁ : t ≤ B₁.l) (htl₂ : t ≤ B₂.l) (hU₁ : B₁.e + B₁.l < U) (hU₂ : B₁.e + B₂.l < U)
    (hderiv : B₁.deriv I₁ (B₁.l - J₁) (B₁.l - t) = B₂.deriv I₂ (B₂.l - J₂) (B₂.l - t))
    (hquad : quadPart B₁.X I₁ (B₁.l - J₁) (B₁.l - t)
      = quadPart B₂.X I₂ (B₂.l - J₂) (B₂.l - t))
    (harmI : ∀ u < U, B₁.arm u I₁ = B₂.arm u I₂)
    (harmT : ∀ u < U, B₁.arm u (B₁.l - t) = B₂.arm u (B₂.l - t))
    (harmJ : ∀ u < U, B₁.arm u (B₁.l - J₁) = B₂.arm u (B₂.l - J₂))
    (hterm : ∀ u < U, B₁.arm u I₁ * (B₁.ent ((B₁.l : ℤ) - t) ((B₁.l : ℤ) - t + T + u)
      - B₂.ent ((B₂.l : ℤ) - t) ((B₂.l : ℤ) - t + T + u)) = 0)
    (hinit : ∀ u < U, B₁.arm u (B₁.l - J₁)
      * (B₁.ent ((t : ℤ) - T - u) t - B₂.ent ((t : ℤ) - T - u) t) = 0) :
    ∑ u ∈ range U,
      ((B₁.arm u I₁ + B₁.arm u (B₁.l - t)) * (B₁.ent (x₁ - u) J₁ - B₂.ent (x₂ - u) J₂)
        - (B₁.arm u (B₁.l - J₁) + B₁.arm u (B₁.l - t))
          * (B₁.ent I₁ ((J₁ : ℤ) + t - B₁.e + u)
            - B₂.ent I₂ ((J₂ : ℤ) + t - B₁.e + u))) = 0 := by
  have h1 := B₁.ordered_arms (x := x₁) (T := T) (t := t) (I := I₁) (J := J₁) (U := U) hI₁ hJ₁
    hIl₁ hJl₁ ht htl₁ hU₁
  have h2 := B₂.ordered_arms (x := x₂) (T := T) (t := t) (I := I₂) (J := J₂) (U := U)
    (by rw [he]; exact hI₂) hJ₂ hIl₂ hJl₂ ht htl₂ (by rw [he]; exact hU₂)
  rw [hderiv, hquad, h2] at h1
  have key := sub_eq_zero.2 (add_right_cancel h1).symm
  rw [← sum_sub_distrib] at key
  refine Eq.trans (sum_congr rfl fun u hu => ?_) key
  have hu' := mem_range.1 hu
  simp only [Board.arms, he]
  rw [← harmI u hu', ← harmT u hu', ← harmJ u hu']
  linear_combination hterm u hu' - hinit u hu'

/-! ## The positioned row -/

variable {b : ℕ}

/-- Two placements of the row at residue `s`, column residue `X`, adjusted length `k`, in two
domains: `z u` and `m u` are the differences of the two moving families. -/
structure RowPlacementTwo [NeZero b] (e : ℕ) (Q : ℕ → ZMod b → HField) (ρ k : ℕ)
    (X s : ZMod b) (z m : ℕ → HField) : Prop where
  data : ∃ (B₁ B₂ : Board HField) (x₁ x₂ : ℤ) (T t I₁ I₂ J₁ J₂ U : ℕ),
    B₁.e = e ∧ B₂.e = e ∧ b ≤ U ∧ k < U ∧ e + B₁.l < U ∧ e + B₂.l < U ∧
    (I₁ : ℤ) = x₁ + t - e ∧ (I₂ : ℤ) = x₂ + t - e ∧ (J₁ : ℤ) = x₁ + T ∧
    (J₂ : ℤ) = x₂ + T ∧ I₁ ≤ B₁.l ∧ I₂ ≤ B₂.l ∧ J₁ ≤ B₁.l ∧ J₂ ≤ B₂.l ∧ 0 < t ∧
    t ≤ B₁.l ∧ t ≤ B₂.l ∧
    B₁.deriv I₁ (B₁.l - J₁) (B₁.l - t) = B₂.deriv I₂ (B₂.l - J₂) (B₂.l - t) ∧
    quadPart B₁.X I₁ (B₁.l - J₁) (B₁.l - t) = quadPart B₂.X I₂ (B₂.l - J₂) (B₂.l - t) ∧
    (∀ u < U, B₁.arm u I₁ = B₂.arm u I₂ ∧ B₁.arm u (B₁.l - t) = B₂.arm u (B₂.l - t) ∧
      B₁.arm u (B₁.l - J₁) = B₂.arm u (B₂.l - J₂)) ∧
    (∀ u < U, B₁.arm u I₁ * (B₁.ent ((B₁.l : ℤ) - t) ((B₁.l : ℤ) - t + T + u)
      - B₂.ent ((B₂.l : ℤ) - t) ((B₂.l : ℤ) - t + T + u)) = 0) ∧
    (∀ u < U, B₁.arm u (B₁.l - J₁)
      * (B₁.ent ((t : ℤ) - T - u) t - B₂.ent ((t : ℤ) - T - u) t) = 0) ∧
    (∀ u < U, B₁.arm u I₁ = Q u (s + (X + k - u))) ∧
    (∀ u < U, B₁.arm u (B₁.l - t) = -Q u s) ∧
    (∀ u < U, B₁.arm u (B₁.l - J₁) = -Q u (X + ρ - e)) ∧
    (∀ u < U, z u = B₁.ent (x₁ - u) J₁ - B₂.ent (x₂ - u) J₂) ∧
    (∀ u < U, m u = B₁.ent I₁ ((J₁ : ℤ) + t - e + u)
      - B₂.ent I₂ ((J₂ : ℤ) + t - e + u)) ∧
    (∀ u < U, b ≤ u → z u * (Q u (s + (X + k - u)) - Q u s) = 0) ∧
    (∀ u < U, k < u → m u * (Q u (X + ρ - e) + Q u s) = 0)

/-- **`eq:positioned-row`** from placements in two domains. -/
theorem RowPlacementTwo.row [NeZero b] {e ρ k : ℕ} {Q : ℕ → ZMod b → HField} {X s : ZMod b}
    {z m : ℕ → HField} (P : RowPlacementTwo e Q ρ k X s z m) :
    0 = firstSum Q z (fun u => X + k - u) s
      + ∑ u ∈ range (k + 1), m u * (Q u (X + ρ - e) + Q u s) := by
  obtain ⟨B₁, B₂, x₁, x₂, T, t, I₁, I₂, J₁, J₂, U, he₁, he₂, hbU, hkU, hU₁, hU₂, hI₁, hI₂, hJ₁,
    hJ₂, hIl₁, hIl₂, hJl₁, hJl₂, ht, htl₁, htl₂, hderiv, hquad, harm, hterm, hinit, hstart,
    hcol, hend, hz, hm, ztail, mtail⟩ := P.data
  have H := boards_difference B₁ B₂ (x₁ := x₁) (x₂ := x₂) (T := T) (t := t) (I₁ := I₁)
    (I₂ := I₂) (J₁ := J₁) (J₂ := J₂) (U := U) (he₂.trans he₁.symm) (by rw [he₁]; exact hI₁)
    (by rw [he₁]; exact hI₂) hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ ht htl₁ htl₂ (by rw [he₁]; exact hU₁)
    (by rw [he₁]; exact hU₂) hderiv hquad (fun u hu => (harm u hu).1)
    (fun u hu => (harm u hu).2.1) (fun u hu => (harm u hu).2.2) hterm hinit
  have eq : ∑ u ∈ range U, (z u * (Q u (s + (X + k - u)) - Q u s)
      + m u * (Q u (X + ρ - e) + Q u s)) = 0 := by
    refine Eq.trans (sum_congr rfl fun u hu => ?_) H
    have hu' := mem_range.1 hu
    rw [hstart u hu', hcol u hu', hend u hu', hz u hu', hm u hu', he₁]
    ring
  rw [sum_add_distrib] at eq
  have first : ∑ u ∈ range U, z u * (Q u (s + (X + k - u)) - Q u s)
      = firstSum Q z (fun u => X + k - u) s := by
    refine (sum_subset (range_mono hbU) fun u hu h => ?_).symm
    exact ztail u (mem_range.1 hu) (not_lt.1 fun c => h (mem_range.2 c))
  have second : ∑ u ∈ range U, m u * (Q u (X + ρ - e) + Q u s)
      = ∑ u ∈ range (k + 1), m u * (Q u (X + ρ - e) + Q u s) := by
    refine (sum_subset (range_mono hkU) fun u hu h => ?_).symm
    exact mtail u (mem_range.1 hu) (by simp only [mem_range] at h; omega)
  rw [first, second] at eq
  exact eq.symm

/-- Placements in one domain are placements in two. -/
theorem RowPlacementTwo.of_one [NeZero b] {e ρ k : ℕ} {Q : ℕ → ZMod b → HField} {X s : ZMod b}
    {z m : ℕ → HField} (P : RowPlacement e Q ρ k X s z m) :
    RowPlacementTwo e Q ρ k X s z m := by
  obtain ⟨B, B₂, x₁, x₂, T, t, I₁, I₂, J₁, J₂, U, rfl, he, hbU, hkU, hU, hI₁, hI₂, hJ₁, hJ₂,
    hIl₁, hIl₂, hJl₁, hJl₂, ht, htl, hderiv, hquad, hper, hstart, hcol, hend, hz, hm, ztail,
    mtail⟩ := P.data
  rw [he] at hU hI₁ hI₂
  refine ⟨B, B, x₁, x₂, T, t, I₁, I₂, J₁, J₂, U, he, he, hbU, hkU, hU, hU, hI₁, hI₂, hJ₁, hJ₂,
    hIl₁, hIl₂, hJl₁, hJl₂, ht, htl, htl, hderiv, hquad,
    fun u hu => ⟨(hper u hu).1, rfl, (hper u hu).2⟩,
    fun u _ => by rw [sub_self, mul_zero], fun u _ => by rw [sub_self, mul_zero],
    hstart, hcol, hend, hz, fun u hu => by rw [hm u hu, he], ztail, mtail⟩

variable {N M n s s' d c φ D D' e : ℕ} {A A' : Diagram} {hA : IsConnectedSkew A}
  {hN : span A = N} {hB : IsConnectedSkew A'} {hM : span A' = M}

/-- **`Slab.SubtractedRows` from placements in two domains.** -/
theorem subtractedRows_of_two_domains [NeZero b] {Q : ℕ → ZMod b → HField}
    {w : Window hA hN s n} {w' : Window hB hM s' n}
    (H : ∀ i : Corner n c d φ ⊕ Corner n c d φ, D ∣ famCol b i → ∀ k, 0 < k → k < D →
      ∃ (μ : ℕ) (z : ℕ → HField) (m : ℕ → ZMod b → HField),
        ((c % D : ℕ) : ℤ) - e ≤ μ ∧
        (∀ u ≤ k, z u = famResp w w' i (k - u)) ∧
        (∀ u < b, k < u → z u ≠ 0 → (D' : ℤ) ∣ (famCol b i : ℤ) + k - u) ∧
        (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 → ∃ I J : Fin n, m u s = (wK w - wK w') I J ∧
          J.val + (k - u) = I.val + c ∧
          Slab.Placed φ c D (((s + (k : ZMod b)).val : ℕ) : ZMod D) i I J) ∧
        (∀ s : ZMod b, s + (k : ZMod b) ∉ SkewExistenceAyb.Slab.H b D →
          (∀ j, j + μ ≤ k → s ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
          RowPlacementTwo e Q (c % D) k (famCol b i : ZMod b) s z (fun u => m u s))) :
    SubtractedRows e D' Q w w' d c φ D := by
  intro i hi k hk0 hkD
  obtain ⟨μ, z, m, hμ, hz, hzhi, hm, hrow⟩ := H i hi k hk0 hkD
  exact ⟨μ, z, m, hμ, hz, hzhi, hm, fun s h1 h2 => (hrow s h1 h2).row⟩

/-! ## The domains of two coequal pairs -/

variable {F G F' G' : Diagram} {l l' : ℕ} {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- The quadratic part of a test of reach `T > e` vanishes. -/
private lemma quad_zero (B : Board HField) {x : ℤ} {T t I J : ℕ} (heT : B.e < T)
    (hI : (I : ℤ) = x + t - B.e) (hJ : (J : ℤ) = x + T) (_hIl : I ≤ B.l) (hJl : J ≤ B.l)
    (htl : t ≤ B.l) : quadPart B.X I (B.l - J) (B.l - t) = 0 := by
  refine B.quadPart_eq_zero ?_
  omega

/-- The differentiated entries of the two placements are equal when the lists are. -/
private lemma value_eq {T t I₁ I₂ J₁ J₂ : ℕ} {x₁ x₂ : ℤ} (hI₁ : (I₁ : ℤ) = x₁ + t - e)
    (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T) (hJ₂ : (J₂ : ℤ) = x₂ + T)
    (hJl₁ : J₁ ≤ l) (hJl₂ : J₂ ≤ l')
    (hper : T ≤ t → (h.board e hreach).arm (t - T) I₁ = (h'.board e hreach').arm (t - T) I₂) :
    SkewExistenceAyb.ent h.xM I₁ (l - J₁) = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) := by
  by_cases htT : t < T
  · rw [hreach _ _ (by omega), hreach' _ _ (by omega)]
  have e1 : (h.board e hreach).arm (t - T) I₁ = SkewExistenceAyb.ent h.xM I₁ (l - J₁) := by
    change armF (SkewExistenceAyb.ent h.xM) l e (t - T) I₁ = _
    rw [armF, ite_eq_left (by omega), show l + (t - T) - e - I₁ = l - J₁ by omega]
  have e2 : (h'.board e hreach').arm (t - T) I₂ = SkewExistenceAyb.ent h'.xM I₂ (l' - J₂) := by
    change armF (SkewExistenceAyb.ent h'.xM) l' e (t - T) I₂ = _
    rw [armF, ite_eq_left (by omega), show l' + (t - T) - e - I₂ = l' - J₂ by omega]
  rw [← e1, ← e2, hper (by omega)]

/-- The derivatives of the two placements are equal: the differentiated value uses letters below
`L` and the weights `1/W` of the two words agree below `L - t`. -/
private lemma deriv_two {T t I₁ I₂ J₁ J₂ L : ℕ} {x₁ x₂ : ℤ} (hI₁ : (I₁ : ℤ) = x₁ + t - e)
    (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T) (hJ₂ : (J₂ : ℤ) = x₂ + T)
    (hJl₁ : J₁ ≤ l) (hJl₂ : J₂ ≤ l') (htl : t ≤ l) (htl' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hper : T ≤ t → (h.board e hreach).arm (t - T) I₁ = (h'.board e hreach').arm (t - T) I₂)
    (hV : ∀ n : ℕ, L ≤ n → dh n.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0)
    (hw : ∀ m, m < L - t →
      PowerSeries.coeff m (SkewExistenceAyb.wS h.left)⁻¹ = PowerSeries.coeff m
        (SkewExistenceAyb.wS h'.left)⁻¹) :
    (h.board e hreach).deriv I₁ (l - J₁) (l - t)
      = (h'.board e hreach').deriv I₂ (l' - J₂) (l' - t) :=
  deriv_eq_deriv h h' hreach hreach' htl htl' hL hL'
    (value_eq hI₁ hI₂ hJ₁ hJ₂ hJl₁ hJl₂ hper) hV hw

/-- The fixed entry at the closing end vanishes for `t < T + u`. -/
private lemma ent_closing (B : Board HField) {T t u : ℕ} (hu : t < T + u) :
    B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) = 0 := by
  unfold Board.ent cint
  exact ite_eq_right (by omega)

/-- The fixed entry at the opening end vanishes for `t < T + u`. -/
private lemma ent_opening (B : Board HField) {T t u : ℕ} (hu : t < T + u) :
    B.ent ((t : ℤ) - T - u) t = 0 := by
  unfold Board.ent cint
  exact ite_eq_right (by omega)

/-- **The ordered difference of two words read in domains of different lengths**, for a test of
reach `T > e`.  The derivative and the quadratic terms are discharged. -/
theorem two_domain_identity {x₁ x₂ : ℤ} {T t I₁ I₂ J₁ J₂ U L : ℕ} (heT : e < T)
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (ht : 0 < t) (htl : t ≤ l) (htl' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hU : e + l < U) (hU' : e + l' < U)
    (harmI : ∀ u < U, (h.board e hreach).arm u I₁ = (h'.board e hreach').arm u I₂)
    (harmT : ∀ u < U, (h.board e hreach).arm u (l - t) = (h'.board e hreach').arm u (l' - t))
    (harmJ : ∀ u < U,
      (h.board e hreach).arm u (l - J₁) = (h'.board e hreach').arm u (l' - J₂))
    (hV : ∀ n : ℕ, L ≤ n → dh n.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0)
    (hw : ∀ m, m < L - t →
      PowerSeries.coeff m (SkewExistenceAyb.wS h.left)⁻¹ = PowerSeries.coeff m
        (SkewExistenceAyb.wS h'.left)⁻¹)
    (hterm : ∀ u < U, T + u ≤ t →
      (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - t + T + u)
        = (h'.board e hreach').ent ((l' : ℤ) - t) ((l' : ℤ) - t + T + u))
    (hinit : ∀ u < U, T + u ≤ t → (h.board e hreach).ent ((t : ℤ) - T - u) t
        = (h'.board e hreach').ent ((t : ℤ) - T - u) t) :
    let B := h.board e hreach
    let B' := h'.board e hreach'
    ∑ u ∈ range U,
      ((B.arm u I₁ + B.arm u (l - t)) * (B.ent (x₁ - u) J₁ - B'.ent (x₂ - u) J₂)
        - (B.arm u (l - J₁) + B.arm u (l - t))
          * (B.ent I₁ ((J₁ : ℤ) + t - e + u) - B'.ent I₂ ((J₂ : ℤ) + t - e + u))) = 0 := by
  intro B B'
  refine boards_difference B B' (T := T) rfl hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ ht htl htl' hU
    hU' (deriv_two hI₁ hI₂ hJ₁ hJ₂ hJl₁ hJl₂ htl htl' hL hL'
      (fun _ => harmI _ (by omega)) hV hw)
    ((quad_zero B heT hI₁ hJ₁ hIl₁ hJl₁ htl).trans
      (quad_zero B' heT hI₂ hJ₂ hIl₂ hJl₂ htl').symm)
    harmI harmT harmJ (fun u hu => ?_) (fun u hu => ?_)
  · have z : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u)
        = B'.ent ((B'.l : ℤ) - t) ((B'.l : ℤ) - t + T + u) := by
      by_cases c : T + u ≤ t
      · exact hterm u hu c
      · rw [ent_closing B (by omega), ent_closing B' (by omega)]
    rw [z, sub_self, mul_zero]
  · have z : B.ent ((t : ℤ) - T - u) t = B'.ent ((t : ℤ) - T - u) t := by
      by_cases c : T + u ≤ t
      · exact hinit u hu c
      · rw [ent_opening B (by omega), ent_opening B' (by omega)]
    rw [z, sub_self, mul_zero]

/-- **The `RowPlacementTwo` of two coequal pairs.**  What remains: the lists of the two pairs
agree and are the profiles `Q` at the three positions, the letter and weight bounds of the
derivative, the fixed entries for `T + u ≤ t`, and the two tails. -/
theorem rowPlacementTwo_of_words [NeZero b] {Q : ℕ → ZMod b → HField} {ρ k : ℕ} {X r : ZMod b}
    {x₁ x₂ : ℤ} {T t I₁ I₂ J₁ J₂ U L : ℕ} (heT : e < T)
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (ht : 0 < t) (htl : t ≤ l) (htl' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hbU : b ≤ U) (hkU : k < U) (hU : e + l < U) (hU' : e + l' < U)
    (harmI : ∀ u < U, (h.board e hreach).arm u I₁ = (h'.board e hreach').arm u I₂)
    (harmT : ∀ u < U, (h.board e hreach).arm u (l - t) = (h'.board e hreach').arm u (l' - t))
    (harmJ : ∀ u < U,
      (h.board e hreach).arm u (l - J₁) = (h'.board e hreach').arm u (l' - J₂))
    (hV : ∀ n : ℕ, L ≤ n → dh n.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0)
    (hw : ∀ m, m < L - t →
      PowerSeries.coeff m (SkewExistenceAyb.wS h.left)⁻¹ = PowerSeries.coeff m
        (SkewExistenceAyb.wS h'.left)⁻¹)
    (hterm : ∀ u < U, T + u ≤ t →
      (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - t + T + u)
        = (h'.board e hreach').ent ((l' : ℤ) - t) ((l' : ℤ) - t + T + u))
    (hinit : ∀ u < U, T + u ≤ t → (h.board e hreach).ent ((t : ℤ) - T - u) t
        = (h'.board e hreach').ent ((t : ℤ) - T - u) t)
    (start : ∀ u < U, (h.board e hreach).arm u I₁ = Q u (r + (X + k - u)))
    (col : ∀ u < U, (h.board e hreach).arm u (l - t) = -Q u r)
    (fin : ∀ u < U, (h.board e hreach).arm u (l - J₁) = -Q u (X + ρ - e))
    (ztail : ∀ u < U, b ≤ u →
      ((h.board e hreach).ent (x₁ - u) J₁ - (h'.board e hreach').ent (x₂ - u) J₂)
        * (Q u (r + (X + k - u)) - Q u r) = 0)
    (mtail : ∀ u < U, k < u →
      ((h.board e hreach).ent I₁ ((J₁ : ℤ) + t - e + u)
        - (h'.board e hreach').ent I₂ ((J₂ : ℤ) + t - e + u))
        * (Q u (X + ρ - e) + Q u r) = 0) :
    RowPlacementTwo e Q ρ k X r
      (fun u => (h.board e hreach).ent (x₁ - u) J₁ - (h'.board e hreach').ent (x₂ - u) J₂)
      (fun u => (h.board e hreach).ent I₁ ((J₁ : ℤ) + t - e + u)
        - (h'.board e hreach').ent I₂ ((J₂ : ℤ) + t - e + u)) := by
  refine ⟨h.board e hreach, h'.board e hreach', x₁, x₂, T, t, I₁, I₂, J₁, J₂, U, rfl, rfl, hbU,
    hkU, hU, hU', hI₁, hI₂, hJ₁, hJ₂, hIl₁, hIl₂, hJl₁, hJl₂, ht, htl, htl',
    deriv_two hI₁ hI₂ hJ₁ hJ₂ hJl₁ hJl₂ htl htl' hL hL' (fun _ => harmI _ (by omega)) hV hw,
    (quad_zero (h.board e hreach) heT hI₁ hJ₁ hIl₁ hJl₁ htl).trans
      (quad_zero (h'.board e hreach') heT hI₂ hJ₂ hIl₂ hJl₂ htl').symm,
    fun u hu => ⟨harmI u hu, harmT u hu, harmJ u hu⟩, fun u hu => ?_, fun u hu => ?_,
    start, col, fin, fun _ _ => rfl, fun _ _ => rfl, ztail, mtail⟩
  · have z : (h.board e hreach).ent (((h.board e hreach).l : ℤ) - t)
          (((h.board e hreach).l : ℤ) - t + T + u)
        = (h'.board e hreach').ent (((h'.board e hreach').l : ℤ) - t)
          (((h'.board e hreach').l : ℤ) - t + T + u) := by
      by_cases c : T + u ≤ t
      · exact hterm u hu c
      · rw [ent_closing _ (by omega), ent_closing _ (by omega)]
    rw [z, sub_self, mul_zero]
  · have z : (h.board e hreach).ent ((t : ℤ) - T - u) t
        = (h'.board e hreach').ent ((t : ℤ) - T - u) t := by
      by_cases c : T + u ≤ t
      · exact hinit u hu c
      · rw [ent_opening _ (by omega), ent_opening _ (by omega)]
    rw [z, sub_self, mul_zero]

/-- `RowPlacementTwo` holds for the domains of two words of any positive spans, each compared
with itself, with zero profiles.  The differences `z`, `m` are between the two words, but every
list vanishes: this shows consistency of the fields only. -/
theorem rowPlacementTwo_self [NeZero b] {F F' : Diagram} {l l' : ℕ} (hF : IsConnectedSkew F)
    (hl : span F = l) (hF' : IsConnectedSkew F') (hl' : span F' = l') (h1 : 1 ≤ l) (h1' : 1 ≤ l')
    (ρ k : ℕ) (X r : ZMod b) :
    ∃ z m : ℕ → HField, RowPlacementTwo 0 (fun _ _ => 0) ρ k X r z m := by
  let h : Coequal F F l := ⟨hF, hF, rfl, hl⟩
  let h' : Coequal F' F' l' := ⟨hF', hF', rfl, hl'⟩
  have zero : ∀ {F : Diagram} {l : ℕ} (h : Coequal F F l) (i j : ℕ),
      SkewExistenceAyb.ent h.xM i j = 0 := fun h i j => by
    have hX : h.xM = 0 := sub_self (cM h.left h.span_left)
    unfold SkewExistenceAyb.ent
    rw [hX]
    split_ifs <;> rfl
  set B := h.board 0 (fun i j _ => zero h i j) with hB
  set B' := h'.board 0 (fun i j _ => zero h' i j) with hB'
  have X0 : ∀ i j, B.X i j = 0 := fun i j => zero h i j
  have X0' : ∀ i j, B'.X i j = 0 := fun i j => zero h' i j
  have arm0 : ∀ u i, B.arm u i = 0 := fun u i => by
    unfold Board.arm armF
    split_ifs
    exacts [X0 _ _, rfl]
  have arm0' : ∀ u i, B'.arm u i = 0 := fun u i => by
    unfold Board.arm armF
    split_ifs
    exacts [X0' _ _, rfl]
  have q : ∀ a c k, quadPart B.X a c k = 0 := fun a c k => by
    simp only [quadPart, X0, mul_zero, sum_const_zero, add_zero, sub_zero]
  have q' : ∀ a c k, quadPart B'.X a c k = 0 := fun a c k => by
    simp only [quadPart, X0', mul_zero, sum_const_zero, add_zero, sub_zero]
  refine ⟨fun u => B.ent ((0 : ℤ) - u) (1 : ℕ) - B'.ent ((0 : ℤ) - u) (1 : ℕ),
    fun u => B.ent (1 : ℕ) (((1 : ℕ) : ℤ) + (1 : ℕ) - (0 : ℕ) + u)
      - B'.ent (1 : ℕ) (((1 : ℕ) : ℤ) + (1 : ℕ) - (0 : ℕ) + u),
    B, B', 0, 0, 1, 1, 1, 1, 1, 1, b + k + l + l' + 1, rfl, rfl, by omega, by omega,
    show 0 + l < b + k + l + l' + 1 by omega, show 0 + l' < b + k + l + l' + 1 by omega,
    by norm_num, by norm_num, by norm_num, by norm_num, h1, h1', h1, h1', one_pos, h1, h1',
    ?_, (q _ _ _).trans (q' _ _ _).symm,
    fun u _ => ⟨(arm0 _ _).trans (arm0' _ _).symm, (arm0 _ _).trans (arm0' _ _).symm,
      (arm0 _ _).trans (arm0' _ _).symm⟩,
    fun u _ => by rw [arm0, zero_mul], fun u _ => by rw [arm0, zero_mul],
    fun u _ => arm0 _ _, fun u _ => by rw [arm0, neg_zero], fun u _ => by rw [arm0, neg_zero],
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => by rw [sub_self, mul_zero],
    fun _ _ _ => by rw [add_zero, mul_zero]⟩
  rw [hB, hB', h.board_deriv_zero _ (zero h _ _), h'.board_deriv_zero _ (zero h' _ _)]

end SkewExistenceAyb.Slab
