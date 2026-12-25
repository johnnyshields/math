/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Natural.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Inclusive

/-!
# Naturality of the coframes and of the graph points

Formalizes the transport of the physical right coframes `U_D`, and of `β = U_B / U_A`, along
field homomorphisms and along changes of the letters above the span, used in
`shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`: a point `p` over any field
carries the generic point of the graph through a field embedding, so `Σ` and the coefficients of
`β` are those of the generic point.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

section Congr

variable {E : Type*} [Field E]

theorem proper_index_lt (D : BetaDiagram (n + 1)) (i j : Fin n) :
    D.row i.succ - D.col j.castSucc < (span D : ℤ) := by
  rw [span_cast D]
  exact D.index_lt_largestLabel i.succ j.castSucc (Or.inl (Fin.succ_ne_zero i))

theorem top_index_lt (D : BetaDiagram (n + 1)) (i : Fin n) :
    D.row i.succ - D.col (Fin.last n) < (span D : ℤ) := by
  rw [span_cast D]
  exact D.index_lt_largestLabel i.succ (Fin.last n) (Or.inl (Fin.succ_ne_zero i))

theorem letterOf_congr (h h' : ℕ → E) (D : BetaDiagram (n + 1))
    (hh : ∀ k < span D, h k = h' k) {m : ℤ} (hm : m < (span D : ℤ)) :
    letterOf h m = letterOf h' m := by
  unfold letterOf
  split_ifs with h1
  · rfl
  · exact hh _ (by omega)

theorem properMatrixOf_congr (h h' : ℕ → E) (D : BetaDiagram (n + 1))
    (hh : ∀ k < span D, h k = h' k) : properMatrixOf h D = properMatrixOf h' D := by
  ext i j
  exact letterOf_congr h h' D hh (proper_index_lt D i j)

theorem topVecOf_congr (h h' : ℕ → E) (D : BetaDiagram (n + 1))
    (hh : ∀ k < span D, h k = h' k) : topVecOf h D = topVecOf h' D := by
  funext i
  exact letterOf_congr h h' D hh (top_index_lt D i)

theorem coframeOf_congr (h h' : ℕ → E) (D : BetaDiagram (n + 1))
    (hh : ∀ k < span D, h k = h' k) : coframeOf h D = coframeOf h' D := by
  unfold coframeOf coframeVecOf
  rw [properMatrixOf_congr h h' D hh, topVecOf_congr h h' D hh]

end Congr

section Map

variable {E E' : Type*} [Field E] [Field E']

theorem coframeVecOf_map (φ : E →+* E') (h : ℕ → E) (D : BetaDiagram (n + 1))
    (hT : (properMatrixOf h D).det ≠ 0) :
    coframeVecOf (fun k => φ (h k)) D = fun j => φ (coframeVecOf h D j) := by
  have hT' : (properMatrixOf (fun k => φ (h k)) D).det ≠ 0 := by
    rw [properMatrixOf_map φ h D, ← RingHom.map_det]
    exact (map_ne_zero_iff _ φ.injective).2 hT
  have h1 := properMatrix_mulVec_coframeVecOf (fun k => φ (h k)) D hT'
  have h2 := properMatrix_mulVec_coframeVecOf h D hT
  have h3 : properMatrixOf (fun k => φ (h k)) D *ᵥ (fun j => φ (coframeVecOf h D j)) =
      -topVecOf (fun k => φ (h k)) D := by
    rw [properMatrixOf_map φ h D, topVecOf_map]
    funext i
    have := congrArg φ (congrFun h2 i)
    rw [RingHom.map_mulVec, Pi.neg_apply, map_neg] at this
    exact this
  have := Matrix.eq_zero_of_mulVec_eq_zero hT'
    (v := coframeVecOf (fun k => φ (h k)) D - fun j => φ (coframeVecOf h D j))
    (by rw [Matrix.mulVec_sub, h1, h3, sub_self])
  exact sub_eq_zero.mp this

theorem coframeOf_map (φ : E →+* E') (h : ℕ → E) (D : BetaDiagram (n + 1))
    (hT : (properMatrixOf h D).det ≠ 0) :
    coframeOf (fun k => φ (h k)) D = (coframeOf h D).map φ := by
  rw [coframeOf_eq_uniPoly, coframeOf_eq_uniPoly, uniPoly_map, coframeVecOf_map φ h D hT]

theorem fullMatrixOf_map (φ : E →+* E') (h : ℕ → E) (D : BetaDiagram (n + 1)) :
    fullMatrixOf (fun k => φ (h k)) D = φ.mapMatrix (fullMatrixOf h D) := by
  refine Matrix.ext fun i j => ?_
  simp only [fullMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact letterOf_map φ (map_zero φ) h _

theorem schurOf_map (φ : E →+* E') (h : ℕ → E) (D : BetaDiagram (n + 1)) :
    schurOf (fun k => φ (h k)) D = φ (schurOf h D) := by
  unfold schurOf
  rw [fullMatrixOf_map, ← RingHom.map_det]

end Map

section TopLetter

variable {E : Type*} [Field E] [CharZero E]

/-- At a graph point the top letter is determined by the lower letters. -/
theorem Point.top_eq {S : Setting n} (p : Point S E) :
    p.h S.M = -∑ j : Fin n, coframeVecOf p.h S.A j *
      letterOf p.h (S.A.row 0 - S.A.col j.castSucc) := by
  have hAm : S.IsMember S.A := Or.inl rfl
  have hT := p.properDet_ne_zero hAm
  have h1 := schurOf_eq_corner_mul p.h S.A _ (properMatrix_mulVec_coframeVecOf p.h S.A hT)
  rw [p.graph] at h1
  have h2 := (mul_eq_zero.mp h1.symm).resolve_left (p.corner_ne_zero hAm)
  rw [coeff_span] at h2
  have h3 : letterOf p.h S.A.largestLabel = p.h S.M := by
    have := span_cast S.A
    rw [← this, letterOf_natCast]; rfl
  rw [h3] at h2
  linear_combination h2

/-- Two points that agree on the letters below `M` agree at `M`. -/
theorem Point.top_unique {S : Setting n} (p q : Point S E)
    (h : ∀ k < S.M, p.h k = q.h k) : p.h S.M = q.h S.M := by
  rw [p.top_eq, q.top_eq]
  have hAm : S.IsMember S.A := Or.inl rfl
  have hspan : span S.A = S.M := rfl
  have hh : ∀ k < span S.A, p.h k = q.h k := fun k hk => h k hk
  have hcf : coframeVecOf p.h S.A = coframeVecOf q.h S.A := by
    unfold coframeVecOf
    rw [properMatrixOf_congr p.h q.h S.A hh, topVecOf_congr p.h q.h S.A hh]
  rw [hcf]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply letterOf_congr p.h q.h S.A hh
  have := S.A.index_lt_largestLabel 0 j.castSucc (Or.inr (Fin.castSucc_lt_last j).ne)
  rw [span_cast]
  exact this

end TopLetter

section PointMap

variable {S : Setting n} {E E' : Type*} [Field E] [CharZero E] [Field E'] [CharZero E']

/-- The image of a point under a field homomorphism. -/
noncomputable def Point.map (p : Point S E) (φ : E →+* E') : Point S E' where
  h := fun k => φ (p.h k)
  h_zero := by rw [p.h_zero, map_one]
  indep := p.indep.map' (f := φ.toRatAlgHom) φ.injective
  graph := by rw [schurOf_map, p.graph, map_zero]

theorem Point.U_map (p : Point S E) (φ : E →+* E') {D : BetaDiagram (n + 1)}
    (hD : S.IsMember D) : (p.map φ).U D = (p.U D).map φ :=
  coframeOf_map φ p.h D (p.properDet_ne_zero hD)

theorem Point.beta_map (p : Point S E) (φ : E →+* E') :
    (p.map φ).beta = PowerSeries.map φ p.beta := by
  have hAm : S.IsMember S.A := Or.inl rfl
  have hBm : S.IsMember S.B := Or.inr rfl
  have hne : ((p.map φ).U S.A : PowerSeries E') ≠ 0 := fun h =>
    (p.map φ).constantCoeff_ne_zero_U S.A (by rw [h]; simp)
  apply mul_right_cancel₀ hne
  rw [(p.map φ).beta_mul_U, p.U_map φ hBm, p.U_map φ hAm, Polynomial.polynomial_map_coe,
    Polynomial.polynomial_map_coe, ← map_mul, p.beta_mul_U]

theorem Point.sigma_map (p : Point S E) (φ : E →+* E') : (p.map φ).sigma = p.sigma := by
  ext j
  simp only [Point.sigma, Finset.mem_filter, p.beta_map φ, PowerSeries.coeff_map, ne_eq,
    map_eq_zero_iff φ φ.injective]

/-- Points that agree on the letters below `M` have the same coframes. -/
theorem Point.U_congr (p q : Point S E) (h : ∀ k < S.M, p.h k = q.h k) {D : BetaDiagram (n + 1)}
    (hD : S.IsMember D) : p.U D = q.U D :=
  coframeOf_congr p.h q.h D (fun k hk => h k (hD.span_eq ▸ hk))

theorem Point.beta_congr (p q : Point S E) (h : ∀ k < S.M, p.h k = q.h k) : p.beta = q.beta := by
  unfold Point.beta
  rw [p.U_congr q h (Or.inl rfl), p.U_congr q h (Or.inr rfl)]

theorem Point.sigma_congr (p q : Point S E) (h : ∀ k < S.M, p.h k = q.h k) :
    p.sigma = q.sigma := by
  unfold Point.sigma
  rw [p.beta_congr q h]

end PointMap

section Generic

variable (S : Setting n)

/-- The polynomial ring in the letters `h₁, …, h_{M-1}`. -/
abbrev GenRing : Type := MvPolynomial (Set.Ioo 0 S.M) ℚ

/-- The function field `E = ℚ(h₁, …, h_{M-1})` of the graph. -/
abbrev GenField : Type := FractionRing (GenRing S)

/-- The letters below `M`: `h₀ = 1`, the indeterminates `h_k` for `0 < k < M`, zero above. -/
noncomputable def lowLetters : ℕ → GenField S := fun k =>
  if hk : 0 < k ∧ k < S.M then algebraMap (GenRing S) (GenField S) (MvPolynomial.X ⟨k, hk⟩)
  else if k = 0 then 1 else 0

/-- The solved top letter `h_M = -∑_{s ∈ S_A} G_s h_{M-s}`. -/
noncomputable def topLetter : GenField S :=
  -∑ j : Fin n, coframeVecOf (lowLetters S) S.A j *
    letterOf (lowLetters S) (S.A.row 0 - S.A.col j.castSucc)

/-- The letters of the generic point of the graph. -/
noncomputable def genLetters : ℕ → GenField S := fun k =>
  if k = S.M then topLetter S else lowLetters S k

theorem M_pos : 0 < S.M := span_pos S.A

theorem genLetters_low {k : ℕ} (hk : k < S.M) : genLetters S k = lowLetters S k := by
  unfold genLetters
  rw [ite_eq_right (by omega)]

theorem genLetters_lowerGeneric : LowerGeneric S (genLetters S) := by
  refine ⟨?_, ?_⟩
  · rw [genLetters_low S (M_pos S)]
    simp [lowLetters]
  · have h1 := (MvPolynomial.algebraicIndependent_X (Set.Ioo 0 S.M) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (GenRing S) (GenField S))
      (IsFractionRing.injective (GenRing S) (GenField S))
    convert h1 using 1
    funext k
    rw [genLetters_low S k.2.2]
    simp [lowLetters, k.2.1, k.2.2]

theorem genLetters_graph : schurOf (genLetters S) S.A = 0 := by
  have hAm : S.IsMember S.A := Or.inl rfl
  have hT := (genLetters_lowerGeneric S).properDet_ne_zero hAm
  rw [schurOf_eq_cornerOf_mul_topQuotientOf _ _ hT]
  unfold topQuotientOf
  rw [seriesOf, coframeOf_eq_uniPoly, coeff_span]
  have h3 : letterOf (genLetters S) S.A.largestLabel = topLetter S := by
    have := span_cast S.A
    rw [← this, letterOf_natCast]
    exact ite_eq_left rfl
  have hh : ∀ k < span S.A, genLetters S k = lowLetters S k := fun k hk => genLetters_low S hk
  have hcf : coframeVecOf (genLetters S) S.A = coframeVecOf (lowLetters S) S.A := by
    unfold coframeVecOf
    rw [properMatrixOf_congr _ _ S.A hh, topVecOf_congr _ _ S.A hh]
  rw [h3, hcf]
  have h4 : ∀ j : Fin n, letterOf (genLetters S) (S.A.row 0 - S.A.col j.castSucc) =
      letterOf (lowLetters S) (S.A.row 0 - S.A.col j.castSucc) := fun j => by
    apply letterOf_congr _ _ S.A hh
    have := S.A.index_lt_largestLabel 0 j.castSucc (Or.inr (Fin.castSucc_lt_last j).ne)
    rw [span_cast]
    exact this
  simp only [h4]
  unfold topLetter
  ring

/-- The generic point of the graph over `E = ℚ(h₁, …, h_{M-1})`. -/
noncomputable def genericPoint : Point S (GenField S) where
  h := genLetters S
  h_zero := (genLetters_lowerGeneric S).h_zero
  indep := (genLetters_lowerGeneric S).indep
  graph := genLetters_graph S

variable {S} {E : Type*} [Field E] [CharZero E]

/-- The field embedding of the function field of the graph into the field of a point, sending
the generic letters to the letters of the point. -/
noncomputable def Point.embed (p : Point S E) : GenField S →+* E :=
  IsFractionRing.lift (A := GenRing S) (K := GenField S)
    (g := (MvPolynomial.aeval (fun k : Set.Ioo 0 S.M => p.h k) :
      GenRing S →ₐ[ℚ] E).toRingHom)
    (algebraicIndependent_iff_injective_aeval.mp p.indep)

theorem Point.embed_low (p : Point S E) {k : ℕ} (hk : k < S.M) :
    p.embed (genLetters S k) = p.h k := by
  rw [genLetters_low S hk]
  unfold lowLetters
  by_cases h1 : 0 < k
  · rw [dite_eq_left ⟨h1, hk⟩, Point.embed, IsFractionRing.lift_algebraMap]
    simp
  · have : k = 0 := by omega
    subst this
    simp [p.h_zero]

theorem Point.embed_map_agree (p : Point S E) :
    ∀ k < S.M, ((genericPoint S).map p.embed).h k = p.h k := fun _ hk => p.embed_low hk

theorem Point.embed_top (p : Point S E) : p.embed (genLetters S S.M) = p.h S.M :=
  Point.top_unique ((genericPoint S).map p.embed) p p.embed_map_agree

/-- The embedding sends the generic letter `k ≤ M` to the letter of the point.  No consumer: the
combined form of `embed_low` and `embed_top`. -/
theorem Point.embed_letter (p : Point S E) {k : ℕ} (hk : k ≤ S.M) :
    p.embed (genLetters S k) = p.h k := by
  rcases hk.lt_or_eq with hk | rfl
  · exact p.embed_low hk
  · exact p.embed_top

theorem Point.sigma_eq_generic (p : Point S E) : p.sigma = (genericPoint S).sigma := by
  rw [← (genericPoint S).sigma_map p.embed]
  exact ((genericPoint S).map p.embed).sigma_congr p (fun k hk => p.embed_low hk) |>.symm

theorem Point.beta_eq_generic (p : Point S E) :
    p.beta = PowerSeries.map p.embed (genericPoint S).beta := by
  rw [← (genericPoint S).beta_map p.embed]
  exact (((genericPoint S).map p.embed).beta_congr p (fun k hk => p.embed_low hk)).symm

end Generic

end SkewCoframeRigidity.Exchange
