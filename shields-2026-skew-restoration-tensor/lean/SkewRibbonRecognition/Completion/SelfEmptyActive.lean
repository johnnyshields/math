-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyActive.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyActive.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyActive.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyIndep

/-!
# The extraction over the active coordinates

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": the
kernel `C_{nm}` with `n + m ≤ N` reads only the coordinates `q_{d,j}`, `g_{c,j}` with
`d ∈ D`, `c ∈ C`, `j ≤ N` (`kerC_congr`).  If those finitely many coordinates are algebraically
independent over `F`, the identity `∑ c_{ij} C_{M-i,M-j} = 0` at their values gives the antidiagonal
sums for the reader cases (`selfEmpty_of_active`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section active

variable {S : Type*} [CommRing S]

theorem qPart_congr (r : ℕ) (D : Finset ℕ) (q q' : ℕ → ℕ → S) (e : ℕ)
    (h : ∀ d ∈ D, ∀ j ≤ e / r, q d j = q' d j) : qPart r D q e = qPart r D q' e := by
  unfold qPart
  refine Finset.sum_congr rfl fun d hd => ?_
  split_ifs with hc
  · exact h d hd _ (Nat.div_le_div_right (Nat.sub_le e d))
  · rfl

theorem kerC_congr (r w : ℕ) (D C : Finset ℕ) (Φ : ℕ → S) (q q' g g' : ℕ → ℕ → S) (n m : ℕ)
    (hq : ∀ d ∈ D, ∀ j ≤ n + m, q d j = q' d j)
    (hg : ∀ c ∈ C, ∀ j ≤ n + m, g c j = g' c j) (hr : 0 < r) :
    kerC r w D C Φ q g n m = kerC r w D C Φ q' g' n m := by
  have hdiv : ∀ e, e ≤ (n + m) * r → e / r ≤ n + m := fun e he =>
    (Nat.div_le_div_right he).trans (by rw [Nat.mul_div_cancel _ hr])
  have hQ : ∀ e, e ≤ (n + m) * r → qSeries r D Φ q e = qSeries r D Φ q' e := by
    intro e he
    unfold qSeries
    rw [qPart_congr r D q q' e (fun d hd j hj => hq d hd j (hj.trans (hdiv e he)))]
  unfold kerC
  have he : (n + m) * r - w ≤ (n + m) * r := Nat.sub_le _ _
  rw [hQ _ he]
  congr 1
  unfold gTerm
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun j hj => ?_
  by_cases hle : c + j * r ≤ (n + m) * r - w
  · rw [if_pos hle, if_pos hle, hQ _ ((Nat.sub_le _ _).trans he),
      hg c hc j (by have := Finset.mem_range.mp hj; omega)]
  · rw [if_neg hle, if_neg hle]

end active

section identity

universe u

variable (D C : Finset ℕ) (N : ℕ)

/-- The active coordinate index: `q_{d,j}` with `d ∈ D`, `j ≤ N` and `g_{c,j}` with `c ∈ C`,
`j ≤ N`. -/
abbrev ActiveIdx : Type := (C ⊕ D) × Fin (N + 1)

/-- The `q`-array of an assignment of the active coordinates (zero off them). -/
def qAct {T : Type*} [Zero T] (y : ActiveIdx D C N → T) : ℕ → ℕ → T := fun d j =>
  if h : d ∈ D ∧ j ≤ N then y (Sum.inr ⟨d, h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩) else 0

/-- The `g`-array of an assignment of the active coordinates (zero off them). -/
def gAct {T : Type*} [Zero T] (y : ActiveIdx D C N → T) : ℕ → ℕ → T := fun c j =>
  if h : c ∈ C ∧ j ≤ N then y (Sum.inl ⟨c, h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩) else 0

theorem qAct_map {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (y : ActiveIdx D C N → T)
    (d j : ℕ) : f (qAct D C N y d j) = qAct D C N (fun i => f (y i)) d j := by
  unfold qAct; split_ifs <;> simp

theorem gAct_map {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (y : ActiveIdx D C N → T)
    (d j : ℕ) : f (gAct D C N y d j) = gAct D C N (fun i => f (y i)) d j := by
  unfold gAct; split_ifs <;> simp

/-- **Independent active coordinates give the identity at every value.** -/
theorem kerC_identity_active {F : Type*} {K S : Type u} [CommRing F] [CommRing K] [Algebra F K]
    [CommRing S] [Algebra F S] {r w M : ℕ} (hr : 0 < r) (hMN : 2 * M ≤ N)
    (Φ : ℕ → F) (c : ℕ → ℕ → F) (x : ActiveIdx D C N → K) (hx : AlgebraicIndependent F x)
    (h : ∑ i ∈ range M, ∑ j ∈ range M, algebraMap F K (c i j) *
      kerC r w D C (fun k => algebraMap F K (Φ k)) (qAct D C N x) (gAct D C N x)
        (M - i) (M - j) = 0)
    (q g : ℕ → ℕ → S) :
    ∑ i ∈ range M, ∑ j ∈ range M, algebraMap F S (c i j) *
      kerC r w D C (fun k => algebraMap F S (Φ k)) q g (M - i) (M - j) = 0 := by
  let p : MvPolynomial (ActiveIdx D C N) F :=
    ∑ i ∈ range M, ∑ j ∈ range M, MvPolynomial.C (c i j) *
      kerC r w D C (fun k => MvPolynomial.C (Φ k))
        (qAct D C N (fun i => MvPolynomial.X i)) (gAct D C N (fun i => MvPolynomial.X i))
        (M - i) (M - j)
  have key : ∀ {T : Type u} [CommRing T] [Algebra F T] (y : ActiveIdx D C N → T),
      MvPolynomial.aeval y p =
        ∑ i ∈ range M, ∑ j ∈ range M, algebraMap F T (c i j) *
          kerC r w D C (fun k => algebraMap F T (Φ k)) (qAct D C N y) (gAct D C N y)
            (M - i) (M - j) := by
    intro T _ _ y
    simp only [p, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmap := kerC_map (MvPolynomial.aeval y : MvPolynomial _ F →ₐ[F] T).toRingHom r w D C
      (fun k => MvPolynomial.C (Φ k)) (qAct D C N (fun i => MvPolynomial.X i))
      (gAct D C N (fun i => MvPolynomial.X i)) (M - i) (M - j)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C] at hmap
    rw [hmap, MvPolynomial.aeval_C]
    have e1 : (fun d j => (MvPolynomial.aeval y : MvPolynomial _ F →ₐ[F] T)
        (qAct D C N (fun i => MvPolynomial.X i) d j)) = qAct D C N y := by
      funext d j
      have := qAct_map D C N (MvPolynomial.aeval y : MvPolynomial _ F →ₐ[F] T).toRingHom
        (fun i => MvPolynomial.X i) d j
      simpa [MvPolynomial.aeval_X] using this
    have e2 : (fun d j => (MvPolynomial.aeval y : MvPolynomial _ F →ₐ[F] T)
        (gAct D C N (fun i => MvPolynomial.X i) d j)) = gAct D C N y := by
      funext d j
      have := gAct_map D C N (MvPolynomial.aeval y : MvPolynomial _ F →ₐ[F] T).toRingHom
        (fun i => MvPolynomial.X i) d j
      simpa [MvPolynomial.aeval_X] using this
    rw [e1, e2]
  have hp : p = 0 := hx (by rw [key x, h, map_zero])
  have := key (T := S) (fun i : ActiveIdx D C N => Sum.elim (fun u => g u.1 i.2)
    (fun u => q u.1 i.2) i.1)
  rw [hp, map_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_) this.symm
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  congr 1
  refine kerC_congr r w D C _ _ _ _ _ _ _ ?_ ?_ hr
  · intro d hd k hk
    unfold qAct
    rw [dif_pos ⟨hd, by omega⟩]
    rfl
  · intro c' hc' k hk
    unfold gAct
    rw [dif_pos ⟨hc', by omega⟩]
    rfl

/-- **The extraction from independent active coordinates.** -/
theorem selfEmpty_of_active {F : Type*} {K : Type u} [CommRing F] [CommRing K] [Algebra F K]
    {r w M : ℕ} (hr : 0 < r) (hw0 : 0 < w) (hw : w < r)
    (hD : ∀ d ∈ D, 0 < d ∧ d < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r) (hMN : 2 * M ≤ N)
    (Φ : ℕ → F) (c : ℕ → ℕ → F) (x : ActiveIdx D C N → K) (hx : AlgebraicIndependent F x)
    (h : ∑ i ∈ range M, ∑ j ∈ range M, algebraMap F K (c i j) *
      kerC r w D C (fun k => algebraMap F K (Φ k)) (qAct D C N x) (gAct D C N x)
        (M - i) (M - j) = 0)
    (hreader : r - w ∈ D ∨ ∃ d ∈ D, ∃ c₀ ∈ C, r ∣ w + d + c₀) {K' : ℕ} (hK : K' + 2 ≤ 2 * M) :
    (∑ i ∈ range M, ∑ j ∈ range M, if i + j = K' then algebraMap F K (c i j) else 0) = 0 :=
  selfEmpty_extraction hr hw0 hw hD hC (fun i j => algebraMap F K (c i j))
    (fun q g => kerC_identity_active D C N hr hMN Φ c x hx h q g) hreader hK

end identity

end SkewRibbonRecognition
