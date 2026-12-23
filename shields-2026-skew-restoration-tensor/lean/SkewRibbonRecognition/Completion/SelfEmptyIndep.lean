-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyIndep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyIndep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyIndep.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import SkewRibbonRecognition.Completion.SelfEmptyKernel

/-!
# From independent coordinates to an identity in every value

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": the
coordinates `q_{d,j}`, `g_{c,j}` are algebraically independent over the field of the coarse letters,
so the scalar identity `∑ c_{ij} C_{M-i,M-j} = 0` in them is an identity for every value of the
variables, which is the hypothesis of `selfEmpty_extraction`.

* `kerC_map`: the kernel commutes with ring homomorphisms.
* `kerC_identity_of_algIndep`: the passage from independent values to all values.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset MvPolynomial

universe u

section map

variable {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)

theorem qPart_map (r : ℕ) (D : Finset ℕ) (q : ℕ → ℕ → S) (e : ℕ) :
    f (qPart r D q e) = qPart r D (fun d j => f (q d j)) e := by
  unfold qPart
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem phiPart_map (r : ℕ) (Φ : ℕ → S) (e : ℕ) :
    f (phiPart r Φ e) = phiPart r (fun n => f (Φ n)) e := by
  unfold phiPart; split_ifs <;> simp

theorem qSeries_map (r : ℕ) (D : Finset ℕ) (Φ : ℕ → S) (q : ℕ → ℕ → S) (e : ℕ) :
    f (qSeries r D Φ q e) = qSeries r D (fun n => f (Φ n)) (fun d j => f (q d j)) e := by
  unfold qSeries; rw [map_add, qPart_map, phiPart_map]

theorem gTerm_map (r : ℕ) (C : Finset ℕ) (F : ℕ → S) (g : ℕ → ℕ → S) (e n m : ℕ) :
    f (gTerm r C F g e n m) = gTerm r C (fun x => f (F x)) (fun c j => f (g c j)) e n m := by
  unfold gTerm
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem kerC_map (r w : ℕ) (D C : Finset ℕ) (Φ : ℕ → S) (q g : ℕ → ℕ → S) (n m : ℕ) :
    f (kerC r w D C Φ q g n m) =
      kerC r w D C (fun k => f (Φ k)) (fun d j => f (q d j)) (fun c j => f (g c j)) n m := by
  unfold kerC
  rw [map_add, qSeries_map, gTerm_map]
  congr 2
  funext x
  rw [qSeries_map]

end map

/-- **Independent values give every value.**  Let `x` be algebraically independent over `F`, indexed by
the variables `q_{d,j}` (left) and `g_{c,j}` (right).  If the identity `∑ c_{ij} C_{M-i,M-j} = 0`
holds for the values `x` and `Φ`, `c` coming from `F`, it holds for all values in every
`F`-algebra. -/
theorem kerC_identity_of_algIndep {F : Type*} {K S : Type u} [CommRing F] [CommRing K] [Algebra F K]
    [CommRing S] [Algebra F S] {r w M : ℕ} {D C : Finset ℕ} (Φ : ℕ → F) (c : ℕ → ℕ → F)
    (x : ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → K) (hx : AlgebraicIndependent F x)
    (h : ∑ i ∈ range M, ∑ j ∈ range M, algebraMap F K (c i j) *
      kerC r w D C (fun k => algebraMap F K (Φ k)) (fun d j => x (Sum.inl (d, j)))
        (fun a j => x (Sum.inr (a, j))) (M - i) (M - j) = 0)
    (q g : ℕ → ℕ → S) :
    ∑ i ∈ range M, ∑ j ∈ range M, algebraMap F S (c i j) *
      kerC r w D C (fun k => algebraMap F S (Φ k)) q g (M - i) (M - j) = 0 := by
  let p : MvPolynomial ((ℕ × ℕ) ⊕ (ℕ × ℕ)) F :=
    ∑ i ∈ range M, ∑ j ∈ range M, MvPolynomial.C (c i j) *
      kerC r w D C (fun k => MvPolynomial.C (Φ k)) (fun d j => MvPolynomial.X (Sum.inl (d, j)))
        (fun a j => MvPolynomial.X (Sum.inr (a, j))) (M - i) (M - j)
  have key : ∀ {T : Type u} [CommRing T] [Algebra F T] (y : ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → T),
      MvPolynomial.aeval y p =
        ∑ i ∈ range M, ∑ j ∈ range M, algebraMap F T (c i j) *
          kerC r w D C (fun k => algebraMap F T (Φ k)) (fun d j => y (Sum.inl (d, j)))
            (fun a j => y (Sum.inr (a, j))) (M - i) (M - j) := by
    intro T _ _ y
    have hmap := fun n m => kerC_map (MvPolynomial.aeval y : MvPolynomial _ F →ₐ[F] T).toRingHom r w D C
      (fun k => MvPolynomial.C (Φ k)) (fun d j => MvPolynomial.X (Sum.inl (d, j)))
      (fun a j => MvPolynomial.X (Sum.inr (a, j))) n m
    simp only [p, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := hmap (M - i) (M - j)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X] at this
    rw [this, MvPolynomial.aeval_C]
  have hp : p = 0 := hx (by rw [key x, h, map_zero])
  have := key (T := S) (fun v => Sum.elim (fun a => q a.1 a.2) (fun a => g a.1 a.2) v)
  rw [hp, map_zero] at this
  simpa using this.symm

/-- **`rt:self-empty-scalar`, from independent coordinates.**  If the coordinates `q_{d,j}`,
`g_{c,j}` are algebraically independent over `F` and the identity holds at their values, then
when a reader exists the antidiagonal sums of `c` vanish. -/
theorem selfEmpty_of_algIndep {F : Type*} {K : Type u} [CommRing F] [CommRing K] [Algebra F K]
    {r w M : ℕ} (hr : 0 < r) (hw0 : 0 < w) (hw : w < r) {D C : Finset ℕ}
    (hD : ∀ d ∈ D, 0 < d ∧ d < r) (hC : ∀ a ∈ C, 0 < a ∧ a < r) (Φ : ℕ → F) (c : ℕ → ℕ → F)
    (x : ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → K) (hx : AlgebraicIndependent F x)
    (h : ∑ i ∈ range M, ∑ j ∈ range M, algebraMap F K (c i j) *
      kerC r w D C (fun k => algebraMap F K (Φ k)) (fun d j => x (Sum.inl (d, j)))
        (fun a j => x (Sum.inr (a, j))) (M - i) (M - j) = 0)
    (hreader : r - w ∈ D ∨ ∃ d ∈ D, ∃ c₀ ∈ C, r ∣ w + d + c₀) {K' : ℕ} (hK : K' + 2 ≤ 2 * M) :
    (∑ i ∈ range M, ∑ j ∈ range M, if i + j = K' then algebraMap F K (c i j) else 0) = 0 :=
  selfEmpty_extraction hr hw0 hw hD hC (fun i j => algebraMap F K (c i j))
    (fun q g => kerC_identity_of_algIndep Φ c x hx h q g) hreader hK

end SkewRibbonRecognition
