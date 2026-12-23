-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosTransfer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosTransfer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosKernel
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# From the actual relation to every specialization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the relation `relP = 0` holds at the actual chart coordinates, whose
non-fixed coordinates are algebraically independent over a field `F` containing the weights
`c_{ij}`, `e_i`, the cap `Z` and the fixed coordinates.  Hence it holds for every specialization
that agrees with the actual values on the fixed coordinates (`pos_transfer`), which is the
hypothesis `h` of `pos_extract_unit`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset MvPolynomial

section map

variable {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S')

theorem qSz_map (r : ℕ) (B0 : Finset ℕ) (q : ℕ → ℕ → S) (e : ℤ) :
    f (qSz r B0 q e) = qSz r B0 (fun d ℓ => f (q d ℓ)) e := by
  unfold qSz
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem inP_map (v n c ℓ : ℕ) : f (inP (S := S) v n c ℓ) = inP v n c ℓ := by
  unfold inP; split_ifs <;> simp

theorem relP_map (r v t : ℕ) (τ : ℤ) (B0 C0 : Finset ℕ) (Z : ℕ → S) (M : ℕ) (c : ℕ → ℕ → S)
    (e : ℕ → S) (q g : ℕ → ℕ → S) :
    f (relP r v t τ B0 C0 Z M c e q g) =
      relP r v t τ B0 C0 (fun k => f (Z k)) M (fun i j => f (c i j)) (fun i => f (e i))
        (fun d ℓ => f (q d ℓ)) (fun d ℓ => f (g d ℓ)) := by
  unfold relP kerCP capP
  simp only [map_sub, map_sum, map_mul, map_add, map_one, qSz_map, inP_map]

end map

section congr

variable {S : Type*} [CommRing S]

theorem qSz_congr (r : ℕ) (B0 : Finset ℕ) {q q' : ℕ → ℕ → S}
    (h : ∀ d, d < r → d ∉ B0 → ∀ ℓ, q d ℓ = q' d ℓ) (e : ℤ) :
    qSz r B0 q e = qSz r B0 q' e := by
  unfold qSz
  refine Finset.sum_congr rfl fun d hd => ?_
  by_cases h1 : d ∉ B0 ∧ 0 ≤ e - d ∧ (r : ℤ) ∣ e - d
  · rw [if_pos h1, if_pos h1, h d (Finset.mem_range.1 hd) h1.1]
  · rw [if_neg h1, if_neg h1]

theorem relP_congr (r v t : ℕ) (τ : ℤ) (B0 C0 : Finset ℕ) (Z : ℕ → S) (M : ℕ)
    (c : ℕ → ℕ → S) (e : ℕ → S) {q q' g g' : ℕ → ℕ → S}
    (hq : ∀ d, d < r → d ∉ B0 → ∀ ℓ, q d ℓ = q' d ℓ) (hg : ∀ c', c' ∈ C0 → ∀ ℓ, g c' ℓ = g' c' ℓ) :
    relP r v t τ B0 C0 Z M c e q g = relP r v t τ B0 C0 Z M c e q' g' := by
  unfold relP kerCP capP
  simp only [qSz_congr r B0 hq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun c' hc' => Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hg c' hc' ℓ]

/-- `qSz` reads only levels `≤ N` when `e < (N + 1) r`. -/
theorem qSz_level {r : ℕ} (hr : 0 < r) (B0 : Finset ℕ) {N : ℕ} {q q' : ℕ → ℕ → S}
    (h : ∀ d, d < r → d ∉ B0 → ∀ ℓ, ℓ ≤ N → q d ℓ = q' d ℓ) {e : ℤ}
    (he : e < ((N : ℤ) + 1) * r) :
    qSz r B0 q e = qSz r B0 q' e := by
  unfold qSz
  refine Finset.sum_congr rfl fun d hdr => ?_
  by_cases h1 : d ∉ B0 ∧ 0 ≤ e - d ∧ (r : ℤ) ∣ e - d
  · rw [if_pos h1, if_pos h1]
    refine h d (Finset.mem_range.1 hdr) h1.1 _ ?_
    have hr' : (0 : ℤ) < r := by exact_mod_cast hr
    have h2 : (e - d) / r < N + 1 := by
      apply Int.ediv_lt_of_lt_mul hr'
      have : (0 : ℤ) ≤ d := by positivity
      nlinarith
    omega
  · rw [if_neg h1, if_neg h1]

/-- **`relP` reads only levels `≤ 2 M + 1`** (given `τ < r`). -/
theorem relP_level (r v t : ℕ) (hr : 0 < r) (τ : ℤ) (hτ : τ < r) (B0 C0 : Finset ℕ) (Z : ℕ → S)
    (M : ℕ) (c : ℕ → ℕ → S) (e : ℕ → S) {N : ℕ} (hN : 2 * M + 1 ≤ N) {q q' g g' : ℕ → ℕ → S}
    (hq : ∀ d, d < r → d ∉ B0 → ∀ ℓ, ℓ ≤ N → q d ℓ = q' d ℓ)
    (hg : ∀ c', c' ∈ C0 → ∀ ℓ, ℓ ≤ N → g c' ℓ = g' c' ℓ) :
    relP r v t τ B0 C0 Z M c e q g = relP r v t τ B0 C0 Z M c e q' g' := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  unfold relP kerCP capP
  congr 1
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have hX : (((M - i) + (M - j) : ℕ) : ℤ) ≤ 2 * M := by
      push_cast [Nat.cast_sub hi.le, Nat.cast_sub hj.le]; omega
    have hlt : ∀ x : ℤ, 0 ≤ x → ((((M - i) + (M - j) : ℕ) : ℤ)) * r + τ - x < ((N : ℤ) + 1) * r :=
      fun x hx => by
        have : ((((M - i) + (M - j) : ℕ) : ℤ)) * r ≤ 2 * M * r := by nlinarith
        have h3 : (2 * (M : ℤ) + 1) ≤ N := by exact_mod_cast hN
        nlinarith
    congr 2
    · exact qSz_level hr B0 hq (by
        have := hlt (t : ℤ) (by positivity)
        linarith)
    · refine Finset.sum_congr rfl fun c' hc' => Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ := Finset.mem_range.1 hℓ
      have hℓN : ℓ ≤ N := by omega
      rw [hg c' hc' ℓ hℓN, qSz_level hr B0 hq (e := ((((M - i) + (M - j) : ℕ) : ℤ)) * r + τ - c' - ℓ * r)
        (by
          have : (0 : ℤ) ≤ c' := by positivity
          have : (0 : ℤ) ≤ ℓ * r := by positivity
          have := hlt ((c' : ℤ) + ℓ * r) (by positivity)
          linarith)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine qSz_level hr B0 hq ?_
    have h3 : (2 * (M : ℤ) + 1) ≤ N := by exact_mod_cast hN
    have : (((M - i : ℕ) : ℤ)) ≤ M := by push_cast [Nat.cast_sub hi.le]; omega
    have : (0 : ℤ) ≤ k := by positivity
    nlinarith

end congr

section transfer

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Positions of the free `q` variables. -/
def FreeQ (r : ℕ) (B0 F0 : Finset ℕ) (s L d ℓ : ℕ) : Prop :=
  d < r ∧ d ∉ B0 ∧ ¬ PosFixed F0 s L d ℓ

/-- Positions of the free `g` variables. -/
def FreeG (C0 : Finset ℕ) (L c ℓ : ℕ) : Prop := c ∈ C0 ∧ ¬ (ℓ = 0 ∨ L < ℓ)

/-- **The transfer.**  If the free coordinates of the actual chart are algebraically independent
over `F`, the weights and fixed coordinates lie in `F`, and `relP = 0` at the actual chart, then
`relP = 0` at every specialization agreeing with the actual values on the fixed coordinates (on
the levels `≤ L` that `relP` reads). -/
theorem pos_transfer {r v t : ℕ} {τ : ℤ} {B0 C0 F0 : Finset ℕ} {s L M : ℕ} (hr : 0 < r)
    (hτ : τ < r) (hL : 2 * M + 1 ≤ L)
    (cF : ℕ → ℕ → F) (eF ZF : ℕ → F) (qF gF : ℕ → ℕ → F) (qa ga : ℕ → ℕ → K)
    (hqF : ∀ d ℓ, d < r → d ∉ B0 → ℓ ≤ L → PosFixed F0 s L d ℓ →
      qa d ℓ = algebraMap F K (qF d ℓ))
    (hgF : ∀ c ∈ C0, ∀ ℓ, ℓ ≤ L → (ℓ = 0 ∨ L < ℓ) → ga c ℓ = algebraMap F K (gF c ℓ))
    (hind : AlgebraicIndependent F
      (Sum.elim (fun p : {p : ℕ × ℕ // FreeQ r B0 F0 s L p.1 p.2} => qa p.1.1 p.1.2)
        (fun p : {p : ℕ × ℕ // FreeG C0 L p.1 p.2} => ga p.1.1 p.1.2)))
    (hrel : relP r v t τ B0 C0 (fun k => algebraMap F K (ZF k)) M
      (fun i j => algebraMap F K (cF i j)) (fun i => algebraMap F K (eF i)) qa ga = 0)
    (q g : ℕ → ℕ → K)
    (hq : ∀ d ℓ, d < r → d ∉ B0 → ℓ ≤ L → PosFixed F0 s L d ℓ → q d ℓ = qa d ℓ)
    (hg : ∀ c ∈ C0, ∀ ℓ, ℓ ≤ L → (ℓ = 0 ∨ L < ℓ) → g c ℓ = ga c ℓ) :
    relP r v t τ B0 C0 (fun k => algebraMap F K (ZF k)) M
      (fun i j => algebraMap F K (cF i j)) (fun i => algebraMap F K (eF i)) q g = 0 := by
  classical
  set ι := {p : ℕ × ℕ // FreeQ r B0 F0 s L p.1 p.2} ⊕ {p : ℕ × ℕ // FreeG C0 L p.1 p.2} with hι
  let qP : ℕ → ℕ → MvPolynomial ι F := fun d ℓ =>
    if h : FreeQ r B0 F0 s L d ℓ then X (Sum.inl ⟨(d, ℓ), h⟩) else C (qF d ℓ)
  let gP : ℕ → ℕ → MvPolynomial ι F := fun c ℓ =>
    if h : FreeG C0 L c ℓ then X (Sum.inr ⟨(c, ℓ), h⟩) else C (gF c ℓ)
  let P0 : MvPolynomial ι F := relP r v t τ B0 C0 (fun k => C (ZF k)) M (fun i j => C (cF i j))
    (fun i => C (eF i)) qP gP
  have hev : ∀ σ : ι → K, aeval σ P0 = relP r v t τ B0 C0 (fun k => algebraMap F K (ZF k)) M
      (fun i j => algebraMap F K (cF i j)) (fun i => algebraMap F K (eF i))
      (fun d ℓ => if h : FreeQ r B0 F0 s L d ℓ then σ (Sum.inl ⟨(d, ℓ), h⟩)
        else algebraMap F K (qF d ℓ))
      (fun c ℓ => if h : FreeG C0 L c ℓ then σ (Sum.inr ⟨(c, ℓ), h⟩)
        else algebraMap F K (gF c ℓ)) := by
    intro σ
    have := relP_map (aeval σ).toRingHom r v t τ B0 C0 (fun k => (C (ZF k) : MvPolynomial ι F)) M
      (fun i j => C (cF i j)) (fun i => C (eF i)) qP gP
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C] at this
    refine this.trans ?_
    congr 1
    · funext d ℓ
      by_cases h : FreeQ r B0 F0 s L d ℓ <;> simp [qP, h]
    · funext c ℓ
      by_cases h : FreeG C0 L c ℓ <;> simp [gP, h]
  set σ0 : ι → K := Sum.elim (fun p : {p : ℕ × ℕ // FreeQ r B0 F0 s L p.1 p.2} => qa p.1.1 p.1.2)
    (fun p : {p : ℕ × ℕ // FreeG C0 L p.1 p.2} => ga p.1.1 p.1.2) with hσ0
  have hP0 : P0 = 0 := by
    have h1 : aeval σ0 P0 = 0 := by
      rw [hev, ← hrel]
      refine relP_level r v t hr τ hτ _ _ _ _ _ _ hL ?_ ?_
      · intro d hd hB ℓ hℓ
        by_cases h : FreeQ r B0 F0 s L d ℓ
        · simp [h, hσ0]
        · have hf : PosFixed F0 s L d ℓ := by
            by_contra hn; exact h ⟨hd, hB, hn⟩
          simp [h, hqF d ℓ hd hB hℓ hf]
      · intro c hc ℓ hℓ
        by_cases h : FreeG C0 L c ℓ
        · simp [h, hσ0]
        · have hf : (ℓ = 0 ∨ L < ℓ) := by
            by_contra hn; exact h ⟨hc, hn⟩
          simp [h, hgF c hc ℓ hℓ hf]
    exact (algebraicIndependent_iff_injective_aeval.1 hind) (by rw [h1, map_zero])
  set σ : ι → K := Sum.elim (fun p : {p : ℕ × ℕ // FreeQ r B0 F0 s L p.1 p.2} => q p.1.1 p.1.2)
    (fun p : {p : ℕ × ℕ // FreeG C0 L p.1 p.2} => g p.1.1 p.1.2) with hσ
  have h2 := hev σ
  rw [hP0, map_zero] at h2
  refine Eq.trans (relP_level r v t hr τ hτ _ _ _ _ _ _ hL ?_ ?_) h2.symm
  · intro d hd hB ℓ hℓ
    by_cases h : FreeQ r B0 F0 s L d ℓ
    · simp [h, hσ]
    · have hf : PosFixed F0 s L d ℓ := by
        by_contra hn; exact h ⟨hd, hB, hn⟩
      simp [h, ← hqF d ℓ hd hB hℓ hf, hq d ℓ hd hB hℓ hf]
  · intro c hc ℓ hℓ
    by_cases h : FreeG C0 L c ℓ
    · simp [h, hσ]
    · have hf : (ℓ = 0 ∨ L < ℓ) := by
        by_contra hn; exact h ⟨hc, hn⟩
      simp [h, ← hgF c hc ℓ hℓ hf, hg c hc ℓ hℓ hf]

end transfer

end SkewRibbonRecognition
