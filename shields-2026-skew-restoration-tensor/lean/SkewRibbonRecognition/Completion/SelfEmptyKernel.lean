-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyKernel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyKernel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyKernel.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The kernel of the empty finer, and its coefficient extraction

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer"
(`rt:self-empty-coordinates`, `rt:self-empty-kernel`, `rt:self-empty-scalar`).

With `T = z^r`, `Q(z) = Φ(T) + ∑_{d ∈ D} q_d(T) z^d` and `P(z) = 1 - ∑_{c ∈ C} g_c(T) z^c`, the
coefficient `C_{nm} = [z^{(n+m)r - w}] Q (P_n + P_m - P)`, where `P_n` keeps the terms of `P` of
`T`-degree below `n`, is `kerC`.  Taking `q_{d,ℓ}` and `g_{c,j}` to be independent variables over a
ring containing `Φ`, the identity `∑ c_{ij} C_{M-i,M-j} = 0` gives the antidiagonal sums
`∑_{i+j=K} c_{ij} = 0` as soon as one of the two readers exists: `k = r - w ∈ D`, or
`d + c = k + ε r` for some `d ∈ D`, `c ∈ C`, `ε ∈ {0, 1}`.

* `kerC`, `qSeries`: the kernel.
* `selfEmpty_extraction`: the extraction.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section kernel

variable {S : Type*} [CommRing S]

/-- The `Φ`-part of the coefficient of `z^e` in `Q`. -/
def phiPart (r : ℕ) (Φ : ℕ → S) (e : ℕ) : S := if r ∣ e then Φ (e / r) else 0

/-- The `q`-part of the coefficient of `z^e` in `Q = Φ(z^r) + ∑_{d ∈ D} q_d(z^r) z^d`. -/
def qPart (r : ℕ) (D : Finset ℕ) (q : ℕ → ℕ → S) (e : ℕ) : S :=
  ∑ d ∈ D, if d ≤ e ∧ r ∣ e - d then q d ((e - d) / r) else 0

/-- The coefficient of `z^e` in `Q`. -/
def qSeries (r : ℕ) (D : Finset ℕ) (Φ : ℕ → S) (q : ℕ → ℕ → S) (e : ℕ) : S :=
  phiPart r Φ e + qPart r D q e

/-- The tail terms `∑_{c,j} (1 - [j<n] - [j<m]) g_{c,j} f(e - c - j r)`. -/
def gTerm (r : ℕ) (C : Finset ℕ) (f : ℕ → S) (g : ℕ → ℕ → S) (e n m : ℕ) : S :=
  ∑ c ∈ C, ∑ j ∈ range (n + m + 1),
    if c + j * r ≤ e then
      ((1 : S) - (if j < n then 1 else 0) - (if j < m then 1 else 0)) * g c j * f (e - (c + j * r))
    else 0

/-- The kernel `C_{nm} = [z^{(n+m) r - w}] Q (P_n + P_m - P)`. -/
def kerC (r w : ℕ) (D C : Finset ℕ) (Φ : ℕ → S) (q g : ℕ → ℕ → S) (n m : ℕ) : S :=
  qSeries r D Φ q ((n + m) * r - w) +
    gTerm r C (qSeries r D Φ q) g ((n + m) * r - w) n m

theorem qPart_zero (r : ℕ) (D : Finset ℕ) (e : ℕ) : qPart r D (fun _ _ => (0 : S)) e = 0 := by
  simp [qPart]

theorem gTerm_add (r : ℕ) (C : Finset ℕ) (f f' : ℕ → S) (g : ℕ → ℕ → S) (e n m : ℕ) :
    gTerm r C (fun x => f x + f' x) g e n m = gTerm r C f g e n m + gTerm r C f' g e n m := by
  unfold gTerm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem gTerm_zero_g (r : ℕ) (C : Finset ℕ) (f : ℕ → S) (e n m : ℕ) :
    gTerm r C f (fun _ _ => 0) e n m = 0 := by
  simp [gTerm]

/-- The `q`-dependent part of the identity, from the whole identity. -/
theorem kerQ_identity {r w M : ℕ} {D C : Finset ℕ} {Φ : ℕ → S} (c : ℕ → ℕ → S)
    (h : ∀ q g : ℕ → ℕ → S,
      ∑ i ∈ range M, ∑ j ∈ range M, c i j * kerC r w D C Φ q g (M - i) (M - j) = 0)
    (q g : ℕ → ℕ → S) :
    ∑ i ∈ range M, ∑ j ∈ range M, c i j *
      (qPart r D q ((M - i + (M - j)) * r - w) +
        gTerm r C (qPart r D q) g ((M - i + (M - j)) * r - w) (M - i) (M - j)) = 0 := by
  have h1 := h q g
  have h0 := h (fun _ _ => 0) g
  rw [← sub_eq_zero.mpr (h1.trans h0.symm), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  congr 1
  have hq0 : qPart r D (fun _ _ => (0 : S)) = fun _ => 0 := funext fun e => qPart_zero r D e
  have hg0 : gTerm r C (fun _ => (0 : S)) g ((M - i + (M - j)) * r - w) (M - i) (M - j) = 0 := by
    simp [gTerm]
  unfold kerC qSeries
  rw [show (fun x => phiPart r Φ x + qPart r D q x) = fun x => phiPart r Φ x + qPart r D q x
    from rfl, gTerm_add, gTerm_add, hq0]
  simp only [hg0, add_zero]
  ring

/-- The unit variable `q_{d₀, ℓ}`. -/
def unitVar (d₀ ℓ : ℕ) : ℕ → ℕ → S := fun d j => if d = d₀ ∧ j = ℓ then 1 else 0

theorem qPart_unit {r : ℕ} (hr : 0 < r) {D : Finset ℕ} {d₀ : ℕ} (hd : d₀ ∈ D) (ℓ e : ℕ) :
    qPart r D (unitVar (S := S) d₀ ℓ) e = if e = d₀ + ℓ * r then 1 else 0 := by
  unfold qPart
  rw [Finset.sum_eq_single d₀]
  · by_cases he : e = d₀ + ℓ * r
    · subst he
      have h1 : d₀ + ℓ * r - d₀ = ℓ * r := by omega
      simp [unitVar, h1, Nat.mul_div_cancel _ hr]
    · rw [if_neg he]
      split_ifs with h2
      · obtain ⟨⟨_, t, ht⟩⟩ := (⟨h2⟩ : Nonempty _)
        have hc' := Nat.mul_comm t r
        have : (e - d₀) / r = t := by rw [ht]; exact Nat.mul_div_cancel_left t hr
        simp only [unitVar, this]
        rw [if_neg]
        rintro ⟨-, rfl⟩
        exact he (by omega)
      · rfl
  · intro d _ hne
    simp [unitVar, hne]
  · intro h; exact absurd hd h

/-- **Extraction at a direct reader.**  If `k = r - w ∈ D`, the antidiagonal sums vanish. -/
theorem extract_direct {r w M : ℕ} (hr : 0 < r) (hw : w < r) {D C : Finset ℕ} {Φ : ℕ → S}
    (c : ℕ → ℕ → S)
    (h : ∀ q g : ℕ → ℕ → S,
      ∑ i ∈ range M, ∑ j ∈ range M, c i j * kerC r w D C Φ q g (M - i) (M - j) = 0)
    (hk : r - w ∈ D) {K : ℕ} (hK : K + 2 ≤ 2 * M) :
    (∑ i ∈ range M, ∑ j ∈ range M, if i + j = K then c i j else 0) = 0 := by
  have h1 := kerQ_identity c h (unitVar (r - w) (2 * M - K - 1)) (fun _ _ => 0)
  simp only [gTerm_zero_g, add_zero, qPart_unit hr hk] at h1
  refine Eq.trans (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_) h1
  have hi := Finset.mem_range.mp hi
  have hj := Finset.mem_range.mp hj
  have hiff : ((M - i + (M - j)) * r - w = r - w + (2 * M - K - 1) * r) ↔ i + j = K := by
    have h2' : 2 ≤ M - i + (M - j) := by omega
    have h2 : 2 * r ≤ (M - i + (M - j)) * r := Nat.mul_le_mul_right r h2'
    constructor
    · intro he
      have h3 : (M - i + (M - j)) * r = (2 * M - K) * r := by
        have : (2 * M - K) * r = r + (2 * M - K - 1) * r := by
          calc (2 * M - K) * r = ((2 * M - K - 1) + 1) * r := by congr 1; omega
            _ = r + (2 * M - K - 1) * r := by ring
        omega
      have := Nat.eq_of_mul_eq_mul_right hr h3
      omega
    · intro he
      have h3 : M - i + (M - j) = (2 * M - K - 1) + 1 := by omega
      have e : (2 * M - K - 1 + 1) * r = r + (2 * M - K - 1) * r := by ring
      rw [h3]; omega
  by_cases hij : i + j = K
  · rw [if_pos hij, if_pos (hiff.mpr hij), mul_one]
  · rw [if_neg hij, if_neg (fun h' => hij (hiff.mp h')), mul_zero]

/-- **Extraction at a carry reader.**  If `d + c + w = a r` with `d ∈ D`, `c ∈ C`, `a ∈ {1, 2}`,
the antidiagonal sums vanish. -/
theorem extract_carry {r w M : ℕ} (hr : 0 < r) (hw : w < r) {D C : Finset ℕ} {Φ : ℕ → S}
    (c : ℕ → ℕ → S)
    (h : ∀ q g : ℕ → ℕ → S,
      ∑ i ∈ range M, ∑ j ∈ range M, c i j * kerC r w D C Φ q g (M - i) (M - j) = 0)
    {d c₀ a : ℕ} (hd : d ∈ D) (hc : c₀ ∈ C) (hdr : d < r) (hcr : c₀ < r) (ha : w + d + c₀ = a * r)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {K : ℕ} (hK : K + 2 ≤ 2 * M) :
    (∑ i ∈ range M, ∑ j ∈ range M, if i + j = K then c i j else 0) = 0 := by
  have hid := kerQ_identity c h
  have h1 := hid (unitVar (S := S) d (2 * M - K - a)) (fun _ _ => 0)
  have h2 := hid (unitVar (S := S) d (2 * M - K - a)) (unitVar (S := S) c₀ 0)
  simp only [gTerm_zero_g, add_zero] at h1
  have h5 : ∑ i ∈ range M, ∑ j ∈ range M, c i j *
      gTerm r C (qPart r D (unitVar (S := S) d (2 * M - K - a))) (unitVar (S := S) c₀ 0)
        ((M - i + (M - j)) * r - w) (M - i) (M - j) = 0 := by
    have := h2
    simp only [mul_add, Finset.sum_add_distrib] at this h1
    rw [← sub_eq_zero.mpr (this.trans h1.symm)]
    ring
  have h6 : ∀ i ∈ range M, ∀ j ∈ range M, c i j *
      gTerm r C (qPart r D (unitVar (S := S) d (2 * M - K - a))) (unitVar (S := S) c₀ 0)
        ((M - i + (M - j)) * r - w) (M - i) (M - j) = -(if i + j = K then c i j else 0) := by
    intro i hi j hj
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    have h2' : 2 ≤ M - i + (M - j) := by omega
    have h2r : 2 * r ≤ (M - i + (M - j)) * r := Nat.mul_le_mul_right r h2'
    have hcle : c₀ ≤ (M - i + (M - j)) * r - w := by omega
    have hg : gTerm r C (qPart r D (unitVar (S := S) d (2 * M - K - a))) (unitVar (S := S) c₀ 0)
        ((M - i + (M - j)) * r - w) (M - i) (M - j) =
        -(if (M - i + (M - j)) * r - w - c₀ = d + (2 * M - K - a) * r then 1 else 0) := by
      unfold gTerm
      rw [Finset.sum_eq_single c₀]
      · rw [Finset.sum_eq_single 0]
        · rw [if_pos (by simpa using hcle), qPart_unit hr hd]
          have hn : 0 < M - i := by omega
          have hm : 0 < M - j := by omega
          simp [unitVar, hn, hm]
          split_ifs <;> simp
        · intro j' _ hj'
          simp [unitVar, hj']
        · intro h0; exact absurd (by simp) h0
      · intro c' _ hne
        apply Finset.sum_eq_zero
        intro j' _
        simp [unitVar, hne]
      · intro h0; exact absurd hc h0
    rw [hg]
    have hiff : ((M - i + (M - j)) * r - w - c₀ = d + (2 * M - K - a) * r) ↔ i + j = K := by
      have e1 : (a + (2 * M - K - a)) * r = a * r + (2 * M - K - a) * r := add_mul _ _ _
      constructor
      · intro he
        have h3 : (M - i + (M - j)) * r = (a + (2 * M - K - a)) * r := by omega
        have := Nat.eq_of_mul_eq_mul_right hr h3
        omega
      · intro he
        have h3 : M - i + (M - j) = a + (2 * M - K - a) := by omega
        rw [h3]; omega
    by_cases hij : i + j = K
    · rw [if_pos (hiff.mpr hij), if_pos hij]; ring
    · rw [if_neg (fun h' => hij (hiff.mp h')), if_neg hij]; ring
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h6 i hi)] at h5
  simpa [Finset.sum_neg_distrib] using h5

/-- **`rt:self-empty-scalar`, the extraction.**  With `D, C ⊆ [1, r)`, `0 < w < r`, and the identity
`∑ c_{ij} C_{M-i,M-j} = 0` for every value of the variables `q`, `g`, the antidiagonal sums of
`c` vanish whenever a reader exists: `r - w ∈ D`, or `r ∣ w + d + c` for some `d ∈ D`, `c ∈ C`. -/
theorem selfEmpty_extraction {r w M : ℕ} (hr : 0 < r) (hw0 : 0 < w) (hw : w < r)
    {D C : Finset ℕ} (hD : ∀ d ∈ D, 0 < d ∧ d < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r) {Φ : ℕ → S}
    (c : ℕ → ℕ → S)
    (h : ∀ q g : ℕ → ℕ → S,
      ∑ i ∈ range M, ∑ j ∈ range M, c i j * kerC r w D C Φ q g (M - i) (M - j) = 0)
    (hreader : r - w ∈ D ∨ ∃ d ∈ D, ∃ c₀ ∈ C, r ∣ w + d + c₀) {K : ℕ} (hK : K + 2 ≤ 2 * M) :
    (∑ i ∈ range M, ∑ j ∈ range M, if i + j = K then c i j else 0) = 0 := by
  rcases hreader with hk | ⟨d, hd, c₀, hc, a, ha⟩
  · exact extract_direct hr hw c h hk hK
  · obtain ⟨hd0, hdr⟩ := hD d hd
    obtain ⟨hc0, hcr⟩ := hC c₀ hc
    have ha' : w + d + c₀ = a * r := by rw [ha, Nat.mul_comm]
    have h1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; simp at ha'; omega
      · exact h0
    have h2 : a ≤ 2 := by
      by_contra hcon
      have : 3 * r ≤ a * r := Nat.mul_le_mul_right r (by omega)
      omega
    exact extract_carry hr hw c h hd hc hdr hcr (by rw [ha']) h1 h2 hK

end kernel

end SkewRibbonRecognition
