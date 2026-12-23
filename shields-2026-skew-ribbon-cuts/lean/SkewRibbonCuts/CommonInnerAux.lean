/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Residues
import SkewRibbonAYB.Assembly
import SkewRibbonCoarsenings.DepthCancel

/-!
# The common inner factor: auxiliary facts

Formalizes `shields-2026-skew-ribbon-cuts.tex`, the statement and proof of `thm:common-inner`:
the first asymmetric step of a word, the reading of the second word that agrees with the first at
that step, the reflected two-part sums at the first step, and the composition of two common inner
factors.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The substitution `Ψ_ε` of a ribbon `ε` of positive weight is injective: the first ordinary
degree of a nonzero polynomial is preserved. -/
theorem psi_injective {p : ℕ} {E : Finset ℕ} (hp : 0 < p) (hE : IsCutSet p E) :
    Function.Injective (Psi p E) := by
  intro F F' h
  by_contra hne
  obtain ⟨r, hr⟩ := exists_isFirstDegree (sub_ne_zero.mpr hne)
  have h0 : Psi p E (F - F') = 0 := by rw [map_sub, h, sub_self]
  exact (depth_cancel_int hp hE hr).1.2 (by rw [h0]; simp)

/-- Equal inventories of two composition products over a common inner factor give equal
inventories of the outer ribbons. -/
lemma G_eq_of_comp {m e : ℕ} {A Z E : Finset ℕ} (he : 0 < e) (hA : IsCutSet m A)
    (hZ : IsCutSet m Z) (hE : IsCutSet e E)
    (h : G (m * e) (compCuts m A e E) = G (m * e) (compCuts m Z e E)) : G m A = G m Z := by
  rw [SkewRibbonAYB.G_compCuts he hA hE, SkewRibbonAYB.G_compCuts he hZ hE] at h
  exact psi_injective he hE h

/-- `eq:reflected-sums`: `P_i + P_{n-i} = Q_i + Q_{n-i}`, as numbers. -/
lemma refl_sum {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {i : ℕ} (h0 : 0 < i) (hi : i < n) :
    (if i ∈ P then 1 else 0) + (if n - i ∈ P then 1 else 0) =
      (if i ∈ Q then 1 else 0) + (if n - i ∈ Q then 1 else 0) := by
  classical
  have hn : 0 < n := by omega
  by_cases h2 : 2 * i = n
  · have h := mid_eq hP hQ hG h0 h2
    have e : n - i = i := by omega
    rw [e]
    by_cases hp : i ∈ P <;> simp_all
  · have h := mult_eq_of_G_eq hn hP hQ hG {i, n - i}
    rw [mult_two hP h0 (by omega) (by omega), mult_two hQ h0 (by omega) (by omega)] at h
    have hne : i ≠ n - i := by omega
    simp only [hne, ite_false] at h
    exact h

/-- Bits of a word versus its reversal. -/
lemma mem_rev_iff {n : ℕ} {S : Finset ℕ} (hS : IsCutSet n S) {x : ℕ} (hx : x ≤ n) :
    x ∈ revCuts n S ↔ n - x ∈ S := mem_revCuts_iff hS hx

/-- A word equals its reversal iff its bits are symmetric. -/
lemma revCuts_eq_iff {n : ℕ} {S : Finset ℕ} (hS : IsCutSet n S) :
    revCuts n S = S ↔ ∀ i, 0 < i → i < n → (i ∈ S ↔ n - i ∈ S) := by
  constructor
  · intro h i _ hi
    rw [← mem_revCuts_iff hS hi.le, h]
  · intro h
    ext x
    constructor
    · intro hx
      have hx' := Finset.mem_Ioo.mp (revCuts_isCutSet hS hx)
      rw [mem_revCuts_iff hS hx'.2.le] at hx
      exact (h x hx'.1 hx'.2).mpr hx
    · intro hx
      have hx' := Finset.mem_Ioo.mp (hS hx)
      rw [mem_revCuts_iff hS hx'.2.le]
      exact (h x hx'.1 hx'.2).mp hx

/-- `p` is the first asymmetric step of `F`: the first `p` with `F_p ≠ F_{n-p}`. -/
def IsFirstAsym (n : ℕ) (F : Finset ℕ) (p : ℕ) : Prop :=
  0 < p ∧ p < n ∧ ¬ (p ∈ F ↔ n - p ∈ F) ∧ ∀ i, 0 < i → i < p → (i ∈ F ↔ n - i ∈ F)

/-- Two words with equal inventories that differ have an asymmetric step in the first. -/
lemma exists_asym {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) (hne : Q ≠ P) : ∃ i, 0 < i ∧ i < n ∧ ¬ (i ∈ P ↔ n - i ∈ P) := by
  by_contra hcon
  push Not at hcon
  apply hne
  ext x
  by_cases hx : 0 < x ∧ x < n
  · have h1 := refl_sum hP hQ hG hx.1 hx.2
    have h2 := hcon x hx.1 hx.2
    by_cases a : x ∈ P <;> by_cases b : n - x ∈ P <;> by_cases c : x ∈ Q <;>
      by_cases d : n - x ∈ Q <;> simp_all
  · constructor
    · intro h; exact absurd (Finset.mem_Ioo.mp (hQ h)) hx
    · intro h; exact absurd (Finset.mem_Ioo.mp (hP h)) hx

/-- The first asymmetric step exists when the words differ. -/
lemma exists_firstAsym {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) (hne : Q ≠ P) : ∃ p, IsFirstAsym n P p := by
  classical
  have hex := exists_asym hP hQ hG hne
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, h3, fun i hi0 hip => ?_⟩
  by_contra hh
  exact Nat.find_min hex hip ⟨hi0, by omega, hh⟩

/-- At the first asymmetric step of `F`, exactly one of the two readings of `H` agrees with `F`. -/
lemma agree_dichotomy {n : ℕ} {F H : Finset ℕ} (hF : IsCutSet n F) (hH : IsCutSet n H)
    (hG : G n F = G n H) {p : ℕ} (hp : IsFirstAsym n F p) :
    ((p ∈ H ↔ p ∈ F) ∨ (p ∈ revCuts n H ↔ p ∈ F)) ∧
      ¬ ((p ∈ H ↔ p ∈ F) ∧ (p ∈ revCuts n H ↔ p ∈ F)) := by
  classical
  obtain ⟨h0, h1, h2, -⟩ := hp
  have hs := refl_sum hF hH hG h0 h1
  rw [mem_revCuts_iff hH h1.le]
  by_cases a : p ∈ F <;> by_cases b : n - p ∈ F <;> by_cases c : p ∈ H <;>
    by_cases d : n - p ∈ H <;> simp_all

/-- The reading `G'` of `H` that agrees with `F` at the first asymmetric step, and its
uniqueness. -/
lemma choose_agree {n : ℕ} {F H : Finset ℕ} (hF : IsCutSet n F) (hH : IsCutSet n H)
    (hG : G n F = G n H) {p : ℕ} (hp : IsFirstAsym n F p) :
    ∃ G' : Finset ℕ, (G' = H ∨ G' = revCuts n H) ∧ (p ∈ G' ↔ p ∈ F) ∧
      ∀ G'', (G'' = H ∨ G'' = revCuts n H) → (p ∈ G'' ↔ p ∈ F) → G'' = G' := by
  obtain ⟨hor, hnot⟩ := agree_dichotomy hF hH hG hp
  by_cases hag : p ∈ H ↔ p ∈ F
  · refine ⟨H, Or.inl rfl, hag, ?_⟩
    rintro G'' (rfl | rfl) h
    · rfl
    · exact absurd ⟨hag, h⟩ hnot
  · have hrev : p ∈ revCuts n H ↔ p ∈ F := hor.resolve_left hag
    refine ⟨revCuts n H, Or.inr rfl, hrev, ?_⟩
    rintro G'' (rfl | rfl) h
    · exact absurd h hag
    · rfl

/-- A coprime-style computation: the residue of `n - x` modulo `e` off the grid. -/
lemma sub_mod_off {m e x : ℕ} (hx : x < m * e) (hr : x % e ≠ 0) :
    (m * e - x) % e = e - x % e := by
  have he : 0 < e := Nat.pos_of_ne_zero (fun h => by subst h; simp at hx)
  have hlt : x / e < m := (Nat.div_lt_iff_lt_mul he).mpr hx
  obtain ⟨k, hk⟩ : ∃ k, m = k + x / e + 1 := ⟨m - x / e - 1, by omega⟩
  have h1 : m * e = k * e + x / e * e + e := by rw [hk]; ring
  have h2 := Nat.div_add_mod' x e
  have hre : x % e < e := Nat.mod_lt _ he
  have h3 : m * e - x = k * e + (e - x % e) := by omega
  rw [h3, Nat.add_comm, Nat.mul_comm k e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- `m * e = N` and a decomposition of both words over a common inner factor give a common
inner weight. -/
lemma commonInner_of_decomp {N e m : ℕ} {F H A Z E : Finset ℕ} (he : 0 < e) (hme : m * e = N)
    (hA : IsCutSet m A) (hZ : IsCutSet m Z) (hE : IsCutSet e E)
    (hF : F = compCuts m A e E) (hH : H = compCuts m Z e E) : CommonInner N F H e := by
  have hmn : N / e = m := by rw [← hme]; exact Nat.mul_div_cancel _ he
  refine ⟨he, ⟨m, by rw [← hme, Nat.mul_comm]⟩, A, Z, E, ?_, ?_, hE, ?_, ?_⟩
  · rw [hmn]; exact hA
  · rw [hmn]; exact hZ
  · rw [hmn]; exact hF
  · rw [hmn]; exact hH

end SkewRibbonCuts
