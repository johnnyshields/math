-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/PortClass.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/PortClass.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/PortClass.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.PortLocalize

/-!
# The class specialization at the actual band functions

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "Fix any connected span-`u` component prime
`f = c_f h_u + d_f`.  Localize `c_f ≠ 0` and set `f = ε`, so `h_u = (ε - d_f) / c_f`.  A port of
class `f` is `c_f / ε`; other ports are regular units in `ε`.  In the entire identity
`eq:weighted-seam-ribbon`, put `x_j = (ε / c_f) y_j` for all `j`, multiply by `c_f / ε`, and take
the constant coefficient.  Exactly the cut sets contained in the class-`f` positions survive."

`class_seam_localize` is this step at the actual band functions.  Over a `ℚ`-algebra domain `R`
inside a field `K`, the port of band `i` satisfies `s_i q_i = c_i` with `s_i` the band function
and `c_i` its `h_u`-coefficient (`portRatio_eq_derivative`).  If the bands of `S` (resp. `S'`) are
those whose band function is the prime `f`, with coefficient `c` not divisible by `f`, and no other
band function is divisible by `f`, then equal weighted seam polynomials on the two sides give equal
indicator seam polynomials of `S` and `S'` over `ℤ`.  The ring of the paper is the localization of
`R` at `c` and the other band functions, and the constant coefficient is read modulo `f`
(`localization_quotient`); the paper's `ε` is `f / c`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial

/-- The seam sum from `p` reads its ports only on `(p, L)`. -/
theorem seamSum_congr_ports {A : Type*} [CommRing A] (x : ℕ → A) {q q' : ℕ → A} {p L : ℕ}
    (h : ∀ i, p < i → i < L → q i = q' i) : seamSum x q p L = seamSum x q' p L := by
  unfold seamSum
  refine Finset.sum_congr rfl fun T hT => ?_
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_Ioo.mp (Finset.mem_powerset.mp hT hi)
  exact h i this.1 this.2

/-- **The class specialization at the actual band functions.** -/
theorem class_seam_localize {R K : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] [Field K]
    [Algebra R K] (hRK : Function.Injective (algebraMap R K)) {f c : R} (hf : Prime f)
    (hc : ¬ f ∣ c) {L : ℕ} (s s' : ℕ → R) (q q' : ℕ → K) (S S' : Finset ℕ)
    (hSq : ∀ i ∈ S, algebraMap R K f * q i = algebraMap R K c)
    (hS'q : ∀ i ∈ S', algebraMap R K f * q' i = algebraMap R K c)
    (hO : ∀ i, 0 < i → i < L → i ∉ S →
      ¬ f ∣ s i ∧ ∃ a, algebraMap R K (s i) * q i = algebraMap R K a)
    (hO' : ∀ i, 0 < i → i < L → i ∉ S' →
      ¬ f ∣ s' i ∧ ∃ a, algebraMap R K (s' i) * q' i = algebraMap R K a)
    (heq : seamSum (fun j => (X j : MvPolynomial ℕ K)) (fun i => C (q i)) 0 L =
      seamSum (fun j => (X j : MvPolynomial ℕ K)) (fun i => C (q' i)) 0 L) :
    seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic S) 0 L =
      seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic S') 0 L := by
  classical
  -- the localizing element: `c` and the band functions off the class
  set N := (Finset.Ioo 0 L).filter (· ∉ S)
  set N' := (Finset.Ioo 0 L).filter (· ∉ S')
  set s₀ : R := c * ((∏ i ∈ N, s i) * ∏ i ∈ N', s' i) with hs₀
  have hNd : ∀ i ∈ N, ¬ f ∣ s i := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨a, b⟩ := Finset.mem_Ioo.mp h1
    exact (hO i a b h2).1
  have hNd' : ∀ i ∈ N', ¬ f ∣ s' i := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨a, b⟩ := Finset.mem_Ioo.mp h1
    exact (hO' i a b h2).1
  have hprod : ∀ (M : Finset ℕ) (t : ℕ → R), (∀ i ∈ M, ¬ f ∣ t i) → ¬ f ∣ ∏ i ∈ M, t i := by
    intro M t ht hdvd
    obtain ⟨i, hi, hd⟩ := (Prime.dvd_finset_prod_iff hf _).mp hdvd
    exact ht i hi hd
  have hfs : ¬ f ∣ s₀ := by
    intro hd
    rcases hf.dvd_or_dvd hd with h | h
    · exact hc h
    rcases hf.dvd_or_dvd h with h | h
    · exact hprod N s hNd h
    · exact hprod N' s' hNd' h
  have hs0 : s₀ ≠ 0 := fun h => hfs (h ▸ dvd_zero f)
  set O := Localization.Away s₀
  have hunitK : ∀ y : Submonoid.powers s₀, IsUnit (algebraMap R K y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n (isUnit_iff_ne_zero.mpr fun h => hs0 (hRK (h.trans (map_zero _).symm)))
  letI : Algebra O K := (IsLocalization.lift (M := Submonoid.powers s₀) hunitK).toAlgebra
  have hcomp : ∀ x : R, algebraMap O K (algebraMap R O x) = algebraMap R K x :=
    fun x => IsLocalization.lift_eq hunitK x
  have hinjRO : Function.Injective (algebraMap R O) :=
    IsLocalization.injective O (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  have hinj : Function.Injective (algebraMap O K) := by
    rw [show (algebraMap O K) = IsLocalization.lift hunitK from rfl,
      IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => by rw [hinjRO h], fun h => by rw [hRK h]⟩
  -- units of `O`
  have hs₀u : IsUnit (algebraMap R O s₀) := IsLocalization.Away.algebraMap_isUnit s₀
  have hcu : IsUnit (algebraMap R O c) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right c _)) hs₀u
  have hsu : ∀ i ∈ N, IsUnit (algebraMap R O (s i)) := fun i hi => by
    refine isUnit_of_dvd_unit (map_dvd _ ?_) hs₀u
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hi) _) _
  have hsu' : ∀ i ∈ N', IsUnit (algebraMap R O (s' i)) := fun i hi => by
    refine isUnit_of_dvd_unit (map_dvd _ ?_) hs₀u
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hi) _) _
  -- an inverse in `O`, read in `K`
  have hinvK : ∀ {x : R} (hx : IsUnit (algebraMap R O x)),
      algebraMap O K (↑hx.unit⁻¹) * algebraMap R K x = 1 := by
    intro x hx
    rw [← hcomp, ← map_mul, IsUnit.val_inv_mul, map_one]
  -- the parameter `ε = f / c`
  set ε : O := algebraMap R O f * ↑hcu.unit⁻¹ with hεdef
  have hεq : ∀ {t : K}, algebraMap R K f * t = algebraMap R K c → algebraMap O K ε * t = 1 := by
    intro t ht
    rw [hεdef, map_mul, hcomp, mul_comm (algebraMap R K f), mul_assoc, ht, hinvK hcu]
  have hf0 : f ≠ 0 := hf.ne_zero
  have hε : ε ≠ 0 := by
    intro h
    have : ε * algebraMap R O c = algebraMap R O f := by
      rw [hεdef, mul_assoc, IsUnit.val_inv_mul, mul_one]
    rw [h, zero_mul] at this
    exact hf0 (hinjRO (by rw [← this, map_zero]))
  obtain ⟨hnt, hch, hπf⟩ := localization_quotient (A := R) hf hfs
  set I : Ideal O := Ideal.span {algebraMap R O f}
  let _ := hnt
  let _ := hch
  have hπ : Ideal.Quotient.mk I ε = 0 := by
    rw [hεdef, map_mul, hπf, zero_mul]
  -- the ports, cut off outside `(0, L)`
  set inR : ℕ → Prop := fun i => 0 < i ∧ i < L
  set qt : ℕ → K := fun i => if inR i then q i else 0
  set qt' : ℕ → K := fun i => if inR i then q' i else 0
  set S₀ := S.filter inR
  set S₀' := S'.filter inR
  have hS₀ : ∀ i ∈ S₀, algebraMap O K ε * qt i = 1 := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    simp only [qt, if_pos h2]; exact hεq (hSq i h1)
  have hS₀' : ∀ i ∈ S₀', algebraMap O K ε * qt' i = 1 := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    simp only [qt', if_pos h2]; exact hεq (hS'q i h1)
  have hmemN : ∀ i, inR i → i ∉ S → i ∈ N := fun i h h' =>
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr h, h'⟩
  have hmemN' : ∀ i, inR i → i ∉ S' → i ∈ N' := fun i h h' =>
    Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr h, h'⟩
  let qO : ℕ → O := fun i => if h : inR i ∧ i ∉ S then
      algebraMap R O (Classical.choose (hO i h.1.1 h.1.2 h.2).2) * ↑(hsu i (hmemN i h.1 h.2)).unit⁻¹
    else 0
  let qO' : ℕ → O := fun i => if h : inR i ∧ i ∉ S' then
      algebraMap R O (Classical.choose (hO' i h.1.1 h.1.2 h.2).2) *
        ↑(hsu' i (hmemN' i h.1 h.2)).unit⁻¹
    else 0
  have hint : ∀ i ∉ S₀, qt i = algebraMap O K (qO i) := by
    intro i hi
    by_cases hr : inR i
    · have hS : i ∉ S := fun h => hi (Finset.mem_filter.mpr ⟨h, hr⟩)
      have hspec := Classical.choose_spec (hO i hr.1 hr.2 hS).2
      simp only [qt, qO, if_pos hr, dif_pos (And.intro hr hS), map_mul, hcomp]
      rw [← hspec, mul_comm (algebraMap R K (s i)) (q i), mul_assoc,
        mul_comm (algebraMap R K (s i)), hinvK, mul_one]
    · simp only [qt, qO, if_neg hr, dif_neg (fun h : inR i ∧ i ∉ S => hr h.1), map_zero]
  have hint' : ∀ i ∉ S₀', qt' i = algebraMap O K (qO' i) := by
    intro i hi
    by_cases hr : inR i
    · have hS : i ∉ S' := fun h => hi (Finset.mem_filter.mpr ⟨h, hr⟩)
      have hspec := Classical.choose_spec (hO' i hr.1 hr.2 hS).2
      simp only [qt', qO', if_pos hr, dif_pos (And.intro hr hS), map_mul, hcomp]
      rw [← hspec, mul_comm (algebraMap R K (s' i)) (q' i), mul_assoc,
        mul_comm (algebraMap R K (s' i)), hinvK, mul_one]
    · simp only [qt', qO', if_neg hr, dif_neg (fun h : inR i ∧ i ∉ S' => hr h.1), map_zero]
  have heqt : seamSum (fun j => (X j : MvPolynomial ℕ K)) (fun i => C (qt i)) 0 L =
      seamSum (fun j => (X j : MvPolynomial ℕ K)) (fun i => C (qt' i)) 0 L := by
    rw [seamSum_congr_ports _ (q' := fun i => C (q i)) (fun i h1 h2 => by
        simp only [qt, if_pos (show inR i from ⟨h1, h2⟩)]),
      seamSum_congr_ports _ (q := fun i => C (qt' i)) (q' := fun i => C (q' i)) (fun i h1 h2 => by
        simp only [qt', if_pos (show inR i from ⟨h1, h2⟩)])]
    exact heq
  have key := seam_indicator_eq (R := O ⧸ I) hinj (Ideal.Quotient.mk I) ε hε hπ qt qt' S₀ S₀'
    hS₀ hS₀' qO qO' hint hint' L heqt
  have hc0 : ∀ T : Finset ℕ, seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic T) 0 L =
      seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic (T.filter inR)) 0 L := fun T =>
    seamSum_congr_ports _ fun i h1 h2 => by
      simp only [indic, Finset.mem_filter, show inR i from ⟨h1, h2⟩, and_true]
  rw [hc0 S, hc0 S']
  exact key

end SkewRibbonPeriod
