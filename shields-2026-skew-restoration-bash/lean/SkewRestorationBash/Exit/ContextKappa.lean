/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.WeakCapFactorization
import SkewRestorationBash.Exit.SingleCondensation

/-!
# The determinant of a context as a power of a whole times a prime-to-it cofactor

A weak cap determinant is a product of connected Schur functions.  For the whole `g` of a profile,
it is therefore `g^k · u` with `g ∤ u`, where `k` counts the components whose whole is `g`; and
`g ∤ κ` exactly when no component has whole `g`.  These are the two facts the faithful-residue
theorem uses about the prefix and suffix of a context.
-/

namespace SkewRestorationBash

open SkewGluing SkewCofactorIndependence
open SkewCoframeRigidity.CapRecognition (WeakCap)

/-- **The component decomposition of a weak cap determinant at a prime whole.**  Whatever the weak
cap, its determinant is `g^k u` with `g ∤ u`, for `g` the Schur function of a profile. -/
theorem detA_eq_pow_mul_not_dvd {r y : ℕ} (c : WeakCap r) (PY : Profile y) :
    ∃ (k : ℕ) (u : Lambda), c.detA = PY.schur ^ k * u ∧ ¬ PY.schur ∣ u := by
  classical
  obtain ⟨comp, uu, hdet, -⟩ := weakCap_factorization r c
  have hirrg : Irreducible PY.schur := capComponent_irreducible ⟨y, PY⟩
  have hgp : Prime PY.schur := hirrg.prime
  let p : CapComponent → Prop := fun x => x.2.schur = PY.schur
  refine ⟨(comp.filter p).card, ((comp.filter (fun x => ¬ p x)).map fun x => x.2.schur).prod,
    ?_, ?_⟩
  · rw [hdet]
    conv_lhs => rw [← Multiset.filter_add_not p comp]
    rw [Multiset.map_add, Multiset.prod_add]
    congr 1
    have : (comp.filter p).map (fun x => x.2.schur) =
        Multiset.replicate (comp.filter p).card PY.schur := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp, fun a ha => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
      exact (Multiset.mem_filter.mp hx).2
    rw [this, Multiset.prod_replicate]
  · intro hdvd
    obtain ⟨a, ha, hga⟩ := hgp.exists_mem_multiset_dvd hdvd
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨hxc, hnp⟩ := Multiset.mem_filter.mp hx
    have hirrx : Irreducible x.2.schur := capComponent_irreducible x
    have hass : Associated PY.schur x.2.schur :=
      associated_of_dvd_dvd hga (hirrg.dvd_symm hirrx hga)
    exact hnp (capComponent_assoc (x := x) (y := ⟨y, PY⟩) hass.symm)

/-- **Last occurrence.**  If no component of a weak cap has the whole `g` of a profile, `g` does
not divide its determinant; and conversely. -/
theorem not_dvd_detA_iff_no_component {r y : ℕ} (c : WeakCap r) (PY : Profile y) :
    ¬ PY.schur ∣ c.detA ↔
      ∃ (comp : Multiset CapComponent) (uu : ℕ),
        c.detA = (comp.map fun x => x.2.schur).prod ∧
        r = (comp.map fun x => x.1 + 1).sum + uu ∧ ∀ x ∈ comp, x.2.schur ≠ PY.schur := by
  classical
  have hirrg : Irreducible PY.schur := capComponent_irreducible ⟨y, PY⟩
  have hgp : Prime PY.schur := hirrg.prime
  constructor
  · intro hnd
    obtain ⟨comp, uu, hdet, hr⟩ := weakCap_factorization r c
    refine ⟨comp, uu, hdet, hr, fun x hx hxe => hnd ?_⟩
    rw [hdet]
    exact hxe ▸ Multiset.dvd_prod (Multiset.mem_map_of_mem _ hx)
  · rintro ⟨comp, uu, hdet, -, hno⟩ hdvd
    rw [hdet] at hdvd
    obtain ⟨a, ha, hga⟩ := hgp.exists_mem_multiset_dvd hdvd
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    have hirrx : Irreducible x.2.schur := capComponent_irreducible x
    have hass : Associated PY.schur x.2.schur :=
      associated_of_dvd_dvd hga (hirrg.dvd_symm hirrx hga)
    exact hno x hx (capComponent_assoc (x := x) (y := ⟨y, PY⟩) hass.symm)

/-- The weak cap of a window of a board: strictly decreasing rows and columns with nonnegative
columns and `Y ≤ X`, shifted by one so that the columns are positive (the determinant is
unchanged). -/
def windowCap {n : ℕ} (X Y : Fin n → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hY0 : ∀ i, 0 ≤ Y i) (hle : ∀ i, Y i ≤ X i) : WeakCap n where
  X := fun i => X i + 1
  Y := fun i => Y i + 1
  X_anti := fun a b h => by have := hX h; show X b + 1 < X a + 1; omega
  Y_anti := fun a b h => by have := hY h; show Y b + 1 < Y a + 1; omega
  Y_pos := fun i => by have := hY0 i; show 0 < Y i + 1; omega
  Y_le := fun i => by have := hle i; show Y i + 1 ≤ X i + 1; omega

theorem windowCap_detA {n : ℕ} (X Y : Fin n → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hY0 : ∀ i, 0 ≤ Y i) (hle : ∀ i, Y i ≤ X i) :
    (windowCap X Y hX hY hY0 hle).detA = betaDet X Y := by
  rw [weakCap_detA_eq_betaDet]
  unfold betaDet
  congr 1
  ext i j
  simp only [windowCap, Matrix.of_apply]
  congr 1
  ring

/-- **The determinant of a window is `g^k u` with `g ∤ u`.** -/
theorem window_det_eq_pow_mul_not_dvd {n y : ℕ} (X Y : Fin n → ℤ) (hX : StrictAnti X)
    (hY : StrictAnti Y) (hY0 : ∀ i, 0 ≤ Y i) (hle : ∀ i, Y i ≤ X i) (PY : Profile y) :
    ∃ (k : ℕ) (u : Lambda), betaDet X Y = PY.schur ^ k * u ∧ ¬ PY.schur ∣ u := by
  rw [← windowCap_detA X Y hX hY hY0 hle]
  exact detA_eq_pow_mul_not_dvd _ PY

/-- **Last occurrence for a window:** `g` does not divide the determinant exactly when no connected
component of the window has the whole `g`. -/
theorem not_dvd_window_det_iff {n y : ℕ} (X Y : Fin n → ℤ) (hX : StrictAnti X)
    (hY : StrictAnti Y) (hY0 : ∀ i, 0 ≤ Y i) (hle : ∀ i, Y i ≤ X i) (PY : Profile y) :
    ¬ PY.schur ∣ betaDet X Y ↔
      ∃ (comp : Multiset CapComponent) (uu : ℕ),
        betaDet X Y = (comp.map fun x => x.2.schur).prod ∧
        n = (comp.map fun x => x.1 + 1).sum + uu ∧ ∀ x ∈ comp, x.2.schur ≠ PY.schur := by
  rw [← windowCap_detA X Y hX hY hY0 hle]
  exact not_dvd_detA_iff_no_component _ PY

/-- The corner determinant `DD` of a window of a board is the `betaDet` of its rows and columns. -/
theorem DD_eq_betaDet (ρ γ : ℕ → ℤ) (S T : ℕ → ℕ) (n : ℕ) :
    PeriodBand.DD hh ρ γ S T n = betaDet (fun k : Fin n => ρ (S k)) (fun k : Fin n => γ (T k)) :=
  rfl

end SkewRestorationBash
