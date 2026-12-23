-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ShiftClasses.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ShiftClasses.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ShiftClasses.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied.MixedChart
import Mathlib.Data.Int.GCD

/-!
# Shift-closed residue sets are unions of complete `gcd`-classes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:mixed-native`, `ph:zero-matrix`, `ph:ordinary-zero`): "A
permutation of a finite cyclic set turns inclusion into equality", "closure under \(-\delta\) makes
each finite foreign \(g\)-cycle full or empty", and the resulting gcd facts.

A set of residues modulo `r` that is carried into itself by `x ↦ x + δ` is a union of complete
classes modulo `g = gcd(r, δ)`.  This is the exact input type `FullOrEmptyAll` and
`FullOrEmptyOff2` of the mixed fold of `SkewGluing.FoldSupplied`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing.FoldSupplied

/-- Two residues in one class modulo `gcd(r, δ)` are joined by a multiple of `δ` modulo `r`. -/
theorem exists_shift_multiple {r : ℕ} (hr : 0 < r) (δ : ℤ) {x y : ℤ}
    (hxy : (Int.gcd r δ : ℤ) ∣ y - x) : ∃ k : ℕ, x + k * δ ≡ y [ZMOD r] := by
  obtain ⟨m, hm⟩ := hxy
  have hb := Int.gcd_eq_gcd_ab (r : ℤ) δ
  set b := Int.gcdB (r : ℤ) δ
  set a := Int.gcdA (r : ℤ) δ
  refine ⟨((b * m) % (r : ℤ)).toNat, ?_⟩
  have hnn : 0 ≤ (b * m) % (r : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hr.ne')
  have hcast : ((((b * m) % (r : ℤ)).toNat : ℕ) : ℤ) = (b * m) % (r : ℤ) := Int.toNat_of_nonneg hnn
  rw [hcast]
  have h1 : (b * m) % (r : ℤ) * δ ≡ b * m * δ [ZMOD r] :=
    (Int.mod_modEq (b * m) r).mul_right δ
  have h2 : x + b * m * δ = y - r * (a * m) := by
    have : y = x + (Int.gcd r δ : ℤ) * m := by linarith
    rw [this, hb]; ring
  calc x + (b * m) % (r : ℤ) * δ ≡ x + b * m * δ [ZMOD r] := Int.ModEq.add_left x h1
    _ = y - r * (a * m) := h2
    _ ≡ y [ZMOD r] := Int.modEq_iff_dvd.mpr ⟨a * m, by ring⟩

/-- `S` is carried into itself by `x ↦ x + δ (mod r)` on the elements satisfying `P`. -/
def ShiftClosedOn (S : Finset ℕ) (r : ℕ) (δ : ℤ) (P : ℕ → Prop) : Prop :=
  ∀ x ∈ S, P x → ∀ y : ℕ, y < r → (y : ℤ) ≡ x + δ [ZMOD r] → y ∈ S

theorem ShiftClosedOn.iterate {S : Finset ℕ} {r : ℕ} {δ : ℤ} {P : ℕ → Prop}
    (hS : ∀ x ∈ S, x < r) (hr : 0 < r) (hP : ∀ x y : ℕ, (x : ℤ) ≡ y [ZMOD (Int.gcd (r : ℤ) δ : ℤ)] → P x → P y)
    (hcl : ShiftClosedOn S r δ P) {x : ℕ} (hx : x ∈ S) (hPx : P x) :
    ∀ (k : ℕ) (y : ℕ), y < r → (y : ℤ) ≡ x + k * δ [ZMOD r] → y ∈ S := by
  intro k
  induction k with
  | zero =>
    intro y hy hyx
    have : y = x := by
      have h1 : (y : ℤ) ≡ x [ZMOD r] := by simpa using hyx
      have := (Int.natCast_modEq_iff.mp h1)
      exact (Nat.ModEq.eq_of_lt_of_lt this hy (hS x hx))
    exact this ▸ hx
  | succ k ih =>
    intro y hy hyx
    set z : ℕ := ((x + k * δ) % (r : ℤ)).toNat with hz
    have hzr : (z : ℤ) = (x + k * δ) % (r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hr.ne'))
    have hzlt : z < r := by
      have := Int.emod_lt_of_pos (x + k * δ) (by exact_mod_cast hr : (0 : ℤ) < r)
      omega
    have hzm : (z : ℤ) ≡ x + k * δ [ZMOD r] := by rw [hzr]; exact Int.mod_modEq _ _
    have hzS : z ∈ S := ih z hzlt hzm
    have hPz : P z := by
      refine hP x z ?_ hPx
      have h1 : (z : ℤ) ≡ x + k * δ [ZMOD r] := hzm
      have hg1 : (Int.gcd (r : ℤ) δ : ℤ) ∣ r := Int.gcd_dvd_left (r : ℤ) δ
      have hg2 : (Int.gcd (r : ℤ) δ : ℤ) ∣ δ := Int.gcd_dvd_right (r : ℤ) δ
      have h2 : (z : ℤ) ≡ x + k * δ [ZMOD (Int.gcd (r : ℤ) δ : ℤ)] := h1.of_dvd hg1
      have h3 : (x : ℤ) + k * δ ≡ x [ZMOD (Int.gcd (r : ℤ) δ : ℤ)] := by
        have : (k * δ : ℤ) ≡ 0 [ZMOD (Int.gcd (r : ℤ) δ : ℤ)] :=
          (Int.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_left hg2 _))
        simpa using (Int.ModEq.refl (x : ℤ)).add this
      exact (h2.trans h3).symm
    refine hcl z hzS hPz y hy ?_
    have : (y : ℤ) ≡ x + (k + 1 : ℕ) * δ [ZMOD r] := hyx
    calc (y : ℤ) ≡ x + (k + 1 : ℕ) * δ [ZMOD r] := this
      _ = (x + k * δ) + δ := by push_cast; ring
      _ ≡ z + δ [ZMOD r] := (hzm.symm).add_right δ

/-- **A shift-closed class is full or empty.** -/
theorem fullOrEmpty_of_shiftClosed {S : Finset ℕ} {r g : ℕ} {δ : ℤ} {P : ℕ → Prop}
    (hS : ∀ x ∈ S, x < r) (hr : 0 < r) (hg : g = Int.gcd (r : ℤ) δ)
    (hP : ∀ x y : ℕ, (x : ℤ) ≡ y [ZMOD (Int.gcd (r : ℤ) δ : ℤ)] → P x → P y)
    (hcl : ShiftClosedOn S r δ P) {ρ : ℕ} (hρ : ρ < g) (hPρ : ∀ j, j < r / g → P (j * g + ρ)) :
    (∀ j, j < r / g → j * g + ρ ∈ S) ∨ (∀ j, j < r / g → j * g + ρ ∉ S) := by
  have hgpos : 0 < g := by omega
  have hgr : g ∣ r := by
    rw [hg]; exact_mod_cast Int.gcd_dvd_left (r : ℤ) δ
  have hlt : ∀ j, j < r / g → j * g + ρ < r := by
    intro j hj
    have h1 : (j + 1) * g ≤ (r / g) * g := Nat.mul_le_mul_right g hj
    have h2 : (r / g) * g = r := Nat.div_mul_cancel hgr
    nlinarith
  by_cases hex : ∃ j0, j0 < r / g ∧ j0 * g + ρ ∈ S
  · left
    obtain ⟨j0, hj0, hmem⟩ := hex
    intro j hj
    have hdv : (Int.gcd (r : ℤ) δ : ℤ) ∣ ((j * g + ρ : ℕ) : ℤ) - ((j0 * g + ρ : ℕ) : ℤ) := by
      have : ((j * g + ρ : ℕ) : ℤ) - ((j0 * g + ρ : ℕ) : ℤ) = ((j : ℤ) - j0) * g := by
        push_cast; ring
      rw [this, ← hg]
      exact Dvd.intro_left _ rfl
    obtain ⟨k, hk⟩ := exists_shift_multiple hr δ hdv
    exact hcl.iterate hS hr hP hmem (hPρ j0 hj0) k (j * g + ρ) (hlt j hj) hk.symm
  · right
    push Not at hex
    intro j hj hmem
    exact hex j hj hmem

theorem nat_mod_eq_of_modEq {r : ℕ} {δ : ℤ} {x y : ℕ}
    (h : (x : ℤ) ≡ y [ZMOD (Int.gcd (r : ℤ) δ : ℤ)]) : x % Int.gcd (r : ℤ) δ = y % Int.gcd (r : ℤ) δ :=
  Int.natCast_modEq_iff.mp (by exact_mod_cast h)

/-- **Every residue class modulo `g = gcd(r, δ)` of a shift-closed set is full or empty.** -/
theorem fullOrEmptyAll_of_shiftClosed {S : Finset ℕ} {r g : ℕ} {δ : ℤ} (hS : ∀ x ∈ S, x < r)
    (hr : 0 < r) (hg : g = Int.gcd (r : ℤ) δ) (hcl : ShiftClosedOn S r δ (fun _ => True)) :
    FullOrEmptyAll S g r := fun ρ hρ =>
  fullOrEmpty_of_shiftClosed hS hr hg (fun _ _ _ _ => trivial) hcl hρ (fun _ _ => trivial)

/-- **Every class outside two exceptional residues of a shift-closed-off-them set is full or
empty.** -/
theorem fullOrEmptyOff2_of_shiftClosed {S : Finset ℕ} {r g e₁ e₂ : ℕ} {δ : ℤ}
    (hS : ∀ x ∈ S, x < r) (hr : 0 < r) (hg : g = Int.gcd (r : ℤ) δ)
    (hcl : ShiftClosedOn S r δ (fun x => x % g ≠ e₁ % g ∧ x % g ≠ e₂ % g)) :
    FullOrEmptyOff2 S g r e₁ e₂ := by
  intro ρ hρ h1 h2
  have hgpos : 0 < g := by omega
  refine fullOrEmpty_of_shiftClosed hS hr hg ?_ hcl hρ ?_
  · intro x y hxy hx
    have := nat_mod_eq_of_modEq hxy
    rw [← hg] at this
    rw [← this]; exact hx
  · intro j _
    have : (j * g + ρ) % g = ρ := by
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hρ
    rw [this]; exact ⟨h1, h2⟩

/-- **The gcd facts of `ph:mixed-native`.**  If `𝓑 ⊂ [0, r)` is carried into itself by `x ↦ x + δ`,
omits `0` and contains `v`, and `r ∤ δ`, then with `g = gcd(r, δ)`: `2 ≤ g < r` and `g ∤ v`. -/
theorem gcd_facts {S : Finset ℕ} {r g v : ℕ} {δ : ℤ} (hS : ∀ x ∈ S, x < r) (hr : 0 < r)
    (hg : g = Int.gcd (r : ℤ) δ) (hcl : ShiftClosedOn S r δ (fun _ => True)) (h0 : 0 ∉ S)
    (hv : v ∈ S) (hδ : ¬ (r : ℤ) ∣ δ) : 2 ≤ g ∧ g < r ∧ ¬ g ∣ v := by
  have hgr : g ∣ r := by rw [hg]; exact_mod_cast Int.gcd_dvd_left (r : ℤ) δ
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgr hr
  have hnd : ¬ g ∣ v := by
    intro hdv
    have hfe := fullOrEmptyAll_of_shiftClosed hS hr hg hcl 0 hgpos
    have hrg : 0 < r / g := Nat.div_pos (Nat.le_of_dvd hr hgr) hgpos
    rcases hfe with hall | hnone
    · exact h0 (by simpa using hall 0 hrg)
    · obtain ⟨j, hj⟩ := hdv
      have hjlt : j < r / g := by
        by_contra hcon
        push Not at hcon
        have h1 : (r / g) * g ≤ j * g := Nat.mul_le_mul_right g hcon
        have h2 : (r / g) * g = r := Nat.div_mul_cancel hgr
        have h3 := hS v hv
        rw [hj] at h3
        nlinarith
      exact hnone j hjlt (by simpa [hj, Nat.mul_comm] using hv)
  have h2 : 2 ≤ g := by
    by_contra hlt
    have : g = 1 := by omega
    exact hnd (this ▸ one_dvd v)
  have hlt : g < r := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd hr hgr) with h | h
    · exact h
    · exfalso
      apply hδ
      have : (Int.gcd (r : ℤ) δ : ℤ) ∣ δ := Int.gcd_dvd_right (r : ℤ) δ
      rw [← hg, h] at this
      exact_mod_cast this
  exact ⟨h2, hlt, hnd⟩

end SkewRibbonRecognition
