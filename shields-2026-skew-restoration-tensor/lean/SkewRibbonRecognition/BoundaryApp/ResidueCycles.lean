-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/ResidueCycles.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/ResidueCycles.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/ResidueCycles.lean (dependency closure of the cell admission)
import SkewGluing.PeriodWords

/-!
# Directed comparisons on addition-by-`Q` residue cycles

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" (`app:boundary`,
`rt:wide`): "On a complete addition-by-\(Q\) residue cycle not containing a finer hole, these
directed comparisons force equality throughout."

A word `f` on the positions `1, …, L` that has period `r` off the residues `H` is read through its
generic values at the residues modulo `r` (`eq_generic`).  If moreover `f (i + Q) ≤ f i` on
`1 ≤ i < w` with `r < w` and `Q + w - 1 ≤ L`, the generic values are nonincreasing along the
cycles of `ρ ↦ ρ + Q (mod r)`.  These cycles are the residue classes modulo `g = gcd (r, Q)`, so
the word is constant on every class modulo `g` that contains no residue of `H`
(`eq_of_upper_le`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

namespace ResidueCycles

/-- The representative in `[1, r]` of a residue `ρ ∈ [0, r)`. -/
def rep (r : ℕ) (ρ : ℤ) : ℤ := if ρ = 0 then r else ρ

theorem rep_mod {r : ℕ} (hr : 0 < r) {ρ : ℤ} (h0 : 0 ≤ ρ) (h1 : ρ < r) : rep r ρ % r = ρ := by
  unfold rep
  split_ifs with h
  · subst h; simp
  · exact Int.emod_eq_of_lt h0 h1

theorem rep_bounds {r : ℕ} (hr : 0 < r) {ρ : ℤ} (h0 : 0 ≤ ρ) (h1 : ρ < r) :
    1 ≤ rep r ρ ∧ rep r ρ ≤ r := by
  unfold rep
  split_ifs with h <;> omega

variable {f : ℤ → ℤ} {L r : ℕ} {H : Finset ℤ}

/-- A word of period `r` off the residues `H` takes, at every position off `H`, its value at the
representative in `[1, r]` of the residue. -/
theorem eq_generic (hr : 0 < r) (hrL : r ≤ L) (hp : PeriodWords.PeriodExcept L r H f) :
    ∀ x : ℤ, 1 ≤ x → x ≤ L → x % r ∉ H → f x = f (rep r (x % r)) := by
  have key : ∀ n : ℕ, ∀ x : ℤ, x.toNat ≤ n → 1 ≤ x → x ≤ L → x % r ∉ H →
      f x = f (rep r (x % r)) := by
    intro n
    induction n with
    | zero => intro x hx h1; omega
    | succ n ih =>
      intro x hx h1 hL hH
      by_cases hxr : x ≤ r
      · by_cases hxr' : x = r
        · subst hxr'; simp [rep]
        · have : x % r = x := Int.emod_eq_of_lt (by omega) (by omega)
          rw [this]; unfold rep; rw [if_neg (by omega)]
      · have hmod : (x - r) % (r : ℤ) = x % r := by
          rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
        have he := hp (x - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by rw [hmod]; exact hH)
        rw [sub_add_cancel] at he
        rw [← he, ← hmod]
        exact ih (x - r) (by omega) (by omega) (by omega) (by rw [hmod]; exact hH)
  intro x h1 hL hH
  exact key x.toNat x le_rfl h1 hL hH

/-- Bezout on residues: two residues modulo `r` congruent modulo `gcd (r, Q)` are joined by a
number of steps of `+Q`. -/
theorem exists_steps {Q ρ ρ' : ℤ} (hr : 0 < r) (h0 : 0 ≤ ρ') (h1 : ρ' < r)
    (hc : ρ % (Int.gcd r Q : ℤ) = ρ' % (Int.gcd r Q : ℤ)) :
    ∃ k : ℕ, (ρ + k * Q) % r = ρ' := by
  have hg : (Int.gcd r Q : ℤ) = r * Int.gcdA r Q + Q * Int.gcdB r Q := Int.gcd_eq_gcd_ab _ _
  obtain ⟨m, hm⟩ : (Int.gcd r Q : ℤ) ∣ ρ' - ρ := Int.ModEq.dvd hc
  set k0 := Int.gcdB r Q * m
  refine ⟨(k0 % r).toNat, ?_⟩
  have hk : (((k0 % r).toNat : ℕ) : ℤ) = k0 % r := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [hk]
  have e1 : (ρ + k0 % r * Q) % r = (ρ + k0 * Q) % r := by
    apply Int.ModEq.eq
    apply Int.ModEq.add_left
    exact Int.ModEq.mul_right _ (Int.mod_modEq _ _)
  rw [e1]
  have e2 : ρ + k0 * Q = ρ' + r * (-(Int.gcdA r Q * m)) := by
    simp only [k0]; linear_combination (-m) * hg - hm
  rw [e2, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt h0 h1

/-- The steps of a residue class modulo `gcd (r, Q)` containing no member of `H`: from a residue
`ρ` whose representative in `[1, r]` is below `w`, the generic value does not increase under
`ρ ↦ ρ + Q`.  Iterated `k` times, as long as the residue `0` (whose representative is `r`) is only
left when `r < w`. -/
theorem iter_le {Q w : ℤ} (hr : 0 < r) (hrw : (r : ℤ) ≤ w) (hQ : 0 < Q)
    (hQw : Q + w - 1 ≤ L) (hp : PeriodWords.PeriodExcept L r H f)
    (hup : ∀ i, 1 ≤ i → i ≤ w - 1 → f (i + Q) ≤ f i) {c : ℤ}
    (hH : ∀ h ∈ H, h % (Int.gcd r Q : ℤ) ≠ c) {ρ : ℤ} (h0 : 0 ≤ ρ) (h1 : ρ < r)
    (hc : ρ % (Int.gcd r Q : ℤ) = c) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → (r : ℤ) < w ∨ (ρ + j * Q) % r ≠ 0) →
      f (rep r ((ρ + k * Q) % r)) ≤ f (rep r ρ) := by
  set g : ℤ := (Int.gcd r Q : ℤ) with hgdef
  have hgr : g ∣ (r : ℤ) := Int.gcd_dvd_left _ _
  have hgQ : g ∣ Q := Int.gcd_dvd_right _ _
  have hrL : r ≤ L := by omega
  have modg : ∀ z : ℤ, (z % r) % g = z % g := fun z => Int.emod_emod_of_dvd _ hgr
  have notH : ∀ z : ℤ, z % g = c → z % r ∉ H := by
    intro z hz hmem
    apply hH _ hmem
    rw [modg, hz]
  have gen := eq_generic hr hrL hp
  have hr0 : (0 : ℤ) < r := by omega
  have step : ∀ σ : ℤ, 0 ≤ σ → σ < r → σ % g = c → ((r : ℤ) < w ∨ σ ≠ 0) →
      f (rep r ((σ + Q) % r)) ≤ f (rep r σ) := by
    intro σ h0 h1 hc hw
    obtain ⟨b1, b2⟩ := rep_bounds hr h0 h1
    have hm := rep_mod hr h0 h1
    have hb : rep r σ ≤ w - 1 := by
      rcases hw with hw | hw
      · omega
      · unfold rep; rw [if_neg hw]; omega
    have hu := hup (rep r σ) b1 hb
    have hcl : (rep r σ + Q) % g = c := by
      rw [Int.add_emod, Int.emod_eq_zero_of_dvd hgQ, add_zero, Int.emod_emod_of_dvd,
        ← modg (rep r σ), hm, hc]
      exact dvd_refl _
    rw [gen (rep r σ + Q) (by omega) (by omega) (notH _ hcl)] at hu
    have e : (rep r σ + Q) % (r : ℤ) = (σ + Q) % r := by
      rw [Int.add_emod, hm, Int.add_emod σ Q, Int.emod_eq_of_lt h0 h1]
    rw [e] at hu
    exact hu
  intro k
  induction k with
  | zero => intro _; simp [Int.emod_eq_of_lt h0 h1]
  | succ k ih =>
    intro hk
    have b0 : 0 ≤ (ρ + k * Q) % r := Int.emod_nonneg _ (by omega)
    have b1 : (ρ + k * Q) % r < r := Int.emod_lt_of_pos _ hr0
    have hc' : ((ρ + k * Q) % r) % g = c := by
      rw [modg, Int.add_emod, Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left hgQ _), add_zero,
        Int.emod_emod_of_dvd _ (dvd_refl _), hc]
    have hs := step _ b0 b1 hc' (hk k (Nat.lt_succ_self k))
    have e : ((ρ + k * Q) % r + Q) % (r : ℤ) = (ρ + ((k + 1 : ℕ) : ℤ) * Q) % r := by
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
      push_cast; ring_nf
    rw [e] at hs
    exact le_trans hs (ih fun j hj => hk j (Nat.lt_succ_of_lt hj))

/-- **The residue cycles.**  A word of period `r` off the residues `H` on `1, …, L`, with
`f (i + Q) ≤ f i` for `1 ≤ i < w`, `r ≤ w` and `Q + w - 1 ≤ L`, is constant on every residue class
modulo `gcd (r, Q)` containing no member of `H`, provided the class is not that of zero when
`w = r` (the representative `r` of zero then has no comparison). -/
theorem eq_of_upper_le {Q w : ℤ} (hr : 0 < r) (hrw : (r : ℤ) ≤ w) (hQ : 0 < Q)
    (hQw : Q + w - 1 ≤ L) (hp : PeriodWords.PeriodExcept L r H f)
    (hup : ∀ i, 1 ≤ i → i ≤ w - 1 → f (i + Q) ≤ f i) {x y : ℤ} (hx1 : 1 ≤ x) (hxL : x ≤ L)
    (hy1 : 1 ≤ y) (hyL : y ≤ L) (hxy : x % (Int.gcd r Q : ℤ) = y % (Int.gcd r Q : ℤ))
    (hH : ∀ h ∈ H, h % (Int.gcd r Q : ℤ) ≠ x % (Int.gcd r Q : ℤ))
    (hc0 : (r : ℤ) < w ∨ x % (Int.gcd r Q : ℤ) ≠ 0) : f x = f y := by
  set g : ℤ := (Int.gcd r Q : ℤ) with hgdef
  have hgr : g ∣ (r : ℤ) := Int.gcd_dvd_left _ _
  have hrL : r ≤ L := by omega
  have modg : ∀ z : ℤ, (z % r) % g = z % g := fun z => Int.emod_emod_of_dvd _ hgr
  have gen := eq_generic hr hrL hp
  have hr0 : (0 : ℤ) < r := by omega
  have notH : ∀ z : ℤ, z % g = x % g → z % r ∉ H := by
    intro z hz hmem
    apply hH _ hmem
    rw [modg, hz]
  have const : ∀ ρ ρ' : ℤ, 0 ≤ ρ → ρ < r → 0 ≤ ρ' → ρ' < r → ρ % g = x % g → ρ' % g = x % g →
      f (rep r ρ') ≤ f (rep r ρ) := by
    intro ρ ρ' h0 h1 h0' h1' hc hc'
    obtain ⟨k, hk⟩ := exists_steps (Q := Q) (ρ := ρ) hr h0' h1' (by rw [← hgdef, hc, hc'])
    have := iter_le hr hrw hQ hQw hp hup hH h0 h1 hc k (fun j _ => by
      rcases hc0 with h | h
      · exact Or.inl h
      · right; intro hz
        apply h
        have : ((ρ + j * Q) % r) % g = x % g := by
          rw [modg, Int.add_emod, Int.emod_eq_zero_of_dvd
            (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) _), add_zero,
            Int.emod_emod_of_dvd _ (dvd_refl _), hc]
        rw [hz] at this; simpa using this.symm)
    rwa [hk] at this
  have hxc : (x % r) % g = x % g := modg x
  have hyc : (y % r) % g = x % g := by rw [modg]; exact hxy.symm
  rw [gen x hx1 hxL (notH x rfl), gen y hy1 hyL (notH y hxy.symm)]
  have a1 := const (x % r) (y % r) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hr0)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hr0) hxc hyc
  have a2 := const (y % r) (x % r) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hr0)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hr0) hyc hxc
  exact le_antisymm a2 a1

/-- **The class of zero at `w = r`.**  On the class of zero modulo `gcd (r, Q)`, if it contains no
member of `H`, the word is at least its value at `r`: the comparisons run from every residue of
the class to zero without leaving it. -/
theorem le_of_upper_le_zero {Q w : ℤ} (hr : 0 < r) (hrw : (r : ℤ) ≤ w) (hQ : 0 < Q)
    (hQw : Q + w - 1 ≤ L) (hp : PeriodWords.PeriodExcept L r H f)
    (hup : ∀ i, 1 ≤ i → i ≤ w - 1 → f (i + Q) ≤ f i) {x : ℤ} (hx1 : 1 ≤ x) (hxL : x ≤ L)
    (hx0 : x % (Int.gcd r Q : ℤ) = 0) (hH : ∀ h ∈ H, h % (Int.gcd r Q : ℤ) ≠ 0) :
    f r ≤ f x := by
  classical
  set g : ℤ := (Int.gcd r Q : ℤ) with hgdef
  have hgr : g ∣ (r : ℤ) := Int.gcd_dvd_left _ _
  have hgQ : g ∣ Q := Int.gcd_dvd_right _ _
  have hrL : r ≤ L := by omega
  have modg : ∀ z : ℤ, (z % r) % g = z % g := fun z => Int.emod_emod_of_dvd _ hgr
  have gen := eq_generic hr hrL hp
  have hr0 : (0 : ℤ) < r := by omega
  have notH : x % r ∉ H := by
    intro hmem
    apply hH _ hmem
    rw [modg, hx0]
  set ρ := x % r
  have h0 : 0 ≤ ρ := Int.emod_nonneg _ (by omega)
  have h1 : ρ < r := Int.emod_lt_of_pos _ hr0
  have hc : ρ % g = 0 := by rw [modg]; exact hx0
  have hex : ∃ k : ℕ, (ρ + k * Q) % r = 0 :=
    exists_steps (Q := Q) (ρ := ρ) hr le_rfl hr0 (by rw [← hgdef, hc]; simp)
  let k := Nat.find hex
  have hk : (ρ + k * Q) % r = 0 := Nat.find_spec hex
  have := iter_le hr hrw hQ hQw hp hup (c := 0) hH h0 h1 hc k
    (fun j hj => Or.inr (Nat.find_min hex hj))
  rw [hk] at this
  rw [gen x hx1 hxL notH]
  simpa [rep] using this

/-- **Constancy on a hole-free class, both regimes.**  As `eq_of_upper_le`, with `r ≤ w`; on the
class of zero at `w = r` the value at `r` is supplied as the maximum of the word. -/
theorem class_eq {Q w : ℤ} (hr : 0 < r) (hrw : (r : ℤ) ≤ w) (hQ : 0 < Q)
    (hQw : Q + w - 1 ≤ L) (hp : PeriodWords.PeriodExcept L r H f)
    (hup : ∀ i, 1 ≤ i → i ≤ w - 1 → f (i + Q) ≤ f i) {x y : ℤ} (hx1 : 1 ≤ x) (hxL : x ≤ L)
    (hy1 : 1 ≤ y) (hyL : y ≤ L) (hxy : x % (Int.gcd r Q : ℤ) = y % (Int.gcd r Q : ℤ))
    (hH : ∀ h ∈ H, h % (Int.gcd r Q : ℤ) ≠ x % (Int.gcd r Q : ℤ))
    (hmax : x % (Int.gcd r Q : ℤ) = 0 → ∀ z : ℤ, 1 ≤ z → z ≤ L → f z ≤ f r) : f x = f y := by
  by_cases hc : (r : ℤ) < w ∨ x % (Int.gcd r Q : ℤ) ≠ 0
  · exact eq_of_upper_le hr hrw hQ hQw hp hup hx1 hxL hy1 hyL hxy hH hc
  · push Not at hc
    obtain ⟨-, hx0⟩ := hc
    have hH0 : ∀ h ∈ H, h % (Int.gcd r Q : ℤ) ≠ 0 := by
      intro h hh; rw [← hx0]; exact hH h hh
    have a1 := le_of_upper_le_zero hr hrw hQ hQw hp hup hx1 hxL hx0 hH0
    have a2 := le_of_upper_le_zero hr hrw hQ hQw hp hup hy1 hyL (by rw [← hxy, hx0]) hH0
    have b1 := hmax hx0 x hx1 hxL
    have b2 := hmax hx0 y hy1 hyL
    omega

end ResidueCycles

end SkewRibbonRecognition
