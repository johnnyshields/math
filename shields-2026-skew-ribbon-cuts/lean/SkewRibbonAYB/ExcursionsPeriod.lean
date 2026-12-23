/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/ExcursionsPeriod.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.ExcursionsCoefficient

/-!
# A word invariant under the shift `x` on the block has period `gcd(x, P)`

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:excursions`
(`lem:complementary-lengths`, base case: since `P ∣ x + y`, a shifted index and its representative
in the block of length `x + y` have the same residue modulo `P`, hence the same bit; the block
contains every residue modulo `P`, so the word has period `gcd(x, P)`).

If the cut bits of `F` off `ℓℤ` have period `P`, `P ∣ N`, `P ∣ x + y`, and shifting by `x` fixes the
bits on the block `[0, x + y]` (`bit F (x + n) = bit F n` for `0 < n < y`, and
`bit F (y + n) = bit F n` for `0 < n < x`, off `ℓℤ`), then `CommonPeriodic N F ℓ (gcd x P)`.
Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

lemma cutInd_eq_bit {N : ℕ} (S : Finset ℕ) (z : ZMod N) : cutInd N S z = bit S z.val := by
  unfold cutInd bit; rfl

/-- Positions congruent modulo `P`, off the grid, carry equal bits. -/
lemma bit_eq_of_mod {N : ℕ} (hN : 0 < N) {F : Finset ℕ} {ℓ P : ℕ} (hℓP : ℓ ∣ P)
    (hper : CommonPeriodic N F ℓ P) {n n' : ℕ} (hn : n < N) (hn' : n' < N) (hnl : ¬ ℓ ∣ n)
    (hmod : n % P = n' % P) : bit F n = bit F n' := by
  have hnl' : ¬ ℓ ∣ n' := by
    intro hd
    apply hnl
    have h1 : ℓ ∣ n % P := by
      rw [hmod]; exact (Nat.dvd_mod_iff hℓP).mpr hd
    exact (Nat.dvd_mod_iff hℓP).mp h1
  have key : ∀ a b : ℕ, a < N → b < N → ¬ ℓ ∣ a → a ≤ b → a % P = b % P → bit F a = bit F b := by
    intro a b ha hb hal hab hmod'
    have hdvd : P ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hmod'
    obtain ⟨k, hk⟩ := hdvd
    have e : b = a + P * k := by omega
    rw [e]
    exact (bit_eq_iff.mpr (mem_add_period_mul_iff hN hℓP hper hal k (by omega))).symm
  rcases le_total n n' with h | h
  · exact key n n' hn hn' hnl h hmod
  · exact (key n' n hn' hn hnl' h hmod.symm).symm

lemma gcd_lt_of_not_dvd {x P : ℕ} (hP0 : 0 < P) (hPx : ¬ P ∣ x) : Nat.gcd x P < P := by
  have hle : Nat.gcd x P ≤ P := Nat.le_of_dvd hP0 (Nat.gcd_dvd_right x P)
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    apply hPx
    have := Nat.gcd_dvd_left x P
    rwa [h] at this

lemma exists_mul_mod_gcd' {x P : ℕ} (hP0 : 0 < P) (hPx : ¬ P ∣ x) :
    ∃ a : ℕ, x * a % P = Nat.gcd x P := by
  obtain ⟨a, _, ha⟩ := Nat.exists_mul_mod_eq_gcd (gcd_lt_of_not_dvd hP0 hPx)
  exact ⟨a, ha⟩

/-- A shift by `x` keeps the bits off the grid, cyclically in `[0, N)`. -/
lemma shift_x_bit {N : ℕ} (hN : 0 < N) {F : Finset ℕ} {ℓ P x y : ℕ} (hℓP : ℓ ∣ P) (hPN : P ∣ N)
    (hper : CommonPeriodic N F ℓ P) (hℓx : ℓ ∣ x) (hℓy : ℓ ∣ y) (hx : 0 < x) (hy : 0 < y)
    (hPxy : P ∣ x + y) (hxyN : x + y ≤ N)
    (hA : ∀ n, 0 < n → n < y → ¬ ℓ ∣ n → bit F (x + n) = bit F n)
    (hB : ∀ n, 0 < n → n < x → ¬ ℓ ∣ n → bit F (y + n) = bit F n)
    {n : ℕ} (hn : n < N) (hnl : ¬ ℓ ∣ n) : bit F ((n + x) % N) = bit F n := by
  have hm0 : 0 < x + y := by omega
  have hℓm : ℓ ∣ x + y := dvd_add hℓx hℓy
  have hSP : ∀ a b : ℕ, a < N → b < N → ¬ ℓ ∣ a → a % P = b % P → bit F a = bit F b :=
    fun a b ha hb hal hmod => bit_eq_of_mod hN hℓP hper ha hb hal hmod
  have hn0m : n % (x + y) < x + y := Nat.mod_lt _ hm0
  have hn0l : ¬ ℓ ∣ n % (x + y) := fun h => hnl ((Nat.dvd_mod_iff hℓm).mp h)
  have hn0pos : 0 < n % (x + y) := Nat.pos_of_ne_zero (fun h => hn0l (h ▸ dvd_zero ℓ))
  have h1 : n % P = n % (x + y) % P := (Nat.mod_mod_of_dvd n hPxy).symm
  have hbn : bit F n = bit F (n % (x + y)) := hSP n _ hn (by omega) hnl h1
  have hq : ((n + x) % N) % P = (n + x) % P := Nat.mod_mod_of_dvd _ hPN
  have hqN : (n + x) % N < N := Nat.mod_lt _ hN
  have hql : ¬ ℓ ∣ (n + x) % N := by
    intro hd
    have := (Nat.dvd_mod_iff (dvd_trans hℓP hPN)).mp hd
    exact hnl ((Nat.dvd_add_left hℓx).mp this)
  have h2 : (n + x) % P = (n % (x + y) + x) % P :=
    Nat.ModEq.add_right x (show n ≡ n % (x + y) [MOD P] from h1)
  rcases lt_trichotomy (n % (x + y)) y with hlt | heq | hgt
  · have hbq : bit F ((n + x) % N) = bit F (n % (x + y) + x) :=
      hSP _ _ hqN (by omega) hql (by rw [hq, h2])
    rw [hbq, add_comm _ x, hA _ hn0pos hlt hn0l, hbn]
  · exact absurd (by rw [heq]; exact hℓy) hn0l
  · have hn1pos : 0 < n % (x + y) - y := by omega
    have hn1x : n % (x + y) - y < x := by omega
    have hn1l : ¬ ℓ ∣ n % (x + y) - y := by
      intro hd
      apply hn0l
      have : n % (x + y) = (n % (x + y) - y) + y := by omega
      rw [this]; exact dvd_add hd hℓy
    have e1 : (n + x) % P = (n % (x + y) - y) % P := by
      have h3 : n % (x + y) + x = (n % (x + y) - y) + (x + y) := by omega
      rw [h2, h3, Nat.add_mod, Nat.mod_eq_zero_of_dvd hPxy, add_zero, Nat.mod_mod]
    have hbq : bit F ((n + x) % N) = bit F (n % (x + y) - y) :=
      hSP _ _ hqN (by omega) hql (by rw [hq, e1])
    have h4 := hB _ hn1pos hn1x hn1l
    have e2 : y + (n % (x + y) - y) = n % (x + y) := by omega
    rw [e2] at h4
    rw [hbq, ← h4, hbn]

/-- Iterating the shift. -/
lemma shift_x_iter {N : ℕ} (hN : 0 < N) {F : Finset ℕ} {ℓ P x y : ℕ} (hℓP : ℓ ∣ P) (hPN : P ∣ N)
    (hper : CommonPeriodic N F ℓ P) (hℓx : ℓ ∣ x) (hℓy : ℓ ∣ y) (hx : 0 < x) (hy : 0 < y)
    (hPxy : P ∣ x + y) (hxyN : x + y ≤ N)
    (hA : ∀ n, 0 < n → n < y → ¬ ℓ ∣ n → bit F (x + n) = bit F n)
    (hB : ∀ n, 0 < n → n < x → ¬ ℓ ∣ n → bit F (y + n) = bit F n) (a : ℕ) {n : ℕ} (hn : n < N)
    (hnl : ¬ ℓ ∣ n) : bit F ((n + a * x) % N) = bit F n := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt hn]
  | succ a ih =>
    have hlt : (n + a * x) % N < N := Nat.mod_lt _ hN
    have hl : ¬ ℓ ∣ (n + a * x) % N := by
      intro hd
      have := (Nat.dvd_mod_iff (dvd_trans hℓP hPN)).mp hd
      exact hnl ((Nat.dvd_add_left (dvd_mul_of_dvd_right hℓx a)).mp this)
    have e : (n + (a + 1) * x) % N = ((n + a * x) % N + x) % N := by
      rw [Nat.mod_add_mod]; congr 1; ring
    rw [e, shift_x_bit hN hℓP hPN hper hℓx hℓy hx hy hPxy hxyN hA hB hlt hl, ih]

/-- The word has period `gcd(x, P)` off the grid.

**Differs from the paper's route.**  In the induction step the paper argues that the block contains
a full period, so a shift by `x` with `P ∤ x` must change some bit.  Here the shift by `x` fixing
the word on the block is turned into the period `gcd(x, P)`, a smaller compatible period than `P`,
and the base case and the step both end by this lemma against the minimality of `P`. -/
theorem period_of_block {N : ℕ} (hN : 0 < N) {F : Finset ℕ} {ℓ P x y : ℕ} (hP0 : 0 < P)
    (hℓP : ℓ ∣ P) (hPN : P ∣ N) (hper : CommonPeriodic N F ℓ P) (hℓx : ℓ ∣ x) (hℓy : ℓ ∣ y)
    (hx : 0 < x) (hy : 0 < y) (hPxy : P ∣ x + y) (hxyN : x + y ≤ N) (hPx : ¬ P ∣ x)
    (hA : ∀ n, 0 < n → n < y → ¬ ℓ ∣ n → bit F (x + n) = bit F n)
    (hB : ∀ n, 0 < n → n < x → ¬ ℓ ∣ n → bit F (y + n) = bit F n) :
    CommonPeriodic N F ℓ (Nat.gcd x P) := by
  obtain ⟨a, ha⟩ := exists_mul_mod_gcd' hP0 hPx
  intro z hz
  rw [cutInd_eq_bit, cutInd_eq_bit]
  have hzN : z.val < N := by
    have : NeZero N := ⟨hN.ne'⟩
    exact ZMod.val_lt z
  have hgv : (z + ((Nat.gcd x P : ℕ) : ZMod N)).val = (z.val + Nat.gcd x P) % N := by
    have : NeZero N := ⟨hN.ne'⟩
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hgv]
  have hlt : (z.val + Nat.gcd x P) % N < N := Nat.mod_lt _ hN
  have hl : ¬ ℓ ∣ (z.val + Nat.gcd x P) % N := by
    intro hd
    have h1 := (Nat.dvd_mod_iff (dvd_trans hℓP hPN)).mp hd
    have hg : ℓ ∣ Nat.gcd x P := Nat.dvd_gcd hℓx hℓP
    exact hz ((Nat.dvd_add_left hg).mp h1)
  have hit := shift_x_iter hN hℓP hPN hper hℓx hℓy hx hy hPxy hxyN hA hB a hzN hz
  have hl2 : ¬ ℓ ∣ (z.val + a * x) % N := by
    intro hd
    have := (Nat.dvd_mod_iff (dvd_trans hℓP hPN)).mp hd
    exact hz ((Nat.dvd_add_left (dvd_mul_of_dvd_right hℓx a)).mp this)
  have hg : Nat.gcd x P ≡ a * x [MOD P] := by
    rw [← ha, mul_comm a x]; exact Nat.mod_modEq _ _
  have hmod : ((z.val + Nat.gcd x P) % N) % P = ((z.val + a * x) % N) % P := by
    rw [Nat.mod_mod_of_dvd _ hPN, Nat.mod_mod_of_dvd _ hPN]
    exact Nat.ModEq.add_left z.val hg
  rw [bit_eq_of_mod hN hℓP hper hlt (Nat.mod_lt _ hN) hl hmod, hit]

end SkewRibbonAYB
