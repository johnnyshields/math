/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.PrefixOps
import SkewRibbonTensor.Orientation

/-!
# Discrepancy spacing in the full prefix comparison

Apply the orientation theorem to the two sampled cut sets, not to the original ribbons. If
all discrepancies are multiples of the switch gcd, the sampled aligned comparison must use
the reflected mate. Its profile gives a pair of opposite switches below the discrepancy gcd
(`subsec:rigidity`).
-/

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonCoarsenings

private def cutDiff (m : ℕ) (F G : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 m).filter fun i => cutBit F i ≠ cutBit G i

private theorem sample_spacing {m s : ℕ} (hm : 0 < m) {F G : Finset ℕ}
    (hF : IsCutSet m F) (hG : IsCutSet m G) (h3 : EqThroughThree m F G) :
    let S := cutDiff m F G
    let D := cutDiff m F (revCuts m G)
    let g := Nat.gcd m (S.gcd id)
    let b := Nat.gcd m (D.gcd id)
    (∀ a ∈ D, g ∣ a) → D.Nonempty → s ∈ S → (∀ a ∈ S, s ≤ a) →
      g ∣ b ∧ g < b ∧ 2 * s < b := by
  intro S D g b hsupport hD hs hmin
  have hg_m : g ∣ m := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.dvd_gcd hg_m (Finset.dvd_gcd hsupport)
  have hGF : G ≠ F := by
    rintro rfl
    simp [S, cutDiff] at hs
  have hGrev : G ≠ revCuts m F := by
    intro heq
    have hG' : revCuts m G = F := by rw [heq, revCuts_revCuts hF]
    have ⟨a, ha⟩ := hD
    simp [D, cutDiff, hG'] at ha
  obtain ⟨T, e, k, p, γ, hT, hprof, _⟩ := exists_profile hm hF hG hGF hGrev h3
  have he : 0 < e := by have := hprof.three_d; omega
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hprof.p_dvd_N hm
  have hep : e ≤ p := Nat.le_of_dvd hp hprof.d_dvd_p
  have hpm : p ≤ m := Nat.le_of_dvd hm hprof.p_dvd_N
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨x, hx⟩ := hprof.γ_ne
  let i := x.val
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun hz =>
    hx (by rw [show x = 0 from (ZMod.val_eq_zero x).mp hz, hprof.γ_zero])
  have hi : i < p := (ZMod.val_lt x).trans_le hep
  have hγi : γ (i : ZMod e) ≠ 0 := by rw [ZMod.natCast_zmod_val]; exact hx
  have hswitch (j : ℕ) (hj0 : 0 < j) (hj : j < p) (hγj : γ (j : ZMod e) ≠ 0) :
      j ∈ cutDiff m F (revCuts m T) := by
    have hjm := hj.trans_le hpm
    have hnd : ¬ p ∣ j := fun hd => (not_le_of_gt hj) (Nat.le_of_dvd hj0 hd)
    have hnd' : ¬ p ∣ m - j := fun hd => hnd (by
      have h := Nat.dvd_sub hprof.p_dvd_N hd
      rwa [Nat.sub_sub_self hjm.le] at h)
    have href := hprof.off_p_eq (m - j) (by omega) hnd'
    have hdiff := hprof.off_p_diff j hjm hnd
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj0, hjm⟩, ?_⟩
    rw [cutBit_revCuts hj0 hjm hprof.hG', ← href]
    exact sub_ne_zero.mp (hdiff.symm ▸ hγj)
  have hTrev : T = revCuts m G := by
    rcases hT with hTeq | hTre
    · have hiD : i ∈ D := by simpa only [hTeq, D] using hswitch i hi0 hi hγi
      have hpg : p = g := by simpa only [g, S, cutDiff, hTeq] using hprof.p_eq
      exact ((not_le_of_gt (hpg ▸ hi)) (Nat.le_of_dvd hi0 (hsupport i hiD))).elim
    · exact hTre
  have hpb : p = b := by simpa only [b, D, cutDiff, hTrev] using hprof.p_eq
  have hS_i : i ∈ S := by simpa only [hTrev, revCuts_revCuts hG] using hswitch i hi0 hi hγi
  have hγneg : γ ((p - i : ℕ) : ZMod e) = -γ (i : ZMod e) := by
    have hp0 : (p : ZMod e) = 0 := by
      obtain ⟨q, hq⟩ := hprof.d_dvd_p
      rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [Nat.cast_sub hi.le, hp0, zero_sub, hprof.γ_odd]
  have hS_rev : p - i ∈ S := by
    have hh := hswitch (p - i) (Nat.sub_pos_of_lt hi) (Nat.sub_lt hp hi0)
      (hγneg.symm ▸ neg_ne_zero.mpr hγi)
    simpa only [hTrev, revCuts_revCuts hG] using hh
  have hieq : i ≠ p - i := by
    intro heq
    have h := congrArg (fun j : ℕ => γ (j : ZMod e)) heq
    rw [hγneg] at h
    apply hγi
    omega
  have hh1 := hmin i hS_i
  have hh2 := hmin (p - i) hS_rev
  have hgi : g ≤ i := Nat.le_of_dvd hi0
    ((Nat.gcd_dvd_right m (S.gcd id)).trans (Finset.gcd_dvd hS_i))
  exact ⟨hgb, by omega, by omega⟩

/-- In the full comparison, discrepancies are spaced farther apart than twice the least switch.
The input masks are the sample cut bits and the reflected mate's cut bits on proper positions. -/
theorem full_disc_spacing {m : ℕ} (hm : 0 < m) {F G : Finset ℕ}
    (hF : IsCutSet m F) (hG : IsCutSet m G) (h3 : EqThroughThree m F G)
    {P Q Pb : Fin m → ℤ}
    (hP : ∀ i : Fin m, 0 < i.val → P i = cutBit F i.val)
    (hQ : ∀ i : Fin m, 0 < i.val → Q i = cutBit G i.val)
    (hPb : ∀ i : Fin m, 0 < i.val → Pb i = cutBit (revCuts m G) i.val)
    (hsupport : ∀ a ∈ discSet P Pb, switchGcd m P Q ∣ a)
    (hD : (discSet P Pb).Nonempty) {s : ℕ} (hs : s ∈ switchSet P Q)
    (hmin : ∀ a ∈ switchSet P Q, s ≤ a) :
    switchGcd m P Q ∣ Nat.gcd m ((discSet P Pb).gcd id) ∧
      switchGcd m P Q < Nat.gcd m ((discSet P Pb).gcd id) ∧
      2 * s < Nat.gcd m ((discSet P Pb).gcd id) := by
  have hS_eq : switchSet P Q = cutDiff m F G := by
    ext i
    simp only [mem_switchSet_iff, cutDiff, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨hi0, him, hs⟩
      rw [sigma_of_lt him, hQ _ hi0, hP _ hi0] at hs
      exact ⟨⟨hi0, him⟩, (sub_ne_zero.mp hs).symm⟩
    · rintro ⟨⟨hi0, him⟩, hs⟩
      refine ⟨hi0, him, ?_⟩
      rw [sigma_of_lt him, hQ _ hi0, hP _ hi0]
      exact sub_ne_zero.mpr hs.symm
  have hD_eq : discSet P Pb = cutDiff m F (revCuts m G) := by
    ext i
    simp only [mem_discSet_iff, cutDiff, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨hi0, him, hd⟩
      rw [tau_of_lt him, hPb _ hi0, hP _ hi0] at hd
      exact ⟨⟨hi0, him⟩, (sub_ne_zero.mp hd).symm⟩
    · rintro ⟨⟨hi0, him⟩, hd⟩
      refine ⟨hi0, him, ?_⟩
      rw [tau_of_lt him, hPb _ hi0, hP _ hi0]
      exact sub_ne_zero.mpr hd.symm
  unfold switchGcd at hsupport ⊢
  rw [hD_eq, hS_eq] at hsupport ⊢
  exact sample_spacing hm hF hG h3 hsupport (hD_eq ▸ hD) (hS_eq ▸ hs) (hS_eq ▸ hmin)

/-- The signed rule for proper sample cuts, in the prefix convention where both differences
have the opposite sign to the inventory contrasts. -/
theorem full_signed_of_eqThroughThree {m : ℕ} (hm : 0 < m) {F G : Finset ℕ}
    (hF : IsCutSet m F) (hG : IsCutSet m G) (h3 : EqThroughThree m F G)
    {P Q Pb : Fin m → ℤ}
    (hP : ∀ i : Fin m, 0 < i.val → P i = cutBit F i.val)
    (hQ : ∀ i : Fin m, 0 < i.val → Q i = cutBit G i.val)
    (hPb : ∀ i : Fin m, 0 < i.val → Pb i = cutBit (revCuts m G) i.val)
    (hP0 : P ⟨0, hm⟩ = 1) (hQ0 : Q ⟨0, hm⟩ = 1) (hPb0 : Pb ⟨0, hm⟩ = 1)
    (x y : ZMod m) (hne : sigma P Q x.val * tau P Pb y.val ≠ 0) :
    sigma P Q x.val * tau P Pb y.val =
      sigma P Q x.val * tau P Pb (x + y).val + sigma P Q (x + y).val * tau P Pb y.val := by
  have : NeZero m := ⟨hm.ne'⟩
  have hσ (z : ZMod m) : sigma P Q z.val = -(cutInd m F z - cutInd m G z) := by
    by_cases hz : z = 0
    · subst z
      simp only [ZMod.val_zero, sigma_of_lt hm, hP0, hQ0, cutInd_zero hF, cutInd_zero hG,
        sub_self, neg_zero]
    · have hz0 := Nat.pos_of_ne_zero fun h0 => hz ((ZMod.val_eq_zero z).mp h0)
      have hzm := ZMod.val_lt z
      rw [sigma_of_lt hzm, hQ _ hz0, hP _ hz0, cutBit_eq_cutInd hzm, cutBit_eq_cutInd hzm,
        ZMod.natCast_zmod_val]
      ring
  have hτ (z : ZMod m) : tau P Pb z.val = -(cutInd m F z - cutInd m G (-z)) := by
    by_cases hz : z = 0
    · subst z
      simp only [ZMod.val_zero, tau_of_lt hm, hP0, hPb0, cutInd_zero hF, neg_zero,
        cutInd_zero hG, sub_self]
    · have hz0 := Nat.pos_of_ne_zero fun h0 => hz ((ZMod.val_eq_zero z).mp h0)
      have hzm := ZMod.val_lt z
      have hrev := cutInd_neg_natCast hG hzm
      rw [ZMod.natCast_zmod_val] at hrev
      change cutInd m G (-z) = cutBit G (m - z.val) at hrev
      rw [tau_of_lt hzm, hPb _ hz0, hP _ hz0, cutBit_revCuts hz0 hzm hG,
        cutBit_eq_cutInd hzm, ZMod.natCast_zmod_val, hrev]
      ring
  simp only [hσ, hτ, neg_mul_neg] at hne ⊢
  exact eq_signed_of_eqThroughThree h3 hF hG x y hne

end SkewRibbonTensor.FirstColumn
