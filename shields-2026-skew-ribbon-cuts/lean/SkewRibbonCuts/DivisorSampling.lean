/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Layer
import SkewRibbonCuts.ShortTest
import SkewRibbonCuts.InsertionCollapse

/-!
# Sampling at divisors of the terminal modulus

The dilation after `cor:short-test` in `sec:residues` of `shields-2026-skew-ribbon-cuts.tex`.
Once every birth is on the grid, deleting all off-grid cuts leaves the tests at grid points
unchanged. No literal inner factor of the sampling weight is needed.
-/
namespace SkewRibbonCuts
open SkewRibbonCoarsenings Finset

lemma births_grid_congr {P Q X Y : Finset ℕ} {d t : ℕ}
    (hp : ∀ i, d ∣ i → (i ∈ P ↔ i ∈ X)) (hq : ∀ i, d ∣ i → (i ∈ Q ↔ i ∈ Y))
    (h : ∀ s ∈ births P Q t, d ∣ s) (h' : ∀ s ∈ births X Y t, d ∣ s) :
    births P Q t = births X Y t := by
  induction t with
  | zero => simp [births_zero]
  | succ t ih =>
    have ih' := ih (fun s hs => h s (births_mono (by omega) hs))
      (fun s hs => h' s (births_mono (by omega) hs))
    by_cases hd : d ∣ t + 1
    · have key : t + 1 ∈ births P Q (t + 1) ↔ t + 1 ∈ births X Y (t + 1) := by
        rw [mem_births_succ_iff, mem_births_succ_iff, ← ih',hp _ hd,hq _ hd]
        refine and_congr_right fun _ => or_congr_right (exists_congr fun s =>
          and_congr_right fun hs => ?_)
        rw [hp _ (Nat.dvd_sub hd (h s (births_mono (by omega) hs)))]
      by_cases hb : t + 1 ∈ births P Q (t + 1)
      · rw [births_succ_of_mem hb,births_succ_of_mem (key.mp hb),ih']
      · rw [births_succ_of_not_mem hb,births_succ_of_not_mem (mt key.mpr hb),ih']
    · rw [births_succ_of_not_mem (mt (h _) hd),births_succ_of_not_mem (mt (h' _) hd),ih']

/-- Dilation of all the birth tests, including the truncated final copy. -/
theorem births_sample_of_dvd {d n : ℕ} {P Q : Finset ℕ} (hd : 0 < d)
    (h : PositionHyp (d * n) P Q) (hD : d ∣ commonInnerWeight (d * n) P Q)
    {t : ℕ} (ht : t < d * n) :
    births P Q t = (births (sampleCuts d n P) (sampleCuts d n Q) (t / d)).image (d * ·) := by
  have he : IsCutSet d ∅ := empty_subset _
  have grid (F) (hF : IsCutSet (d * n) F) :
      ∀ i, d ∣ i → (i ∈ F ↔ i ∈ compCuts n (sampleCuts d n F) d ∅) := by
    rintro _ ⟨j,rfl⟩
    rw [mem_compCuts_of_dvd hd he,mem_sampleCuts]
    exact ⟨fun hj => ⟨⟨Nat.pos_of_mul_pos_left (mem_Ioo.mp (hF hj)).1,
      Nat.lt_of_mul_lt_mul_left (mem_Ioo.mp (hF hj)).2⟩,hj⟩,And.right⟩
  have e := births_sample (X := sampleCuts d n P) (X' := sampleCuts d n Q) (m := n)
    hd he t (by rwa [Nat.mul_comm])
  rw [← e]
  apply births_grid_congr (grid P h.hP) (grid Q h.hQ)
  · exact fun s hs => dvd_birth_of_dvd_D h.pos h.hP h.hQ h.hG hD s (births_mono (by omega) hs)
  · rw [e]; rintro s hs; obtain ⟨x,_,rfl⟩ := mem_image.mp hs; exact dvd_mul_right _ _

end SkewRibbonCuts
