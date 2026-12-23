/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.FoldFull
import SkewRibbonCuts.Obstruction

/-!
# The common inner factor, with its full conclusion

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `thm:common-inner`.

For Schur-equivalent words `F, H` with `H ∉ {F, F*}`, exactly one reading `G'` of `H` (`H` or
`H*`) agrees with `F` at the first asymmetric step `p` of `F`.  Then `F = A ∘ E`, `G' = Z ∘ E`
with `|E| = D(F, G')`, `G_A = G_Z`, the weights of `A, Z, E` at least three and below `N`, and
`A, Z, E` nonpalindromic.

The fold fixes the spacing. Division gives equal sampled inventories, so the insertion
obstruction forces window balance. Lifting yields a common inner word long enough
to contain the first asymmetric step. A switch distinguishes the two outer words.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- Four bits with equal pair sums, a palindromic first pair and a differing first bit cannot
occur. -/
lemma bits_contra (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (key : (if a then (1 : ℕ) else 0) + (if b then 1 else 0) =
      (if c then 1 else 0) + (if d then 1 else 0)) (hab : a ↔ b) (hne : ¬ (a ↔ c)) : False := by
  split_ifs at key <;> first | omega | tauto

/-- The bits of `F = A ∘ E` at a point off the grid, and at its mirror image. -/
lemma off_grid_bit {m e : ℕ} {A E F : Finset ℕ} (he : 0 < e) (hE : IsCutSet e E)
    (hF : F = compCuts m A e E) {x : ℕ} (hx : x < m * e) (hnd : ¬ e ∣ x) :
    (x ∈ F ↔ x % e ∈ E) ∧ ¬ e ∣ (m * e - x) ∧ (m * e - x ∈ F ↔ e - x % e ∈ E) := by
  have hr : x % e ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hmod := sub_mod_off hx hr
  have hre : x % e < e := Nat.mod_lt _ he
  have hnd' : ¬ e ∣ (m * e - x) := fun hd => by
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  refine ⟨?_, hnd', ?_⟩
  · rw [hF]; exact mem_compCuts_of_not_dvd he hE hnd hx
  · have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hr (by simp [h]))
    rw [hF, mem_compCuts_of_not_dvd he hE hnd' (by omega), hmod]

/-- Restriction to coarsenings with all lengths divisible by the spacing. -/
theorem sample_inventory {d n : ℕ} {F H : Finset ℕ} (hd : 0 < d)
    (h : PositionHyp (d * n) F H) :
    G n (sampleCuts d n F) = G n (sampleCuts d n H) := by
  have hn : 0 < n := Nat.pos_of_mul_pos_left h.pos
  apply (G_eq_iff_mult hn (sampleCuts_isCutSet d n F) (sampleCuts_isCutSet d n H)).mpr
  intro p
  have hp : ∀ x ∈ p.parts, 0 < x := fun _ hx => p.parts_pos hx
  rw [← mult_grid hd h.hP _ hp, ← mult_grid hd h.hQ _ hp]
  exact mult_eq_of_G_eq h.pos h.hP h.hQ h.hG _

/-- The spacing of `lem:fold` divides the greatest full common inner weight.
In particular the first asymmetric step is strictly internal to the first copy. -/
theorem geometric_modulus {N p : ℕ} {F H : Finset ℕ} (h : PositionHyp N F H)
    (hne : H ≠ F) (hrev : H ≠ revCuts N F) (hp : IsFirstAsym N F p)
    (hag : p ∈ H ↔ p ∈ F) :
    ∃ d n, N = d * n ∧ 2 * p + 1 ≤ d ∧ LiftHyp d n F H ∧
      HasProfile d N F ∧ LiftIII d n F H ∧
      commonInnerWeight N F H = d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H) := by
  have hf : FoldHyp N F H p := by
    refine ⟨h.hP,h.hQ,hp,hag,?_,hne,hrev,fun _ _ _ _ _ _ _ _ =>
      mult_eq_of_G_eq h.pos h.hP h.hQ h.hG _⟩
    intro i hi hin
    have he := congrArg (fun x : ℕ => (x : ℤ)) (refl_sum h.hP h.hQ h.hG hi hin)
    simpa [bit] using he
  obtain ⟨d,hdN,_,hdp,γ,ho,_,hz,hl,hw⟩ := fold_statement N F H p hf
  obtain ⟨n,rfl⟩ := hdN
  have hd : 0 < d := by omega
  have hn : 0 < n := Nat.pos_of_mul_pos_left h.pos
  have hlift : LiftHyp d n F H :=
    ⟨hd,hn,h.hP,h.hQ,fun i hi hN hnd => (hw i hi hN hnd).1,sample_inventory hd h⟩
  have prof : HasProfile d (d * n) F :=
    ⟨γ,ho,hz,hl,fun i hi hN hnd => (hw i hi hN hnd).2⟩
  have h3 := (liftII_iff_liftIII hn).mp ((lift_iff_inventory hlift prof).mpr h.hG)
  exact ⟨d,n,rfl,hdp,hlift,prof,h3,commonInnerWeight_lift hlift h3⟩

/-- `thm:common-inner` for the unique reading agreeing at the first asymmetric step. -/
theorem common_inner_full {N : ℕ} {F H : Finset ℕ} (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hG : G N F = G N H) (hne : H ≠ F) (hrev : H ≠ revCuts N F) :
    ∃ p, IsFirstAsym N F p ∧ ∃ G' : Finset ℕ, (G' = H ∨ G' = revCuts N H) ∧ (p ∈ G' ↔ p ∈ F) ∧
      (∀ G'', (G'' = H ∨ G'' = revCuts N H) → (p ∈ G'' ↔ p ∈ F) → G'' = G') ∧
      ∃ (m e : ℕ) (A Z E : Finset ℕ), m * e = N ∧ 3 ≤ m ∧ m < N ∧ 3 ≤ e ∧ e < N ∧
        e = commonInnerWeight N F G' ∧ IsCutSet m A ∧ IsCutSet m Z ∧ IsCutSet e E ∧
        F = compCuts m A e E ∧ G' = compCuts m Z e E ∧ G m A = G m Z ∧
        revCuts m A ≠ A ∧ revCuts m Z ≠ Z ∧ revCuts e E ≠ E := by
  classical
  obtain ⟨p, hp⟩ := exists_firstAsym hF hH hG hne
  obtain ⟨G', hG'o, hag, huniq⟩ := choose_agree hF hH hG hp
  refine ⟨p, hp, G', hG'o, hag, huniq, ?_⟩
  have hG'cut : IsCutSet N G' := by
    rcases hG'o with rfl | rfl
    · exact hH
    · exact revCuts_isCutSet hH
  have hGG' : G N F = G N G' := by
    rcases hG'o with rfl | rfl
    · exact hG
    · exact hG.trans (G_revCuts N H hH).symm
  have hnF : G' ≠ F := by
    rcases hG'o with rfl | rfl
    · exact hne
    · intro h
      apply hrev
      have := congrArg (revCuts N) h
      rwa [revCuts_revCuts hH] at this
  have hnrF : G' ≠ revCuts N F := by
    rcases hG'o with rfl | rfl
    · exact hrev
    · intro h
      apply hne
      have := congrArg (revCuts N) h
      rwa [revCuts_revCuts hH, revCuts_revCuts hF] at this
  have hN : 0 < N := hp.1.trans hp.2.1
  obtain ⟨d,n,rfl,hdp,hlift,_,h3,heq⟩ :=
    geometric_modulus ⟨hN,hF,hG'cut,hGG'⟩ hnF hnrF hp hag
  obtain ⟨m,A,Z,E,hme,hA,hZ,hE,hFe,hHe,hGAZ,_⟩ := lift_outers hlift h3
  have hpos := (commonInner_dD hlift h3).1
  have hdle := Nat.le_of_dvd hpos (dvd_mul_right _ _)
  generalize d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n G') = e
    at hme hE hFe hHe heq hpos hdle
  clear hlift h3
  generalize d * n = N at *
  subst N
  have he0 := hpos
  -- a switch
  obtain ⟨q, hq0, hqN, hq⟩ : ∃ q, 0 < q ∧ q < m * e ∧ ¬ (q ∈ F ↔ q ∈ G') := by
    by_contra hcon
    push Not at hcon
    apply hnF
    ext x
    by_cases hx : 0 < x ∧ x < m * e
    · exact (hcon x hx.1 hx.2).symm
    · constructor
      · intro h; exact absurd (Finset.mem_Ioo.mp (hG'cut h)) hx
      · intro h; exact absurd (Finset.mem_Ioo.mp (hF h)) hx
  have hqd : e ∣ q := by
    by_contra hnd
    exact hq (((off_grid_bit he0 hE hFe hqN hnd).1).trans
      ((off_grid_bit he0 hE hHe hqN hnd).1).symm)
  obtain ⟨j, rfl⟩ := hqd
  have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => by subst h; simp at hq0)
  have hjm : j < m := by
    have : e * j < e * m := by rw [Nat.mul_comm e m]; exact hqN
    exact Nat.lt_of_mul_lt_mul_left this
  have hm3 : 3 ≤ m := by
    by_contra h
    have hm2 : m = 2 := by omega
    subst hm2
    have hj1 : j = 1 := by omega
    subst hj1
    exact hq (mid_eq hF hG'cut hGG' hq0 (by omega))
  have he3 : 3 ≤ e := by have := hp.1; omega
  have hmN : m < m * e := by nlinarith
  have heN : e < m * e := by nlinarith
  -- the outer factors
  have hsub : e * (m - j) = m * e - e * j := by rw [Nat.mul_sub, Nat.mul_comm e m]
  have hAj : j ∈ A ↔ e * j ∈ F := by rw [hFe]; exact (mem_compCuts_of_dvd he0 hE j).symm
  have hAmj : m - j ∈ A ↔ m * e - e * j ∈ F := by
    rw [← hsub, hFe]; exact (mem_compCuts_of_dvd he0 hE (m - j)).symm
  have hZj : j ∈ Z ↔ e * j ∈ G' := by rw [hHe]; exact (mem_compCuts_of_dvd he0 hE j).symm
  have hZmj : m - j ∈ Z ↔ m * e - e * j ∈ G' := by
    rw [← hsub, hHe]; exact (mem_compCuts_of_dvd he0 hE (m - j)).symm
  have key := refl_sum hF hG'cut hGG' hq0 hqN
  have hAnp : revCuts m A ≠ A := by
    intro h
    have hpal := (revCuts_eq_iff hA).1 h j hj0 hjm
    exact bits_contra _ _ _ _ key ((hAj.symm.trans hpal).trans hAmj) hq
  have hZnp : revCuts m Z ≠ Z := by
    intro h
    have hpal := (revCuts_eq_iff hZ).1 h j hj0 hjm
    exact bits_contra _ _ _ _ key.symm ((hZj.symm.trans hpal).trans hZmj) (fun hh => hq hh.symm)
  -- the inner factor
  have hEnp : revCuts e E ≠ E := by
    intro hEpal
    have hpe : p < e := by omega
    obtain ⟨h1, -, h2⟩ := off_grid_bit he0 hE hFe hp.2.1 (Nat.not_dvd_of_pos_of_lt hp.1 hpe)
    rw [Nat.mod_eq_of_lt hpe] at h1 h2
    have hpal := (revCuts_eq_iff hE).mp hEpal p hp.1 hpe
    exact hp.2.2.1 (h1.trans (hpal.trans h2.symm))
  exact ⟨m, e, A, Z, E, rfl, hm3, hmN, he3, heN, heq.symm, hA, hZ, hE, hFe, hHe, hGAZ, hAnp,
    hZnp, hEnp⟩

end SkewRibbonCuts
