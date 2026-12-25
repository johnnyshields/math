/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TwoWords.TwoDomains
import SkewExistenceAyb.TwoWords.WordWitness

/-!
# Truncated placements on an actual diagram

The constructors `ofMeasured` and `ofTwo` on the diagram `stair`.  Every individual difference of
these tests vanishes, so the difference function is zero; the multipliers are nonzero.
-/

namespace SkewExistenceAyb.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing

/-- `ofMeasured` with two distinct placements, `3` and `8`. -/
noncomputable def stairPlacement :
    TPlacement (b := 5) (M := 5) dvd_rfl sF 1 5 (fun _ _ => 0) 2 3 ((4 : ℕ) - (1 : ℕ)) := by
  refine ofMeasured stairMeasured dvd_rfl (x := 3) (a := 5) (i := 3) (I := 6) (T := 2) (t := 4)
    dvd_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (fun u _ => ?_) (fun u _ => ?_) (Finset.sum_eq_zero fun u _ => ?_)
  · rw [stair_ent_upper (((3 : ℕ) : ℤ) - u) (3 + 2 : ℕ) (by push_cast; omega),
      stair_ent_upper (((3 + 5 : ℕ) : ℤ) - u) (3 + 2 + 5 : ℕ) (by push_cast; omega), sub_self]
  · rw [stair_ent_upper (6 : ℕ) _ (by push_cast; omega),
      stair_ent_upper (6 + 5 : ℕ) _ (by push_cast; omega), sub_self]
  · have z : ∀ (i I J : ℕ), J = i + 2 → I + 2 ≤ J + 3 → I = i + 3 →
        (root stairMeasured).arms i 2 4 I J u = 0 := by
      intro i I J hJ _ hI
      unfold Board.arms
      have e : (root stairMeasured).e = 1 := rfl
      have l : (root stairMeasured).l = 16 := rfl
      rw [e, l, stair_ent_upper ((i : ℤ) - u) J (by omega),
        stair_ent_upper I _ (by omega), stair_ent_upper _ ((4 : ℕ) : ℤ) (by omega),
        stair_ent_upper (((16 : ℕ) : ℤ) - (4 : ℕ)) _ (by omega)]
      simp
    rw [z 3 6 (3 + 2) rfl (by norm_num) rfl, z (3 + 5) (6 + 5) (3 + 2 + 5) rfl (by norm_num) rfl,
      sub_self]

/-- A placement of `stair` as one of the two sites of `ofTwo`. -/
theorem stairSite : Site 16 5 (0 + 1) 4 3 4 6 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The hypotheses of `ofTwo` are consistent**: both domains that of `stair`, the same site, and
reach `4` above `t = 3`, so that the differentiated entry vanishes. -/
noncomputable def stairTwo :
    TPlacement (b := 5) (M := 5) dvd_rfl sF 1 5 (fun _ _ => 0) 4 4 ((3 : ℕ) - (1 : ℕ)) := by
  have v : SkewExistenceAyb.ent stairPair.turn.xM 6 (16 - (4 + 4)) = 0 :=
    stair_reach 6 _ (by norm_num)
  refine ofTwo stairMeasured stairMeasured dvd_rfl (x := 4) (L := 0) (V := 18) stairSite stairSite
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) rfl (by norm_num)
    (by norm_num) (fun n _ => ?_) (fun k hk => by omega) (fun u _ => by rw [sub_self, mul_zero])
    (fun u _ => by rw [sub_self, mul_zero]) (fun u _ => sub_self _) (fun u _ => sub_self _)
    (by norm_num) (by norm_num) (by norm_num) (Finset.sum_eq_zero fun u _ => sub_self _)
  rw [v]
  exact map_zero (dhHom _)

end SkewExistenceAyb.TwoWords
