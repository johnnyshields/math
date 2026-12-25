/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Border

/-!
# Factorization at cuts and the two borders of a positive item

Formalizes `shields-2026-skew-existence-ayb.tex`: the factorization of the proper inverse at each
cut (`subsec:proper`) and `eq:local-block` (`subsec:local-borders`).
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N : ℕ}

theorem toep_hS_apply (p q : Fin (N + 1)) :
    toep N hS p q = algebraMap Lambda HField (hh ((p.val : ℤ) - q.val)) := by
  simp only [toep, of_apply, Fin.le_def]
  split_ifs with h
  · rw [← Nat.cast_sub h, hh_natCast, hS, PowerSeries.coeff_mk, hK]
  · rw [hh_of_neg (by omega), map_zero]

/-! ## Heights on the two supports -/

/-- The height counts the two supports up to the position. -/
theorem heightB_eq_card {A : Diagram} (hA : IsConnectedSkew A) {c : ℕ} (hc : c ≤ span A) :
    heightB A c = ((boundaryY A).filter (· ≤ c)).card - ((boundaryX A).filter (· ≤ c)).card := by
  have hcw := closedWord_wordX_wordY hA
  have key : ∀ (w : ℕ → ℤ), (∀ j, j ≤ c → w j = 0 ∨ w j = 1) →
      ∑ j ∈ Finset.range (c + 1), w j
        = (((Finset.range (span A + 1)).filter fun k => w k = 1).filter (· ≤ c)).card := by
    intro w hw
    have e : ((Finset.range (span A + 1)).filter fun k => w k = 1).filter (· ≤ c)
        = (Finset.range (c + 1)).filter fun k => w k = 1 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
    rw [e, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rcases hw j (by omega) with h | h <;> simp [h]
  rw [heightB, wordHeight, Finset.sum_sub_distrib,
    key (wordY A) fun j hj => (hcw.binary_le (hj.trans hc)).2,
    key (wordX A) fun j hj => (hcw.binary_le (hj.trans hc)).1]
  rfl

/-- A *cut after* `c`: a proper position of height one. -/
def IsCut (A : Diagram) (c : ℕ) : Prop := c < span A ∧ heightB A c = 1

private theorem filter_le_eq_Iio {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f) (c : ℕ) :
    ∀ i : Fin m, f i ≤ c ↔ (i : ℕ) < (Finset.univ.filter fun j => f j ≤ c).card := by
  intro i
  constructor
  · intro h
    have : Finset.Iic i ⊆ Finset.univ.filter fun j => f j ≤ c := fun j hj => by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hf.monotone (Finset.mem_Iic.mp hj)).trans h⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hc
    have : (Finset.univ.filter fun j => f j ≤ c) ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      exact hf.lt_iff_lt.mp (hj.2.trans_lt (not_le.mp hc))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- **The proper inverse is lower block triangular at each cut.** -/
theorem lM_eq_zero_of_cut {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) {c : ℕ}
    (hc : IsCut A c) {y x : Fin (N + 1)} (hy : y.val ≤ c) (hx : c < x.val) :
    lM hA hN y x = 0 := by
  have h := isProperInv_lM hA hN
  by_cases hyY : y.val ∈ boundaryY A ∧ y.val ≠ 0
  swap
  · exact h.row_eq_zero hyY x
  by_cases hxX : x.val ∈ boundaryX A ∧ x.val ≠ N
  swap
  · exact h.col_eq_zero hxX y
  obtain ⟨S⟩ := nonempty_seats hA
  have hcN : c < N := hN ▸ hc.1
  have hpx : ∀ i : Fin S.rows, S.properX i < N + 1 := fun i => by
    have := S.properX_lt i; omega
  have hpy : ∀ i : Fin S.rows, S.properY i < N + 1 := fun i => by
    have := S.y_lt i.succ; simp only [Seats.properY]; omega
  set px : Fin S.rows → Fin (N + 1) := fun i => ⟨S.properX i, hpx i⟩ with hpxd
  set py : Fin S.rows → Fin (N + 1) := fun i => ⟨S.properY i, hpy i⟩ with hpyd
  set k := (Finset.univ.filter fun j => S.properX j ≤ c).card with hk
  -- the number of proper inputs up to the cut is the number of proper tests
  have hkY : (Finset.univ.filter fun j => S.properY j ≤ c).card = k := by
    have hX : (boundaryX A).filter (· ≤ c)
        = (Finset.univ.filter fun j => S.properX j ≤ c).image S.properX := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        S.mem_boundaryX]
      constructor
      · rintro ⟨⟨i, rfl⟩, hm⟩
        have hi : i ≠ Fin.last S.rows := fun e => by rw [e, S.x_last, hN] at hm; omega
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        exact ⟨j, hm, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨_, rfl⟩, hj⟩
    have hY : (boundaryY A).filter (· ≤ c)
        = insert 0 ((Finset.univ.filter fun j => S.properY j ≤ c).image S.properY) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        S.mem_boundaryY, Finset.mem_insert]
      constructor
      · rintro ⟨⟨i, rfl⟩, hm⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl S.y_zero
        · exact Or.inr ⟨j, hm, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨⟨0, S.y_zero⟩, Nat.zero_le _⟩
        · exact ⟨⟨_, rfl⟩, hj⟩
    have h0 : 0 ∉ (Finset.univ.filter fun j => S.properY j ≤ c).image S.properY := by
      rw [Finset.mem_image]
      rintro ⟨j, -, hj⟩
      exact (S.y_succ_pos j).ne' hj
    have := heightB_eq_card hA hc.1.le
    rw [hc.2, hX, hY, Finset.card_insert_of_notMem h0,
      Finset.card_image_of_injective _ S.properX_mono.injective,
      Finset.card_image_of_injective _ S.properY_mono.injective, ← hk] at this
    omega
  have hkle : k ≤ S.rows := (Finset.card_filter_le _ _).trans (by simp)
  have hXk : ∀ i : Fin S.rows, S.properX i ≤ c ↔ (i : ℕ) < k :=
    filter_le_eq_Iio S.properX_mono c
  have hYk : ∀ i : Fin S.rows, S.properY i ≤ c ↔ (i : ℕ) < k := fun i => by
    rw [filter_le_eq_Iio S.properY_mono c, hkY]
  set e : Fin k → Fin S.rows := Fin.castLE hkle with he
  set P : Matrix (Fin k) (Fin k) HField :=
    (Matrix.of fun i j : Fin k => hh ((S.properX (e i) : ℤ) - S.properY (e j))).map
      (algebraMap Lambda HField) with hP
  have hPdet : P.det ≠ 0 := by
    have := (algebraMap Lambda HField).map_det
      (Matrix.of fun i j : Fin k => hh ((S.properX (e i) : ℤ) - S.properY (e j)))
    rw [RingHom.mapMatrix_apply] at this
    rw [hP, ← this]
    refine (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr ?_
    have hmono : StrictMono e := Fin.strictMono_castLE hkle
    exact jtDet_ne_zero (S.properX_mono.comp hmono) (S.properY_mono.comp hmono)
      fun i => S.properY_le _
  have hv : P *ᵥ (fun j => lM hA hN (py (e j)) x) = 0 := by
    funext i
    have hix : S.properX (e i) ≤ c := (hXk _).mpr i.isLt
    have hxX' : (px (e i)).val ∈ boundaryX A := S.mem_boundaryX.mpr ⟨_, rfl⟩
    have hxN : (px (e i)).val ≠ N := by
      have := S.properX_lt (e i)
      simp only [hpxd]; omega
    have hne : px (e i) ≠ x := fun c' => by
      have := congrArg Fin.val c'
      simp only [hpxd] at this
      omega
    have hr := h.right (px (e i)) x hxX' hxN hxX.1 hxX.2
    rw [one_apply_ne hne, mul_apply] at hr
    have inj : Function.Injective fun j => py (e j) := fun a b hab =>
      (Fin.castLE_injective hkle) (S.properY_mono.injective (Fin.ext_iff.mp hab))
    have hsum : ∑ z, toep N hS (px (e i)) z * lM hA hN z x
        = ∑ j, toep N hS (px (e i)) (py (e j)) * lM hA hN (py (e j)) x := by
      rw [← Finset.sum_image (f := fun z => toep N hS (px (e i)) z * lM hA hN z x)
        fun a _ b _ hab => inj hab]
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      by_cases hzY : z.val ∈ boundaryY A ∧ z.val ≠ 0
      swap
      · rw [h.row_eq_zero hzY x, mul_zero]
      obtain ⟨t, ht⟩ := S.mem_boundaryY.mp hzY.1
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
      · exact absurd (ht.symm.trans S.y_zero) hzY.2
      have hjk : ¬ (j : ℕ) < k := fun hlt => hz (Finset.mem_image.mpr
        ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext ht⟩)
      have hzc : c < z.val := by
        rw [← ht]
        exact not_le.mp fun c' => hjk ((hYk j).mp c')
      have : toep N hS (px (e i)) z = 0 := by
        simp only [toep, of_apply]
        refine ite_eq_right fun hle => ?_
        have : z.val ≤ S.properX (e i) := hle
        omega
      rw [this, zero_mul]
    rw [Pi.zero_apply, ← hr, hsum]
    change (∑ j, P i j * lM hA hN (py (e j)) x) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    change algebraMap Lambda HField (hh ((S.properX (e i) : ℤ) - S.properY (e j))) * _ = _
    rw [toep_hS_apply]
  have h0 := eq_zero_of_mulVec_eq_zero hPdet hv
  obtain ⟨t, ht⟩ := S.mem_boundaryY.mp hyY.1
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
  · exact absurd (ht.symm.trans S.y_zero) hyY.2
  have hjk : (j : ℕ) < k := (hYk j).mp (by
    change S.y j.succ ≤ c
    rw [ht]; exact hy)
  have ey : py (e ⟨j, hjk⟩) = y := Fin.ext ht
  have := congrFun h0 ⟨j, hjk⟩
  rwa [ey, Pi.zero_apply] at this

end SkewExistenceAyb
