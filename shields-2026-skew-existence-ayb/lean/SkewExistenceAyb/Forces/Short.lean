/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Whole

/-!
# `eq:all-forces` and `lem:whole-force` when the touched wholes are short

The window facts of `lem:whole-force` follow from the lengths of the wholes touching `w`.

* `inverse_low`: through a stop `k` the weak inverse uses no letter beyond `h_k`.
* `windowFacts_of_stops`: apart from the vanishing of the top functional, the window facts follow
  when the upper wholes end before column `m`, the two bottom wholes before `z + δ`, and first
  items separate.
* `row_zero_eq_of_short`: first-item separation when the two bottom wholes end before `z`.
* `forceSetting_of_short`: when every touched whole ends before `z`, `ForceSetting` needs only the
  top functional, the line ratios, the dates and the unit.
* `top_of_ratio`: the top functional vanishes when the continuations satisfy the ratio relation
  at offset `w`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The letters of a weak inverse through a stop.** -/
theorem inverse_low (W : WeakMask n) (k : Fin (n + 1)) (hk : W.IsStop k) (x y : Fin (n + 1))
    (hx : x ≤ k) (hy : y ≤ k) : W.inverse x y ∈ lettersBefore (k.val + 1) := by
  intro ℓ hℓ
  rw [← W.inverse_cut k hk x y hx hy]
  have h := (W.cut k hk).isPaddedInverse
  have d := congrFun (congrFun (dM_paddedInverse h ℓ) x) y
  rw [heatSquare_eq_toep, dM_toep_hS] at d
  change dh ℓ ((W.cut k hk).inverse x y) = _ at d
  rw [d, Matrix.neg_apply, neg_eq_zero, mul_apply]
  refine sum_eq_zero fun s _ => ?_
  by_cases hs : s ∈ (W.cut k hk).S
  swap
  · rw [show (W.cut k hk).inverse s y = 0 from by_contra fun c => hs (h.support _ _ c).1,
      mul_zero]
  rw [mul_apply, sum_eq_zero fun p _ => ?_, zero_mul]
  by_cases hp : p ∈ (W.cut k hk).P
  swap
  · rw [show (W.cut k hk).inverse x p = 0 from by_contra fun c => hp (h.support _ _ c).2,
      zero_mul]
  have pk : p ≤ k := (mem_filter.1 hp).2
  have pk' : p.val ≤ k.val := pk
  rw [toep, of_apply]
  split_ifs with c
  · rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · rw [mul_zero]

/-- The post row is supported through the stop. -/
theorem stopPostRow_eq_zero (W : WeakMask n) (u : PowerSeries HField) (w : Fin (n + 1))
    (η : HField) (l : Fin (n + 1)) (hl : W.stopFrom w < l) : W.stopPostRow u w η l = 0 := by
  have z : ∀ x, W.stopInverse w x l = 0 := fun x =>
    W.stopInverse_eq_zero fun c => not_le.2 hl c.2
  change (toep n u⁻¹ * W.stopInverse w) w l - η * W.stopInverse w 0 l = 0
  rw [mul_apply, sum_eq_zero fun x _ => by rw [z, mul_zero], z, mul_zero, sub_zero]

/-- The post row uses the letters of the unit through `w`, of `η` and of the stop. -/
theorem stopPostRow_low (W : WeakMask n) (u : PowerSeries HField) (w : Fin (n + 1))
    (η : HField) {b : ℕ} (hb : (W.stopFrom w).val < b)
    (hu : ∀ k ≤ w.val, coeff k u⁻¹ ∈ lettersBefore b) (hη : η ∈ lettersBefore b)
    (l : Fin (n + 1)) : W.stopPostRow u w η l ∈ lettersBefore b := by
  obtain ⟨hw, hk⟩ := W.stopFrom_spec w
  have low : ∀ x y, W.stopInverse w x y ∈ lettersBefore b := by
    intro x y
    by_cases h : x ≤ W.stopFrom w ∧ y ≤ W.stopFrom w
    · rw [W.stopInverse_apply h.1 h.2]
      exact lettersBefore_mono (by omega) (inverse_low W _ hk x y h.1 h.2)
    · rw [W.stopInverse_eq_zero h]
      exact zero_mem _
  change (toep n u⁻¹ * W.stopInverse w) w l - η * W.stopInverse w 0 l ∈ _
  refine sub_mem ?_ (mul_mem hη (low _ _))
  rw [mul_apply]
  refine sum_mem fun x _ => mul_mem ?_ (low _ _)
  rw [toep, of_apply]
  split_ifs
  · exact hu _ (Nat.sub_le _ _)
  · exact zero_mem _

variable {M : ℕ} (F : ForceData M)

/-- **First items separate when the bottom wholes are short**: `ψ_0 = 0` gives equal rows zero. -/
theorem row_zero_eq_of_short (z0 : 0 < F.z)
    (hu : ∀ t < F.z, coeff t F.unit ∈ lettersBefore F.z)
    (kg ks : Fin (M + 1)) (hg : (F.gap F.level).IsStop kg) (hs : F.slab.IsStop ks)
    (hgz : kg.val < F.z) (hsz : ks.val < F.z) (ψ : psiZero F = 0) :
    (F.gap F.level).inverse 0 = F.slab.inverse 0 := by
  have low : ∀ (W : WeakMask M) (k : Fin (M + 1)), W.IsStop k → k.val < F.z →
      ∀ y, W.inverse 0 y ∈ lettersBefore F.z := by
    intro W k hk kz y
    rcases le_or_gt y k with h | h
    · exact lettersBefore_mono (by omega) (inverse_low W k hk 0 y (Fin.zero_le _) h)
    · rw [inverse_eq_zero_of_stop W k hk 0 y (Fin.zero_le _) h]
      exact zero_mem _
  set R : Fin (M + 1) → HField := fun y => F.slab.inverse 0 y - (F.gap F.level).inverse 0 y
    with hR
  have eq : ∑ l, R l * postForce F.unit F.z l.val = 0 := ψ
  have sep := force_separation_from z0 le_rfl F.unit F.unit_head
    hu R
    (fun y => sub_mem (low _ ks hs hsz y) (low _ kg hg hgz y))
    (by rw [eq]; exact zero_mem _)
  funext y
  exact (sub_eq_zero.1 (sep y (by omega))).symm

/-- The global part of `ForceSetting`. -/
structure LineFacts (c : ℕ → HField) (m : ℕ) : Prop where
  le_size : m ≤ M + 1
  two_z : 2 * F.z ≤ m
  ne_zero : ∀ h, F.level ≤ h → h ≤ F.data.k → c h ≠ 0
  ratio_low : ∀ h i, F.level < i → i ≤ F.data.k → F.level ≤ h → h ≤ i →
    c h / c i ∈ lettersBefore (F.date i)
  dates : ∀ h i, F.level ≤ h → h < i → i ≤ F.data.k → F.date h + m ≤ F.date i
  unit_low : ∀ h, F.level ≤ h → h ≤ F.data.k → ∀ t < F.date h,
    coeff t F.unit ∈ lettersBefore (F.date h)

/-- **The window facts from the lengths of the touched wholes.** -/
theorem windowFacts_of_stops {c : ℕ → HField} {m : ℕ} (L : LineFacts F c m) (ha : F.a = F.z)
    (w : Fin (M + 1)) (δ : ℕ) (δw : δ ≤ w.val) (wz : w.val < F.z) (δ0 : 0 < δ)
    (cut : ∀ y : ℕ+, F.z + δ ≤ (y : ℕ) → dh y (F.α w.val) = 0)
    (top : ∑ h ∈ Icc F.level F.data.k, c h / c F.data.k * ∑ l : Fin (M + 1),
      ((F.gap h).stopPostRow F.unit w (F.α w.val) l
        - F.slab.stopPostRow F.unit w (F.α w.val) l) * postForce F.unit (F.date h) l.val = 0)
    (upper : ∀ h, F.level < h → h ≤ F.data.k → ((F.gap h).stopFrom w).val < m)
    (gap : ((F.gap F.level).stopFrom w).val < F.z + δ)
    (slab : (F.slab.stopFrom w).val < F.z + δ)
    (zeroth : psiZero F = 0 → (F.gap F.level).inverse 0 = F.slab.inverse 0) :
    WindowFacts F c m w δ := by
  have zm := L.two_z
  have short : ∀ (W : WeakMask M) (b : ℕ), (W.stopFrom w).val < b → ∀ l : Fin (M + 1),
      b ≤ l.val → W.stopPostRow F.unit w (F.α w.val) l = 0 := fun W b h l hl =>
    stopPostRow_eq_zero W _ _ _ l (by rw [Fin.lt_def]; omega)
  have zu : ∀ t < F.z, coeff t F.unit ∈ lettersBefore F.z := by
    have := L.unit_low F.level le_rfl F.level_le
    rwa [show F.date F.level = F.z from ha] at this
  have inv := unit_inv_low F.unit F.unit_head zu
  refine
    { top := top
      upper_end := fun h h1 h2 l hl => ?_
      upper_low := fun h i h1 h2 h3 h4 l => ?_
      end_gap := fun l hl => short _ (F.z + δ) gap l (by omega)
      end_slab := fun l hl => short _ (F.z + δ) slab l (by omega)
      suffix := fun l q hl hq => short _ (F.z + δ) gap l (by omega)
      zeroth := zeroth }
  · rw [short _ m (upper h h1 h2) l hl, short _ m (by omega : (F.slab.stopFrom w).val < m) l hl]
  · have di : F.z + m ≤ F.date i := by
      have := L.dates F.level i le_rfl h1 h2
      rwa [show F.date F.level = F.z from ha] at this
    have low : ∀ W : WeakMask M, (W.stopFrom w).val < m →
        W.stopPostRow F.unit w (F.α w.val) l ∈ lettersBefore (F.date i) := by
      intro W hW
      refine stopPostRow_low W _ _ _ (by omega) (fun k hk => ?_) (fun y hy => cut y ?_) l
      · exact lettersBefore_mono (by omega) (inv k (by omega))
      · omega
    refine sub_mem (low _ ?_) (low _ (by omega))
    rcases eq_or_lt_of_le h3 with e | e
    · rw [← e]
      omega
    · exact upper h e (by omega)

/-- **`eq:all-forces` setting**: every touched whole ends before `z`. -/
theorem forceSetting_of_short {c : ℕ → HField} {m : ℕ} (L : LineFacts F c m) (ha : F.a = F.z)
    (stops : ∀ w : Fin (M + 1), w.val < F.z →
      (∀ h, F.level ≤ h → h ≤ F.data.k → ((F.gap h).stopFrom w).val < F.z) ∧
        (F.slab.stopFrom w).val < F.z)
    (top : ∀ (δ : ℕ) (w : Fin (M + 1)), 0 < δ → δ ≤ w.val → w.val < F.z →
      (∀ i, 0 < i → i < δ → F.α i = 0) →
      ∑ h ∈ Icc F.level F.data.k, c h / c F.data.k * ∑ l : Fin (M + 1),
        ((F.gap h).stopPostRow F.unit w (F.α w.val) l
          - F.slab.stopPostRow F.unit w (F.α w.val) l) * postForce F.unit (F.date h) l.val = 0) :
    ForceSetting F := by
  refine ⟨c, m, L.le_size, L.two_z, L.ne_zero, L.ratio_low, L.dates, L.unit_low,
    fun δ w δ0 δw wz zeros cut _ => ?_⟩
  have zm := L.two_z
  obtain ⟨sg, ss⟩ := stops w wz
  have gz := sg F.level le_rfl F.level_le
  refine windowFacts_of_stops F L ha w δ δw wz δ0 cut (top δ w δ0 δw wz zeros)
    (fun h h1 h2 => ?_) (by omega) (by omega) (fun ψ => ?_)
  · have := sg h h1.le h2
    omega
  · have zu : ∀ t < F.z, coeff t F.unit ∈ lettersBefore F.z := by
      have := L.unit_low F.level le_rfl F.level_le
      rwa [show F.date F.level = F.z from ha] at this
    exact row_zero_eq_of_short F (by omega) zu _ _ ((F.gap F.level).stopFrom_spec w).2
      (F.slab.stopFrom_spec w).2 gz ss ψ

/-- **The top functional from the ratio relation.**  `v` is the input of the top level on its
line, `y` its continuation on the slab and `y_h` the continuations of the unit on the gaps.  If
the normalized coefficient of `y - ∑ (c_h / c_k) y_h` at offset `w` is `η` times the one at `0`,
the top functional vanishes. -/
theorem top_of_ratio (s : Finset ℕ) (γ : ℕ → HField) (date : ℕ → ℕ) (a : ℕ)
    (le : ∀ h ∈ s, date h ≤ a) (u v : PowerSeries HField)
    (line : PowerSeries.X ^ a ∣
      v - u * ∑ h ∈ s, PowerSeries.C (γ h) * PowerSeries.X ^ (a - date h))
    (slab : WeakMask n) (gap : ℕ → WeakMask n)
    (y : PowerSeries HField) (yg : ℕ → PowerSeries HField)
    (supp : ∀ x : Fin (n + 1), x ∉ slab.S → coeff x.val y = 0)
    (test : ∀ p ∈ slab.P, coeff (a + p.val)
      (hS * ((PowerSeries.trunc a v : PowerSeries HField) + PowerSeries.X ^ a * y)) = 0)
    (suppg : ∀ h ∈ s, ∀ x : Fin (n + 1), x ∉ (gap h).S → coeff x.val (yg h) = 0)
    (testg : ∀ h ∈ s, ∀ p ∈ (gap h).P, coeff (date h + p.val)
      (hS * ((PowerSeries.trunc (date h) u : PowerSeries HField)
        + PowerSeries.X ^ date h * yg h)) = 0)
    (w : Fin (n + 1)) (η : HField)
    (ratio : (toep n u⁻¹ *ᵥ (vec n y - ∑ h ∈ s, γ h • vec n (yg h))) w
      = η * (vec n y - ∑ h ∈ s, γ h • vec n (yg h)) 0) :
    ∑ h ∈ s, γ h * ∑ l : Fin (n + 1),
      ((gap h).stopPostRow u w η l - slab.stopPostRow u w η l) * postForce u (date h) l.val
        = 0 := by
  have e := force_functional s γ date a le u v line slab.inverse (fun h => (gap h).inverse)
    slab.isPaddedInverse (fun h _ => (gap h).isPaddedInverse) y yg supp test suppg testg w η
  rw [ratio, sub_self] at e
  simp only [stopPostRow_eq]
  exact e.symm

/-! ### An instance with two different gaps -/

private def fourStep : ColumnData where
  N := 4
  b := 8
  c := 4
  e := 1
  d := 2
  k := 1
  t i := if i = 0 then 2 else if i = 1 then 4 else 8
  span_mod := rfl
  e_lt := by decide
  d_le := by decide
  c_lt := by decide
  t_zero := rfl
  t_last := rfl
  dvd_succ i hi := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide
  lt_succ i hi := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide

private def gapMask : WeakMask 3 where
  S := {0, 1, 3}
  P := {0, 1, 3}
  card_eq := rfl
  weak _ := le_rfl

private def slabMask : WeakMask 3 where
  S := {0, 1}
  P := {0, 1}
  card_eq := rfl
  weak _ := le_rfl

private noncomputable def sample : ForceData 3 where
  data := fourStep
  level := 1
  level_pos := Nat.one_pos
  level_le := le_rfl
  dist := 2
  dist_pos := by decide
  gap _ := gapMask
  slab := slabMask
  unit := 1
  unit_head := by simp
  α w := if w = 0 then 1 else 0
  α_zero := rfl

private theorem sample_stop (w : Fin 4) :
    gapMask.stopFrom w = w ∧ slabMask.stopFrom w = w := by
  have least : ∀ W : WeakMask 3, W.IsStop w → W.stopFrom w = w := fun W h =>
    le_antisymm (min'_le _ _ (mem_filter.2 ⟨mem_univ _, le_rfl, h⟩)) (W.stopFrom_spec w).1
  exact ⟨least _ rfl, least _ rfl⟩

private theorem sample_rows (w : Fin 4) (hw : w.val < 2) (η : HField) :
    gapMask.stopPostRow 1 w η = slabMask.stopPostRow 1 w η := by
  obtain ⟨g, s⟩ := sample_stop w
  refine slabMask.stopPostRow_congr gapMask 1 w η (g.trans s.symm) ?_ ?_
  all_goals
    rw [s]
    obtain rfl | rfl : w = 0 ∨ w = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with h | h
      · exact Or.inl (Fin.ext (by simpa using h))
      · exact Or.inr (Fin.ext h)
    all_goals decide

/-- **`ForceSetting` with gaps different from the slab.**  The two masks differ beyond the
touched wholes, so the common row is that of a nonempty whole. -/
example : ForceSetting sample ∧ sample.a = sample.z ∧ gapMask.S ≠ slabMask.S := by
  have one : ∀ b t : ℕ, coeff t (1 : PowerSeries HField) ∈ lettersBefore b := by
    intro b t
    rw [PowerSeries.coeff_one]
    split_ifs
    exacts [(lettersBefore _).one_mem, (lettersBefore _).zero_mem]
  have a : sample.a = sample.z := by decide
  refine ⟨?_, a, by decide⟩
  have L : LineFacts sample (fun _ => 1) 4 :=
    { le_size := le_rfl
      two_z := by decide
      ne_zero := fun _ _ _ => one_ne_zero
      ratio_low := fun h i a b => by
        change 1 < i at a
        change i ≤ 1 at b
        omega
      dates := fun h i a b d => by
        change 1 ≤ h at a
        change i ≤ 1 at d
        omega
      unit_low := fun _ _ _ t _ => one _ t }
  refine forceSetting_of_short sample L a (fun w hw => ?_) (fun δ w _ _ wz _ => ?_)
  · obtain ⟨g, s⟩ := sample_stop w
    refine ⟨fun _ _ _ => ?_, ?_⟩
    · change (gapMask.stopFrom w).val < 2
      rw [g]
      exact hw
    · change (slabMask.stopFrom w).val < 2
      rw [s]
      exact hw
  · refine sum_eq_zero fun h _ => ?_
    have e : (sample.gap h).stopPostRow sample.unit w (sample.α w.val)
        = sample.slab.stopPostRow sample.unit w (sample.α w.val) := sample_rows w wz _
    rw [e]
    simp

end SkewExistenceAyb.Forces
