/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Growth

/-!
# The hypotheses of proper alignment are consistent

A coequal pair of span `11`, `δ₆/(2,1,1,1)` and `(6,6,6,6,5,2)/δ₅`, carries the leading data of
`lem:proper-alignment` of `shields-2026-skew-existence-ayb.tex` with `b = d = 2`, `e = 0`, and has
the positive item `[4, 9]`, of width `5 > b + c`.  So the hypotheses of
`LeadingCycle.proper_alignment_growth` hold together, with a nontrivial conclusion.  The growth
chain of this instance has no step (`d = b`).

The pair has `U_G = U_F / H(-z)` through degree `10`.
-/

namespace SkewExistenceAyb.AlignmentWitness

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb Matrix
open PowerSeries (coeff)

/-! ## The diagrams -/

/-- `δ₆ / (2,1,1,1)`. -/
def F : Diagram :=
  {(1, 3), (1, 4), (1, 5), (1, 6), (2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (3, 4),
    (4, 2), (4, 3), (5, 1), (5, 2), (6, 1)}

/-- `(6,6,6,6,5,2) / δ₅`. -/
def G : Diagram :=
  {(1, 6), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 3), (4, 4), (4, 5), (4, 6), (5, 2),
    (5, 3), (5, 4), (5, 5), (6, 1), (6, 2)}

/-- The item of `F` at `[4, 9]`, `δ₃ / (1)`. -/
def I : Diagram := {(1, 2), (1, 3), (2, 1), (2, 2), (3, 1)}

private theorem connected_of_key (D : Diagram) (r : ℤ × ℤ) (hr : r ∈ D) (key : ℤ × ℤ → ℕ)
    (step : ∀ x ∈ D, x ≠ r → ∃ y ∈ D, CellAdj x y ∧ key y < key x) : IsEdgeConnected D := by
  set R := fun a b : ℤ × ℤ => a ∈ D ∧ b ∈ D ∧ CellAdj a b with hR
  have sym : ∀ a b, R a b → R b a := fun a b h => ⟨h.2.1, h.1, by
    have := h.2.2
    unfold CellAdj at this ⊢
    rwa [abs_sub_comm a.1, abs_sub_comm a.2] at this⟩
  have up : ∀ n x, x ∈ D → key x = n →
      Relation.ReflTransGen R x r ∧ Relation.ReflTransGen R r x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx hn
    by_cases h : x = r
    · subst h; exact ⟨.refl, .refl⟩
    obtain ⟨y, hy, adj, lt⟩ := step x hx h
    obtain ⟨h1, h2⟩ := ih (key y) (hn ▸ lt) y hy rfl
    have xy : R x y := ⟨hx, hy, adj⟩
    exact ⟨h1.head xy, h2.tail (sym _ _ xy)⟩
  exact ⟨⟨r, hr⟩, fun x hx y hy => (up _ x hx rfl).1.trans (up _ y hy rfl).2⟩

private def key (x : ℤ × ℤ) : ℕ := (100 * x.1 - x.2 + 100).toNat

theorem connF : IsConnectedSkew F :=
  ⟨by decide, connected_of_key F (1, 6) (by decide) key (by decide)⟩

theorem connG : IsConnectedSkew G :=
  ⟨by decide, connected_of_key G (1, 6) (by decide) key (by decide)⟩

theorem connI : IsConnectedSkew I :=
  ⟨by decide, connected_of_key I (1, 3) (by decide) key (by decide)⟩

theorem spanF : span F = 11 := by decide

theorem spanG : span G = 11 := by decide

theorem spanI : span I = 5 := by decide

theorem boundaryX_F : boundaryX F = {1, 3, 5, 7, 9, 11} := by decide

theorem boundaryY_F : boundaryY F = {0, 1, 3, 4, 5, 7} := by decide

theorem boundaryX_G : boundaryX G = {2, 6, 8, 9, 10, 11} := by decide

theorem boundaryY_G : boundaryY G = {0, 2, 4, 6, 8, 10} := by decide

/-! ## Coequality -/

private theorem cellSchur_eq_jtDet {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ}
    (x y : Fin (m + 1) → ℕ) (hx : StrictMono x) (hy : StrictMono y)
    (ix : Finset.univ.image x = boundaryX A) (iy : Finset.univ.image y = boundaryY A) :
    cellSchur A = jtDet x y := by
  obtain ⟨S⟩ := nonempty_seats hA
  have card : ∀ {k : ℕ} (f : Fin k → ℕ), StrictMono f → (Finset.univ.image f).card = k :=
    fun f hf => by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hm : S.rows = m := by
    have h1 := card S.x S.x_mono
    rw [S.image_x, ← ix, card x hx] at h1
    omega
  have uniq : ∀ {k : ℕ} (f g : Fin k → ℕ), StrictMono f → StrictMono g →
      Finset.univ.image f = Finset.univ.image g → f = g := by
    intro k f g hf hg e
    have c := card g hg
    have u : ∀ f' : Fin k → ℕ, StrictMono f' → Finset.univ.image f' = Finset.univ.image g →
        f' = (Finset.univ.image g).orderEmbOfFin c := fun f' hf' e' =>
      Finset.orderEmbOfFin_unique c
        (fun i => e' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hf'
    exact (u f hf e).trans (u g hg rfl).symm
  rw [S.schur_eq]
  subst hm
  rw [uniq S.x x S.x_mono hx (S.image_x.trans ix.symm),
    uniq S.y y S.y_mono hy (S.image_y.trans iy.symm)]

private theorem det_identity {R : Type*} [CommRing R] (a b c d e f g i j k l : R) :
    !![a, 1, 0, 0, 0, 0;
       c, b, 1, 0, 0, 0;
       e, d, b, a, 1, 0;
       g, f, d, c, b, 1;
       j, i, f, e, d, b;
       l, k, i, g, f, d].det
      = !![b, 1, 0, 0, 0, 0;
           f, d, b, 1, 0, 0;
           i, f, d, b, 1, 0;
           j, g, e, c, a, 0;
           k, i, f, d, b, 1;
           l, j, g, e, c, a].det := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem schur_eq : cellSchur F = cellSchur G := by
  rw [cellSchur_eq_jtDet connF ![1, 3, 5, 7, 9, 11] ![0, 1, 3, 4, 5, 7]
      (Fin.strictMono_iff_lt_succ.mpr (by decide)) (Fin.strictMono_iff_lt_succ.mpr (by decide))
      (by rw [boundaryX_F]; decide) (by rw [boundaryY_F]; decide),
    cellSchur_eq_jtDet connG ![2, 6, 8, 9, 10, 11] ![0, 2, 4, 6, 8, 10]
      (Fin.strictMono_iff_lt_succ.mpr (by decide)) (Fin.strictMono_iff_lt_succ.mpr (by decide))
      (by rw [boundaryX_G]; decide) (by rw [boundaryY_G]; decide)]
  have mF : (Matrix.of fun i j : Fin 6 => hh (((![1, 3, 5, 7, 9, 11] : Fin 6 → ℕ) i : ℤ)
        - (![0, 1, 3, 4, 5, 7] : Fin 6 → ℕ) j))
      = !![hPos 1, 1, 0, 0, 0, 0;
           hPos 3, hPos 2, 1, 0, 0, 0;
           hPos 5, hPos 4, hPos 2, hPos 1, 1, 0;
           hPos 7, hPos 6, hPos 4, hPos 3, hPos 2, 1;
           hPos 9, hPos 8, hPos 6, hPos 5, hPos 4, hPos 2;
           hPos 11, hPos 10, hPos 8, hPos 7, hPos 6, hPos 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hh, hPos]
  have mG : (Matrix.of fun i j : Fin 6 => hh (((![2, 6, 8, 9, 10, 11] : Fin 6 → ℕ) i : ℤ)
        - (![0, 2, 4, 6, 8, 10] : Fin 6 → ℕ) j))
      = !![hPos 2, 1, 0, 0, 0, 0;
           hPos 6, hPos 4, hPos 2, 1, 0, 0;
           hPos 8, hPos 6, hPos 4, hPos 2, 1, 0;
           hPos 9, hPos 7, hPos 5, hPos 3, hPos 1, 0;
           hPos 10, hPos 8, hPos 6, hPos 4, hPos 2, 1;
           hPos 11, hPos 9, hPos 7, hPos 5, hPos 3, hPos 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hh, hPos]
  unfold jtDet
  rw [mF, mG]
  exact det_identity _ _ _ _ _ _ _ _ _ _ _

theorem coequal : Coequal F G 11 := ⟨connF, connG, schur_eq, spanF⟩

/-! ## The ratio of the two inputs -/

/-- `H(-z)`. -/
private noncomputable def Hm : PowerSeries HField := PowerSeries.rescale (-1) hS

private theorem cc_hS : PowerSeries.constantCoeff (hS : PowerSeries HField) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hS, PowerSeries.coeff_mk, hK, hPos_zero,
    map_one]

private theorem cc_Hm : PowerSeries.constantCoeff Hm = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Hm, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_hS]

private theorem Hm_inv : Hm * Hm⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [cc_Hm]; exact one_ne_zero)

/-- `V_F` is even through degree `10`. -/
private theorem even_vF : Agree 10 (PowerSeries.rescale (-1) (hS * uS connF)) (hS * uS connF) := by
  intro k hk
  rw [PowerSeries.coeff_rescale]
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_mul]
  · have mem : k ∈ boundaryX F := by
      rw [boundaryX_F]
      obtain ⟨m, rfl⟩ := h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [coeff_hS_mul_uS, show vA connF k = 0 from
      (isInput_uA connF).test k mem (by rw [spanF]; omega), mul_zero]

private noncomputable def P : PowerSeries HField := uS connF * Hm⁻¹

private theorem heat_P :
    Agree 10 (hS * P) (PowerSeries.rescale (-1) (uS connF)) := by
  have e : PowerSeries.rescale (-1) (hS * uS connF) = Hm * PowerSeries.rescale (-1) (uS connF) := by
    rw [map_mul, Hm]
  have h1 : Agree 10 (hS * uS connF) (Hm * PowerSeries.rescale (-1) (uS connF)) :=
    fun k hk => e ▸ (even_vF k hk).symm
  have := h1.mul (g := Hm⁻¹) (g' := Hm⁻¹) (fun _ _ => rfl)
  rwa [mul_assoc, mul_comm Hm, mul_assoc, Hm_inv, mul_one, ← P] at this

private theorem rescale_rescale (f : PowerSeries HField) :
    PowerSeries.rescale (-1) (PowerSeries.rescale (-1) f) = f := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]

/-- `P` is even through degree `10`. -/
private theorem even_P (k : ℕ) (hk : k ≤ 10) (odd : Odd k) : coeff k P = 0 := by
  have cc : PowerSeries.constantCoeff (hS * Hm) ≠ 0 := by
    rw [map_mul, cc_hS, cc_Hm, mul_one]; exact one_ne_zero
  have inv : PowerSeries.rescale (-1) (hS * Hm) = hS * Hm := by
    rw [map_mul, Hm, rescale_rescale, mul_comm]
  have eP : (hS * Hm) * P = hS * uS connF := by
    rw [P, show hS * Hm * (uS connF * Hm⁻¹) = hS * uS connF * (Hm * Hm⁻¹) by ring, Hm_inv,
      mul_one]
  have h1 : Agree 10 ((hS * Hm) * PowerSeries.rescale (-1) P) ((hS * Hm) * P) := by
    intro n hn
    have : (hS * Hm) * PowerSeries.rescale (-1) P
        = PowerSeries.rescale (-1) (hS * uS connF) := by
      rw [← eP, map_mul (PowerSeries.rescale (-1 : HField)) (hS * Hm), inv]
    rw [this, eP]
    exact even_vF n hn
  have h2 := (show Agree 10 (hS * Hm)⁻¹ (hS * Hm)⁻¹ from fun _ _ => rfl).mul h1
  rw [← mul_assoc (hS * Hm)⁻¹ (hS * Hm), ← mul_assoc (hS * Hm)⁻¹ (hS * Hm),
    PowerSeries.inv_mul_cancel _ cc, one_mul, one_mul] at h2
  have := h2 k hk
  rw [PowerSeries.coeff_rescale, odd.neg_one_pow, neg_one_mul] at this
  have two : (2 : HField) * coeff k P = 0 := by linear_combination -this
  exact (mul_eq_zero.mp two).resolve_left two_ne_zero

/-- **`U_G = U_F / H(-z)` through degree `10`.** -/
private theorem agree_uG : Agree 10 (uS connG) P := by
  set u : ℕ → HField := fun k => if k ≤ 10 then coeff k P else 0 with hu
  have input : IsInput G u := by
    refine ⟨fun k hk => ?_, ?_, fun k hk hne => ?_⟩
    · rw [hu]
      dsimp only
      split_ifs with h
      swap
      · rfl
      refine even_P k h (Nat.not_even_iff_odd.mp fun ev => hk ?_)
      rw [boundaryY_G]
      obtain ⟨m, rfl⟩ := ev
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [hu]
      dsimp only
      rw [ite_eq_left (Nat.zero_le _), PowerSeries.coeff_zero_eq_constantCoeff_apply, P,
        map_mul, PowerSeries.constantCoeff_inv, cc_Hm, inv_one, mul_one, uS,
        PowerSeries.constantCoeff_mk, uA_zero]
    · rw [boundaryX_G] at hk
      rw [spanG] at hne
      have k10 : k ≤ 10 ∧ k ∉ boundaryY F := by
        rw [boundaryY_F]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
        omega
      have e : heat u k = coeff k (hS * P) := by
        rw [heat, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Finset.sum_range_reflect
            (fun i => coeff i (hS : PowerSeries HField) * coeff (k - i) P)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [hu]
        dsimp only
        rw [ite_eq_left (by omega), show k + 1 - 1 - j = k - j by omega,
          show k - (k - j) = j by omega, hS, PowerSeries.coeff_mk]
      rw [e, heat_P k k10.1, PowerSeries.coeff_rescale, uS, PowerSeries.coeff_mk,
        (isInput_uA connF).support k k10.2, mul_zero]
  intro k hk
  have := congrFun (eq_uA connG input) k
  rw [uS, PowerSeries.coeff_mk, ← this]
  exact ite_eq_left hk

/-! ## The rows of `[X]` -/

private theorem agree_dS {n : ℕ} {f g : PowerSeries HField} (h : Agree n f g) (s : ℕ+) :
    Agree n (dS s f) (dS s g) := fun k hk => by
  rw [dS, dS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h k hk]

private theorem dh_sign (s : ℕ+) (k : ℕ) (x : HField) :
    dh s ((-1) ^ k * x) = (-1) ^ k * dh s x := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_mul, one_mul]
  · rw [h.neg_one_pow, neg_one_mul, neg_one_mul]
    exact map_neg (dhHom s) x

private theorem dS_Hm (s : ℕ+) :
    dS s Hm = PowerSeries.C ((-1) ^ (s : ℕ)) * PowerSeries.X ^ (s : ℕ) := by
  ext n
  rw [dS, PowerSeries.coeff_mk, Hm, PowerSeries.coeff_rescale, hS, PowerSeries.coeff_mk,
    dh_sign, dh_hK, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [mul_one, h]
  · rw [mul_zero]

/-- The difference of the raw rows: `(-1)^{s+1} z^s / H(-z)` through degree `10`. -/
private theorem qdiff (s : ℕ+) (i : ℕ) (hi : i ≤ 10) :
    coeff i (qS connG s) - coeff i (qS connF s)
      = if (s : ℕ) ≤ i then -(-1) ^ (s : ℕ) * coeff (i - s) Hm⁻¹ else 0 := by
  have ccF : PowerSeries.constantCoeff (uS connF) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have ccP : PowerSeries.constantCoeff P ≠ 0 := by
    rw [P, map_mul, PowerSeries.constantCoeff_inv, cc_Hm, inv_one, mul_one]; exact ccF
  have ccG : PowerSeries.constantCoeff (uS connG) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have inv : Agree 10 (uS connG)⁻¹ P⁻¹ := by
    have h := ((show Agree 10 (uS connG)⁻¹ (uS connG)⁻¹ from fun _ _ => rfl).mul (show Agree 10
        P (uS connG) from fun k hk => (agree_uG k hk).symm)).mul
      (show Agree 10 P⁻¹ P⁻¹ from fun _ _ => rfl)
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ ccP, mul_one, PowerSeries.inv_mul_cancel _ ccG,
      one_mul] at h
    exact h
  have G' : Agree 10 (qS connG s) (dS s P * P⁻¹) := (agree_dS agree_uG s).mul inv
  have inv' : (uS connF * Hm⁻¹)⁻¹ = Hm * (uS connF)⁻¹ := by
    rw [PowerSeries.mul_inv_rev]
    congr 1
    exact (PowerSeries.inv_eq_iff_mul_eq_one (by
      rw [PowerSeries.constantCoeff_inv, cc_Hm, inv_one]; exact one_ne_zero)).mpr Hm_inv
  have dInv : dS s Hm⁻¹ * Hm = -(dS s Hm * Hm⁻¹) := by
    have h := congrArg (dS s) Hm_inv
    have one : dS s (1 : PowerSeries HField) = 0 := by
      ext n
      rw [dS, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
      split_ifs
      · exact dh_one s
      · exact dh_zero s
    rw [dS_mul, one] at h
    linear_combination h
  have e : dS s P * P⁻¹ = qS connF s - dS s Hm * Hm⁻¹ := by
    rw [P, dS_mul, inv', qS]
    have h1 := uS_mul_inv connF
    linear_combination (dS s (uS connF) * (uS connF)⁻¹) * Hm_inv
      + (dS s Hm⁻¹ * Hm) * h1 + dInv
  rw [G' i hi, e, map_sub, sub_sub_cancel_left, dS_Hm, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

private theorem w0 : coeff 0 (wS coequal.left) = 1 := by
  rw [coeff_wS, pairedW]; simp [uA_zero]

private theorem log_rx (s : ℕ+) (hs : (s : ℕ) ≤ 11) (i : ℕ) (hi : i ≤ 10) :
    ∑ t ∈ Finset.range (11 - (s : ℕ) + 1), coequal.rx i (s + t) * coeff t (wS coequal.left)
      = if (s : ℕ) ≤ i then -(-1) ^ (s : ℕ) * coeff (i - s) Hm⁻¹ else 0 := by
  rw [← qdiff s i hi]
  refine Eq.trans ?_ (coequal.log_row s hs (i := i) (by omega)).symm
  rw [← Finset.sum_range_reflect (fun a => ent coequal.xM i a * coeff (11 - s - a) (wS
      coequal.left))]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  rw [Coequal.rx, show 11 - (s + t) = 11 - (s : ℕ) + 1 - 1 - t by omega,
    show 11 - (s : ℕ) - (11 - (s : ℕ) + 1 - 1 - t) = t by omega]

/-- `[X]` is lower triangular on the rows `≤ 10`. -/
private theorem upper {i j : ℕ} (hi : i ≤ 10) (hij : i < j) : coequal.rx i j = 0 := by
  have key : ∀ k s, 11 < s + k → i < s → coequal.rx i s = 0 := by
    intro k
    induction k with
    | zero => exact fun s hs _ => coequal.rx_top i (by omega)
    | succ k ih =>
      intro s hs his
      rcases Nat.lt_or_ge s 11 with h11 | h11
      swap
      · exact coequal.rx_top i h11
      have e := log_rx ⟨s, by omega⟩ (show s ≤ 11 by omega) i hi
      change ∑ t ∈ Finset.range (11 - s + 1), coequal.rx i (s + t) * coeff t (wS coequal.left)
        = if s ≤ i then _ else 0 at e
      rw [ite_eq_right (show ¬ s ≤ i by omega), Finset.sum_eq_single 0] at e
      · rwa [w0, mul_one, Nat.add_zero] at e
      · intro t _ ht0
        rw [ih (s + t) (by omega) (by omega), zero_mul]
      · exact fun c => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) c
  exact key 12 j (by omega) hij

private theorem diag (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ 10) : coequal.rx i i = -(-1) ^ i := by
  have e := log_rx ⟨i, h1⟩ (show i ≤ 11 by omega) i hi
  change ∑ t ∈ Finset.range (11 - i + 1), coequal.rx i (i + t) * coeff t (wS coequal.left)
    = if i ≤ i then -(-1) ^ i * coeff (i - i) Hm⁻¹ else 0 at e
  rw [ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_inv, cc_Hm, inv_one, mul_one, Finset.sum_eq_single 0] at e
  · rwa [w0, mul_one, Nat.add_zero] at e
  · intro t _ ht0
    rw [upper hi (by omega), zero_mul]
  · exact fun c => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) c

private theorem uF1 : uA connF 1 = -hK 1 := by
  have h : vA connF 1 = 0 := (isInput_uA connF).test 1 (by rw [boundaryX_F]; decide)
    (by rw [spanF]; decide)
  rw [vA, heat, Finset.sum_range_succ, Finset.sum_range_one, uA_zero, mul_one,
    Nat.sub_self, show hK 0 = 1 by rw [hK, hPos_zero, map_one], one_mul, Nat.sub_zero] at h
  linear_combination h

private theorem w1 : coeff 1 (wS coequal.left) = -hK 1 := by
  have h0 : uA (isConnectedSkew_rotate connF) 1 = 0 := by
    refine (isInput_uA _).support 1 fun h => ?_
    rw [boundaryY, Finset.mem_filter, wordY_rotate connF (by rw [spanF]; decide), spanF] at h
    exact absurd h.2 (by decide)
  change coeff 1 (wS connF) = _
  rw [coeff_wS, pairedW, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.sub_zero, uA_zero]
  rw [h0, mul_zero, zero_add, mul_one, uF1]

private theorem coeff1_inv : coeff 1 Hm⁻¹ = hK 1 := by
  have h := congrArg (coeff 1) Hm_inv
  have m1 : coeff 1 Hm = -hK 1 := by
    rw [Hm, PowerSeries.coeff_rescale, pow_one, hS, PowerSeries.coeff_mk, neg_one_mul]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_one,
    ite_eq_right one_ne_zero] at h
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [cc_Hm, PowerSeries.constantCoeff_inv, cc_Hm, inv_one, m1, one_mul, mul_one] at h
  linear_combination h

/-- The diagonal below the main one vanishes at odd rows. -/
private theorem sub_diag (i : ℕ) (odd : Odd i) (h3 : 3 ≤ i) (hi : i ≤ 11) :
    coequal.rx i (i - 1) = 0 := by
  -- the first row, at the column `N`
  have first : coequal.rx 1 0 = 0 := by
    have col : ∀ j : ℕ+, (j : ℕ) ≤ 11 → ent coequal.dQ 1 j
        = coeff 1 (qS connG j) - coeff 1 (qS connF j) := by
      intro j hj
      have c : ∀ {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = 11),
          qM hA hN ⟨1, by omega⟩ ⟨j, by omega⟩ = coeff 1 (qS hA j) := by
        intro A hA hN
        have := congrFun (qM_mulVec_eVec hA hN j) ⟨1, by omega⟩
        rwa [eVec_eq_single ⟨j, by omega⟩, mulVec_single_one] at this
      rw [ent_of_lt _ (by omega) (by omega), Coequal.dQ, Matrix.sub_apply, c, c]
    have heat0 : ∑ j : Fin 12, coequal.dQ 1 j * hK j = 0 := by
      have : coequal.dQ *ᵥ vec 11 hS = 0 := by
        rw [Coequal.dQ, sub_mulVec, qM_mulVec_hS, qM_mulVec_hS, sub_self]
      have := congrFun this 1
      simpa [mulVec, dotProduct, vec, hS] using this
    have d0 : coequal.dQ 1 0 = -hK 1 := by
      rw [Fin.sum_univ_succ, Finset.sum_eq_single 0] at heat0
      · have d1 : coequal.dQ 1 (Fin.succ 0) = 1 := by
          have := col 1 (by decide)
          rw [ent_of_lt _ (by decide) (by decide), qdiff 1 1 (by omega)] at this
          have c1 : coeff 0 Hm⁻¹ = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, cc_Hm,
              inv_one]
          refine this.trans ?_
          change -(-1 : HField) ^ 1 * coeff 0 Hm⁻¹ = 1
          rw [c1, pow_one, neg_neg, one_mul]
        rw [d1, one_mul] at heat0
        have e0 : hK ((0 : Fin 12) : ℕ) = 1 := by
          rw [Fin.val_zero, hK, hPos_zero, map_one]
        have e1 : hK ((Fin.succ (0 : Fin 11)) : ℕ) = hK 1 := rfl
        rw [e0, e1, mul_one] at heat0
        linear_combination heat0
      · intro j _ hj
        have jv : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun c => hj (Fin.ext c)
        have q : coeff 1 (qS connG ⟨j + 1, Nat.succ_pos _⟩)
            - coeff 1 (qS connF ⟨j + 1, Nat.succ_pos _⟩) = 0 :=
          (qdiff _ 1 (by omega)).trans (ite_eq_right (by
            change ¬ (j : ℕ) + 1 ≤ 1; omega))
        have z : coequal.dQ 1 j.succ = 0 := by
          have := (col ⟨j + 1, Nat.succ_pos _⟩ (show (j : ℕ) + 1 ≤ 11 by omega)).trans q
          change ent coequal.dQ 1 ((j : ℕ) + 1) = 0 at this
          rw [ent_of_lt _ (by omega) (show (j : ℕ) + 1 < 11 + 1 by omega)] at this
          exact this
        rw [z, zero_mul]
      · exact fun c => absurd (Finset.mem_univ _) c
    have e := congrArg (fun M => ent M 1 0) coequal.xM_mul_hankelW
    rw [ent_of_lt _ (by decide) (by decide), ent_of_lt _ (by decide) (by decide), mul_apply] at e
    have term : ∀ a : Fin 12, coequal.xM ⟨1, by decide⟩ a
        * hankelW 11 (wS coequal.left) a ⟨0, by decide⟩
          = coequal.rx 1 (11 - a) * coeff (11 - a) (wS coequal.left) := by
      intro a
      have := a.isLt
      rw [Coequal.rx, show 11 - (11 - (a : ℕ)) = a by omega, ent_of_lt _ (by omega) this]
      congr 1
      simp [hankelW, toep]
    rw [Finset.sum_congr rfl fun a _ => term a,
      Fin.sum_univ_eq_sum_range (fun a => coequal.rx 1 (11 - a)
        * coeff (11 - a) (wS coequal.left)) 12,
      Finset.sum_range_reflect (fun t => coequal.rx 1 t * coeff t (wS coequal.left)) 12,
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, zero_add] at e
    swap
    · intro t _
      rw [upper (by omega) (by omega), zero_mul]
    rw [zero_add, w0, mul_one, diag 1 le_rfl (by omega), w1, pow_one, neg_neg, one_mul] at e
    have d0' : coequal.dQ ⟨1, by decide⟩ ⟨0, by decide⟩ = -hK 1 := d0
    rw [d0'] at e
    linear_combination e
  rcases hi.lt_or_eq with h | h
  swap
  · subst h
    have : coequal.rx 11 10 = -coequal.rx 1 0 := by
      unfold Coequal.rx
      exact coequal.ent_skew _ _
    change coequal.rx 11 10 = 0
    rw [this, first, neg_zero]
  have hi10 : i ≤ 10 := by omega
  have e := log_rx ⟨i - 1, by omega⟩ (show i - 1 ≤ 11 by omega) i hi10
  change ∑ t ∈ Finset.range (11 - (i - 1) + 1),
      coequal.rx i (i - 1 + t) * coeff t (wS coequal.left)
    = if i - 1 ≤ i then -(-1) ^ (i - 1) * coeff (i - (i - 1)) Hm⁻¹ else 0 at e
  have even : Even (i - 1) := Nat.Odd.sub_odd odd odd_one
  rw [ite_eq_left (Nat.sub_le _ _), even.neg_one_pow, show i - (i - 1) = 1 by omega, coeff1_inv,
    show 11 - (i - 1) + 1 = (11 - i) + 1 + 1 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero, zero_add] at e
  swap
  · intro t _
    rw [upper hi10 (by omega), zero_mul]
  rw [zero_add, Nat.add_zero, show i - 1 + 1 = i by omega, w0, mul_one, w1,
    diag i (by omega) hi10, odd.neg_one_pow] at e
  linear_combination e

/-! ## The leading data -/

/-- The leading cycle on `ℤ / 2`. -/
noncomputable def B : ZMod 2 → HField := fun x => if x = 0 then -1 else 1

private theorem B_cast (i : ℕ) : -(-1 : HField) ^ i = B i := by
  unfold B
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, ite_eq_left (by
      rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.mp h)]
  · rw [h.neg_one_pow, ite_eq_right (by
      rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr h), neg_neg]

private theorem reach : coequal.ReachLE 0 := by
  intro i m hi hm h
  have := upper (i := i) (j := 11 - m) (by omega) (by omega)
  rwa [Coequal.rx, show 11 - (11 - m) = m by omega] at this

private theorem neg_one_ne_one' : (-1 : HField) ≠ 1 := fun h => by
  have : (2 : HField) = 0 := by linear_combination -h
  exact two_ne_zero this

theorem leadingCycle : LeadingCycle coequal 0 2 1 2 B where
  reach := reach
  lt_step := by decide
  step_dvd := dvd_refl 2
  pos := by decide
  span_eq := by decide
  values i h1 hi _ := by rw [Nat.add_zero, diag i h1 (by omega), B_cast]
  blank k hk hk0 := by omega
  odd x := by
    have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases this x with rfl | rfl
    · simp [B]
    · simp [B]
  least t ht := by
    have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    refine (this t).resolve_right fun h => ?_
    have e := ht 0
    unfold B at e
    rw [h, zero_add, ite_eq_right one_ne_zero, ite_eq_left rfl] at e
    exact neg_one_ne_one' e.symm

/-- The lists `f_0 = B` and `f_1 = 0`. -/
noncomputable def g : ℕ → ZMod 2 → HField := fun u => if u = 0 then B else 0

theorem fullLists : FullLists coequal 0 2 1 g := by
  intro u hu i h1 h2 h3 _ hex
  interval_cases u
  · rw [Nat.add_zero, Nat.sub_zero, diag i h1 (by omega), B_cast, g, ite_eq_left rfl]
  · have odd : Odd i := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro c
      exact hex ⟨by decide, (ZMod.natCast_eq_zero_iff _ _).mpr c⟩
    have : 3 ≤ i := by
      obtain ⟨m, rfl⟩ := odd
      omega
    rw [Nat.add_zero, sub_diag i odd this (by omega), g, ite_eq_right one_ne_zero, Pi.zero_apply]

theorem growth : Growth g 0 1 2 0 (fun _ => 2) where
  base := rfl
  top := rfl
  dvd_next i hi := absurd hi (Nat.not_lt_zero i)
  keeps i hi := absurd hi (Nat.not_lt_zero i)
  least i hi := absurd hi (Nat.not_lt_zero i)

theorem itemOf : ItemOf F 4 5 I where
  connected := connI
  span_eq := spanI
  one_le := by decide
  cut_left := ⟨by rw [spanF]; decide, by
    unfold heightB wordHeight
    decide⟩
  cut_right := ⟨by rw [spanF]; decide, by
    unfold heightB wordHeight
    decide⟩
  wordX_eq := by decide
  wordY_eq := by decide

theorem positive : IsPositiveItem (wordX F) (wordY F) 4 (4 + 5) where
  one_le := by decide
  lt := by decide
  cut := by unfold wordHeight; decide
  ret := by unfold wordHeight; decide
  above k h1 h2 := by
    interval_cases k <;> (unfold wordHeight; decide)

/-- **Non-vacuity of `lem:proper-alignment`**: all hypotheses of
`LeadingCycle.proper_alignment_growth` hold together, with `b = 2` and an item of width
`5 > b + c`. -/
theorem hypotheses_consistent :
    ∃ (N a l e b c d n : ℕ) (F G A : Diagram) (h : Coequal F G N) (B : ZMod d → HField)
      (g : ℕ → ZMod b → HField) (D : ℕ → ℕ),
      LeadingCycle h e b c d B ∧ FullLists h e b c g ∧ Growth g e c d n D ∧ (N : ZMod b) = c ∧
        ItemOf F a l A ∧ IsPositiveItem (wordX F) (wordY F) a (a + l) ∧ b + c < l ∧ 1 < b :=
  ⟨11, 4, 5, 0, 2, 1, 2, 0, F, G, I, coequal, B, g, fun _ => 2, leadingCycle, fullLists, growth,
    by decide, itemOf, positive, by decide, by decide⟩

end SkewExistenceAyb.AlignmentWitness
