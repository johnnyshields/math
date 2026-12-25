/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signed.Stops
import SkewExistenceAyb.ClockMeas.LowAngleWitness

/-!
# `eq:signed-inputs` and `eq:signed-end-data` from the grid

`subsec:signed-measure` and `subsec:signed-stops` of `shields-2026-skew-existence-ayb.tex`.  With
`A = N - w`, let `E` be the gcd of `G` with both exponents of every nonzero normalized entry of
total strictly between `A` and `A + G`.  Both parts of `eq:signed-inputs` hold for this `E`, so
`eq:signed-end-data` needs only the visible `G`-grid, the lag and `b ∣ E`.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
  SkewExistenceAyb.LagMarker SkewExistenceAyb.Signed

section Divisor

variable {K : Type*} [Field K]

open Classical in
/-- The divisor `E` measured after the grid on `G`. -/
noncomputable def foldDivisor (X : ℕ → ℕ → K) (A G : ℕ) : ℕ :=
  Nat.gcd G (((range (A + G) ×ˢ range (A + G)).filter
    fun q => A < q.1 + q.2 ∧ q.1 + q.2 < A + G ∧ X q.1 q.2 ≠ 0).gcd fun q => Nat.gcd q.1 q.2)

variable {X : ℕ → ℕ → K} {A G : ℕ}

theorem foldDivisor_dvd : foldDivisor X A G ∣ G := Nat.gcd_dvd_left _ _

theorem foldDivisor_dvd_entry {I J : ℕ} (lo : A < I + J) (hi : I + J < A + G) (ne : X I J ≠ 0) :
    foldDivisor X A G ∣ I ∧ foldDivisor X A G ∣ J := by
  classical
  have m : (I, J) ∈ (range (A + G) ×ˢ range (A + G)).filter
      fun q => A < q.1 + q.2 ∧ q.1 + q.2 < A + G ∧ X q.1 q.2 ≠ 0 := by
    rw [mem_filter, mem_product, mem_range, mem_range]
    exact ⟨⟨by omega, by omega⟩, lo, hi, ne⟩
  have d : foldDivisor X A G ∣ Nat.gcd I J :=
    (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd m)
  exact ⟨d.trans (Nat.gcd_dvd_left _ _), d.trans (Nat.gcd_dvd_right _ _)⟩

/-- A divisor of `G` on whose two axes all those entries lie divides `E`. -/
theorem dvd_foldDivisor {k : ℕ} (kG : k ∣ G)
    (grid : ∀ I J, A < I + J → I + J < A + G → X I J ≠ 0 → k ∣ I ∧ k ∣ J) :
    k ∣ foldDivisor X A G := by
  classical
  refine Nat.dvd_gcd kG (Finset.dvd_gcd fun q hq => ?_)
  obtain ⟨-, lo, hi, ne⟩ := mem_filter.1 hq
  exact Nat.dvd_gcd (grid _ _ lo hi ne).1 (grid _ _ lo hi ne).2

private theorem gcd_mem (H : AddSubgroup ℤ) {a b : ℕ} (ha : (a : ℤ) ∈ H) (hb : (b : ℤ) ∈ H) :
    (Nat.gcd a b : ℤ) ∈ H := by
  rw [Nat.gcd_eq_gcd_ab, mul_comm (a : ℤ), mul_comm (b : ℤ), ← smul_eq_mul, ← smul_eq_mul]
  exact add_mem (H.zsmul_mem ha _) (H.zsmul_mem hb _)

private theorem gcd_finset_mem (H : AddSubgroup ℤ) {ι : Type*} (f : ι → ℕ)
    (s : Finset ι) (hs : ∀ q ∈ s, (f q : ℤ) ∈ H) :
    ∀ g : ℕ, (g : ℤ) ∈ H → (Nat.gcd g (s.gcd f) : ℤ) ∈ H := by
  classical
  induction s using Finset.induction with
  | empty => intro g hg; simpa using hg
  | insert a s _ ih =>
    intro g hg
    rw [Finset.gcd_insert, gcd_eq_nat_gcd, ← Nat.gcd_assoc]
    exact ih (fun q hq => hs q (mem_insert_of_mem hq)) _ (gcd_mem H hg (hs a (mem_insert_self _ _)))

/-- **The `E`-periods below `E`.**  If every positive entry of total below `A + G` shifts the
lists of small enough grade individually (`eq:strict-shifts`), and the list `Y` has the period
`G`, then it has the period `E`.  `A = M + a` is divisible by `E`, and the counted entries have
both exponents at most `A`. -/
theorem fold_period {β : Type*} {E' : ℕ} (hE : E' = foldDivisor X A G) (EA : E' ∣ A)
    (box : ∀ I J, A < I + J → I + J < A + G → X I J ≠ 0 → I ≤ A ∧ J ≤ A)
    (skew : ∀ I J, X I J = -X J I) {Y : ℤ → β} {s : ℕ} (sE : s < E')
    (per : ∀ w, Y (w + G) = Y w)
    (shifts : ∀ u i, 0 < u → u + s < G → i ≤ A → X (A - i) (i + u) ≠ 0 →
      ∀ w, Y (w + (i + u : ℕ)) = Y w) :
    ∀ w, Y (w + E') = Y w := by
  classical
  let H : AddSubgroup ℤ :=
    { carrier := {t | ∀ w, Y (w + t) = Y w}
      zero_mem' := fun w => by rw [add_zero]
      add_mem' := fun {a b} ha hb w => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha w => by
        have := ha (w + -a)
        rwa [neg_add_cancel_right, eq_comm] at this }
  have EG : E' ∣ G := hE ▸ foldDivisor_dvd
  have second : ∀ I J, A < I + J → I + J < A + G → X I J ≠ 0 → (J : ℤ) ∈ H := by
    intro I J lo hi ne
    obtain ⟨IA, -⟩ := box I J lo hi ne
    have dv := foldDivisor_dvd_entry lo hi ne
    rw [← hE] at dv
    have du : E' ∣ I + J - A := Nat.dvd_sub (dv.1.add dv.2) EA
    have lt : I + J - A < G := by omega
    have room : I + J - A + E' ≤ G := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub EG du)
      omega
    have e : A - I + (I + J - A) = J := by omega
    have := shifts (I + J - A) (A - I) (by omega) (by omega) (by omega)
      (by rwa [e, show A - (A - I) = I by omega])
    rw [e] at this
    exact this
  have mem : (foldDivisor X A G : ℤ) ∈ H := by
    refine gcd_finset_mem H _ _ (fun q hq => ?_) G per
    obtain ⟨-, lo, hi, ne⟩ := mem_filter.1 hq
    have ne' : X q.2 q.1 ≠ 0 := fun z => ne (by rw [skew, z, neg_zero])
    exact gcd_mem H (second q.2 q.1 (by omega) (by omega) ne') (second q.1 q.2 lo hi ne)
  rw [← hE] at mem
  exact mem

end Divisor

variable {F G : Diagram} {N D w : ℕ}

private theorem substXY_row_zero (h : Coequal F G N) (φ : PowerSeries HField) (q : ℕ) :
    substXY φ (ent h.xM) 0 q = 0 := by
  unfold substXY
  refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
  obtain rfl : a = 0 := by
    have := mem_range.mp ha
    omega
  rw [h.ent_skew, ent_column_zero, neg_zero, mul_zero]

/-- **`eq:signed-end-data` from the grid.**  `G' ∣ D` and `G' ∣ A`, `A = N - w`; the normalized
entries of total at most `N` are on both `G'`-axes; `b ∣ E = foldDivisor`.  Then `b ∣ D`,
`D + b ≤ d`, the change of variable is trivial through `b - 1`, the rows `D + j` vanish, and the
two end pieces are coequal with ratio one below `z^b`. -/
theorem signed_end_data_of_grid (h : Coequal F G N) {b G' d p : ℕ} (hD : 0 < D) (hG : G' ∣ D)
    (GA : G' ∣ N - w) {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : PowerSeries.coeff 1 φ = 1)
    (bE : b ∣ foldDivisor (substXY φ (ent h.xM)) (N - w) G') (Dd : D + G' ≤ d) (dp : d ≤ 2 * p)
    (wb : w < b)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (grid : ∀ p q, p + q ≤ N → substXY φ (ent h.xM) p q ≠ 0 → G' ∣ p ∧ G' ∣ q)
    (input : substXY φ (ent h.xM) D (N - (D + w)) ≠ 0)
    (last : ∀ a < N - (D + w), substXY φ (ent h.xM) D a = 0) :
    b ∣ D ∧ D + b ≤ d ∧ (∀ t, 2 ≤ t → t ≤ b → PowerSeries.coeff t φ = 0) ∧
      (∀ j, 0 < j → j < b →
        ent h.xM D (N - (D + w) + j) = 0 ∧ ∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
      EndData F G N D w ∧
      ∃ (P Zs : Diagram) (C : CapData F G P Zs N D w),
        Coequal P (rotate Zs) (D + w) ∧
        (∀ j < b, uA (isConnectedSkew_rotate C.right) j = uA C.left j) ∧
        labels P D w = labels F (N - w) w ∧ labels (rotate Zs) 0 w = labels F 0 w ∧
        labels F D w ∩ labels G D w = labels F (N - w) w ∧
        labels F (N - (D + w)) w ∪ labels G (N - (D + w)) w = labels F 0 w := by
  set E := foldDivisor (substXY φ (ent h.xM)) (N - w) G' with hE
  have EG : E ∣ G' := foldDivisor_dvd
  have G0 : 0 < G' := Nat.pos_of_dvd_of_pos hG hD
  have GD : G' ≤ D := Nat.le_of_dvd hD hG
  have b0 : 0 < b := by omega
  have bG : b ≤ G' := Nat.le_of_dvd G0 (bE.trans EG)
  have mN : D + w < N := by
    by_contra c
    apply input
    rw [show N - (D + w) = 0 by omega]
    unfold substXY
    refine sum_eq_zero fun a _ => sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [show q = 0 by omega, ent_column_zero, mul_zero]
  have nd : ∀ j, 0 < j → j < b → ¬G' ∣ D + j := fun j j0 jb c =>
    absurd (Nat.le_of_dvd j0 ((Nat.dvd_add_right hG).1 c)) (by omega)
  have zero : ∀ p q, p + q ≤ N → ¬G' ∣ p → substXY φ (ent h.xM) p q = 0 := fun p q c np => by
    by_contra ne0
    exact np (grid p q c ne0).1
  refine signed_end_data h (E := E) (G' := G') (d := d) (p := p) hD hG bE EG Dd dp wb low ne h0 h1
    ?_ ?_ last ?_ ?_ ?_
  · intro i c Di ib ic cN
    refine zero _ _ (by omega) fun d => ?_
    have := nd (i - D) (by omega) (by omega)
    rw [show D + (i - D) = i by omega] at this
    exact this d
  · unfold xList
    rwa [show N - w - (N - w - D) = D by omega, Nat.add_zero,
      show N - w - D = N - (D + w) by omega]
  · intro y a c e
    refine zero _ _ (by omega) fun q => ?_
    have := nd (y - D) (by omega) (by omega)
    rw [show D + (y - D) = y by omega] at this
    exact this ((Nat.dvd_add_left hG).1 q)
  · intro i u u0 uG _ nz
    unfold xList at nz
    have iA : i ≤ N - w := by
      by_contra c
      rw [show N - w - i = 0 by omega] at nz
      exact nz (substXY_row_zero h φ _)
    exact (foldDivisor_dvd_entry (by omega) (by omega) nz).2
  · intro u u0 uE
    by_contra nz
    unfold xList at nz
    rw [show N - w - (N - w - D) = D by omega] at nz
    have uG : u < G' := uE.trans_le (Nat.le_of_dvd G0 EG)
    have d := (foldDivisor_dvd_entry (X := substXY φ (ent h.xM)) (A := N - w) (G := G')
      (by omega) (by omega) nz).2
    rw [← hE] at d
    have dA : E ∣ N - w - D := Nat.dvd_sub (EG.trans GA) (EG.trans hG)
    exact absurd (Nat.le_of_dvd u0 ((Nat.dvd_add_right dA).1 d)) (by omega)

/-- All hypotheses of `signed_end_data_of_grid` hold together: span `7`, `D = b = G = 2`,
`w = 1`, `d = 4`, `p = 2`, identity substitution. -/
theorem signed_end_data_of_grid_witness : ∃ (F : Diagram) (h : Coequal F (rotate F) 7),
    (∀ i < 2, uA h.left i = uA h.right i) ∧ uA h.left 2 ≠ uA h.right 2 ∧
    2 ∣ foldDivisor (substXY PowerSeries.X (ent h.xM)) (7 - 1) 2 ∧
    (∀ p q, p + q ≤ 7 → substXY PowerSeries.X (ent h.xM) p q ≠ 0 → 2 ∣ p ∧ 2 ∣ q) ∧
    substXY PowerSeries.X (ent h.xM) 2 (7 - (2 + 1)) ≠ 0 ∧
    (∀ a < 7 - (2 + 1), substXY PowerSeries.X (ent h.xM) 2 a = 0) := by
  obtain ⟨F, h, low, ne, grid, input, last⟩ := low_angle_witness
  refine ⟨F, h, low, ne, dvd_foldDivisor dvd_rfl fun I J _ hi nz => grid I J (by omega) nz, ?_,
    input, last⟩
  exact fun p q c nz => grid p q (by omega) nz

end SkewExistenceAyb.ClockMeas
