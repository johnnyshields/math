/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Assembly
import SkewExistenceAyb.WideHigh.Rows
import SkewExistenceAyb.WideCross.Rows
import SkewExistenceAyb.Boundary.PrincipalPrefix

/-!
# The growth chain: items of any width at any displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:physical-growth`, `subsec:full-read`,
`subsec:empty-colors`.

* `wide_stationary_any`: stationary private labels from the data of the growth step.
* `fullReading_wide`: `FullReadingStatement`.
* `full_wide`: the two cases `m = N` of `sec:consequences`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewExistenceAyb.Top
  SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements SkewExistenceAyb.Wide Finset
open PowerSeries (coeff)

/-- The inverse of a series whose coefficients vanish below `q` and on `(q, q+g)`. -/
private theorem coeff_inv_gap {r : PowerSeries HField} {q g : ℕ} (gq : g ≤ q)
    (one : PowerSeries.constantCoeff r = 1) (low : ∀ i, 0 < i → i < q → coeff i r = 0)
    (gap : ∀ s, 0 < s → s < g → coeff (q + s) r = 0) {s : ℕ} (s0 : 0 < s) (sg : s < g) :
    coeff (q + s) r⁻¹ = 0 := by
  have prod : r * r⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [one]; exact one_ne_zero)
  have r0 : coeff 0 r = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, one]
  have only : ∀ n, 0 < n → (∀ ij ∈ antidiagonal n, ij.1 ≠ 0 → coeff ij.1 r * coeff ij.2 r⁻¹ = 0)
      → coeff n r⁻¹ = 0 := by
    intro n n0 others
    have c := congrArg (coeff n) prod
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right n0.ne',
      sum_eq_single (0, n)] at c
    · rwa [r0, one_mul] at c
    · intro ij hij ne
      refine others ij hij fun z => ne ?_
      have := mem_antidiagonal.1 hij
      exact Prod.ext z (by omega)
    · exact fun c => absurd (mem_antidiagonal.2 (zero_add n)) c
  have below : ∀ n, 0 < n → n < q → coeff n r⁻¹ = 0 := by
    intro n n0 nq
    refine only n n0 fun ij hij ne => ?_
    have := mem_antidiagonal.1 hij
    rw [low ij.1 (Nat.pos_of_ne_zero ne) (by omega), zero_mul]
  refine only (q + s) (by omega) fun ij hij ne => ?_
  have e := mem_antidiagonal.1 hij
  rcases lt_or_ge ij.1 q with c | c
  · rw [low ij.1 (Nat.pos_of_ne_zero ne) c, zero_mul]
  rcases Nat.eq_zero_or_pos ij.2 with z | z
  · rw [show ij.1 = q + s by omega, gap s s0 sg, zero_mul]
  · rw [below ij.2 z (by omega), mul_zero]

/-- **Stationary private labels** (`subsec:empty-colors`), items of any width at any
displacement, from the data of the growth step. -/
theorem wide_stationary_any {N g q M d H : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField}
    {B₀ : ZMod d → HField} [NeZero d] [NeZero g] {h : Coequal A B N}
    (L : FullDiagonal.Lists h.turn H g Φ) (C : FullDiagonal.Chain H d g B₀ Φ) (g2 : 2 ≤ g)
    (M2 : 2 ≤ M) (NM : N = M * g) (gq : g ∣ q) (room : q + 4 * g ≤ N) (site : ActiveFirst h q)
    {P : ℕ} (hPq : P ∣ q) (grid : ∀ i ≤ N, h.diagK i ≠ 0 → P ∣ i) (gP : g ≤ P)
    (sig : ∀ s, 0 < s → s < g → PowerSeries.coeff (q + s) h.ratio = 0 ∧
      PowerSeries.coeff (q + s) h.rot.ratio = 0) : StationaryPrivate A g := by
  have g0 : 0 < g := by omega
  have gleq : g ≤ q := Nat.le_of_dvd site.pos gq
  have two : 2 * g ≤ N := by rw [NM]; exact Nat.mul_le_mul_right _ M2
  have dvdN : g ∣ N := ⟨M, by rw [NM, mul_comm]⟩
  obtain ⟨Φ', -, L', C', odd⟩ := exists_reflected L C two dvdN
  -- the companion pair has the same site
  have lower := site.lower
  have site' : ActiveFirst (companionPair h) q := by
    refine ⟨fun i j ij jN => ?_, site.pos, fun i iq => ?_, ?_⟩
    · rw [companion_xM h]
      exact lower i j ij jN
    · unfold Coequal.diagK
      rw [companion_xM h]
      exact site.first i iq
    · unfold Coequal.diagK
      rw [companion_xM h]
      exact site.active
  have grid' : ∀ i ≤ N, (companionPair h).diagK i ≠ 0 → P ∣ i := fun i hi c => by
    refine grid i hi fun z => c ?_
    unfold Coequal.diagK at z ⊢
    rwa [companion_xM h]
  have c : ∀ {E : Diagram} (hE : IsConnectedSkew E), PowerSeries.constantCoeff (uS hE) ≠ 0 :=
    fun hE => by
      rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
      exact one_ne_zero
  have flip : ∀ a b : PowerSeries HField, PowerSeries.constantCoeff a ≠ 0 →
      PowerSeries.constantCoeff b ≠ 0 → PowerSeries.constantCoeff (b * a⁻¹) ≠ 0 →
      a * b⁻¹ = (b * a⁻¹)⁻¹ := fun a b ha hb hab => by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hab,
      show a * b⁻¹ * (b * a⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ring,
      PowerSeries.mul_inv_cancel _ ha, PowerSeries.mul_inv_cancel _ hb, one_mul]
  have unit : ∀ {r : PowerSeries HField}, PowerSeries.constantCoeff r = 1 →
      PowerSeries.constantCoeff r ≠ 0 := fun e => by rw [e]; exact one_ne_zero
  have r1 : (companionPair h).ratio = h.rot.ratio⁻¹ :=
    flip _ _ (c _) (c _) (unit (ActiveFirst.constantCoeff_ratio h.rot))
  have r2 : (companionPair h).rot.ratio = h.ratio⁻¹ := by
    change uS (isConnectedSkew_rotate (isConnectedSkew_rotate h.left))
        * (uS (isConnectedSkew_rotate (isConnectedSkew_rotate h.right)))⁻¹
      = (uS h.right * (uS h.left)⁻¹)⁻¹
    rw [rotate_rotate_uS h.left, rotate_rotate_uS h.right]
    exact flip _ _ (c _) (c _) (unit (ActiveFirst.constantCoeff_ratio h))
  have s1 : ∀ s, 0 < s → s < g → PowerSeries.coeff (q + s) (companionPair h).ratio = 0 := by
    intro s s0 sg
    rw [r1]
    exact coeff_inv_gap gleq (ActiveFirst.constantCoeff_ratio h.rot)
      (fun i i0 iq => site.rot.coeff_ratio_low i0 iq) (fun t t0 tg => (sig t t0 tg).2) s0 sg
  have s2 : ∀ s, 0 < s → s < g → PowerSeries.coeff (q + s) (companionPair h).rot.ratio = 0 := by
    intro s s0 sg
    rw [r2]
    exact coeff_inv_gap gleq (ActiveFirst.constantCoeff_ratio h)
      (fun i i0 iq => site.coeff_ratio_low i0 iq) (fun t t0 tg => (sig t t0 tg).1) s0 sg
  obtain ⟨L₀, gL, LN, cutL, words, cq, cq1⟩ :=
    Cut.exists_shift site hPq grid g0 gP fun s s0 sg => (sig s s0 sg).1
  obtain ⟨L₁, gL', LN', cutL', words', cq', cq1'⟩ :=
    Cut.exists_shift site.rot hPq
      (fun i hi c => grid i hi (by rwa [h.diagK_rot, neg_ne_zero] at c)) g0 gP
      fun s s0 sg => (sig s s0 sg).2
  obtain ⟨L₂, gL2, LN2, cutL2, words2, cq2, cq21⟩ :=
    Cut.exists_shift site' hPq grid' g0 gP s1
  obtain ⟨L₃, gL3, LN3, cutL3, words3, cq3, cq31⟩ :=
    Cut.exists_shift site'.rot hPq
      (fun i hi c => grid' i hi (by rwa [(companionPair h).diagK_rot, neg_ne_zero] at c)) g0 gP s2
  have E : Wide.Setting h.turn H g q M d Φ' B₀ :=
    { lists := L'
      chain := C'
      two := g2
      cells := M2
      span := NM
      pos := site.pos
      dvd := gq
      room := room
      rep := ⟨L₀, gL, LN, cutL, words, cq, cq1⟩
      turned := ⟨L₁, gL', LN', cutL', words', cq', cq1'⟩ }
  have E' : Wide.Setting (WideHigh.swapped h.turn) H g q M d (fun u z => -Φ' u z)
      (fun i => -B₀ i) :=
    { lists := WideHigh.lists_swapped L'
      chain := chain_neg C'
      two := g2
      cells := M2
      span := NM
      pos := site.pos
      dvd := gq
      room := room
      rep := ⟨L₂, gL2, LN2, cutL2, words2, cq2, cq21⟩
      turned := ⟨L₃, gL3, LN3, cutL3, words3, cq3, cq31⟩ }
  exact WideHigh.stationaryPrivate E E' odd

/-- **`FullReadingStatement`**. -/
theorem fullReading_wide : FullReadingStatement := by
  intro N FM EB F B pair h n q t D q₀ lose data hint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have nN := data.nN
  have hmin : ∀ i < q, diagList (ent h.xM) N i = 0 := fun i hi => by
    unfold diagList
    split_ifs
    exacts [data.minX i hi, rfl]
  have hdiag : ∀ (X : ℕ → ℕ → HField) (k i : ℕ), i ≤ k → X i (k - i) ≠ 0 →
      diagList X k i ≠ 0 := fun X k i hi hx => by
    rw [diagList, ite_eq_left hi]
    exact hx
  have hqN0 : q ≤ N := by have := data.double; omega
  have htn0 : t ≤ n := by
    by_contra c
    have zero : ∀ (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField), (∀ i, M i 0 = 0) →
        ∀ i, ent M i 0 = 0 := fun M hM i => by
      unfold SkewExistenceAyb.ent
      split_ifs
      exacts [hM _, rfl]
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    exact zero _ h.turn.xM_zero_col t
  obtain ⟨φ, p, d, g, sig, h0, h1, hg, hdg, hgp, hpq, -, stable_g, -, -, hY, -, G₀, T⟩ :=
    h.stable_data_ratio (n := n) (q := q) data.nN data.vX data.vY
      (hdiag _ _ _ hqN0 data.activeX) hmin
      ⟨t, data.order, hdiag _ _ _ htn0 data.activeY⟩ hint
  have hr : ∀ i j, i + j + (N - n) < N → ent h.turn.xM i j = 0 := fun i j c =>
    data.vY i j (by omega) (by omega) (by omega)
  have hd0 : 0 < d := by exact_mod_cast T.d_pos
  have hHd : N - n < d := by exact_mod_cast T.H_lt
  have hp0 : 0 < p := by exact_mod_cast T.p_pos
  have hpN : p ∣ N := Int.natCast_dvd_natCast.1 T.p_dvd_N
  have hgN : g ∣ N := hgp.trans hpN
  have h3g : 3 * g ≤ N := by
    have le : g ≤ p := Nat.le_of_dvd hp0 hgp
    have pq : (p : ℤ) ≤ q := T.p_le_q
    have room := T.room
    omega
  have hN0 : 0 < N := by omega
  set y := yList h φ (N - n) with hy
  have vX' : ∀ i j, i + j < N → ent h.xM i j = 0 := fun i j c' =>
    data.vX i j (by omega) (by omega) c'
  obtain ⟨skA, skB, hE⟩ := h.lowest_data le_rfl data.nN data.vX data.vY
  have castL : ∀ (f : ℕ → HField) (i : ℕ), intList f i = f i := fun f i => by
    rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
  have hsupp : Function.support (intList (diagList (ent h.xM) N))
      = Function.support (xList h φ 0) := by
    have key : ∀ i : ℤ, xList h φ 0 i = -intList (diagList (ent h.xM) N) i := by
      intro i
      by_cases c' : 0 ≤ i ∧ i ≤ N
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le c'.1
        have hm : m ≤ N := by omega
        rw [castL, xList, ite_eq_left (by omega), show ((N : ℤ) - m).toNat = N - m by omega,
          show ((m : ℤ) + ((0 : ℕ) : ℤ)).toNat = m by omega,
          substXY_diag h0 h1 vX' (by omega), h.ent_skew, diagList, ite_eq_left hm]
      · have : intList (diagList (ent h.xM) N) i = 0 := by
          by_contra c''
          have a1 := skA.pos i c''
          have a2 := skA.lt i c''
          omega
        rw [this, neg_zero, xList, ite_eq_right (by omega)]
    ext i
    rw [Function.mem_support, Function.mem_support, key, neg_ne_zero]
  have hA : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) N)))
      = AddSubgroup.zmultiples (p : ℤ) := by rw [hsupp]; exact T.x_zero_gen
  have grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i := fun i hi c => by
    have h2 : (i : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := by
      rw [← hA]
      refine AddSubgroup.subset_closure ?_
      rw [h.diagK_eq_diagList hi] at c
      rwa [Function.mem_support, castL]
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 h2)
  -- the leading profile is not constant
  have d2 : 2 ≤ d := by
    by_contra c
    have d1 : d = 1 := by omega
    have per : Function.Periodic G₀ 1 := by
      have := T.G_periodic
      rwa [d1, Nat.cast_one] at this
    have G00 : ∀ z : ℤ, G₀ z = 0 := fun z => by
      have h1 := per.int_mul z 0
      simp only [Int.cast_id, mul_one, zero_add] at h1
      rw [h1]
      exact T.G_blank 0 le_rfl (by positivity)
    -- an active entry of the opposite diagonal below the first period
    have vY' : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j c' => by
      have := data.nN
      exact data.vY i j (by omega) (by omega) c'
    have htn : t ≤ n := by
      by_contra c'
      refine data.activeY ?_
      rw [show n - t = 0 by omega]
      unfold SkewExistenceAyb.ent
      split_ifs with e
      · exact h.turn.xM_zero_col _
      · rfl
    have hqN : q ≤ N := by
      have := data.double
      omega
    have natL : ∀ (f : ℕ → HField) (i : ℤ), intList f i ≠ 0 →
        ∃ m : ℕ, (m : ℤ) = i ∧ f m ≠ 0 := fun f i hi => by
      unfold intList at hi
      split_ifs at hi with c'
      · exact ⟨i.toNat, by omega, hi⟩
      · exact absurd rfl hi
    have haq : intList (diagList (ent h.xM) N) q ≠ 0 := by
      rw [castL, diagList, ite_eq_left hqN]
      exact data.activeX
    have hbt : intList (diagList (ent h.turn.xM) n) t ≠ 0 := by
      rw [castL, diagList, ite_eq_left htn]
      exact data.activeY
    have ht0 : 0 < t := by
      have := skB.pos t hbt
      omega
    have hq₀ : (0 : ℤ) < q₀ := by
      have : (t : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) := by
        rw [← data.gcdY]
        exact AddSubgroup.subset_closure hbt
      have dv := Int.mem_zmultiples_iff.1 this
      rcases Nat.eq_zero_or_pos q₀ with c' | c'
      · rw [c', Nat.cast_zero, zero_dvd_iff] at dv
        omega
      · exact_mod_cast c'
    obtain ⟨B1, l, -, -, -, -, -, -, hlp, -, -, htl, -⟩ :=
      lowest_profile skA skB hE le_rfl (by exact_mod_cast data.nN) (p := (p : ℤ))
        (by exact_mod_cast hp0) hq₀ hA data.gcdY haq
        (fun x hx => by
          obtain ⟨m, rfl, hm⟩ := natL _ x hx
          refine Int.ofNat_le.2 (not_lt.1 fun c' => hm ?_)
          unfold diagList
          split_ifs
          exacts [data.minX m c', rfl])
        hbt
        (fun z hz => by
          obtain ⟨m, rfl, hm⟩ := natL _ z hz
          refine Int.ofNat_le.2 (not_lt.1 fun c' => hm ?_)
          unfold diagList
          split_ifs
          exacts [data.minY m c', rfl])
        (by exact_mod_cast data.order)
    have htp : t < p := by
      have := Int.le_of_dvd (by exact_mod_cast hp0) hlp
      omega
    -- that entry is read by the initial list
    have hy0 : y 0 ((N : ℤ) - t) = ent h.turn.xM t (n - t) := by
      have nN := data.nN
      rw [hy, yList, ite_eq_left (by omega), show ((N : ℤ) - ((N : ℤ) - t)).toNat = t by omega,
        show ((N : ℤ) - t + ((0 : ℕ) : ℤ) - ((N - n : ℕ) : ℤ)).toNat = n - t by omega,
        substXY_diag h0 h1 vY' (by omega)]
    refine data.activeY ?_
    rw [← hy0, T.y_zero _ (by omega) (by omega) (fun _ c' => ?_), G00, neg_zero]
    have c1 : (p : ℤ) ∣ t := by
      have := T.p_dvd_N.sub c'
      rwa [sub_sub_cancel] at this
    have := Int.le_of_dvd (by exact_mod_cast ht0) c1
    omega
  -- the least stable step
  classical
  have hex : ∃ δ : ℕ, d ∣ δ ∧ δ ∣ g ∧ StableStep y N (N - n) δ := ⟨g, hdg, dvd_rfl, stable_g⟩
  set g' := Nat.find hex with hg'
  obtain ⟨dg', g'g, st⟩ := Nat.find_spec hex
  have g'0 : 0 < g' := Nat.pos_of_dvd_of_pos g'g hg
  have : NeZero g' := ⟨g'0.ne'⟩
  have g'2 : 2 ≤ g' := le_trans d2 (Nat.le_of_dvd g'0 dg')
  have g'N : g' ∣ N := g'g.trans hgN
  have g'le : g' ≤ g := Nat.le_of_dvd hg g'g
  obtain ⟨M, hM⟩ := g'N
  have NM : N = M * g' := by rw [hM, mul_comm]
  have M2 : 2 ≤ M := by
    by_contra c
    have : M * g' ≤ 1 * g' := Nat.mul_le_mul_right _ (by omega)
    omega
  have least : ∀ δ, d ∣ δ → δ ∣ g' → StableStep y N (N - n) δ → δ = g' := by
    intro δ a b c
    exact le_antisymm (Nat.le_of_dvd g'0 b)
      (Nat.find_min' hex ⟨a, b.trans g'g, c⟩)
  -- the lists of the pair at the least stable step
  have g'p : (g' : ℤ) ∣ p := by exact_mod_cast g'g.trans hgp
  have : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨B₀, Φ, arms, pad, refl, hΦ0, odd, blank, perB, Hd, -⟩ :=
    profiles_of_stable h hr (by omega : N = n + (N - n))
      (fun a b ha hb c => hY a b ha hb (by omega)) st T dg' g'p (by omega)
  -- the growth chain
  have hNg : (N : ZMod g') = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨M, hM⟩
  have h3 : 3 * g' ≤ N := by omega
  -- a stable step of the profiles is a stable step of the lists
  have lists : ∀ δ : ℕ, d ∣ δ → ∀ hδ : δ ∣ g',
      (∀ w : ZMod g', ZMod.castHom hδ (ZMod δ) w = 0 → ∀ s, 0 < s → s < δ → ∀ z : ZMod g',
        (ZMod.castHom hδ (ZMod δ) z ≠ 0 ∨ s ≠ N - n) → Φ s (z + w) = Φ s z) → δ = g' := by
    intro δ hdδ hδ hpres
    refine least δ hdδ hδ fun v hv0 hvδ i hi hi0 hiN hiH => ?_
    have hδ0 : 0 < δ := by omega
    have δle : δ ≤ g' := Nat.le_of_dvd g'0 hδ
    have vg : v < g' := by omega
    -- a representative away from the ends
    have value : ∀ j : ℤ, 0 ≤ j → j ≤ N → j ≤ N + ((N - n : ℕ) : ℤ) - v →
        (v = N - n → ¬(δ : ℤ) ∣ j) → y v j = Φ v (-(j : ZMod g')) := by
      intro j j0 jN jH hj
      obtain ⟨j1, hj1⟩ : ∃ j1 : ℤ, j1 = j % g' + g' := ⟨_, rfl⟩
      have r0 := Int.emod_nonneg j (show (g' : ℤ) ≠ 0 by omega)
      have r1 := Int.emod_lt_of_pos j (show (0 : ℤ) < g' by omega)
      have dj : (g' : ℤ) ∣ j1 - j := by
        rw [hj1, Int.emod_def, show j - (g' : ℤ) * (j / g') + g' - j = g' * (1 - j / g') by ring]
        exact dvd_mul_right _ _
      have off : v = N - n → ¬(g' : ℤ) ∣ j := fun e c => hj e
        ((show (δ : ℤ) ∣ g' by exact_mod_cast hδ).trans c)
      have hv := hv0
      rw [show y v j = y v j1 from (list_congr st (v := v) hv0 vg (i := j1) (j := j)
        (by have := dj.neg_right; rwa [neg_sub] at this)
        (fun e c => off e (by
          have := c.sub dj
          rwa [sub_sub_cancel] at this)) (by omega) (by omega) (by omega) j0 jN jH)]
      obtain ⟨I, hI⟩ : ∃ I : ℕ, (I : ℤ) = N - j1 := ⟨((N : ℤ) - j1).toNat, by omega⟩
      have arm := arms v vg I (by omega) (by omega)
      have cI : (I : ZMod g') = -(j : ZMod g') := by
        have e : ((j1 : ℤ) : ZMod g') = (j : ZMod g') := by
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
          have := dj.neg_right
          rwa [neg_sub] at this
        rw [← Int.cast_natCast (R := ZMod g') I, hI, Int.cast_sub, Int.cast_natCast, hNg,
          zero_sub, e]
      rw [arm_eq_yList h hr (by omega : N = n + (N - n))
        (fun a b ha hb c => hY a b ha hb (by omega)) vg (by omega) (by omega), ← hy] at arm
      rw [show ((N - I : ℕ) : ℤ) = j1 by omega] at arm
      rw [arm (by
        by_cases e : v = N - n
        swap
        · exact Or.inr e
        refine Or.inl fun c => off e ?_
        rw [cI, neg_eq_zero] at c
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 c), cI]
    have hi' : v = N - n → ¬(δ : ℤ) ∣ i + δ := fun e c => hi e (by
      have := c.sub (dvd_refl (δ : ℤ))
      rwa [add_sub_cancel_right] at this)
    rw [value (i + δ) (by omega) hiN hiH hi', value i hi0 (by omega) (by omega) hi]
    set w : ZMod g' := -((δ : ℕ) : ZMod g') with hw
    have e : -(((i + δ : ℤ)) : ZMod g') = -(i : ZMod g') + w := by
      rw [hw, Int.cast_add, Int.cast_natCast]
      ring
    rw [e]
    refine hpres w (by rw [hw, map_neg, map_natCast, ZMod.natCast_self, neg_zero]) v hv0 hvδ _ ?_
    by_cases c : v = N - n
    swap
    · exact Or.inr c
    refine Or.inl fun q => hi c ?_
    rw [map_neg, neg_eq_zero, map_intCast] at q
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 q
  obtain ⟨m, δ, δ0, δm, hδ, step, per, grow⟩ := chain_of_stable Φ dg' lists
  have perΦ : ∀ i (hi : i < m), ∀ s < δ i, ∀ z w : ZMod g',
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
      (s ≠ N - n ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → Φ s (z + w) = Φ s z := by
    intro i hi s hs z w hw c
    rcases Nat.eq_zero_or_pos s with rfl | s0
    swap
    · exact per i hi s hs z w hw s0 c
    -- the leading list has period `d`
    have dδ : ∀ j ≤ m, d ∣ δ j := by
      intro j
      induction j with
      | zero => intro _; rw [δ0]
      | succ j ih => intro hj; exact (ih (by omega)).trans (step j hj)
    have wd : ZMod.castHom dg' (ZMod d) w = 0 := by
      have e : ((w.val : ℕ) : ZMod g') = w := ZMod.natCast_zmod_val w
      rw [← e, map_natCast, ZMod.natCast_eq_zero_iff] at hw ⊢
      exact (dδ (i + 1) hi).trans hw
    rw [hΦ0, hΦ0, map_add, wd, add_zero]
  -- the word repeats at distance `q`, near both ends
  have q0 : 0 < q := by
    have pq : (p : ℤ) ≤ q := T.p_le_q
    have pp : (0 : ℤ) < p := T.p_pos
    omega
  have H := activeFirst_of_entry data q0
  have gp : g' ≤ p := Nat.le_of_dvd hp0 (g'g.trans hgp)
  have gq : g' ∣ q := g'g.trans (hgp.trans hpq)
  have gq' : g' ≤ q := Nat.le_of_dvd q0 gq
  have room : q + 4 * g' ≤ N := by
    have pq : p ≤ q := Nat.le_of_dvd q0 hpq
    have five := T.five
    rcases eq_or_lt_of_le pq with e | lt
    · omega
    have two : 2 * p ≤ q := by
      obtain ⟨c, hc⟩ := hpq
      have : 1 < c := by
        by_contra c'
        have : p * c ≤ p * 1 := Nat.mul_le_mul_left _ (by omega)
        omega
      rw [hc, mul_comm 2]
      exact Nat.mul_le_mul_left _ this
    -- an interior active pair and its reflection leave room for two further periods
    obtain ⟨a, a1, a2, a3⟩ := T.interior
    have odd' := T.x_odd 0 a
    rw [Nat.cast_zero, sub_zero] at odd'
    have a4 : xList h φ 0 (N - a) ≠ 0 := by
      rw [odd']
      exact neg_ne_zero.2 a3
    have step : ∀ b : ℤ, (p : ℤ) ∣ b → (q : ℤ) < b → (q : ℤ) + p ≤ b := fun b hb lt' => by
      have := Int.le_of_dvd (by omega) (hb.sub T.p_dvd_q)
      omega
    have s1 := step a (T.x_zero a a3) a1
    have s2 := step (N - a) (T.x_zero _ a4) (by omega)
    omega
  have Lt : FullDiagonal.Lists h.turn (N - n) g' Φ := by
    refine ⟨hr, fun u hu i h1 h2 h3 off => ?_, pad⟩
    have e := arms u hu i h1 h2 off
    change armF (SkewExistenceAyb.ent h.turn.xM) N (N - n) u i = _ at e
    rwa [armF, ite_eq_left (by omega)] at e
  obtain ⟨n', D', Gr⟩ : ∃ k E, Growth Φ (N - n) 0 d k E :=
    ⟨m, δ, growth_of_steps Hd dg' m δ δ0 δm hδ step perΦ grow⟩
  have C : FullDiagonal.Chain (N - n) d g' B₀ Φ := ⟨Hd, dg', hΦ0, odd, blank, perB, n', D', Gr⟩
  by_cases sh : ShortItems F g'
  swap
  · have sg' : ∀ s, 0 < s → s < g' →
        coeff (q + s) h.ratio = 0 ∧ coeff (q + s) h.rot.ratio = 0 := fun s s0 sg =>
      sig s s0 (by omega)
    exact ⟨F, Or.inl rfl, g', M, g'2, M2, NM, wide_stationary_any Lt C g'2 M2 NM gq room H hpq
      grid gp sg'⟩
  have W : WordLists h.turn hr Φ := ⟨large_of_short sh, arms, pad, refl⟩
  have room2 : q + 2 * g' ≤ N := by omega
  obtain ⟨L, gL, LN, cutL, words, cq, cq1⟩ :=
    Cut.exists_shift H hpq grid g'0 gp fun s s0 sg => (sig s s0 (by omega)).1
  obtain ⟨L', gL', LN', cutL', words', cq', cq1'⟩ :=
    Cut.exists_shift H.rot hpq
      (fun i hi c => grid i hi (by rwa [h.diagK_rot, neg_ne_zero] at c)) g'0 gp
      fun s s0 sg => (sig s s0 (by omega)).2
  have P := Cut.reading_of_shift (h := h.turn) (hreach := hr) W dg' B₀ Hd hΦ0 odd blank perB hNg
    gq q0 room
    (fun _ _ T1 Tg lo hi => Cut.arc_shift h.left h.span_left q0 gq' room2 gL LN cutL words cq cq1
      T1 Tg lo hi)
    (fun _ _ T1 Tg lo hi => Cut.arc_shift h.turn.rot.left h.turn.rot.span_left q0 gq' room2 gL'
      LN' cutL' words' cq' cq1' T1 Tg lo hi)
    m δ δ0 δm hδ step perΦ grow
  have S : AtStable g' (N - n) q M h hr :=
    ⟨g'2, H, gq, NM, sh, same_of_reading (h := h) (hr := hr) P⟩
  have span : N = n + (N - n) := by omega
  obtain ⟨St, hblank, Bl, Ld, blankB⟩ := stable_of_topLists (hreach := hr) (h := h) span
    ⟨M, hM⟩ dg' g'p T h0 h1 (fun a b ha hb c => hY a b ha hb (by omega)) st
  obtain ⟨L₀, gL, LN, cutL, words, cq, cq1⟩ :=
    Cut.exists_shift H hpq grid g'0 gp fun s s0 sg => (sig s s0 (by omega)).1
  obtain ⟨L₁, gL', LN', cutL', words', cq', cq1'⟩ :=
    Cut.exists_shift H.rot hpq
      (fun i hi c => grid i hi (by rwa [h.diagK_rot, neg_ne_zero] at c)) g'0 gp
      fun s s0 sg => (sig s s0 (by omega)).2
  exact ⟨F, Or.inl rfl, g', M, g'2, M2, NM, (stationary_shifted S St hblank Ld blankB Lt C
    ⟨gL, LN, cutL, words, cq, cq1⟩ ⟨gL', LN', cutL', words', cq', cq1'⟩).2⟩

/-- The two cases `m = N` of `sec:consequences`. -/
theorem full_wide : FullBothStatement ∧ FullShortStatement :=
  ⟨fullBoth_of fullReading_wide, fullShort_of fullReading_wide⟩

end SkewExistenceAyb.Induction
