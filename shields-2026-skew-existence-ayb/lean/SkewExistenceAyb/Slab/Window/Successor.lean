/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Window.Domains
import SkewExistenceAyb.FullDiagonal.Strips
import SkewExistenceAyb.Caps.Heads
import SkewExistenceAyb.Boxes.CutRanks
import SkewExistenceAyb.Slab.Join
import SkewExistenceAyb.Cases.CapRestriction

/-!
# Successor squares in `lem:short-slab`

An actual successor supplies a window. To use the same induction on that window, its square must
be identified on the compared family. If its position is internal to the family this follows
from coverage. A stopped copy can instead give the identification by the two masks and the
common lower units. These constructions also apply with an antidiagonal reflection on the
turned heading.
-/

namespace SkewExistenceAyb.Slab.Window

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Offsets
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.FullDiagonal Finset Matrix
open PowerSeries (coeff)

/-- The same complete square on two windows follows from their two local letter lists and their
common units. The first letter in a window is at relative index `1`. -/
theorem square_eq_of_letters {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B}
    {L L' p q n : ℕ} {hL : span A = L} {hL' : span B = L'} (u : Window hA hL p n)
    (v : Window hB hL' q n) (pL : p + n < L) (qL : q + n < L') (units : CommonUnits hA hB n)
    (letters : ∀ k, 0 < k → k ≤ n → wordX A (p + k) = wordX B (q + k) ∧
      wordY A (p + k) = wordY B (q + k)) : wK u = wK v := by
  have bits (k : Fin n) :
      (pos u k).val ∈ boundaryY A ↔ (pos v k).val ∈ boundaryY B := by
    have e := (letters (k.val + 1) (by omega) k.isLt).2
    rw [boundaryY, boundaryY, mem_filter, mem_filter, mem_range, mem_range, hL, hL', pos_val,
      pos_val, show p + 1 + k.val = p + (k.val + 1) by omega,
      show q + 1 + k.val = q + (k.val + 1) by omega, e]
    have := k.isLt
    simp only [show p + (k.val + 1) < L + 1 by omega,
      show q + (k.val + 1) < L' + 1 by omega, true_and]
  have tests (k : Fin n) :
      (pos u k).val ∈ boundaryX A ∧ (pos u k).val ≠ L ↔
        (pos v k).val ∈ boundaryX B ∧ (pos v k).val ≠ L' := by
    have e := (letters (k.val + 1) (by omega) k.isLt).1
    rw [boundaryX, boundaryX, mem_filter, mem_filter, mem_range, mem_range, hL, hL', pos_val,
      pos_val, show p + 1 + k.val = p + (k.val + 1) by omega,
      show q + 1 + k.val = q + (k.val + 1) by omega, e]
    have := k.isLt
    simp only [show p + (k.val + 1) < L + 1 by omega,
      show q + (k.val + 1) < L' + 1 by omega, true_and]
    exact ⟨fun z => ⟨z.1, by omega⟩, fun z => ⟨z.1, by omega⟩⟩
  have hS : wS u = wS v := by
    ext k
    rw [wS, wS, mem_filter, mem_filter]
    exact and_congr_right fun _ => bits k
  have hP : wP u = wP v := by
    ext k
    rw [wP, wP, mem_filter, mem_filter]
    exact and_congr_right fun _ => tests k
  ext i j
  exact ent_eq_of_windows u v hS hP units i.isLt j.isLt

/-- A stopped copy through relative `b - 1` gives the successor's whole slab square if the two
stopped words retain the actual letters after the heads. A completion may change a head bit;
no letter of the slab itself may be replaced to satisfy the copy. -/
theorem successor_square_of_stopped_copy {A B P R : Diagram} {hA : IsConnectedSkew A}
    {hB : IsConnectedSkew B} {L L' a a' b c : ℕ} {hL : span A = L} {hL' : span B = L'}
    (u : Window hA hL (a + c) (b - c - 1)) (v : Window hB hL' (a' + c) (b - c - 1))
    (aL : a + b ≤ L) (a'L : a' + b ≤ L') (cb : c < b)
    (units : CommonUnits hA hB b) (hP : IsConnectedSkew P) (hR : IsConnectedSkew R)
    (bP : b ≤ span P) (bR : b ≤ span R) (copy : ∀ k < b, uA hP k = uA hR k)
    (actual : ∀ k, c < k → k < b → wordX A (a + k) = wordX P k ∧ wordY A (a + k) = wordY P k)
    (actual' : ∀ k, c < k → k < b → wordX B (a' + k) = wordX R k ∧ wordY B (a' + k) = wordY R k) :
    wK u = wK v := by
  have pre : ∀ k < b, wordX P k = wordX R k ∧ wordY P k = wordY R k := by
    rcases le_total (span P) (span R) with le | le
    · obtain ⟨t, bt, -, -, eq⟩ := exists_common_prefix hR hP rfl rfl le bP copy
      exact fun k kb => eq k (by omega)
    · obtain ⟨t, bt, -, -, eq⟩ := exists_common_prefix hP hR rfl rfl le bR
        (fun k hk => (copy k hk).symm)
      exact fun k kb => ⟨(eq k (by omega)).1.symm, (eq k (by omega)).2.symm⟩
  refine square_eq_of_letters u v (by omega) (by omega)
    ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩ ?_
  intro k k0 kb
  have p := actual (c + k) (by omega) (by omega)
  have r := actual' (c + k) (by omega) (by omega)
  have e := pre (c + k) (by omega)
  simpa only [Nat.add_assoc] using
    And.intro (p.1.trans (e.1.trans r.1.symm)) (p.2.trans (e.2.trans r.2.symm))

/-- The first slab is a literal copy of the actual slab after a natural cap head that has the
unit log response through `b - 1` and a literal stopped continuation.

The `Cap` data supply the preceding lag and the low raw zero. `stopped_power_weak` supplies the
positive completion without changing the slab letters. This is the input to the external
successor comparison of `lem:two-caps`, separately on each physical heading. -/
theorem cap_successor_eq_first_of_unit_response {F G P : Diagram} {L t b c : ℕ}
    (h : Coequal F G L) (hP : IsConnectedSkew P)
    (capF : Layers.Cap F P t c) (capG : Layers.Cap G P t c)
    (cb : c < b) (bt : b ≤ t) (room : t + b ≤ L)
    (stop : IsCut F (t + b - 1)) (one : ∑ k ∈ range (c + 1), Layers.gain F G (t + k) = 1)
    (literal : ∀ k, c < k → k < b →
      (t + k ∈ boundaryY F ↔ t + k ∈ boundaryY G) ∧
      (t + k ∈ boundaryX F ↔ t + k ∈ boundaryX G))
    (B : HField) (B0 : B ≠ 0)
    (response : ∀ i < b,
      coeff (t + i) (qS h.right ⟨t + c, by have := capF.pos; omega⟩
        - qS h.left ⟨t + c, by have := capF.pos; omega⟩) =
        if i = 0 then B else 0)
    (w : Window h.left h.span_left (t + c) (b - c - 1))
    (v : Window h.left h.span_left c (b - c - 1)) : wK w = wK v := by
  let ℓ : ℕ+ := ⟨t + c, by have := capF.pos; omega⟩
  have lag : ∀ k < t, uA h.right k = uA h.left k := fun k kt =>
    (Caps.uA_agree h.right hP capG kt).trans (Caps.uA_agree h.left hP capF kt).symm
  have cut : ∀ k < t, coeff k (qS h.left ℓ) = 0 := by
    intro k kt
    rw [Caps.coeff_qS_of_low h.left (fun j jk => Caps.dh_uA_low h.left hP capF le_rfl (by omega))]
    exact Caps.dh_uA_low h.left hP capF le_rfl kt
  have low : ∀ k < t, coeff k (qS h.right ℓ - qS h.left ℓ) = 0 := by
    intro k kt
    rw [map_sub, coeff_qS_sub h.left h.right (fun i ik => (lag i (by omega)).symm), lag k kt,
      sub_self, dh_zero]
  have series : ∀ i ≤ b - 1, coeff (t + i) (qS h.right ℓ - qS h.left ℓ) =
      B * coeff i (1 : PowerSeries HField) := by
    intro i ib
    rw [response i (by omega), PowerSeries.coeff_one]
    split_ifs <;> simp
  have fitF : t + (b - 1) < span F := by rw [h.span_left]; omega
  have fitG : t + (b - 1) < span G := by rw [h.span_right]; omega
  obtain ⟨W, hW, sp, -, Y, X, inp⟩ := Layers.stopped_power_weak h.left h.right t t c (b - 1)
    (b - 1) ℓ rfl B 1 B0 (by simp) (by omega) lag cut low series le_rfl (by omega) (by omega)
    fitF fitG capF.cut_before (by rw [show t + (b - 1) = t + b - 1 by omega]; exact stop.2) one
    (fun k kc kb => literal k kc (by omega))
  have bW : b ≤ span W := by omega
  have bF : b ≤ span F := by rw [h.span_left]; omega
  have v' : Window h.left h.span_left (0 + c) (b - c - 1) := by rw [zero_add]; exact v
  have eqv : wK v' = wK v := by ext i j; simp only [wK, of_apply, zero_add]
  rw [← eqv]
  refine successor_square_of_stopped_copy w v' room (by omega) cb (commonUnits_self _ _)
    hW h.left bW bF (fun k kb => by rw [inp k (by omega), one_mul, uS, PowerSeries.coeff_mk]) ?_
    (fun k _ _ => by simp)
  intro k ck kb
  have xy := literal k ck kb
  have wx : k ∈ boundaryX W ↔ t + k ∈ boundaryX F :=
    (X k (by omega) (by omega)).trans ⟨And.left, fun q => ⟨q, xy.2.mp q⟩⟩
  have wy : k ∈ boundaryY W ↔ t + k ∈ boundaryY F :=
    (Y k (by omega)).trans ⟨fun q => q.elim id xy.1.mpr, Or.inl⟩
  rw [Boxes.wordX_ite h.left h.span_left (by omega), Boxes.wordX_ite hW sp (by omega),
    Boxes.wordY_ite h.left h.span_left (by omega), Boxes.wordY_ite hW sp (by omega)]
  simp only [wx, wy, and_true]
  exact if_congr ⟨fun z => ⟨z.1, by omega⟩, fun z => ⟨z.1, by omega⟩⟩ rfl rfl

/-- `lem:two-caps`: the actual unit response at the cap column gives the successor square.
The earlier exponent columns of `eq:log-row` vanish by the two cuts and the literal continuation;
one does not have to assume an equality of normalized successor squares. -/
theorem cap_successor_eq_first_of_column {F G P : Diagram} {L t b c : ℕ}
    (h : Coequal F G L) (hP : IsConnectedSkew P)
    (capF : Layers.Cap F P t c) (capG : Layers.Cap G P t c)
    (cb : c < b) (bt : b ≤ t) (room : t + b ≤ L)
    (stop : IsCut F (t + b - 1)) (one : ∑ k ∈ range (c + 1), Layers.gain F G (t + k) = 1)
    (literal : ∀ k, c < k → k < b →
      (t + k ∈ boundaryY F ↔ t + k ∈ boundaryY G) ∧
      (t + k ∈ boundaryX F ↔ t + k ∈ boundaryX G))
    (B : HField) (B0 : B ≠ 0)
    (response : ∀ i < b, SkewExistenceAyb.ent h.xM (t + i) (L - (t + c)) =
      if i = 0 then B else 0)
    (w : Window h.left h.span_left (t + c) (b - c - 1))
    (v : Window h.left h.span_left c (b - c - 1)) : wK w = wK v := by
  have headF : IsCut F (t + c) := ⟨capF.span_F, capF.cut_after⟩
  have headG : IsCut G (t + c) := ⟨capG.span_F, capG.cut_after⟩
  have stopG : IsCut G (t + b - 1) := by
    refine ⟨by rw [h.span_right]; omega, ?_⟩
    by_cases empty : b = c + 1
    · rw [show t + b - 1 = t + c by omega]
      exact capG.cut_after
    let a := t + c + 1
    let m := b - c - 2
    have endEq : a + m = t + b - 1 := by dsimp [a, m]; omega
    have heightF := Layers.height_interval h.left (a := a) (e := m) (by dsimp [a]; omega)
      (by rw [endEq, h.span_left]; omega)
    have heightG := Layers.height_interval h.right (a := a) (e := m) (by dsimp [a]; omega)
      (by rw [endEq, h.span_right]; omega)
    have sums : ∑ i ∈ range (m + 1),
          ((if a + i ∈ boundaryY F then (1 : ℤ) else 0) -
            if a + i ∈ boundaryX F then 1 else 0) =
        ∑ i ∈ range (m + 1),
          ((if a + i ∈ boundaryY G then (1 : ℤ) else 0) -
            if a + i ∈ boundaryX G then 1 else 0) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have e := literal (c + 1 + i) (by omega) (by dsimp [m] at hi; omega)
      rw [show a + i = t + (c + 1 + i) by dsimp only [a]; omega]
      simp only [e.1, e.2]
    rw [endEq, show a - 1 = t + c by simp [a], capF.cut_after, stop.2, sums] at heightF
    rw [endEq, show a - 1 = t + c by simp [a], capG.cut_after, ← heightF] at heightG
    exact heightG
  have wG : Window h.right h.span_right (t + c) (b - c - 1) := by
    have cl : t + c + (b - c - 1) = t + b - 1 := by omega
    refine ⟨by omega, sep_of_isCut _ _ headG, ?_⟩
    rw [cl]
    exact sep_of_isCut _ _ stopG
  have lag : ∀ k < b, uA h.left k = uA h.right k := fun k kb =>
    (Caps.uA_agree h.left hP capF (by omega)).trans (Caps.uA_agree h.right hP capG (by omega)).symm
  have units := commonUnits_of_coequal h.left h.right h.schur (by rw [h.span_left]; omega) lag
  have square : wK w = wK wG := by
    refine square_eq_of_letters w wG (by omega) (by omega)
      ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩ ?_
    intro k k0 kb
    have xy := literal (c + k) (by omega) (by omega)
    rw [show t + c + k = t + (c + k) by omega,
      Boxes.wordX_ite h.left h.span_left (by omega),
      Boxes.wordX_ite h.right h.span_right (by omega),
      Boxes.wordY_ite h.left h.span_left (by omega),
      Boxes.wordY_ite h.right h.span_right (by omega)]
    simp only [xy.1, xy.2, and_self]
  have zero : ∀ i < b, ∀ a < L - (t + c), SkewExistenceAyb.ent h.xM (t + i) a = 0 := by
    intro i ib a ha
    let j := L - a
    have ja : L - j = a := by dsimp [j]; omega
    have jL : j ≤ L := Nat.sub_le _ _
    have cj : t + c < j := by dsimp [j]; omega
    rw [← ja, h.ent_xM, sub_eq_zero]
    by_cases inside : i ≤ c
    · rw [cM_eq_zero_of_cut h.right h.span_right headG (by omega) cj jL,
        cM_eq_zero_of_cut h.left h.span_left headF (by omega) cj jL]
    by_cases endj : t + b ≤ j
    · rw [cM_eq_zero_of_cut h.right h.span_right stopG (by omega) (by omega) jL,
        cM_eq_zero_of_cut h.left h.span_left stop (by omega) (by omega) jL]
    let x : Fin (b - c - 1) := ⟨i - c - 1, by omega⟩
    let y : Fin (b - c - 1) := ⟨j - (t + c + 1), by omega⟩
    have e := congrFun (congrFun square x) y
    change SkewExistenceAyb.ent (cM h.left h.span_left) (t + c + 1 + x.val)
        (L - (t + c + 1 + y.val)) =
      SkewExistenceAyb.ent (cM h.right h.span_right) (t + c + 1 + x.val)
        (L - (t + c + 1 + y.val)) at e
    rwa [show t + c + 1 + x.val = t + i by dsimp [x]; omega,
      show t + c + 1 + y.val = j by dsimp [y]; omega, eq_comm] at e
  refine cap_successor_eq_first_of_unit_response h hP capF capG cb bt room stop one literal B B0
    (fun i ib => ?_) w v
  let ℓ : ℕ+ := ⟨t + c, by have := capF.pos; omega⟩
  have r := h.log_row ℓ (by change t + c ≤ L; omega) (i := t + i) (by omega)
  change _ = ∑ a ∈ range (L - (t + c) + 1), SkewExistenceAyb.ent h.xM (t + i) a *
    coeff (L - (t + c) - a) (SkewExistenceAyb.wS h.left) at r
  change coeff (t + i) (qS h.right ℓ - qS h.left ℓ) = _
  have w0 : coeff 0 (SkewExistenceAyb.wS h.left) = 1 := by
    rw [coeff_wS, pairedW, sum_range_one, uA_zero, uA_zero, mul_one]
  rw [map_sub, r, sum_range_succ, sum_eq_zero (fun a ha => by
    rw [mem_range] at ha
    rw [zero i ib a ha, zero_mul]), zero_add, Nat.sub_self, w0, mul_one, response i ib]

/-- The successor input of `short_slab_of_windows` at a natural cap, produced by the actual
unit column and its stopped continuation. `ref` may already be reflected for a turned heading. -/
theorem cap_successor_in_family {F G P : Diagram} {L t b c : ℕ} (h : Coequal F G L) {τ : Type*}
    (hP : IsConnectedSkew P) (capF : Layers.Cap F P t c) (capG : Layers.Cap G P t c)
    (cb : c < b) (bt : b ≤ t) (room : t + b ≤ L)
    (stop : IsCut F (t + b - 1)) (one : ∑ k ∈ range (c + 1), Layers.gain F G (t + k) = 1)
    (literal : ∀ k, c < k → k < b →
      (t + k ∈ boundaryY F ↔ t + k ∈ boundaryY G) ∧
      (t + k ∈ boundaryX F ↔ t + k ∈ boundaryX G))
    (B : HField) (B0 : B ≠ 0)
    (response : ∀ i < b, SkewExistenceAyb.ent h.xM (t + i) (L - (t + c)) =
      if i = 0 then B else 0)
    (v : Window h.left h.span_left c (b - c - 1))
    (ref : τ → Matrix (Fin (b - c - 1)) (Fin (b - c - 1)) HField) (base : ∃ s, wK v = ref s) :
    ∃ s, ∀ w : Window h.left h.span_left (t + c) (b - c - 1), wK w = ref s := by
  obtain ⟨s, hs⟩ := base
  exact ⟨s, fun w =>
    (cap_successor_eq_first_of_column h hP capF capG cb bt room stop one literal B B0 response
      w v).trans hs⟩

/-- The last-slab successor inputs of `short_slab_of_windows` on a cap and its actual turn.
The cap's physical grade zeros give the unit columns. Its stopped continuations must run
through the actual closing cut of each successor, with literal letters after each head. -/
theorem cap_setting_successors_in_family {F G P Zs : Diagram} {N t b c d a : ℕ} {τ : Type*}
    {f : ℕ → ZMod b → HField} (S : SkewExistenceAyb.Induction.CapRead.CapSetting F G P Zs
      N t c b d a f) (room : t + b ≤ N)
    (stop : IsCut F (t + b - 1)) (stop' : IsCut (rotate F) (t + b - 1))
    (one : ∑ k ∈ range (c + 1), Layers.gain F G (t + k) = 1)
    (one' : ∑ k ∈ range (c + 1), Layers.gain (rotate F) (rotate G) (t + k) = 1)
    (literal : ∀ k, c < k → k < b →
      (t + k ∈ boundaryY F ↔ t + k ∈ boundaryY G) ∧
      (t + k ∈ boundaryX F ↔ t + k ∈ boundaryX G))
    (literal' : ∀ k, c < k → k < b →
      (t + k ∈ boundaryY (rotate F) ↔ t + k ∈ boundaryY (rotate G)) ∧
      (t + k ∈ boundaryX (rotate F) ↔ t + k ∈ boundaryX (rotate G)))
    (v : Window S.cap.pair.left S.cap.pair.span_left c (b - c - 1))
    (v' : Window S.cap.pair.rot.left S.cap.pair.rot.span_left c (b - c - 1))
    (ref : τ → Matrix (Fin (b - c - 1)) (Fin (b - c - 1)) HField)
    (base : ∃ u, wK v = ref u) (base' : ∃ u, wK v' = anti (ref u)) :
    (∃ u, ∀ w : Window S.cap.pair.left S.cap.pair.span_left (t + c) (b - c - 1),
      wK w = ref u) ∧
    ∃ u, ∀ w : Window S.cap.pair.rot.left S.cap.pair.rot.span_left (t + c) (b - c - 1),
      wK w = anti (ref u) := by
  let B := SkewExistenceAyb.ent S.cap.pair.xM t (N - (t + c))
  have B0 : B ≠ 0 := (Caps.row_lag S.cap.pair S.cap.left S.cap.capF S.cap.capG
    S.cap.room S.cap.lag).2
  have response : ∀ i < b, SkewExistenceAyb.ent S.cap.pair.xM (t + i) (N - (t + c)) =
      if i = 0 then B else 0 := by
    intro i ib
    split_ifs with iz
    · rw [iz, Nat.add_zero]
    · exact S.grades _ _ (by omega) (by omega) (by have := S.cap.room; omega)
        (by have := S.cap.room; omega)
  refine ⟨cap_successor_in_family S.cap.pair S.cap.left S.cap.capF S.cap.capG S.cb S.bt room
    stop one literal B B0 response v ref base,
    cap_successor_in_family S.cap.pair.rot S.cap.right S.cap.capFs S.cap.capGs S.cb S.bt room
      stop' one' literal' (-B) (neg_ne_zero.mpr B0) ?_ v' (fun u => anti (ref u)) base'⟩
  intro i ib
  rw [S.cap.pair.ent_rot, response i ib]
  split_ifs <;> simp

private theorem units_of_paired_prefix {P F : Diagram} (hP : IsConnectedSkew P)
    (hF : IsConnectedSkew F) (b : ℕ)
    (low : ∀ k < b, uA hP k = uA hF k)
    (paired : ∀ k < b, coeff k (SkewExistenceAyb.wS hP) =
      coeff k (SkewExistenceAyb.wS hF)) : CommonUnits hP hF b := by
  refine ⟨low, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro kb
    have sum := paired k kb
    rw [coeff_wS, coeff_wS, pairedW, pairedW, sum_range_succ', sum_range_succ',
      uA_zero, uA_zero, one_mul, one_mul, Nat.sub_zero] at sum
    have rest :
        ∑ j ∈ range k, uA hP (j + 1) * uA (isConnectedSkew_rotate hP) (k - (j + 1)) =
        ∑ j ∈ range k, uA hF (j + 1) * uA (isConnectedSkew_rotate hF) (k - (j + 1)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [low _ (by omega), ih _ (by omega) (by omega)]
    rw [rest] at sum
    exact add_left_cancel sum

/-- The placed squares themselves transfer from the cap prefixes to the actual ambient domains.
This needs only the cap's prefix letters and the paired-unit comparison, not the successor
response. The two directions use their own true prefixes. -/
theorem cap_setting_prefix_squares {F G P Zs : Diagram} {N t b c d a p n : ℕ}
    {f : ℕ → ZMod b → HField} (S : SkewExistenceAyb.Induction.CapRead.CapSetting F G P Zs
      N t c b d a f) (pn : p + n < t) (nb : n ≤ b)
    (u : Window S.cap.left S.cap.capF.span_P p n)
    (v : Window S.cap.pair.left S.cap.pair.span_left p n)
    (u' : Window S.cap.right S.cap.capFs.span_P p n)
    (v' : Window S.cap.pair.rot.left S.cap.pair.rot.span_left p n) :
    wK u = wK v ∧ wK u' = wK v' := by
  have room := S.cap.room
  have bt := S.bt
  have q : ∀ k < b, coeff k (SkewExistenceAyb.wS S.cap.left) =
      coeff k (SkewExistenceAyb.wS S.cap.pair.left) := fun k kb => S.units k (by omega)
  have s : ∀ k < b, coeff k (SkewExistenceAyb.wS S.cap.right) =
      coeff k (SkewExistenceAyb.wS S.cap.pair.rot.left) := by
    obtain ⟨cp, -⟩ := Layers.cap_input S.cap
    intro k kb
    have co := paired_input cp.left cp.right cp.schur (m := k) (by rw [cp.span_left]; omega)
    rw [← coeff_wS, ← coeff_wS] at co
    change coeff k (SkewExistenceAyb.wS S.cap.left) =
      coeff k (SkewExistenceAyb.wS (isConnectedSkew_rotate S.cap.right)) at co
    rw [wS_rotate S.cap.right] at co
    rw [wS_rotate S.cap.pair.left, ← co]
    exact q k kb
  have U := units_of_paired_prefix S.cap.left S.cap.pair.left b
    (fun k kb => (Caps.uA_agree S.cap.pair.left S.cap.left S.cap.capF (by omega)).symm) q
  have U' := units_of_paired_prefix S.cap.right S.cap.pair.rot.left b
    (fun k kb => (Caps.uA_agree S.cap.pair.rot.left S.cap.right S.cap.capFs (by omega)).symm) s
  exact ⟨square_eq_of_letters u v (by omega) (by omega)
      ⟨fun k hk => U.left k (by omega), fun k hk => U.right k (by omega)⟩
      (fun k _ kn => S.cap.capF.agree _ (by omega)),
    square_eq_of_letters u' v' (by omega) (by omega)
      ⟨fun k hk => U'.left k (by omega), fun k hk => U'.right k (by omega)⟩
      (fun k _ kn => S.cap.capFs.agree _ (by omega))⟩

/-- A window at a genuine successor whose index belongs to the compared family has the exact
successor witness required by `short_slab_of_windows`. -/
theorem successor_of_covered_index {ι τ : Type*} {F G : ι → Diagram} {l M : ι → ℕ} {b c : ℕ}
    {h : ∀ i, Coequal (F i) (G i) (l i)} {ti : τ → ι} {tj : τ → ℕ} {i : ι} {j : ℕ}
    (fit : j + 2 ≤ M i) (cover : ∀ k < M i, ∃ t, ti t = i ∧ tj t = k) :
    ∃ s, ∀ (w : Window (h i).left (h i).span_left ((j + 1) * b + c) (b - c - 1))
      (w₀ : Window (h (ti s)).left (h (ti s)).span_left (tj s * b + c) (b - c - 1)),
      wK w = wK w₀ := by
  obtain ⟨s, hs, hs'⟩ := cover (j + 1) (by omega)
  refine ⟨s, ?_⟩
  intro w w₀
  revert w₀
  rw [hs, hs']
  intro w₀
  rfl

/-- The same needed witness for a physical terminal successor on the straight heading, when
its turn is the first slab of the turned heading. `first` is exactly the linked first-slab
witness in `short_slab_of_windows`. -/
theorem successor_of_turned_first {τ : Type*} {A A' : Diagram} {L m b c e : ℕ}
    {h : Coequal A A' L} {hr : ∀ i j, i + j + e < L → SkewExistenceAyb.ent h.xM i j = 0}
    (len : L = m * b + c) (cb : c < b) {j : ℕ} (terminal : j + 2 = m)
    (first : Window h.rot.left h.rot.span_left (0 * b + c) (b - c - 1))
    (ref : τ → Matrix (Fin (b - c - 1)) (Fin (b - c - 1)) HField)
    (base : ∃ t, wK first = anti (ref t)) :
    ∃ t, ∀ w : Window h.left h.span_left ((j + 1) * b + c) (b - c - 1), wK w = ref t := by
  obtain ⟨t, ht⟩ := base
  refine ⟨t, fun w => ?_⟩
  ext x y
  have e := congrFun (congrFun ht ⟨b - c - 1 - 1 - y.val, by have := y.isLt; omega⟩)
    ⟨b - c - 1 - 1 - x.val, by have := x.isLt; omega⟩
  rw [wK_rot_slab len cb (j := 0) (j₂ := j + 1) (by omega) first w hr] at e
  have ix : (⟨b - c - 1 - 1 - (b - c - 1 - 1 - x.val), by have := x.isLt; omega⟩ :
      Fin (b - c - 1)) = x := Fin.ext (by
        have := x.isLt
        change b - c - 1 - 1 - (b - c - 1 - 1 - x.val) = x.val
        omega)
  have iy : (⟨b - c - 1 - 1 - (b - c - 1 - 1 - y.val), by have := y.isLt; omega⟩ :
      Fin (b - c - 1)) = y := Fin.ext (by
        have := y.isLt
        change b - c - 1 - 1 - (b - c - 1 - 1 - y.val) = y.val
        omega)
  change wK w _ _ = ref t _ _ at e
  simpa only [ix, iy] using e

/-- A physical terminal successor on the turned heading reflects the first forward slab.
This supplies the turned successor witness when the forward first slab is in the family. -/
theorem turned_successor_of_forward_first {τ : Type*} {A A' : Diagram} {L m b c e : ℕ}
    {h : Coequal A A' L} {hr : ∀ i j, i + j + e < L → SkewExistenceAyb.ent h.xM i j = 0}
    (len : L = m * b + c) (cb : c < b) {j : ℕ} (terminal : j + 2 = m)
    (first : Window h.left h.span_left (0 * b + c) (b - c - 1))
    (ref : τ → Matrix (Fin (b - c - 1)) (Fin (b - c - 1)) HField)
    (base : ∃ t, wK first = ref t) :
    ∃ t, ∀ w : Window h.rot.left h.rot.span_left ((j + 1) * b + c) (b - c - 1),
      wK w = anti (ref t) := by
  obtain ⟨t, ht⟩ := base
  refine ⟨t, fun w => ?_⟩
  ext x y
  rw [wK_rot_slab len cb (j := j + 1) (j₂ := 0) (by omega) w first hr, ht]
  rfl

/-- A nonzero moving entry inside a successor is the corresponding difference of two complete
squares. This is the `z = 1` exit in the second sum of `eq:positioned-row`. -/
theorem successor_diff {F G F' G' : Diagram} {L L' e b c p q : ℕ}
    {h : Coequal F G L} {h' : Coequal F' G' L'}
    {hr : ∀ i j, i + j + e < L → SkewExistenceAyb.ent h.xM i j = 0}
    {hr' : ∀ i j, i + j + e < L' → SkewExistenceAyb.ent h'.xM i j = 0}
    (w : Window h.left h.span_left (p + b) (b - c - 1))
    (w' : Window h'.left h'.span_left (q + b) (b - c - 1))
    {S T : Matrix (Fin (b - c - 1)) (Fin (b - c - 1)) HField}
    (sw : wK w = S) (tw : wK w' = T) (i j : Fin (b - c - 1)) :
    diffB (h.board e hr) (h'.board e hr') p q ((b : ℤ) + i.val) ((b : ℤ) + j.val) =
      (S - T) i j := by
  rw [Matrix.sub_apply, ← sw, ← tw, ← board_ent_window (hreach := hr) w i j,
    ← board_ent_window (hreach := hr') w' i j, diffB]
  push_cast
  ring_nf

/-- For a family covering the actual forward domains, the successor on a physical turn is
represented by the reflection of its forward slab. Here `m` is the number of slabs of the whole
domain, not merely the number of measured slabs on the forward heading. -/
theorem successor_of_covered_turn {ι τ : Type*} {F G : ι → Diagram} {l M : ι → ℕ}
    {b c e : ℕ} {h : ∀ i, Coequal (F i) (G i) (l i)} {ti : τ → ι} {tj : τ → ℕ}
    {i : ι} {j : ℕ}
    (hr : ∀ x y, x + y + e < l i → SkewExistenceAyb.ent (h i).xM x y = 0)
    (len : l i = M i * b + c) (cb : c < b) (fit : j + 2 ≤ M i)
    (cover : ∀ k < M i, ∃ t, ti t = i ∧ tj t = k) :
    ∃ s, ∀ (w : Window (h i).rot.left (h i).rot.span_left ((j + 1) * b + c) (b - c - 1))
      (w₀ : Window (h (ti s)).left (h (ti s)).span_left (tj s * b + c) (b - c - 1)),
      wK w = anti (wK w₀) := by
  obtain ⟨s, si, sj⟩ := cover (M i - (j + 2)) (by omega)
  refine ⟨s, fun w => ?_⟩
  rw [si, sj]
  intro w₀
  ext x y
  exact wK_rot_slab len cb (j := j + 1) (j₂ := M i - (j + 2)) (by omega) w w₀ hr x y

private theorem square_same_start {A : Diagram} {hA : IsConnectedSkew A}
    {L p q n : ℕ} {hL : span A = L} (eq : p = q)
    (u : Window hA hL p n) (v : Window hA hL q n) : wK u = wK v := by
  subst q
  rfl

/-- When the compared family ranges over every read slab, both actual successors already
supply members of the family. All moving coefficients inside their slabs are therefore exact
differences of compared squares; this selection is independent of the growth step and of the
indices of the coefficient. -/
theorem covered_successor_diff {ι τ : Type*} {F G : ι → Diagram} {l M : ι → ℕ} {b c e : ℕ}
    {h : ∀ i, Coequal (F i) (G i) (l i)}
    {hr : ∀ i x y, x + y + e < l i → SkewExistenceAyb.ent (h i).xM x y = 0}
    {ti : τ → ι} {tj : τ → ℕ} {i i' : ι} {j j' : ℕ} (cb : c < b)
    (cuts : ∀ k, WCuts (F k) (l k) b c (M k))
    (fit : j + 2 ≤ M i) (fit' : j' + 2 ≤ M i')
    (cover : ∀ k p, p < M k → ∃ s, ti s = k ∧ tj s = p) :
    ∃ s s', ∀ (w : Window (h (ti s)).left (h (ti s)).span_left (tj s * b + c) (b - c - 1))
      (v : Window (h (ti s')).left (h (ti s')).span_left (tj s' * b + c) (b - c - 1))
      (x y : Fin (b - c - 1)),
      diffB ((h i).board e (hr i)) ((h i').board e (hr i')) (j * b + c) (j' * b + c)
        ((b : ℤ) + x.val) ((b : ℤ) + y.val) = (wK w - wK v) x y := by
  obtain ⟨s, eq⟩ := successor_of_covered_index (h := h) (b := b) (c := c) fit (cover i)
  obtain ⟨s', eq'⟩ := successor_of_covered_index (h := h) (b := b) (c := c) fit' (cover i')
  have u := slabWindow_w (cuts i) (h i).left (h i).span_left cb (j + 1) (by omega)
  have u' := slabWindow_w (cuts i') (h i').left (h i').span_left cb (j' + 1) (by omega)
  have shift (k : ℕ) : k * b + c + b = (k + 1) * b + c := by
    rw [Nat.add_mul, one_mul]
    omega
  have u₀ : Window (h i).left (h i).span_left (j * b + c + b) (b - c - 1) :=
    (shift j).symm ▸ u
  have u₀' : Window (h i').left (h i').span_left (j' * b + c + b) (b - c - 1) :=
    (shift j').symm ▸ u'
  refine ⟨s, s', fun w v x y => ?_⟩
  exact successor_diff (hr := hr i) (hr' := hr i') (S := wK w) (T := wK v)
    u₀ u₀' ((square_same_start (shift j) u₀ u).trans (eq u w))
    ((square_same_start (shift j') u₀' u').trans (eq' u' v)) x y

/-! ## The cap comparison with its actual last successor -/

section CapWindows

variable {F G P Zs : Diagram} {N t m b c d a : ℕ} [NeZero b]
  {f Q : ℕ → ZMod b → HField}
  (S : SkewExistenceAyb.Induction.CapRead.CapSetting F G P Zs N t c b d a f)

omit [NeZero b] in
private theorem cap_reads_turn
    (hr : ∀ i j, i + j + (c - a) < N →
      SkewExistenceAyb.ent S.cap.pair.turn.xM i j = 0)
    (H : ReadsNear (S.cap.pair.turn.board (c - a) hr) b
      (((c : ℤ) - (c - a : ℕ) : ℤ) : ZMod b) Q ((m + 1) * b + c)) :
    ReadsNear (S.cap.pair.turn.rot.board (c - a) (reach_rot hr)) b
      (((c : ℤ) - (c - a : ℕ) : ℤ) : ZMod b) (fun u s => -Q u s) ((m + 1) * b + c) := by
  intro u ub i iN inwin lo hi ex
  have eq : (S.cap.pair.turn.rot.board (c - a) (reach_rot hr)).arm u i =
      -(S.cap.pair.turn.board (c - a) hr).arm u i := by
    change armF (SkewExistenceAyb.ent S.cap.pair.turn.rot.xM) N (c - a) u i =
      -armF (SkewExistenceAyb.ent S.cap.pair.turn.xM) N (c - a) u i
    unfold armF
    split_ifs
    · exact S.cap.pair.turn.ent_rot _ _
    · rw [neg_zero]
  rw [eq, H u ub i iN inwin lo hi ex]

/-- The `m` slabs of the cap have equal squares, with the last placement read through the actual
natural successor rather than a hypothesized square copy there. The measured ambient windows
have `m+1` slabs. The first `m` slabs on the two readings represent the same squares up to
reflection. The successor witnesses are derived, including the external slab at index `m`.

The placement boards are the earlier comparison and its true turn. Their required
`ReadsNear`, cuts, bounds, and reach are still the hypotheses of `short_slab_of_windows`. -/
theorem short_slab_of_cap_windows
    (hr : ∀ i j, i + j + (c - a) < N →
      SkewExistenceAyb.ent S.cap.pair.turn.xM i j = 0)
    (hQ : SlabLists b d c (c - a) Q) (growth : SlabStep b d c (c - a) Q b)
    (c0 : 0 < c) (cd : c < d) (tm : t = m * b) (m0 : 0 < m)
    (cuts : WCuts F N b c (m + 1)) (cuts' : WCuts (rotate F) N b c (m + 1))
    (cutG : IsCut (rotate G) (b - 1))
    (reads : ReadsNear (S.cap.pair.turn.board (c - a) hr) b
      (((c : ℤ) - (c - a : ℕ) : ℤ) : ZMod b) Q ((m + 1) * b + c))
    (upper : ∀ i j, i < m + 1 → j < m + 1 →
      ∀ (w : Window S.cap.pair.left S.cap.pair.span_left (i * b + c) (b - c - 1))
        (v : Window S.cap.pair.left S.cap.pair.span_left (j * b + c) (b - c - 1)),
        CornersOnly w v c d (c + 1))
    (upper' : ∀ i j, i < m + 1 → j < m + 1 →
      ∀ (w : Window S.cap.pair.rot.left S.cap.pair.rot.span_left (i * b + c) (b - c - 1))
        (v : Window S.cap.pair.rot.left S.cap.pair.rot.span_left (j * b + c) (b - c - 1)),
        CornersOnly w v c d (c + 1))
    (bounds : HeadBounds F F ((m + 1) * b + c) b c)
    (bounds' : HeadBounds (rotate F) (rotate F) ((m + 1) * b + c) b c)
    (one : ∑ k ∈ range (c + 1), Layers.gain F G (t + k) = 1)
    (one' : ∑ k ∈ range (c + 1), Layers.gain (rotate F) (rotate G) (t + k) = 1)
    (literal : ∀ k, c < k → k < b →
      (t + k ∈ boundaryY F ↔ t + k ∈ boundaryY G) ∧
      (t + k ∈ boundaryX F ↔ t + k ∈ boundaryX G))
    (literal' : ∀ k, c < k → k < b →
      (t + k ∈ boundaryY (rotate F) ↔ t + k ∈ boundaryY (rotate G)) ∧
      (t + k ∈ boundaryX (rotate F) ↔ t + k ∈ boundaryX (rotate G)))
    (turning : ∀ j < m, ∃ k, k < m ∧
      ∀ (w : Window S.cap.pair.left S.cap.pair.span_left (j * b + c) (b - c - 1))
        (v : Window S.cap.pair.rot.left S.cap.pair.rot.span_left (k * b + c) (b - c - 1)),
        wK v = anti (wK w))
    (turnCover : ∀ k < m, ∃ j, j < m ∧
      ∀ (w : Window S.cap.pair.left S.cap.pair.span_left (j * b + c) (b - c - 1))
        (v : Window S.cap.pair.rot.left S.cap.pair.rot.span_left (k * b + c) (b - c - 1)),
        wK v = anti (wK w)) :
    ∀ i j, i < m → j < m →
      ∀ (w : Window S.cap.pair.left S.cap.pair.span_left (i * b + c) (b - c - 1))
        (v : Window S.cap.pair.left S.cap.pair.span_left (j * b + c) (b - c - 1)),
        wK w = wK v ∧ wS w = wS v ∧ wP w = wP v := by
  have cb := S.cb
  have v₀ := slabWindow_w cuts S.cap.pair.left S.cap.pair.span_left cb 0 (by omega)
  have v₀' := slabWindow_w cuts' S.cap.pair.rot.left S.cap.pair.rot.span_left cb 0 (by omega)
  let k₀ : Fin m := ⟨0, m0⟩
  obtain ⟨k, km, match₀⟩ := turnCover 0 m0
  let k₁ : Fin m := ⟨k, km⟩
  let T (j : Fin m) := slabWindow_w cuts S.cap.pair.left S.cap.pair.span_left cb j.val
    (by omega)
  have bfirst : wK v₀ = wK (T k₀) := rfl
  have bfirst' : wK v₀' = anti (wK (T k₁)) := match₀ (T k₁) v₀'
  have a₀ : Window S.cap.pair.left S.cap.pair.span_left c (b - c - 1) := by
    rwa [zero_mul, zero_add] at v₀
  have a₀' : Window S.cap.pair.rot.left S.cap.pair.rot.span_left c (b - c - 1) := by
    rwa [zero_mul, zero_add] at v₀'
  have room : t + b ≤ N := by
    have := cuts.room
    rw [Nat.add_mul, one_mul, ← tm] at this
    omega
  have stops (X : Diagram) (hc : WCuts X N b c (m + 1)) : IsCut X (t + b - 1) := by
    rw [show t + b - 1 = (m + 1) * b - 1 by rw [tm, Nat.add_mul, one_mul]]
    exact hc.before (m + 1) (by omega) le_rfl
  obtain ⟨last, last'⟩ := cap_setting_successors_in_family S room (stops F cuts)
    (stops (rotate F) cuts') one one' literal literal' a₀ a₀' (fun j => wK (T j))
    ⟨k₀, (square_same_start (by rw [zero_mul, zero_add]) a₀ v₀).trans bfirst⟩
    ⟨k₁, (square_same_start (by rw [zero_mul, zero_add]) a₀' v₀').trans bfirst'⟩
  let h := S.cap.pair.turn
  have result := short_slab_of_windows (ι := Unit) (κ := Unit) (τ := Fin m)
    (h := fun _ => h) (hreach := fun _ => hr)
    (h' := fun _ => h.rot) (hreach' := fun _ => reach_rot hr)
    (M := fun _ => m + 1) (M' := fun _ => m + 1)
    hQ () () c0 cd cb (fun _ => by omega) (fun _ => cuts) cutG
    (fun _ => commonUnits_self _ _) (fun _ => reads) (fun _ _ => upper)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ => bounds)
    (fun _ => by omega) (fun _ => cuts') (fun _ => commonUnits_self _ _)
    (fun _ => cap_reads_turn S hr reads) (fun _ _ => upper') (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ => bounds') growth
    (fun _ => ()) Fin.val (fun k => by have := k.isLt; omega)
    ⟨k₀, fun _ _ => rfl⟩ ⟨k₁, fun _ _ => bfirst'⟩ ?_ ?_
  · intro i j hi hj w v
    exact result.1 ⟨i, hi⟩ ⟨j, hj⟩ w v
  · intro j
    have jm := j.isLt
    refine ⟨(), j.val, by omega, fun _ _ => rfl, ?_⟩
    rcases (show j.val + 1 < m ∨ j.val + 1 = m by omega) with inside | exit
    · exact ⟨⟨j.val + 1, inside⟩, fun _ _ => rfl⟩
    · obtain ⟨u, hu⟩ := last
      refine ⟨u, fun w w₀ => ?_⟩
      have eq : (j.val + 1) * b + c = t + c := by rw [exit, tm]
      have z : Window S.cap.pair.left S.cap.pair.span_left (t + c) (b - c - 1) := eq ▸ w
      exact (square_same_start eq w z).trans (hu z)
  · intro j
    obtain ⟨p, pm, eqP⟩ := turning j.val j.isLt
    refine ⟨(), p, by omega, fun v w => eqP w v, ?_⟩
    rcases (show p + 1 < m ∨ p + 1 = m by omega) with inside | exit
    · obtain ⟨u, um, eqU⟩ := turnCover (p + 1) inside
      exact ⟨⟨u, um⟩, fun v w => eqU w v⟩
    · obtain ⟨u, hu⟩ := last'
      refine ⟨u, fun v w => ?_⟩
      have eq : (p + 1) * b + c = t + c := by rw [exit, tm]
      have z : Window S.cap.pair.rot.left S.cap.pair.rot.span_left (t + c) (b - c - 1) := eq ▸ v
      exact (square_same_start eq v z).trans (hu z)

omit [NeZero b] in
/-- Pull the equal ambient slab squares back to the two cap words and read their charts.
The input `equal` is the square conclusion of `short_slab_of_cap_windows`; the stopped
successor is not a slab of either output chart. -/
theorem cap_charts_of_equal_windows (tm : t = m * b) (m2 : 2 ≤ m)
    (cuts : WCuts F N b c (m + 1)) (cuts' : WCuts (rotate F) N b c (m + 1))
    (capCuts : HeadCuts P (t + c) b c) (capCuts' : HeadCuts Zs (t + c) b c)
    (bounds : HeadBounds P P (t + c) b c)
    (rbounds : HeadBounds (rotate P) (rotate P) (t + c) b c)
    (bounds' : HeadBounds Zs Zs (t + c) b c)
    (rbounds' : HeadBounds (rotate Zs) (rotate Zs) (t + c) b c)
    (equal : ∀ i j, i < m → j < m →
      ∀ (w : Window S.cap.pair.left S.cap.pair.span_left (i * b + c) (b - c - 1))
        (v : Window S.cap.pair.left S.cap.pair.span_left (j * b + c) (b - c - 1)), wK w = wK v)
    (turnCover : ∀ k < m, ∃ j, j < m ∧
      ∀ (w : Window S.cap.pair.left S.cap.pair.span_left (j * b + c) (b - c - 1))
        (v : Window S.cap.pair.rot.left S.cap.pair.rot.span_left (k * b + c) (b - c - 1)),
        wK v = anti (wK w)) :
    Three.HasChart P b ∧ Three.HasChart Zs b := by
  have cb := S.cb
  have b2 : 2 ≤ b := by have := S.lists.pos; have := S.lists.le; omega
  have fits (j : ℕ) (jm : j < m) : j * b + b ≤ t := by
    have e := Nat.mul_le_mul_right b (show j + 1 ≤ m by omega)
    rwa [Nat.add_mul, one_mul, ← tm] at e
  have slab (j : ℕ) (jm : j < m) :
      Window S.cap.left S.cap.capF.span_P (j * b + c) (b - c - 1) := by
    have := fits j jm
    exact slabWindow capCuts S.cap.left S.cap.capF.span_P cb j (by
      rw [Nat.add_mul, one_mul]
      omega)
  have slab' (j : ℕ) (jm : j < m) :
      Window S.cap.right S.cap.capFs.span_P (j * b + c) (b - c - 1) := by
    have := fits j jm
    exact slabWindow capCuts' S.cap.right S.cap.capFs.span_P cb j (by
      rw [Nat.add_mul, one_mul]
      omega)
  have fw (j : ℕ) (jm : j < m) :=
    slabWindow_w cuts S.cap.pair.left S.cap.pair.span_left cb j (by omega)
  have rv (j : ℕ) (jm : j < m) :=
    slabWindow_w cuts' S.cap.pair.rot.left S.cap.pair.rot.span_left cb j (by omega)
  have copy (j : ℕ) (jm : j < m) := by
    have := fits j jm
    exact cap_setting_prefix_squares S (by omega) (by omega) (slab j jm) (fw j jm)
      (slab' j jm) (rv j jm)
  have len : t + c = m * b + c := by rw [tm]
  refine ⟨(Three.chart_of_equal_slabs S.cap.left S.cap.capF.span_P len m2 cb b2 capCuts bounds
    rbounds (fun i j hi hj u v => ?_)).1,
    (Three.chart_of_equal_slabs S.cap.right S.cap.capFs.span_P len m2 cb b2 capCuts' bounds'
      rbounds' (fun i j hi hj u v => ?_)).1⟩
  · exact (copy i hi).1.trans ((equal i j hi hj (fw i hi) (fw j hj)).trans (copy j hj).1.symm)
  · obtain ⟨ki, hik, ei⟩ := turnCover i hi
    obtain ⟨kj, hjk, ej⟩ := turnCover j hj
    exact (copy i hi).2.trans ((ei (fw ki hik) (rv i hi)).trans
      ((congrArg anti (equal ki kj hik hjk (fw ki hik) (fw kj hjk))).trans
        ((ej (fw kj hjk) (rv j hj)).symm.trans (copy j hj).2.symm)))

end CapWindows

/-! ## An actual successor outside the compared corner phases -/

private theorem empty_square {A : Diagram} {hA : IsConnectedSkew A} {L s n : ℕ} {hL : span A = L}
    (w : Window hA hL s n) (empty : wS w = ∅) : wK w = 0 := by
  have inv0 : wL w = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    exact not_not.mp fun nz => by simpa [empty] using ((isPaddedInverse_window w).support i j nz).1
  rw [wK_eq, inv0, Matrix.mul_zero, Matrix.zero_mul, neg_zero]

private theorem inv_one_zero {A : Diagram} (hA : IsConnectedSkew A) (vac : 1 ∉ boundaryY A) :
    coeff 1 (uS hA)⁻¹ = 0 := by
  have z := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (uS hA) (constantCoeff_uS hA))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_succ, sum_range_zero, zero_add, PowerSeries.coeff_one] at z
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have u1 : coeff 1 (uS hA) = 0 := by
    rw [uS, PowerSeries.coeff_mk]
    exact (isInput_uA hA).support _ vac
  simpa only [Nat.sub_zero, Nat.sub_self, u0, u1, mul_zero, mul_one, zero_add,
    ite_eq_right one_ne_zero] using z

private theorem singleton_upper {A : Diagram} {hA : IsConnectedSkew A} {L s n : ℕ}
    {hL : span A = L} (w : Window hA hL s n) {x y : Fin n}
    (seat : wS w = {x}) (test : wP w = {y}) (dy : y.val = x.val + 1)
    (vac : 1 ∉ boundaryY A) (rvac : 1 ∉ boundaryY (rotate A)) :
    wK w x y ≠ 0 ∧ ∀ i j, i ≤ j → ¬(i = x ∧ j = y) → wK w i j = 0 := by
  have P := isPaddedInverse_window w
  have zero : ∀ i j, ¬(i = x ∧ j = y) → wL w i j = 0 := by
    intro i j off
    by_contra nz
    have z := P.support i j nz
    rw [seat, test, mem_singleton, mem_singleton] at z
    exact off z
  have nz : wL w x y ≠ 0 := by
    intro e
    have xs : x ∈ wS w := by rw [seat]; exact mem_singleton_self _
    have h := P.left x xs x xs
    rw [Matrix.mul_apply, ite_eq_left rfl, sum_eq_zero] at h
    · exact zero_ne_one h
    · intro t _
      by_cases e' : t = y
      · rw [e', e, zero_mul]
      · rw [zero x t (fun q => e' q.2), zero_mul]
  have single : wL w = Matrix.single x y (wL w x y) := by
    ext i j
    rw [Matrix.single_apply]
    by_cases h : i = x ∧ j = y
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right (fun e => h ⟨e.1.symm, e.2.symm⟩), zero i j h]
  have formula (i j : Fin n) : wK w i j =
      -(lower n (uS hA)⁻¹ i x * wL w x y * lower n (uS (isConnectedSkew_rotate hA))⁻¹ y j) := by
    conv_lhs => rw [wK_eq, Matrix.neg_apply, Matrix.mul_assoc, single]
    rw [Matrix.mul_apply, sum_eq_single x]
    · rw [single_mul_apply_same]
      ring
    · intro k _ kx
      rw [single_mul_apply_of_ne _ _ _ _ _ kx, mul_zero]
    · simp
  have diag {E : Diagram} (hE : IsConnectedSkew E) (k : Fin n) : lower n (uS hE)⁻¹ k k = 1 := by
    simp only [lower, of_apply, le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
      PowerSeries.constantCoeff_mk, uA_zero, inv_one]
  constructor
  · rw [formula, diag, diag, one_mul, mul_one]
    exact neg_ne_zero.mpr nz
  · intro i j ij off
    rw [formula]
    by_cases xi : x ≤ i
    swap
    · rw [show lower n (uS hA)⁻¹ i x = 0 from ite_eq_right xi, zero_mul, zero_mul, neg_zero]
    by_cases jy : j ≤ y
    swap
    · rw [show lower n (uS (isConnectedSkew_rotate hA))⁻¹ y j = 0 from ite_eq_right jy,
        mul_zero, neg_zero]
    have z : i = x ∧ j = x ∨ i = y ∧ j = y := by
      simp only [Fin.ext_iff, Fin.le_def] at xi jy ij off ⊢
      omega
    rcases z with ⟨ix, jx⟩ | ⟨iy, jy'⟩
    · rw [ix, jx, show lower n (uS (isConnectedSkew_rotate hA))⁻¹ y x =
        coeff (y.val - x.val) (uS (isConnectedSkew_rotate hA))⁻¹ from
          ite_eq_left (jx ▸ jy), show y.val - x.val = 1 by omega,
        inv_one_zero _ rvac, mul_zero, neg_zero]
    · rw [iy, jy', show lower n (uS hA)⁻¹ y x = coeff (y.val - x.val) (uS hA)⁻¹ from
        ite_eq_left (iy ▸ xi), show y.val - x.val = 1 by omega,
        inv_one_zero _ vac, zero_mul, zero_mul, neg_zero]

private def exampleX (i : ℕ) : ℤ := if i = 25 ∨ i = 37 ∨ i = 65 then 1 else 0

private def exampleY (i : ℕ) : ℤ := if i = 0 ∨ i = 24 ∨ i = 36 then 1 else 0

private theorem example_height (i : ℕ) (hi : i < 65) :
    wordHeight exampleX exampleY i = if i = 24 ∨ i = 36 then 2 else 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    by_cases hit : i = 23 ∨ i = 24 ∨ i = 35 ∨ i = 36
    · rcases hit with rfl | rfl | rfl | rfl <;> decide +kernel
    · rw [wordHeight_succ, ih (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have x : ¬(i + 1 = 25 ∨ i + 1 = 37 ∨ i + 1 = 65) := by omega
      have y : ¬(i + 1 = 0 ∨ i + 1 = 24 ∨ i + 1 = 36) := by omega
      rw [exampleX, exampleY, ite_eq_right x, ite_eq_right y, sub_self, add_zero]

private theorem example_closed : ClosedWord 65 exampleX exampleY where
  pos := by decide
  cap_zero := by decide
  cap_span := by decide
  binary i _ _ := by unfold exampleX exampleY; split_ifs <;> simp
  height_pos i hi := by rw [example_height i hi]; split_ifs <;> decide
  height_span := by rw [show (65 : ℕ) = 64 + 1 by decide, wordHeight_succ, example_height 64
                        (by decide)]; decide

/-- Actual cut windows alone do not propagate confinement to a successor outside the compared
family. At pitch `16`, the two compared slabs differ only at phase `8`, but the successor of
the second differs from the first at phase `4`. Both compared squares have placements with
predecessors and successors. This tests the geometry, not the physical profile hypotheses. -/
theorem successor_geometry_counterexample :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (hL : span A = 65)
      (w₀ : Window hA hL 1 14) (w₁ : Window hA hL 17 14)
      (w₂ : Window hA hL 33 14) (w₃ : Window hA hL 49 14),
      wK w₀ = wK w₃ ∧ CornersOnly w₀ w₁ 1 8 2 ∧ CornersOnly w₀ w₂ 1 4 2 ∧
        CornersOnly w₁ w₂ 1 4 2 ∧
        wK w₀ 6 7 ≠ wK w₁ 6 7 ∧ wK w₁ 2 3 ≠ wK w₂ 2 3 := by
  obtain ⟨A, hA, hL, words, -⟩ := exists_connectedSkew_of_closedWord example_closed
  have cuts (i : ℕ) (hi : i < 65) (off : i ≠ 24 ∧ i ≠ 36) : IsCut A i := by
    refine ⟨by omega, ?_⟩
    have ht : heightB A i = wordHeight exampleX exampleY i := by
      unfold heightB wordHeight
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [(words j (by omega)).1, (words j (by omega)).2]
    rw [ht, example_height i hi, ite_eq_right (not_or.mpr off)]
  have win (s : ℕ) (sl : s + 14 < 65) (left : s ≠ 24 ∧ s ≠ 36)
      (right : s + 14 ≠ 24 ∧ s + 14 ≠ 36) : Window hA hL s 14 :=
    ⟨sl.le, sep_of_isCut _ _ (cuts s (by omega) left), sep_of_isCut _ _ (cuts _ sl right)⟩
  let w₀ := win 1 (by decide) (by decide) (by decide)
  let w₁ := win 17 (by decide) (by decide) (by decide)
  let w₂ := win 33 (by decide) (by decide) (by decide)
  let w₃ := win 49 (by decide) (by decide) (by decide)
  have seats {s : ℕ} (v : Window hA hL s 14) (sl : s + 14 < 65) (i : Fin 14) :
      i ∈ wS v ↔ s + 1 + i.val = 24 ∨ s + 1 + i.val = 36 := by
    have il := i.isLt
    rw [wS, mem_filter, boundaryY, mem_filter, mem_range, pos_val, hL, (words _ (by omega)).2]
    have n : s + 1 + i.val ≠ 0 := by omega
    have lt : s + 1 + i.val < 66 := by omega
    simp only [mem_univ, true_and, lt, exampleY, n, false_or]
    split_ifs <;> simp_all
  have tests {s : ℕ} (v : Window hA hL s 14) (sl : s + 14 < 65) (i : Fin 14) :
      i ∈ wP v ↔ s + 1 + i.val = 25 ∨ s + 1 + i.val = 37 := by
    have il := i.isLt
    have ne : s + 1 + i.val ≠ 65 := by omega
    rw [wP, mem_filter, boundaryX, mem_filter, mem_range, pos_val, hL, (words _ (by omega)).1]
    have lt : s + 1 + i.val < 66 := by omega
    simp only [mem_univ, true_and, lt, exampleX, ne, or_false]
    split_ifs <;> simp_all
  have o₀ : wS w₀ = ∅ := by
    ext i
    rw [seats w₀ (by decide)]
    simp only [Finset.notMem_empty, iff_false]
    have := i.isLt
    omega
  have o₃ : wS w₃ = ∅ := by
    ext i
    rw [seats w₃ (by decide)]
    simp only [Finset.notMem_empty, iff_false]
    omega
  have s₁ : wS w₁ = {6} := by
    ext i
    rw [seats w₁ (by decide), mem_singleton, Fin.ext_iff]
    change 17 + 1 + i.val = 24 ∨ 17 + 1 + i.val = 36 ↔ i.val = 6
    have := i.isLt
    omega
  have p₁ : wP w₁ = {7} := by
    ext i
    rw [tests w₁ (by decide), mem_singleton, Fin.ext_iff]
    change 17 + 1 + i.val = 25 ∨ 17 + 1 + i.val = 37 ↔ i.val = 7
    have := i.isLt
    omega
  have s₂ : wS w₂ = {2} := by
    ext i
    rw [seats w₂ (by decide), mem_singleton, Fin.ext_iff]
    change 33 + 1 + i.val = 24 ∨ 33 + 1 + i.val = 36 ↔ i.val = 2
    omega
  have p₂ : wP w₂ = {3} := by
    ext i
    rw [tests w₂ (by decide), mem_singleton, Fin.ext_iff]
    change 33 + 1 + i.val = 25 ∨ 33 + 1 + i.val = 37 ↔ i.val = 3
    omega
  have vac : 1 ∉ boundaryY A := by
    rw [boundaryY, mem_filter, (words 1 (by decide)).2]
    exact fun z => (by decide : exampleY 1 ≠ 1) z.2
  have rvac : 1 ∉ boundaryY (rotate A) := by
    rw [boundaryY, mem_filter, wordY_rotate hA (by omega), hL, (words 64 (by decide)).1]
    exact fun z => (by decide : exampleX 64 ≠ 1) z.2
  have z₀ := empty_square w₀ o₀
  have z₃ := empty_square w₃ o₃
  obtain ⟨n₁, off₁⟩ := singleton_upper w₁ s₁ p₁ (by decide) vac rvac
  obtain ⟨n₂, off₂⟩ := singleton_upper w₂ s₂ p₂ (by decide) vac rvac
  refine ⟨A, hA, hL, w₀, w₁, w₂, w₃, z₀.trans z₃.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j ij nz
    by_cases pair : i = 6 ∧ j = 7
    · obtain ⟨rfl, rfl⟩ := pair
      decide
    · exfalso
      apply nz
      rw [Matrix.sub_apply, z₀, off₁ i j ij pair, Matrix.zero_apply, sub_self]
  · intro i j ij nz
    by_cases pair : i = 2 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := pair
      decide
    · exfalso
      apply nz
      rw [Matrix.sub_apply, z₀, off₂ i j ij pair, Matrix.zero_apply, sub_self]
  · intro i j ij nz
    by_cases pair : i = 6 ∧ j = 7
    · obtain ⟨rfl, rfl⟩ := pair
      decide
    by_cases other : i = 2 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := other
      decide
    · exfalso
      apply nz
      rw [Matrix.sub_apply, off₁ i j ij pair, off₂ i j ij other, sub_self]
  · rw [z₀, Matrix.zero_apply]
    exact Ne.symm n₁
  · rw [off₁ 2 3 (by decide) (by decide)]
    exact Ne.symm n₂

end SkewExistenceAyb.Slab.Window
