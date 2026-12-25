/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Caps.Ends
import SkewExistenceAyb.Coefficient.LagTests
import SkewExistenceAyb.Signal2.Units

/-!
# The vertical and transverse tests

The second item of `lem:lag-marker` of `shields-2026-skew-existence-ayb.tex`.  On a coequal pair
of lag `D` whose head ends at `m = D + ω`, the intersection fragments give connected words `P`,
`Z` of span `m` with `[X]_{D,m-i} = [X]_{D,m} [z^i] (U_Z / U_P)` for `i < D`, and `[X]_{D,m}` is a
Gauss unit.  The vertical and transverse tests through `s` then kill the substitution through
order `s` and the rows `D + j`, `j ≤ s`; for `s ≥ ω` both unions of the heads are the initial
mask.

The far borders `[X]_{y+D, y+m} = 0`, `m < y ≤ D + s`, are taken in the physical entries.

**Differs from the paper's route.**  The intersection fragment is positive because the two words
have no common cut inside `[D, m)`: there the entry `[X]_{D,m}` would vanish.

Here `[X]_{i,j}` is `ent h.xM i (N - j)`, the substituted series is `φ = z θ`, and `θ_j` is the
coefficient of `z^{j+1}` in `φ`.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
  SkewCofactorIndependence
open PowerSeries (coeff)
open SkewCoframeRigidity.RowCap (toFrac)

variable {F G : Diagram} {N D m : ℕ}

private theorem coeff_X_pow_self (w : PowerSeries HField) (n : ℕ) :
    coeff n (PowerSeries.X ^ n * w) = PowerSeries.constantCoeff w := by
  have := PowerSeries.coeff_X_pow_mul w n 0
  rwa [Nat.zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this

/-! ## The heads -/

private theorem bit_eq {A : Diagram} {k : ℕ} (hk : k ≤ span A) :
    (k ∈ boundaryY A ↔ wordY A k = 1) ∧ (k ∈ boundaryX A ↔ wordX A k = 1) := by
  unfold boundaryY boundaryX
  rw [mem_filter, mem_filter, mem_range]
  exact ⟨and_iff_right (by omega), and_iff_right (by omega)⟩

private theorem gain_sum_eq (F G : Diagram) (D m : ℕ) (hDm : D ≤ m) :
    ∑ i ∈ range (m - D + 1), gain F G (D + i) = changes F G D m := by
  have shift : ∀ s t : Finset ℕ, ∑ i ∈ range (m - D + 1), (if D + i ∈ s ∧ D + i ∉ t then 1 else 0)
      = (s.filter (fun k => D ≤ k ∧ k ≤ m) \ t).card := by
    intro s t
    rw [sum_boole, Nat.cast_id]
    refine card_bij (fun i _ => D + i) (fun i hi => ?_) (fun a _ b _ e => by omega)
      fun k hk => ?_
    · rw [mem_filter, mem_range] at hi
      exact mem_sdiff.2 ⟨mem_filter.2 ⟨hi.2.1, by omega, by omega⟩, hi.2.2⟩
    · obtain ⟨a, b⟩ := mem_sdiff.1 hk
      obtain ⟨a, c, d⟩ := mem_filter.1 a
      have e : D + (k - D) = k := by omega
      exact ⟨k - D, mem_filter.2 ⟨mem_range.2 (by omega), by rw [e]; exact ⟨a, b⟩⟩, e⟩
  simp only [gain, sum_add_distrib, shift, changes]

/-- A common cut of the two words strictly inside the head would make `[X]_{D,m}` vanish. -/
theorem no_common_cut (h : Coequal F G N) (hD : 0 < D) (hmN : m < N) {k : ℕ}
    (hDk : D ≤ k) (hkm : k < m) (cF : IsCut F k) (cG : IsCut G k)
    (input : ent h.xM D (N - m) ≠ 0) : False := by
  have low : ∀ {A : Diagram} (hA : IsConnectedSkew A), IsCut A k → ∀ a : ℕ+, k < (a : ℕ) →
      ∀ j ≤ D, dh a (uA hA j) = 0 := by
    intro A hA cut a ha j hj
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA cut
    rw [← hPu j (by omega)]
    exact dh_uA hP (by omega) j
  refine input (ent_zero_of_qS h (i := D) (by omega) (M := N - m + 1) (by omega)
    (fun a ha haM => ?_) (N - m) (by omega))
  have big : k < (a : ℕ) := by omega
  have q : ∀ {A : Diagram} (hA : IsConnectedSkew A), IsCut A k → coeff D (qS hA a) = 0 := by
    intro A hA cut
    rw [coeff_qS_of_low hA fun j hj => low hA cut a big j (by omega),
      low hA cut a big D le_rfl]
  rw [q h.right cG, q h.left cF, sub_self]

/-- **The heads of the lag marker**, from the cuts after `m` and the one change on `[D, m]`. -/
theorem heads_of_cuts (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (cF : IsCut F m) (cG : IsCut G m) (one : changes F G D m = 1)
    (input : ent h.xM D (N - m) ≠ 0) :
    Heads F G D (m - D) ∧ ∑ i ∈ range (m - D + 1), gain F G (D + i) = 1 := by
  have hmN : m < N := h.span_left ▸ cF.1
  obtain ⟨-, bF, -, bG, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
  have sF : span F = N := h.span_left
  have sG : span G = N := h.span_right
  have gsum : ∑ i ∈ range (m - D + 1), gain F G (D + i) = 1 := by
    rw [gain_sum_eq F G D m hDm, one]
  have agree : ∀ k < D, wordX F k = wordX G k ∧ wordY F k = wordY G k := by
    intro k hk
    have e := labels_of_uA_eq h.left h.right (c := D - 1) (by omega) (by omega)
      fun i hi => low i (by omega)
    have t := (labels_eq_iff.1 e) k (by omega)
    rw [Nat.zero_add] at t
    have cwF := closedWord_wordX_wordY h.left
    have cwG := closedWord_wordX_wordY h.right
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]
      exact ⟨rfl, rfl⟩
    have bF' := cwF.binary k k0 (by omega)
    have bG' := cwG.binary k k0 (by omega)
    have a := bit_eq (A := F) (k := k) (by omega)
    have b := bit_eq (A := G) (k := k) (by omega)
    rw [a.1, b.1, a.2, b.2] at t
    omega
  have eq_c : D + (m - D) = m := by omega
  -- the height of the end piece
  have cwF := closedWord_wordX_wordY h.left
  have cwG := closedWord_wordX_wordY h.right
  have bit : ∀ k, D ≤ k → k < N → (wordX F k = 0 ∨ wordX F k = 1) ∧
      (wordY F k = 0 ∨ wordY F k = 1) ∧ (wordX G k = 0 ∨ wordX G k = 1) ∧
      (wordY G k = 0 ∨ wordY G k = 1) := fun k h1 h3 =>
    ⟨(cwF.binary k (by omega) (by omega)).1, (cwF.binary k (by omega) (by omega)).2,
      (cwG.binary k (by omega) (by omega)).1, (cwG.binary k (by omega) (by omega)).2⟩
  have step : ∀ k, D ≤ k → k < m →
      capY F G D (m - D) k - capX F G D (m - D) k
        = (wordY F k - wordX F k) - (gain G F k : ℤ) := by
    intro k h1 h3
    have a := bit_eq (A := F) (k := k) (by omega)
    have b := bit_eq (A := G) (k := k) (by omega)
    obtain ⟨x, y, x', y'⟩ := bit k h1 (by omega)
    unfold capY capX gain
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [a.1, a.2, b.1, b.2]
    rcases x with x | x <;> rcases y with y | y <;> rcases x' with x' | x' <;>
      rcases y' with y' | y' <;> simp [x, y, x', y']
  have stepG : ∀ k, D ≤ k → k < m →
      capY F G D (m - D) k - capX F G D (m - D) k
        = (wordY G k - wordX G k) - (gain F G k : ℤ) := by
    intro k h1 h3
    have a := bit_eq (A := F) (k := k) (by omega)
    have b := bit_eq (A := G) (k := k) (by omega)
    obtain ⟨x, y, x', y'⟩ := bit k h1 (by omega)
    unfold capY capX gain
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [a.1, a.2, b.1, b.2]
    rcases x with x | x <;> rcases y with y | y <;> rcases x' with x' | x' <;>
      rcases y' with y' | y' <;> simp [x, y, x', y']
  have base : wordHeight (capX F G D (m - D)) (capY F G D (m - D)) (D - 1) = heightB F (D - 1) := by
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold capX capY
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have height : ∀ (A : Diagram) (g : ℕ → ℕ),
      (∀ k, D ≤ k → k < m → capY F G D (m - D) k - capX F G D (m - D) k
        = (wordY A k - wordX A k) - (g k : ℤ)) → heightB A (D - 1) = 1 →
      ∀ n, D + n ≤ m →
        wordHeight (capX F G D (m - D)) (capY F G D (m - D)) (D - 1 + n)
          = heightB A (D - 1 + n) - ∑ i ∈ range n, (g (D + i) : ℤ) := by
    intro A g st cut n
    induction n with
    | zero =>
      intro _
      rw [Nat.add_zero, sum_range_zero, sub_zero, base, bF.2, cut]
    | succ n ih =>
      intro hn
      have e : D - 1 + (n + 1) = (D - 1 + n) + 1 := by omega
      have e' : D - 1 + n + 1 = D + n := by omega
      unfold heightB at ih ⊢
      rw [e, wordHeight_succ, wordHeight_succ, ih (by omega), e', sum_range_succ,
        st (D + n) (by omega) (by omega)]
      ring
  have hF := height F (gain G F) step bF.2
  have hG := height G (gain F G) stepG bG.2
  have total : ∀ g : ℕ → ℕ, ∀ n ≤ m - D + 1,
      ∑ i ∈ range n, (g (D + i) : ℤ) ≤ ∑ i ∈ range (m - D + 1), (g (D + i) : ℤ) :=
    fun g n hn => sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ => Int.natCast_nonneg _
  have gsumZ : ∑ i ∈ range (m - D + 1), (gain F G (D + i) : ℤ) = 1 := by
    exact_mod_cast gsum
  -- the number of losses is the number of gains
  have hbF : ∀ (A : Diagram), IsConnectedSkew A → heightB A (D - 1) = 1 → heightB A m = 1 →
      IsCut A m → ∑ i ∈ range (m - D + 1),
        ((if D + i ∈ boundaryY A then (1 : ℤ) else 0)
          - if D + i ∈ boundaryX A then 1 else 0) = 0 := by
    intro A hA c1 c2 cut
    have t := height_interval hA (a := D) (e := m - D) (by omega) (by have := cut.1; omega)
    rw [eq_c, c1, c2] at t
    omega
  have lsum : ∑ i ∈ range (m - D + 1), (gain G F (D + i) : ℤ) = 1 := by
    have a := hbF F h.left bF.2 cF.2 cF
    have b := hbF G h.right bG.2 cG.2 cG
    have diff : ∀ i, (gain F G i : ℤ) - gain G F i
        = ((if i ∈ boundaryY G then (1 : ℤ) else 0) - if i ∈ boundaryX G then 1 else 0)
          - ((if i ∈ boundaryY F then (1 : ℤ) else 0) - if i ∈ boundaryX F then 1 else 0) := by
      intro i
      unfold gain
      by_cases p : i ∈ boundaryY G <;> by_cases q : i ∈ boundaryY F <;>
        by_cases r : i ∈ boundaryX F <;> by_cases s : i ∈ boundaryX G <;> simp [p, q, r, s]
    have := sum_congr (Eq.refl (range (m - D + 1))) fun i _ => diff (D + i)
    rw [sum_sub_distrib, sum_sub_distrib, a, b, sub_zero] at this
    omega
  have positive : ∀ k, D ≤ k → k < m →
      0 < wordHeight (capX F G D (m - D)) (capY F G D (m - D)) k := by
    intro k h1 h3
    have e : D - 1 + (k - D + 1) = k := by omega
    have a := hF (k - D + 1) (by omega)
    have b := hG (k - D + 1) (by omega)
    rw [e] at a b
    have p : 0 < heightB F k := cwF.height_pos k (by omega)
    have q : 0 < heightB G k := cwG.height_pos k (by omega)
    have l := total (gain G F) (k - D + 1) (by omega)
    have g := total (gain F G) (k - D + 1) (by omega)
    rw [lsum] at l
    rw [gsumZ] at g
    by_contra c
    have x : heightB F k = 1 := by omega
    have y : heightB G k = 1 := by omega
    exact no_common_cut h hD hmN h1 h3 ⟨by omega, x⟩ ⟨by omega, y⟩ input
  have lastH : wordHeight (capX F G D (m - D)) (capY F G D (m - D)) (m - 1) = 1 := by
    rcases hDm.eq_or_lt with c | c
    · have e : m - 1 = D - 1 := by omega
      rw [e, base, bF.2]
    have pos := positive (m - 1) (by omega) (by omega)
    have a := hF (m - D) (by omega)
    have e : D - 1 + (m - D) = m - 1 := by omega
    rw [e] at a
    have prev : heightB F m = heightB F (m - 1) + (wordY F m - wordX F m) := by
      have e2 : m = (m - 1) + 1 := by omega
      unfold heightB
      conv_lhs => rw [e2]
      rw [wordHeight_succ, ← e2]
    have l := lsum
    rw [sum_range_succ, eq_c] at l
    have l0 : 0 ≤ ∑ i ∈ range (m - D), (gain G F (D + i) : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    have am := bit_eq (A := F) (k := m) (by omega)
    have bm := bit_eq (A := G) (k := m) (by omega)
    obtain ⟨x, y, -, -⟩ := bit m hDm hmN
    have c2 := cF.2
    rcases x with x | x <;> rcases y with y | y
    · omega
    · omega
    · have z : gain G F m = 0 := by
        unfold gain
        simp [am.1, am.2, y, x]
      rw [z] at l
      omega
    · omega
  refine ⟨⟨hD, ?_, ?_, agree, bF.2, ?_, bG.2, ?_, ?_, ?_⟩, gsum⟩
  · rw [eq_c, sF]; exact hmN
  · rw [eq_c, sG]; exact hmN
  · rw [eq_c]; exact cF.2
  · rw [eq_c]; exact cG.2
  · rw [eq_c]; exact positive
  · rw [eq_c]; exact lastH

/-! ## The two readings -/

/-- The turned pair has the same true lag. -/
theorem turned_lag (h : Coequal F G N) (hD : 0 < D) (hDN : D < N)
    (low : ∀ i < D, uA h.left i = uA h.right i) (input : ent h.xM D (N - m) ≠ 0) :
    (∀ i < D, uA h.rot.left i = uA h.rot.right i) ∧ uA h.rot.left D ≠ uA h.rot.right D := by
  have lowT : ∀ i < D, uA h.rot.left i = uA h.rot.right i := uA_rotate_agree h hDN.le low
  refine ⟨lowT, fun c => ?_⟩
  have low' : ∀ i < D + 1, uA h.rot.left i = uA h.rot.right i := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | q
    · exact lowT i q
    · rw [q]; exact c
  have := rows_below_lag h.rot (D := D + 1) (by omega) low' (p := D) (by omega) hDN.le
    (N - m) (by omega)
  rw [h.ent_rot, neg_eq_zero] at this
  exact input this

/-- The data of the heads on the pair and on its turn, from the cuts and the one change of each. -/
theorem endData_of_cuts (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (cF : IsCut F m) (cG : IsCut G m) (one : changes F G D m = 1)
    (cFT : IsCut (rotate F) m) (cGT : IsCut (rotate G) m)
    (oneT : changes (rotate F) (rotate G) D m = 1) (input : ent h.xM D (N - m) ≠ 0) :
    EndData F G N D (m - D) := by
  have hmN : m < N := h.span_left ▸ cF.1
  obtain ⟨H, g⟩ := heads_of_cuts h hD hDm low ne cF cG one input
  obtain ⟨lowT, neT⟩ := turned_lag h hD (by omega) low input
  obtain ⟨HT, gT⟩ := heads_of_cuts h.rot hD hDm lowT neT cFT cGT oneT
    (by rw [h.ent_rot]; exact neg_ne_zero.2 input)
  exact ⟨h, by omega, by omega, ne, H, HT, g, gT⟩

/-- The data of the head of `lem:lag-marker`: a coequal pair of lag `D` whose row `D` has its last
input at `m < 2 D`, with no visible difference on the rows `D < i ≤ m`. -/
theorem endData (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0) :
    EndData F G N D (m - D) := by
  obtain ⟨hmN, cF, cG⟩ := head_cuts h hD hDm h2 low ne visible input last
  obtain ⟨lowT, neT⟩ := turned_lag h hD (by omega) low input
  have visibleT : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.rot.xM i (N - j) = 0 :=
    fun i j a b c d => by rw [h.ent_rot, visible i j a b c d, neg_zero]
  obtain ⟨-, cFT, cGT⟩ := head_cuts h.rot hD hDm h2 lowT neT visibleT
    (by rw [h.ent_rot]; exact neg_ne_zero.2 input)
    (fun a ha => by rw [h.ent_rot, last a ha, neg_zero])
  exact endData_of_cuts h hD hDm h2 low ne cF cG
    (head_changes h hD hDm h2 low ne cF cG visible) cFT cGT
    (head_changes h.rot hD hDm h2 lowT neT cFT cGT visibleT) input

/-! ## The intersection fragments -/

private theorem gaussUnit_div_of_mul {x y z : HField} (hy : GaussUnit y) (hz : GaussUnit z)
    (e : x * y = z) : GaussUnit x := by
  obtain ⟨n, d, hn, hd, e1⟩ := hy
  obtain ⟨n', d', hn', hd', e2⟩ := hz
  have mulne : ∀ {a b : Base.CompleteRing},
      (∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) a ≠ 0) →
      (∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) b ≠ 0) →
      ∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) (a * b) ≠ 0 := by
    intro a b ha hb ℓ hℓ
    have : Fact ℓ.Prime := ⟨hℓ⟩
    rw [map_mul]
    exact mul_ne_zero (ha ℓ hℓ) (hb ℓ hℓ)
  refine ⟨n' * d, d' * n, mulne hn' hd, mulne hd' hn, ?_⟩
  simp only [map_mul]
  linear_combination toFrac (integerLift d') * toFrac (integerLift d) * e
    + toFrac (integerLift d) * e2 - x * toFrac (integerLift d') * e1

/-- **The intersection fragments of `lem:lag-marker`.**  They are connected words `P`, `Z` of
span `m`, the entry `[X]_{D,m}` is a Gauss unit, and `[X]_{D,m-i} = [X]_{D,m} [z^i] (U_Z / U_P)`
for `i < D`. -/
theorem lag_caps_of_data (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m)
    (E : EndData F G N D (m - D)) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) (last : ∀ a < N - m, ent h.xM D a = 0) :
    GaussUnit (ent h.xM D (N - m)) ∧
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = m ∧ span Z = m ∧ cellSchur P = cellSchur Z ∧
        ∀ i < D, ent h.xM D (N - m + i) = ent h.xM D (N - m) * coeff i (uS hZ * (uS hP)⁻¹) := by
  obtain ⟨P, Zs, C⟩ := cap_input_words h E.room E.lag E.heads E.turned
  obtain ⟨coeq, α, -, -, sval, -, amp⟩ := cap_input C
  have eq_c : D + (m - D) = m := by omega
  have sP : span P = m := C.capF.span_P.trans eq_c
  have sZ : span (rotate Zs) = m := span_rotate.trans (C.capFs.span_P.trans eq_c)
  obtain ⟨-, row⟩ := amp (by rw [eq_c]; exact last)
  rw [eq_c] at row
  have α_eq : α = ent h.xM D (N - m) := by
    have := row 0 hD
    rw [Nat.add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
      PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one, mul_one] at this
    exact this.symm
  refine ⟨?_, P, rotate Zs, C.left, isConnectedSkew_rotate C.right, sP, sZ, coeq.schur,
    fun i hi => by rw [← α_eq]; exact row i hi⟩
  -- the unit
  have diff : coeff D (uS h.right * (uS h.left)⁻¹) = uA h.right D - uA h.left D := by
    have e1 : uS h.right * (uS h.left)⁻¹ = 1 + (uS h.right - uS h.left) * (uS h.left)⁻¹ := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS h.left)]
      ring
    have z : (PowerSeries.X : PowerSeries HField) ^ D ∣ uS h.right - uS h.left :=
      PowerSeries.X_pow_dvd_iff.mpr fun k hk => by
        simp only [uS, map_sub, PowerSeries.coeff_mk, low k hk, sub_self]
    obtain ⟨w, hw⟩ := z
    have w0 : PowerSeries.constantCoeff w = uA h.right D - uA h.left D := by
      have := congrArg (coeff D) hw
      rw [coeff_X_pow_self, map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
      exact this.symm
    rw [e1, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add, hw, mul_assoc,
      coeff_X_pow_self, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one,
      mul_one, w0]
  refine gaussUnit_div_of_mul (Signal2.gaussUnit_chi C.left)
    (gaussUnit_first_difference h.left h.right (h.span_left.trans h.span_right.symm) low ne) ?_
  rw [← diff, sval, α_eq]

/-- `lag_caps_of_data` from the physical visible zeros on the rows `D < i ≤ m`. -/
theorem lag_caps (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0) :
    GaussUnit (ent h.xM D (N - m)) ∧
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = m ∧ span Z = m ∧ cellSchur P = cellSchur Z ∧
        ∀ i < D, ent h.xM D (N - m + i) = ent h.xM D (N - m) * coeff i (uS hZ * (uS hP)⁻¹) :=
  lag_caps_of_data h hD hDm (endData h hD hDm h2 low ne visible input last) low ne last

/-! ## The tests -/

/-- **`lem:lag-marker`(1), integrality.**  If the vertical test holds at the first order `j` of the
substitution, then `D θ_j` is integral at every prime. -/
theorem lag_marker_vertical (h : Coequal F G N) {J₀ j : ℕ} (hD : 0 < D) (hJ : J₀ < D) (hj : 0 < j)
    (hjN : D + j ≤ N) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (visible : ∀ i c, D < i → i ≤ D + max J₀ j → i ≤ c → c ≤ N → ent h.xM i (N - c) = 0)
    (input : ent h.xM D (N - (D + J₀)) ≠ 0) (last : ∀ a < N - (D + J₀), ent h.xM D a = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0)
    (test : substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0) :
    GaussIntegral (D * coeff (j + 1) φ) := by
  have visible' : ∀ i c, D < i → i ≤ D + J₀ → i ≤ c → c ≤ N → ent h.xM i (N - c) = 0 :=
    fun i c a b d e => visible i c a (by omega) d e
  have unit := (lag_caps h hD (show D ≤ D + J₀ by omega) (by omega) low ne visible' input last).1
  have mN := (head_cuts h hD (show D ≤ D + J₀ by omega) (by omega) low ne visible' input last).1
  exact (vertical_integral h hD (show D ≤ D + J₀ by omega) mN.le hj hjN low last
    (fun c a b => visible (D + j) c (by omega) (by omega) a b) h0 h1 flat test).2 unit

/-- A quotient `D / V` with `0 < D < V` is not integral at every prime. -/
private theorem not_integral_ratio {V : ℕ} (hD : 0 < D) (hDV : D < V) :
    ¬ GaussIntegral ((D : HField) / (V : HField)) := by
  rintro ⟨n, d, hd, e⟩
  have V0 : (V : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have poly : (D : Base.CompleteRing) * d = (V : Base.CompleteRing) * n := by
    have inj : Function.Injective
        (fun p : Base.CompleteRing => toFrac (integerLift p)) := by
      intro a b ab
      refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
      exact IsFractionRing.injective _ HField ab
    apply inj
    simp only [map_mul, map_natCast]
    rw [← e]
    field_simp
  obtain ⟨g, D', V', g0, cop, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left V hD)
  have cancel : (D' : Base.CompleteRing) * d = (V' : Base.CompleteRing) * n := by
    have gne : (g : Base.CompleteRing) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine mul_left_cancel₀ gne ?_
    push_cast at poly
    linear_combination poly
  have V1 : V' ≠ 1 := by
    rintro rfl
    have : 0 < D' := Nat.pos_of_mul_pos_right hD
    nlinarith
  set p := V'.minFac with hp
  have prime : p.Prime := Nat.minFac_prime V1
  have : Fact p.Prime := ⟨prime⟩
  have m := congrArg (MvPolynomial.map (Int.castRingHom (ZMod p))) cancel
  have Vp : (V' : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 V'.minFac_dvd
  have Dp : (D' : ZMod p) ≠ 0 := fun c => by
    have a := (ZMod.natCast_eq_zero_iff _ _).1 c
    exact prime.ne_one (Nat.dvd_one.1 (cop ▸ Nat.dvd_gcd a V'.minFac_dvd))
  rw [map_mul, map_mul, map_natCast, map_natCast,
    ← map_natCast (MvPolynomial.C : ZMod p →+* MvPolynomial ℕ+ (ZMod p)) V', Vp, map_zero,
    zero_mul, ← map_natCast (MvPolynomial.C : ZMod p →+* MvPolynomial ℕ+ (ZMod p)) D',
    mul_eq_zero, MvPolynomial.C_eq_zero] at m
  exact m.elim Dp (hd p prime)

/-- **The first discrepancy of the two fragments is primitive.**  If the quotient `U_Z / U_P` has
no term of positive order below `j`, its term of order `j` is `-V θ` and `D θ` is integral at
every prime, with `0 < D < V`, then `θ = 0`. -/
theorem first_discrepancy {P Z : Diagram} (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (sPZ : span P = span Z) {j V : ℕ} (hD : 0 < D) (j0 : 0 < j) (gap : D < V)
    (zeros : ∀ i, 0 < i → i < j → coeff i (uS hZ * (uS hP)⁻¹) = 0) {θ : HField}
    (Sj : coeff j (uS hZ * (uS hP)⁻¹) = -((V : HField) * θ))
    (int : GaussIntegral ((D : HField) * θ)) : θ = 0 := by
  set S := uS hZ * (uS hP)⁻¹ with hS
  by_contra θne
  have V0 : (V : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have Sne : coeff j S ≠ 0 := by
    rw [Sj]; exact neg_ne_zero.2 (mul_ne_zero V0 θne)
  have S1 : (PowerSeries.X : PowerSeries HField) ^ j ∣ S - 1 := by
    refine PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_
    rw [map_sub, PowerSeries.coeff_one]
    split_ifs with i0
    · rw [i0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hS, map_mul,
        PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
        PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one, sub_self]
    · rw [sub_zero]
      exact zeros i (by omega) hi
  have prod : uS hZ - uS hP = (S - 1) * uS hP := by
    rw [sub_mul, one_mul, hS, mul_assoc,
      PowerSeries.inv_mul_cancel _ (constantCoeff_uS hP), mul_one]
  have lowZ : ∀ i < j, uA hP i = uA hZ i := fun i hi => by
    have d := PowerSeries.X_pow_dvd_iff.1 (S1.mul_right (uS hP)) i hi
    rw [← prod, map_sub, sub_eq_zero, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at d
    exact d.symm
  have first : uA hZ j - uA hP j = coeff j S := by
    obtain ⟨w, hw⟩ := S1
    have a : coeff j (S - 1) = PowerSeries.constantCoeff w := by
      rw [hw, coeff_X_pow_self]
    have b : coeff j (uS hZ - uS hP) = PowerSeries.constantCoeff w := by
      rw [prod, hw, mul_assoc, coeff_X_pow_self, map_mul, constantCoeff_uS_one, mul_one]
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at a
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← a] at b
    exact b
  have u : GaussUnit (coeff j S) := by
    rw [← first]
    exact gaussUnit_first_difference hP hZ sPZ lowZ fun c => Sne (by
      rw [← first, c, sub_self])
  refine not_integral_ratio hD gap (GaussIntegral.of_mul_unit u ?_)
  have e : (D : HField) / V * coeff j S = -(D * θ) := by
    rw [Sj]
    field_simp
  rw [e]
  exact int.neg

/-- **`lem:lag-marker`(2).**  With the vertical and transverse tests through `s < D`, the
substitution is trivial through order `s`, and the entire rows `D + j`, `0 < j ≤ s`, vanish before
and after it. -/
theorem lag_marker_tests (h : Coequal F G N) {J₀ s : ℕ} (hD : 0 < D) (hJ : J₀ < D) (hs : s < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (far : ∀ y, D + J₀ < y → y ≤ D + s → y + (D + J₀) ≤ N →
      ent h.xM (y + D) (N - (y + (D + J₀))) = 0)
    (visible : ∀ i j, D < i → i ≤ D + max J₀ s → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - (D + J₀)) ≠ 0) (last : ∀ a < N - (D + J₀), ent h.xM D a = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (vertical : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0)
    (transverse : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) D (N - (D + J₀) + j) = 0) :
    (∀ t, 2 ≤ t → t ≤ s + 1 → coeff t φ = 0) ∧
      ∀ j, 0 < j → j ≤ s →
        ent h.xM D (N - (D + J₀) + j) = 0 ∧ (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
          ∀ q ≤ N, substXY φ (ent h.xM) (D + j) q = 0 := by
  classical
  have visible' : ∀ i j, D < i → i ≤ D + J₀ → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0 :=
    fun i j a b c d => visible i j a (by omega) c d
  obtain ⟨unit, P, Z, hP, hZ, sP, sZ, -, amp⟩ :=
    lag_caps h hD (show D ≤ D + J₀ by omega) (by omega) low ne visible' input last
  have hne : ¬ IsTranslate F G := fun ht => ne (congrFun
    (uA_congr h.left h.right (h.span_left.trans h.span_right.symm)
      fun k hk => words_of_isTranslate h.left ht hk) D)
  have half : 2 * D < N := h.span_left ▸ eq_half h.left h.right h.schur hne hD low ne
  have mN : D + J₀ < N := (head_cuts h hD (show D ≤ D + J₀ by omega) (by omega) low ne visible'
    input last).1
  -- the row `D` is past the antidiagonal
  have gap : D < N - (D + J₀) := by
    by_contra c
    rcases (not_lt.1 c).lt_or_eq with lt | eq
    · apply input
      rw [h.ent_skew, rows_below_lag h hD low lt (by omega) D (by omega), neg_zero]
    · apply input
      have s := h.ent_skew D D
      rw [eq]
      have two : (2 : HField) * ent h.xM D D = 0 := by linear_combination s
      exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have row : ∀ j, 0 < j → j ≤ s → (∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) →
      (∀ i, 0 < i → i < j → ent h.xM D (N - (D + J₀) + i) = 0) →
      coeff (j + 1) φ = 0 ∧ ent h.xM D (N - (D + J₀) + j) = 0 := by
    intro j j0 js flat zeros
    have tr := transverse_entry h hD (show D ≤ N by omega) j0 low last h0 h1 flat
    rw [transverse j j0 js] at tr
    have coeffj := amp j (by omega)
    set S := uS hZ * (uS hP)⁻¹ with hS
    set θ := coeff (j + 1) φ with hθ
    set V := N - (D + J₀) with hV
    set α := ent h.xM D V with hα
    have α0 : α ≠ 0 := input
    have Sj : coeff j S = -((V : HField) * θ) := by
      have : α * (coeff j S + V * θ) = 0 := by linear_combination -tr - coeffj
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left α0)
    have θ0 : θ = 0 := by
      refine first_discrepancy hP hZ (sP.trans sZ.symm) hD j0 gap (fun i i0 hi => ?_) Sj
        ((vertical_integral h hD (show D ≤ D + J₀ by omega) (by omega) j0 (by omega) low
          last (fun c a b => visible (D + j) c (by omega) (by omega) a b) h0 h1 flat
          (vertical j j0 js)).2 unit)
      have z := amp i (by omega)
      rw [zeros i i0 hi] at z
      exact (mul_eq_zero.1 z.symm).resolve_left α0
    refine ⟨θ0, ?_⟩
    rw [θ0, mul_zero, zero_mul, add_zero] at tr
    exact tr.symm
  have flat : ∀ j ≤ s, (∀ t, 2 ≤ t → t ≤ j + 1 → coeff t φ = 0) ∧
      ∀ i, 0 < i → i ≤ j → ent h.xM D (N - (D + J₀) + i) = 0 := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨fun t a b => by omega, fun i a b => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, z⟩ := ih (by omega)
      obtain ⟨θ0, e0⟩ := row (j + 1) (by omega) hj f fun i a b => z i a (by omega)
      refine ⟨fun t a b => ?_, fun i a b => ?_⟩
      · rcases b.lt_or_eq with q | rfl
        · exact f t a (by omega)
        · exact θ0
      · rcases b.lt_or_eq with q | rfl
        · exact z i a (by omega)
        · exact e0
  obtain ⟨all, zeros⟩ := flat s le_rfl
  refine ⟨all, fun j j0 js => ⟨zeros j j0 js, ?_⟩⟩
  exact vertical_row h hD hJ j0 (by omega) low ne
    (fun y a b c => far y a (by omega) c)
    (fun i c a b d e => visible i c a (by omega) d e) input last h0 h1
    (fun t a b => all t a (by omega)) (vertical j j0 js)

/-- **`lem:lag-marker`(2), the unions.**  With the tests through `s ≥ ω`, the two unions of the
heads at `D` and at `N - m` are the initial mask through `ω`, the two intersections are the final
mask, and the heads are exchanged between the two ends. -/
theorem lag_marker_unions (h : Coequal F G N) {J₀ s : ℕ} (hD : 0 < D) (hJs : J₀ ≤ s) (hs : s < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (far : ∀ y, D + J₀ < y → y ≤ D + s → y + (D + J₀) ≤ N →
      ent h.xM (y + D) (N - (y + (D + J₀))) = 0)
    (visible : ∀ i j, D < i → i ≤ D + s → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - (D + J₀)) ≠ 0) (last : ∀ a < N - (D + J₀), ent h.xM D a = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (vertical : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0)
    (transverse : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) D (N - (D + J₀) + j) = 0) :
    labels F D J₀ ∪ labels G D J₀ = labels F 0 J₀ ∧
      labels F D J₀ ∩ labels G D J₀ = labels F (N - J₀) J₀ ∧
      labels F (N - (D + J₀)) J₀ ∪ labels G (N - (D + J₀)) J₀ = labels F 0 J₀ ∧
      labels F (N - (D + J₀)) J₀ ∩ labels G (N - (D + J₀)) J₀ = labels F (N - J₀) J₀ ∧
      labels F (N - (D + J₀)) J₀ = labels G D J₀ ∧
      labels G (N - (D + J₀)) J₀ = labels F D J₀ := by
  have max : max J₀ s = s := max_eq_right hJs
  obtain ⟨-, rows⟩ := lag_marker_tests h hD (by omega) hs low ne far (by rw [max]; exact visible)
    input last h0 h1 vertical transverse
  have E := endData h hD (show D ≤ D + J₀ by omega) (by omega) low ne
    (fun i j a b c d => visible i j a (by omega) c d) input last
  rw [show D + J₀ - D = J₀ by omega] at E
  have tr : ∀ j, 0 < j → j < s + 1 → ent E.pair.xM D (N - (D + J₀) + j) = 0 :=
    fun j j0 js => (rows j j0 (by omega)).1
  have resp : ∀ i, 0 < i → i ≤ J₀ → ent E.pair.xM (D + i) (N - (D + J₀)) = 0 :=
    fun i i0 ic => (rows i i0 (by omega)).2.1 _ (by omega)
  have u := heads_union_inter E (b := s + 1) (by omega) (by omega) tr resp
  have r := heads_reverse E (b := s + 1) (by omega) (by omega) tr resp
  exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2, r.1, r.2⟩

end SkewExistenceAyb.LagMarker
