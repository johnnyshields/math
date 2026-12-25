/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LowerMatch
import SkewExistenceAyb.Coefficient.HeadRankUnits
import SkewExistenceAyb.Coefficient.LagCorner
import SkewExistenceAyb.Coefficient.Opening

/-!
# The head of a lag corner

The head assertions of `lem:lag-corner` of `shields-2026-skew-existence-ayb.tex`: on a coequal
arrow of lag `D` whose visible difference on the rows `D < i ≤ m < 2 D` vanishes and whose row `D`
has its last input at `m`, both words have a cut after `m` and there is exactly one change on
`[D, m]`.  Hence `lem:lag-corner` follows with no further hypothesis, and so does
`lem:lag-marker` on the rows up to a cut below `2 D`.
-/

namespace SkewExistenceAyb.Coefficient

open Finset Matrix SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff X)

/-! ## Entries of an individual inverse -/

/-- `C_A = -M_{1/U_A} L_A M_{1/U_{A*}}` in the unreflected indices. -/
theorem ent_cM_product {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) :
    ent (cM hA hN) i (N - j)
      = -(toep N (uS hA)⁻¹ * lM hA hN * toep N (uS (isConnectedSkew_rotate hA))⁻¹)
          ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq]
  have hrev : (⟨N - j, by omega⟩ : Fin (N + 1)).rev = ⟨j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [hrev]

private theorem inv_coeff_zero {A : Diagram} (hA : IsConnectedSkew A) :
    coeff 0 (uS hA)⁻¹ = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
    PowerSeries.constantCoeff_mk, uA_zero, inv_one]

/-- The column `s` of an item inverse against the zero seat vanishes. -/
private theorem ent_cM_column_zero {D : Diagram} (hD : IsConnectedSkew D) {s : ℕ}
    (hs : span D = s) (p : ℕ) : ent (cM hD hs) p 0 = 0 := by
  by_cases hp : p < s + 1
  swap
  · unfold ent
    rw [dite_eq_right fun c => hp c.1]
  have hs' : span (rotate D) = s := span_rotate.trans hs
  have e := cM_rotate hD hs hs'
  rw [ent_of_lt _ hp (Nat.succ_pos s)]
  have : cM hD hs ⟨p, hp⟩ ⟨0, Nat.succ_pos s⟩
      = cM (isConnectedSkew_rotate hD) hs' 0 ⟨p, hp⟩ := by
    rw [e, transpose_apply]
    rfl
  rw [this, cM, mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [qM_zero_row, zero_mul]

/-- **The other border of an item**: `[C_A]_{a+k, a+s} = -ν[k] / χ_D`. -/
theorem border_entry {A D : Diagram} {a s N : ℕ} (h : ItemOf A a s D) (hA : IsConnectedSkew A)
    (hN : span A = N) {k : ℕ} (hk : k ≤ s) :
    ent (cM hA hN) (a + k) (N - (a + s)) = -(coeff k (h.nu hA) * (chi h.connected)⁻¹) := by
  have e := h.local_block hA hN (x := k) (y := 0) hk (Nat.zero_le _)
  rw [Nat.sub_zero] at e
  have mu0 : coeff 0 (h.mu hA) = 1 := by
    rw [ItemOf.mu, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
      PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]
  rw [e]
  simp only [zero_add, range_one, sum_singleton, and_true, Nat.sub_zero, mu0, mul_one,
    ent_cM_column_zero h.connected h.span_eq, zero_sub]
  rw [sum_eq_single 0]
  · rw [ite_eq_left rfl, Nat.sub_zero, mul_neg]
  · intro p _ hp
    rw [ite_eq_right hp, neg_zero, mul_zero]
  · intro c
    exact absurd (mem_range.mpr (Nat.succ_pos k)) c

/-- A visible entry of the difference which compares two items with one opening and one end, in one
class, cannot vanish below the intrinsic lag. -/
theorem border_ne_zero {F G C C' : Diagram} {N : ℕ} (h : Coequal F G N) {a s k D : ℕ}
    (hC : ItemOf F a s C) (hC' : ItemOf G a s C') (hchi : chi hC'.connected = chi hC.connected)
    (hks : k ≤ s) (hkD : k < D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (cl : ∀ i < k, uA hC.connected i = uA hC'.connected i)
    (ck : uA hC.connected k ≠ uA hC'.connected k) :
    ent h.xM (a + k) (N - (a + s)) ≠ 0 := by
  have aN : a + s < N := h.span_left ▸ hC.lt_span
  have e : ent h.xM (a + k) (N - (a + s))
      = ent (cM h.right h.span_right) (a + k) (N - (a + s))
        - ent (cM h.left h.span_left) (a + k) (N - (a + s)) := by
    simp only [Coequal.xM]
    rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
      ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]
  rw [e, border_entry hC h.left h.span_left hks, border_entry hC' h.right h.span_right hks, hchi]
  have hF0 : PowerSeries.constantCoeff (uS h.left) ≠ 0 := constantCoeff_uS _
  have hG0 : PowerSeries.constantCoeff (uS h.right) ≠ 0 := constantCoeff_uS _
  have diff : coeff k (hC'.nu h.right) - coeff k (hC.nu h.left)
      = uA hC'.connected k - uA hC.connected k := by
    have inv : (X : PowerSeries HField) ^ D ∣ (uS h.right)⁻¹ - (uS h.left)⁻¹ := by
      have agree : (X : PowerSeries HField) ^ D ∣ uS h.left - uS h.right :=
        PowerSeries.X_pow_dvd_iff.mpr fun i hi => by
          simp only [uS, map_sub, PowerSeries.coeff_mk, low i hi, sub_self]
      have : (uS h.right)⁻¹ - (uS h.left)⁻¹
          = (uS h.left - uS h.right) * ((uS h.right)⁻¹ * (uS h.left)⁻¹) := by
        have x1 := PowerSeries.mul_inv_cancel _ hF0
        have x2 := PowerSeries.mul_inv_cancel _ hG0
        linear_combination (-(uS h.right)⁻¹) * x1 + (uS h.left)⁻¹ * x2
      rw [this]
      exact agree.mul_right _
    have s1 : coeff k (hC'.nu h.right) = coeff k (uS hC'.connected * (uS h.left)⁻¹) := by
      have : (X : PowerSeries HField) ^ D ∣
          hC'.nu h.right - uS hC'.connected * (uS h.left)⁻¹ := by
        rw [ItemOf.nu, ← mul_sub]
        exact inv.mul_left _
      have := PowerSeries.X_pow_dvd_iff.mp this k hkD
      rwa [map_sub, sub_eq_zero] at this
    rw [s1, ItemOf.nu, ← map_sub, ← sub_mul, PowerSeries.coeff_mul, sum_eq_single (k, 0)]
    · rw [inv_coeff_zero, mul_one, map_sub, uS, uS, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
    · intro p hp hne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have : p.1 < k := by
        have : p.2 ≠ 0 := fun c => hne (Prod.ext (show p.1 = k by omega) c)
        omega
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, cl p.1 this, sub_self,
        zero_mul]
    · intro c
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)) c
  intro c
  have : (coeff k (hC'.nu h.right) - coeff k (hC.nu h.left)) * (chi hC.connected)⁻¹ = 0 := by
    linear_combination -c
  rw [diff] at this
  exact (mul_eq_zero.mp this).elim (fun d => ck (sub_eq_zero.mp d).symm)
    (inv_ne_zero (chi_ne_zero _))

/-! ## Items at a cut -/

/-- The item of a word at an opening: a neutral letter with input `0` or `-χ_P`, or a positive
item with the input of `eq:opening`. -/
theorem item_at {A P : Diagram} (hA : IsConnectedSkew A) (hP : IsConnectedSkew P) {l : ℕ}
    (hl : 1 ≤ l) (hlN : l < span A) (hcut : IsCut A (l - 1)) (hPs : span P = l)
    (hPu : ∀ i < l, uA hP i = uA hA i) :
    (IsCut A l ∧ (uA hA l = 0 ∨ uA hA l = -chi hP)) ∨
      ∃ (s : ℕ) (C : Diagram) (hC : ItemOf A l s C), 0 < s ∧
        uA hA l = itemInput hP hC.connected l s := by
  have hcw := closedWord_wordX_wordY hA
  have hcut1 : wordHeight (wordX A) (wordY A) (l - 1) = 1 := hcut.2
  rcases exists_item_of_cut hcw hl hlN hcut1 with h | ⟨b, hb, hitem⟩
  swap
  · obtain ⟨C, hC⟩ := exists_itemOf hA hitem hb
    have := hitem.lt
    exact Or.inr ⟨b - l, C, hC, by omega, uA_opening hA hP hC hPs hPu⟩
  refine Or.inl ⟨⟨hlN, h.2.2⟩, ?_⟩
  have hbin := hcw.binary l hl hlN
  have hXY : wordX A l = wordY A l := by
    have e := wordHeight_succ (wordX A) (wordY A) (l - 1)
    rw [show l - 1 + 1 = l by omega, h.2.2, hcut1] at e
    omega
  rcases hbin.2 with hY | hY
  · refine Or.inl ((isInput_uA hA).support l fun hm => ?_)
    simp only [boundaryY, Finset.mem_filter] at hm
    rw [hY] at hm
    exact zero_ne_one hm.2
  refine Or.inr ?_
  have hX : wordX A l = 1 := hXY.trans hY
  have htest : heat (uA hA) l = 0 := by
    refine (isInput_uA hA).test l ?_ (by omega)
    simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hX⟩
  have hchi : heat (uA hP) l = chi hP := by rw [← hPs]; exact vA_span hP
  have h0 : hK 0 = 1 := by simp [hK]
  have e : heat (uA hA) l = heat (uA hP) l + uA hA l := by
    unfold heat
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, h0, one_mul, one_mul,
      uA_of_le hP hPs.le, add_zero]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j hj => by
      rw [hPu j (Finset.mem_range.mp hj)])
  rw [e, hchi] at htest
  exact eq_neg_of_add_eq_zero_right htest

theorem dh_ne_zero_of_simple {a : ℕ+} {x : HField} (h : SimpleZero a x ∨ SimplePole a x) :
    dh a x ≠ 0 := by
  have h1 : dh a (1 : HField) = 0 := by simpa using dh_algebraMap a 1
  rcases h with ⟨u, w, hu, hw, u0, e⟩ | ⟨z, u, w, hz, hu, hw, u0, e⟩
  · rw [e, dh_add, dh_mul, hu, hw, dh_hK_self]
    simpa using u0
  · have den : dh a (hK a + w) = 1 := by rw [dh_add, dh_hK_self, hw, add_zero]
    have d0 : hK a + w ≠ 0 := by
      intro c
      rw [c, dh_zero] at den
      exact zero_ne_one den
    rw [e, dh_add, hz, zero_add, dh_quot a d0, hu, den, zero_mul, zero_sub, mul_one]
    exact div_ne_zero (neg_ne_zero.mpr u0) (pow_ne_zero _ d0)

/-! ## The one-sided cover -/

/-- If one word has a cut after `m` and the other does not, a visible entry of the difference in a
row between the other's last cut and `m` is nonzero. -/
theorem cut_of_visible {E H : Diagram} (hE : IsConnectedSkew E) (hH : IsConnectedSkew H) {N : ℕ}
    (hEN : span E = N) (hHN : span H = N) {e m : ℕ} (heH : IsCut H e) (hem : e ≤ m)
    (hmE : IsCut E m)
    (vis : ∀ i j, e < i → i ≤ m → i ≤ j → j ≤ N →
      ent (cM hE hEN) i (N - j) = ent (cM hH hHN) i (N - j)) : IsCut H m := by
  have hmN : m < N := hEN ▸ hmE.1
  have hcwH := closedWord_wordX_wordY hH
  refine ⟨by omega, ?_⟩
  by_contra hm
  have hm1 : m + 1 < span H := by
    rcases (show m + 1 < N ∨ m + 1 = N by omega) with c | c
    · omega
    · have := hcwH.height_pred
      rw [hHN, show N - 1 = m by omega] at this
      exact absurd this hm
  obtain ⟨a, b, ha, hb, hitem, hbN⟩ := exists_covering_item hH (u := m) (v := m + 1)
    (by have := heH.1; have := hmE.1; have : 0 < m := by
          rcases Nat.eq_zero_or_pos m with c | c
          · exact absurd (by rw [c]; exact hcwH.height_first) hm
          · exact c
        omega)
    (Nat.lt_succ_self m) hm1 (fun c h1 h2 hc => by
      have : c = m := by omega
      exact hm (this ▸ hc.2))
  have hea : e < a := by
    by_contra c
    have := hitem.above e (by omega) (by omega)
    have h1 : heightB H e = 1 := heH.2
    rw [heightB] at h1
    omega
  obtain ⟨C, hC⟩ := exists_itemOf hH hitem hbN
  have hab : a + (b - a) = b := by omega
  have ex := hC.extreme_ne_zero hH hHN
  rw [hab] at ex
  apply ex
  rw [← vis a b hea ha (by omega) (by omega),
    cM_eq_zero_of_cut hE hEN hmE ha (by omega) (by omega)]

/-! ## The head -/

private theorem item_eq {P C C' : Diagram} (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') {l s : ℕ} (hchi : chi hC' = chi hC)
    (hu : uA (isConnectedSkew_rotate hC) = uA (isConnectedSkew_rotate hC')) :
    itemInput hP hC' l s = itemInput hP hC l s := by
  have hS' : uS (isConnectedSkew_rotate hC') = uS (isConnectedSkew_rotate hC) := by
    ext i
    simp only [uS, PowerSeries.coeff_mk, hu]
  unfold itemInput
  rw [hchi, hS']

private theorem eq_of_highest {a b : ℕ+} {x : HField} (ha : HighestLetter a x) (ha' : dh a x ≠ 0)
    (hb : HighestLetter b x) (hb' : dh b x ≠ 0) : a = b := by
  rcases lt_trichotomy a b with c | c | c
  · exact absurd (ha b c) hb'
  · exact c
  · exact absurd (hb a c) ha'

/-- The log coefficient at the lag is `D` times the difference of the inputs. -/
private theorem zlog_at_lag {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    {D : ℕ} (hD : 0 < D) (low : ∀ i < D, uA hF i = uA hG i) :
    coeff D (zlog hG) - coeff D (zlog hF) = D * (uA hG D - uA hF D) := by
  have rec_eq : ∀ {A : Diagram} (hA : IsConnectedSkew A) (n : ℕ),
      ∑ p ∈ antidiagonal n, coeff p.1 (zlog hA) * uA hA p.2 = n * uA hA n := by
    intro A hA n
    have e : zlog hA * uS hA = X * PowerSeries.derivative (uS hA) := by
      rw [zlog, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA), mul_one]
    have := congrArg (coeff n) e
    rw [PowerSeries.coeff_mul] at this
    simp only [uS, PowerSeries.coeff_mk] at this
    refine this.trans ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      push_cast
      ring
  have z0 : ∀ {A : Diagram} (hA : IsConnectedSkew A), coeff 0 (zlog hA) = 0 := by
    intro A hA
    have := rec_eq hA 0
    simpa [uA_zero] using this
  have same : ∀ k < D, coeff k (zlog hG) = coeff k (zlog hF) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have a := rec_eq hF k
      have b := rec_eq hG k
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self,
        uA_zero, mul_one] at a b
      rw [eq_sub_of_add_eq' a, eq_sub_of_add_eq' b, low k hk]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [ih i this (by omega), low (k - i) (by omega)]
  have a := rec_eq hF D
  have b := rec_eq hG D
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self, uA_zero,
    mul_one] at a b
  have s : ∑ i ∈ range D, coeff i (zlog hG) * uA hG (D - i)
      = ∑ i ∈ range D, coeff i (zlog hF) * uA hF (D - i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with c | c
    · rw [c, z0, z0, zero_mul, zero_mul]
    · rw [same i this, low (D - i) (by omega)]
  linear_combination b - a - s

/-- **The head of a lag corner has both cuts after `m`.** -/
theorem head_cuts {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (h2 : m < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0) :
    m < N ∧ IsCut F m ∧ IsCut G m := by
  classical
  have hmN : m < N := by
    by_contra c
    apply input
    rw [show N - m = 0 by omega]
    unfold ent
    split_ifs with hh
    · exact h.xM_zero_col _
    · rfl
  refine ⟨hmN, ?_⟩
  obtain ⟨words, cutF, -, cutG, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
  have hFN := h.span_left
  have hGN := h.span_right
  have hDN : D < N := by omega
  -- the highest letter of the difference at the lag is `h_m`
  set Δ := uA h.right D - uA h.left D with hΔ
  have row : ∀ a : ℕ+, (a : ℕ) ≤ N →
      dh a Δ = ∑ b ∈ range (N - a + 1), ent h.xM D b * coeff (N - a - b) (wS h.left) :=
    fun a ha => dh_row h a ha (by omega) hD (zlog_at_lag h.left h.right hD low)
  set am : ℕ+ := ⟨m, by omega⟩ with ham
  have top : dh am Δ ≠ 0 := by
    rw [row am (show m ≤ N by omega), sum_eq_single (N - m)]
    · change ent h.xM D (N - m) * coeff (N - m - (N - m)) (wS h.left) ≠ 0
      rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one,
        mul_one]
      exact input
    · intro b hb hne
      have := mem_range.mp hb
      change b < N - m + 1 at this
      rw [last b (by omega), zero_mul]
    · intro c
      exact absurd (mem_range.mpr (show N - m < N - m + 1 by omega)) c
  have high : HighestLetter am Δ := by
    intro a ha
    have ha' : m < (a : ℕ) := ha
    by_cases haN : (a : ℕ) ≤ N
    · rw [row a haN]
      refine sum_eq_zero fun b hb => ?_
      have := mem_range.mp hb
      rw [last b (by omega), zero_mul]
    · rw [hΔ, dh_sub, dh_uA h.right (by omega), dh_uA h.left (by omega), sub_zero]
  have level : ∀ {a : ℕ+}, HighestLetter a Δ → (SimpleZero a Δ ∨ SimplePole a Δ) →
      (a : ℕ) = m := by
    intro a h1 h3
    have := eq_of_highest h1 (dh_ne_zero_of_simple h3) high top
    rw [this]
    rfl
  -- the two items at the lag
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix h.left cutF
  have hPs' : span P = D := by omega
  have atF := item_at h.left hP (show 1 ≤ D by omega) (hFN ▸ hDN) cutF hPs'
    fun i hi => hPu i (by omega)
  have atG := item_at h.right hP (show 1 ≤ D by omega) (hGN ▸ hDN) cutG hPs'
    fun i hi => (hPu i (by omega)).trans (low i hi)
  -- it suffices that both items end by `m` and one of them at `m`
  have finish : ∀ eF eG : ℕ, IsCut F eF → IsCut G eG → eF ≤ m → eG ≤ m → D ≤ eF → D ≤ eG →
      (eF = m ∨ eG = m) → IsCut F m ∧ IsCut G m := by
    intro eF eG cF cG leF leG DF DG one
    rcases one with c | c
    · have cFm : IsCut F m := c ▸ cF
      refine ⟨cFm, cut_of_visible h.left h.right hFN hGN cG leG cFm fun i j h1 h3 h4 h5 => ?_⟩
      have v := visible i j (by omega) h3 h4 h5
      simp only [Coequal.xM] at v
      rw [ent_of_lt _ (by omega) (by omega), Matrix.sub_apply, sub_eq_zero] at v
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega)]
      exact v.symm
    · have cGm : IsCut G m := c ▸ cG
      refine ⟨cut_of_visible h.right h.left hGN hFN cF leF cGm fun i j h1 h3 h4 h5 => ?_, cGm⟩
      have v := visible i j (by omega) h3 h4 h5
      simp only [Coequal.xM] at v
      rw [ent_of_lt _ (by omega) (by omega), Matrix.sub_apply, sub_eq_zero] at v
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega)]
      exact v
  have neΔ : Δ ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  rcases atF with ⟨cF, vF⟩ | ⟨s, C, hC, hs, vF⟩ <;>
    rcases atG with ⟨cG, vG⟩ | ⟨s', C', hC', hs', vG⟩
  · have concl : HighestLetter ⟨D, by omega⟩ Δ ∧ SimpleZero ⟨D, by omega⟩ Δ := by
      rcases vF with a | a <;> rcases vG with b | b
      · exact absurd (by rw [hΔ, a, b, sub_self]) neΔ
      · exact neutral_pair hP (show 1 ≤ D by omega) hPs' a b _ (Or.inl rfl)
      · exact neutral_pair hP (show 1 ≤ D by omega) hPs' b a _ (Or.inr rfl)
      · exact absurd (by rw [hΔ, a, b, sub_self]) neΔ
    have e := level concl.1 (Or.inl concl.2)
    change D = m at e
    exact finish D D cF cG (by omega) (by omega) le_rfl le_rfl (Or.inl e)
  · have concl := item_neutral hP hC'.connected (show 1 ≤ D by omega) hPs' hC'.span_eq hs' vF Δ
      (Or.inl (by rw [hΔ, vG]))
    have e := level concl.1 (Or.inl concl.2)
    change D + s' = m at e
    exact finish D (D + s') cF hC'.cut_right (by omega) (by omega) le_rfl (by omega) (Or.inr e)
  · have concl := item_neutral hP hC.connected (show 1 ≤ D by omega) hPs' hC.span_eq hs vG Δ
      (Or.inr (by rw [hΔ, vF]))
    have e := level concl.1 (Or.inl concl.2)
    change D + s = m at e
    exact finish (D + s) D hC.cut_right cG (by omega) (by omega) (by omega) le_rfl (Or.inl e)
  by_cases hsame : cellSchur C = cellSchur C' ∧ s = s'
  swap
  · have hcls : cellSchur C ≠ cellSchur C' := by
      intro c
      refine hsame ⟨c, ?_⟩
      rw [← hC.span_eq, ← hC'.span_eq]
      exact (coequal_invariants hC.connected hC'.connected c).1
    rcases le_total s s' with c | c
    · have concl := class_change hP hC.connected hC'.connected (show 1 ≤ D by omega) hPs'
        hC.span_eq hC'.span_eq c hs' hcls Δ (Or.inl (by rw [hΔ, vF, vG]))
      have e := level concl.1 (Or.inl concl.2)
      change D + s' = m at e
      exact finish (D + s) (D + s') hC.cut_right hC'.cut_right (by omega) (by omega)
        (by omega) (by omega) (Or.inr e)
    · have concl := class_change hP hC'.connected hC.connected (show 1 ≤ D by omega) hPs'
        hC'.span_eq hC.span_eq c hs (Ne.symm hcls) Δ (Or.inr (by rw [hΔ, vF, vG]))
      have e := level concl.1 (Or.inl concl.2)
      change D + s = m at e
      exact finish (D + s) (D + s') hC.cut_right hC'.cut_right (by omega) (by omega)
        (by omega) (by omega) (Or.inl e)
  exfalso
  obtain ⟨hcls, rfl⟩ := hsame
  have hCc := hC.connected
  have hCc' := hC'.connected
  have hsp : span C = span C' := hC.span_eq.trans hC'.span_eq.symm
  have hchi : chi hC'.connected = chi hC.connected := by
    have hL : lastLetter hC'.connected = lastLetter hC.connected := Subtype.ext hsp.symm
    simp only [chi, hL, hcls]
  have hEc := isConnectedSkew_rotate hCc
  have hEc' := isConnectedSkew_rotate hCc'
  have hEs : span (rotate C) = s := span_rotate.trans hC.span_eq
  have hEs' : span (rotate C') = s := span_rotate.trans hC'.span_eq
  have hne : ¬ IsTranslate C C' := by
    intro ht
    have hu : uA hC.connected = uA hC'.connected :=
      uA_congr hC.connected hC'.connected hsp fun j hj => words_of_isTranslate hCc ht hj
    have hS : uS hC.connected = uS hC'.connected := by
      ext i
      simp only [uS, PowerSeries.coeff_mk, hu]
    have hu' : uA hEc = uA hEc' := by
      refine uA_congr hEc hEc' (hEs.trans hEs'.symm) fun j hj => ?_
      have hj' : j ≤ s := hEs ▸ hj
      have w := words_of_isTranslate hCc ht (k := s - j) (by rw [hC.span_eq]; omega)
      have e : span C' = s := hC'.span_eq
      rw [wordX_rotate hCc' (by omega), wordX_rotate hCc (by rw [hC.span_eq]; omega),
        wordY_rotate hCc' (by omega), wordY_rotate hCc (by rw [hC.span_eq]; omega), e,
        hC.span_eq, w.1, w.2]
      exact ⟨rfl, rfl⟩
    apply neΔ
    rw [hΔ, vF, vG, item_eq hP hCc hCc' hchi hu', sub_self]
  have hEne : ¬ IsTranslate (rotate C) (rotate C') := by
    intro ⟨v, hv⟩
    have hu' : uA hEc = uA hEc' := by
      refine uA_congr hEc hEc' (hEs.trans hEs'.symm) fun j hj => ?_
      exact words_of_isTranslate hEc ⟨v, hv⟩ hj
    apply neΔ
    rw [hΔ, vF, vG, item_eq hP hCc hCc' hchi hu', sub_self]
  obtain ⟨k, hk1, hks, -, -, hku, a1, -, hd1, -⟩ :=
    first_difference_unconditional hEc hEc' hEs hEs' hEne
  have hkne : uA hEc k ≠ uA hEc' k := fun c => hd1 (by rw [c, sub_self, dh_zero])
  have concl := same_class hP hCc hCc' (show 1 ≤ D by omega) hPs' hC.span_eq hC'.span_eq hs
    hcls hk1 hks hku hkne
  have eΔ : itemInput hP hCc' D s - itemInput hP hCc D s = Δ := by rw [hΔ, vF, vG]
  rw [eΔ] at concl
  have half : 2 * k < s := by
    have := eq_half hEc hEc' (by rw [cellSchur_rotate, cellSchur_rotate, hcls]) hEne
      (show 0 < k by omega) hku hkne
    rwa [hEs] at this
  rcases Nat.lt_or_ge k D with c | c
  swap
  · obtain ⟨hh, hz⟩ := concl.2 c
    have e := level hh (Or.inr hz)
    change s = m at e
    omega
  obtain ⟨hh, hz⟩ := concl.1 c
  have e := level hh (Or.inl hz)
  change D + s - k = m at e
  -- the unrotated items first differ at the same index
  have ratio : ∀ n ≤ s, coeff n (uS hC'.connected * (uS hC.connected)⁻¹)
      = coeff n (uS hEc * (uS hEc')⁻¹) := by
    intro n hn
    exact paired_ratio hCc hCc' hcls (hC.span_eq.symm ▸ hn)
  have order : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (n : ℕ),
      (∀ i < n, uA hA i = uA hB i) →
      coeff n (uS hB * (uS hA)⁻¹) = (if n = 0 then 1 else 0) + (uA hB n - uA hA n) := by
    intro A B hA hB n hl
    have e1 : uS hB * (uS hA)⁻¹ = 1 + (uS hB - uS hA) * (uS hA)⁻¹ := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS hA)]
      ring
    rw [e1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mul, sum_eq_single (n, 0)]
    · rw [inv_coeff_zero, mul_one, map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    · intro p hp hpne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have : p.1 < n := by
        have : p.2 ≠ 0 := fun c' => hpne (Prod.ext (show p.1 = n by omega) c')
        omega
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hl p.1 this, sub_self,
        zero_mul]
    · intro c'
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) c'
  have cl : ∀ n ≤ k, (∀ i < n, uA hC.connected i = uA hC'.connected i) ∧
      (n < k → uA hC.connected n = uA hC'.connected n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have below : ∀ i < n, uA hC.connected i = uA hC'.connected i := fun i hi =>
        (ih i hi (by omega)).2 (by omega)
      refine ⟨below, fun hnk => ?_⟩
      have r := ratio n (by omega)
      rw [order hC.connected hC'.connected n below,
        order hEc' hEc n fun i hi => (hku i (by omega)).symm, hku n hnk, sub_self] at r
      exact (sub_eq_zero.mp (add_left_cancel r)).symm
  have ck : uA hC.connected k ≠ uA hC'.connected k := by
    intro c'
    have r := ratio k (by omega)
    rw [order hC.connected hC'.connected k (cl k le_rfl).1,
      order hEc' hEc k fun i hi => (hku i hi).symm, c', sub_self] at r
    exact hkne (sub_eq_zero.mp (add_left_cancel r).symm)
  refine border_ne_zero h hC hC' hchi (show k ≤ s by omega) c low (cl k le_rfl).1 ck ?_
  exact visible (D + k) (D + s) (by omega) (by omega) (by omega)
    (by have := hC.lt_span; omega)

/-! ## The local square on `[D, m]` -/

section Window

variable {A : Diagram} {N D m n : ℕ}

private theorem window_sum (hn : n = m - D + 1) (hDm : D ≤ m)
    (hnN : ∀ x : Fin n, D + (x : ℕ) < N + 1)
    (f : Fin (N + 1) → HField) (hf : ∀ q : Fin (N + 1), (q.val < D ∨ m < q.val) → f q = 0) :
    ∑ q, f q = ∑ p : Fin n, f ⟨D + p, hnN p⟩ := by
  symm
  refine Finset.sum_of_injOn (fun p : Fin n => (⟨D + p, hnN p⟩ : Fin (N + 1)))
    (fun a _ b _ e => Fin.ext (by have := congrArg Fin.val e; simp at this; omega))
    (fun _ _ => mem_univ _) (fun q _ hq => hf q ?_) (fun _ _ => rfl)
  by_contra c
  rw [not_or, not_lt, not_lt] at c
  refine hq ⟨⟨q.val - D, by omega⟩, by simp, Fin.ext ?_⟩
  change D + (q.val - D) = q.val
  omega

/-- The proper inverse of `A` on the positions `D, …, D + n - 1`. -/
noncomputable def localL (hA : IsConnectedSkew A) (hAN : span A = N)
    (hnN : ∀ x : Fin n, D + (x : ℕ) < N + 1) : Matrix (Fin n) (Fin n) HField :=
  Matrix.of fun x y => lM hA hAN ⟨D + x, hnN x⟩ ⟨D + y, hnN y⟩

/-- The positions of the window lying in `s`. -/
def localSet (n D : ℕ) (s : Finset ℕ) : Finset (Fin n) :=
  univ.filter fun x => D + (x : ℕ) ∈ s

theorem mem_localSet {s : Finset ℕ} {x : Fin n} : x ∈ localSet n D s ↔ D + (x : ℕ) ∈ s := by
  simp [localSet]

private theorem card_localSet (hn : n = m - D + 1) (hDm : D ≤ m) (s : Finset ℕ) :
    (localSet n D s).card = (s.filter fun k => D ≤ k ∧ k ≤ m).card := by
  refine Finset.card_bij (fun x _ => D + (x : ℕ)) (fun x hx => ?_)
    (fun a _ b _ e => Fin.ext (by omega)) (fun k hk => ?_)
  · have := x.isLt
    exact mem_filter.mpr ⟨mem_localSet.mp hx, by omega, by omega⟩
  · obtain ⟨h1, h3, h4⟩ := mem_filter.mp hk
    have e : D + (k - D) = k := by omega
    refine ⟨⟨k - D, by omega⟩, mem_localSet.mpr ?_, e⟩
    change D + (k - D) ∈ s
    rwa [e]

/-- Between cuts the local proper inverse is the padded inverse of a balanced square. -/
theorem local_square (hA : IsConnectedSkew A) (hAN : span A = N) (hn : n = m - D + 1)
    (hD : 0 < D) (hDm : D ≤ m) (c1 : IsCut A (D - 1)) (c2 : IsCut A m)
    (hnN : ∀ x : Fin n, D + (x : ℕ) < N + 1) :
    IsPaddedInverse (mulMat n hS) (localSet n D (boundaryY A)) (localSet n D (boundaryX A))
        (localL hA hAN hnN) ∧
      (localSet n D (boundaryY A)).card = (localSet n D (boundaryX A)).card := by
  have inv := isProperInv_lM hA hAN
  have hmN : m < N := hAN ▸ c2.1
  have hnm : ∀ x : Fin n, D + (x : ℕ) ≤ m := fun x => by have := x.isLt; omega
  have heatq : ∀ (p q : Fin n), mulMat n hS p q
      = toep N hS ⟨D + p, hnN p⟩ ⟨D + q, hnN q⟩ := by
    intro p q
    simp only [mulMat, toep, of_apply, Fin.le_def, Fin.val_mk, Nat.add_le_add_iff_left,
      Nat.add_sub_add_left]
  refine ⟨⟨fun x y hxy => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩, ?_⟩
  · obtain ⟨h1, h3⟩ := inv.support _ _ hxy
    exact ⟨mem_localSet.mpr h1.1, mem_localSet.mpr h3.1⟩
  · have hxY := mem_localSet.mp hx
    have hx'Y := mem_localSet.mp hx'
    have e := inv.left ⟨D + x, hnN x⟩ ⟨D + x', hnN x'⟩ hxY (by change D + (x : ℕ) ≠ 0; omega)
      hx'Y (by change D + (x' : ℕ) ≠ 0; omega)
    rw [mul_apply, window_sum hn hDm hnN] at e
    swap
    · rintro q (hq | hq)
      · have : toep N hS q ⟨D + x', hnN x'⟩ = 0 := by
          simp only [toep, of_apply]
          refine ite_eq_right fun c => ?_
          have h1 : (q : ℕ) ≥ D + (x' : ℕ) := c
          omega
        rw [this, mul_zero]
      · rw [lM_eq_zero_of_cut hA hAN c2 (hnm x) hq, zero_mul]
    rw [mul_apply]
    simp only [localL, of_apply, heatq]
    rw [e, one_apply]
    exact if_congr (by rw [Fin.mk.injEq, Fin.ext_iff]; omega) rfl rfl
  · have hyX := mem_localSet.mp hy
    have hy'X := mem_localSet.mp hy'
    have e := inv.right ⟨D + y, hnN y⟩ ⟨D + y', hnN y'⟩ hyX
      (by change D + (y : ℕ) ≠ N; have := hnm y; omega) hy'X
      (by change D + (y' : ℕ) ≠ N; have := hnm y'; omega)
    rw [mul_apply, window_sum hn hDm hnN] at e
    swap
    · rintro q (hq | hq)
      · rw [lM_eq_zero_of_cut hA hAN c1 (show q.val ≤ D - 1 by omega)
          (show D - 1 < D + (y' : ℕ) by omega), mul_zero]
      · have : toep N hS ⟨D + y, hnN y⟩ q = 0 := by
          simp only [toep, of_apply]
          refine ite_eq_right fun c => ?_
          have h1 : (q : ℕ) ≤ D + (y : ℕ) := c
          have := hnm y
          omega
        rw [this, zero_mul]
    rw [mul_apply]
    simp only [localL, of_apply, heatq]
    rw [e, one_apply]
    exact if_congr (by rw [Fin.mk.injEq, Fin.ext_iff]; omega) rfl rfl
  · rw [card_localSet hn hDm, card_localSet hn hDm]
    have e1 := heightB_eq_card hA (show D - 1 ≤ span A by omega)
    have e2 := heightB_eq_card hA (show m ≤ span A by omega)
    have h1 : heightB A (D - 1) = 1 := c1.2
    have h3 : heightB A m = 1 := c2.2
    have split : ∀ s : Finset ℕ, (s.filter (· ≤ m)).card
        = (s.filter (· ≤ D - 1)).card + (s.filter fun k => D ≤ k ∧ k ≤ m).card := by
      intro s
      rw [← card_union_of_disjoint, ← filter_or]
      · congr 1
        exact filter_congr fun k _ => by omega
      · exact disjoint_filter.mpr fun k _ a b => by omega
    rw [h1] at e1
    rw [h3, split, split] at e2
    omega

/-- Between cuts the entries of `C_A` on the window are those of the local inverse between the two
units. -/
theorem local_entry (hA : IsConnectedSkew A) (hAN : span A = N) (hn : n = m - D + 1)
    (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D) (c1 : IsCut A (D - 1)) (c2 : IsCut A m)
    (hnN : ∀ x : Fin n, D + (x : ℕ) < N + 1) (f g : PowerSeries HField)
    (f1 : ∀ t < D, coeff t (uS hA)⁻¹ = coeff t f)
    (f2 : ∀ t < D, coeff t (uS (isConnectedSkew_rotate hA))⁻¹ = coeff t g) (x y : Fin n) :
    ent (cM hA hAN) (D + x) (N - (D + y))
      = -(mulMat n f * localL hA hAN hnN * mulMat n g) x y := by
  have hmN : m < N := hAN ▸ c2.1
  have hnm : ∀ x : Fin n, D + (x : ℕ) ≤ m := fun x => by have := x.isLt; omega
  rw [ent_cM_product hA hAN (by have := hnm x; omega) (by have := hnm y; omega)]
  congr 1
  have zleft : ∀ p : Fin (N + 1), D + (x : ℕ) < p.val →
      toep N (uS hA)⁻¹ ⟨D + x, hnN x⟩ p = 0 := by
    intro p hp
    simp only [toep, of_apply]
    refine ite_eq_right fun c => ?_
    have h1 : (p : ℕ) ≤ D + (x : ℕ) := c
    omega
  have zright : ∀ q : Fin (N + 1), q.val < D + (y : ℕ) →
      toep N (uS (isConnectedSkew_rotate hA))⁻¹ q ⟨D + y, hnN y⟩ = 0 := by
    intro q hq
    simp only [toep, of_apply]
    refine ite_eq_right fun c => ?_
    have h1 : (q : ℕ) ≥ D + (y : ℕ) := c
    omega
  have tL : ∀ p : Fin n, toep N (uS hA)⁻¹ ⟨D + x, hnN x⟩ ⟨D + p, hnN p⟩ = mulMat n f x p := by
    intro p
    simp only [toep, mulMat, of_apply, Fin.le_def, Fin.val_mk, Nat.add_le_add_iff_left,
      Nat.add_sub_add_left]
    refine if_congr Iff.rfl (f1 _ ?_) rfl
    have := hnm x
    omega
  have tR : ∀ q : Fin n, toep N (uS (isConnectedSkew_rotate hA))⁻¹ ⟨D + q, hnN q⟩ ⟨D + y, hnN y⟩
      = mulMat n g q y := by
    intro q
    simp only [toep, mulMat, of_apply, Fin.le_def, Fin.val_mk, Nat.add_le_add_iff_left,
      Nat.add_sub_add_left]
    refine if_congr Iff.rfl (f2 _ ?_) rfl
    have := hnm q
    omega
  rw [mul_apply, window_sum hn hDm hnN, mul_apply]
  swap
  · rintro q (hq | hq)
    · rw [zright q (by omega), mul_zero]
    · rw [mul_apply, sum_eq_zero, zero_mul]
      intro p _
      by_cases hp : p.val ≤ D + (x : ℕ)
      · have := hnm x
        rw [lM_eq_zero_of_cut hA hAN c2 (show p.val ≤ m by omega) hq, mul_zero]
      · rw [zleft p (by omega), zero_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [tR q]
  congr 1
  rw [mul_apply, window_sum hn hDm hnN, mul_apply]
  swap
  · rintro p (hp | hp)
    · rw [lM_eq_zero_of_cut hA hAN c1 (show p.val ≤ D - 1 by omega)
        (show D - 1 < D + (q : ℕ) by omega), mul_zero]
    · have := hnm x
      rw [zleft p (by omega), zero_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [tL p]
  rfl

end Window

/-- Two series with constant term one which agree below `D` have inverses which agree there. -/
private theorem coeff_inv_congr {a b : PowerSeries HField} (a0 : PowerSeries.constantCoeff a ≠ 0)
    (b0 : PowerSeries.constantCoeff b ≠ 0) {D : ℕ} (hab : ∀ t < D, coeff t a = coeff t b) :
    ∀ t < D, coeff t a⁻¹ = coeff t b⁻¹ := by
  intro t ht
  have d : (X : PowerSeries HField) ^ D ∣ a - b :=
    PowerSeries.X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, hab i hi, sub_self]
  have : (X : PowerSeries HField) ^ D ∣ a⁻¹ - b⁻¹ := by
    have e : a⁻¹ - b⁻¹ = -(a - b) * (a⁻¹ * b⁻¹) := by
      have x1 := PowerSeries.mul_inv_cancel a a0
      have x2 := PowerSeries.mul_inv_cancel b b0
      linear_combination (-(a⁻¹)) * x2 + b⁻¹ * x1
    rw [e]
    exact (dvd_neg.mpr d).mul_right _
  have := PowerSeries.X_pow_dvd_iff.mp this t ht
  rwa [map_sub, sub_eq_zero] at this

/-- On a coequal arrow of lag `D` the turned inputs agree below `D`. -/
theorem uA_rotate_agree {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D : ℕ} (hDN : D ≤ N)
    (low : ∀ i < D, uA h.left i = uA h.right i) :
    ∀ i < D, uA (isConnectedSkew_rotate h.left) i = uA (isConnectedSkew_rotate h.right) i := by
  have one : ∀ {A : Diagram} (hA : IsConnectedSkew A), PowerSeries.constantCoeff (uS hA) = 1 :=
    fun hA => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have hFN := h.span_left
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hiD
    have r := paired_ratio h.left h.right h.schur (m := i) (by omega)
    have expand : ∀ {a b : PowerSeries HField}, PowerSeries.constantCoeff a = 1 →
        PowerSeries.constantCoeff b = 1 → (∀ j < i, coeff j b = coeff j a) →
        coeff i (b * a⁻¹) = (if i = 0 then 1 else 0) + (coeff i b - coeff i a) := by
      intro a b a1 b1 hl
      have a0 : PowerSeries.constantCoeff a ≠ 0 := by rw [a1]; exact one_ne_zero
      have e1 : b * a⁻¹ = 1 + (b - a) * a⁻¹ := by
        rw [sub_mul, PowerSeries.mul_inv_cancel _ a0]
        ring
      rw [e1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mul, sum_eq_single (i, 0)]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_inv, a1, inv_one, mul_one, map_sub]
      · intro p hp hpne
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        have : p.1 < i := by
          have : p.2 ≠ 0 := fun c' => hpne (Prod.ext (show p.1 = i by omega) c')
          omega
        rw [map_sub, hl p.1 this, sub_self, zero_mul]
      · intro c'
        exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero i)) c'
    change coeff i (uS h.right * (uS h.left)⁻¹)
      = coeff i (uS (isConnectedSkew_rotate h.left)
          * (uS (isConnectedSkew_rotate h.right))⁻¹) at r
    rw [expand (one _) (one _) (fun j hj => by
        simp only [uS, PowerSeries.coeff_mk, low j (by omega)]),
      expand (one _) (one _) (fun j hj => by
        simp only [uS, PowerSeries.coeff_mk, ih j hj (by omega)])] at r
    simp only [uS, PowerSeries.coeff_mk, low i hiD, sub_self] at r
    exact sub_eq_zero.mp (add_left_cancel r.symm)

/-! ## One change -/

/-- **One gain and loss.**  With cuts before `D` and after `m < 2 D` on both words and no visible
difference on the rows `D < i ≤ m`, there is exactly one change on `[D, m]`. -/
theorem head_changes {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (h2 : m < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) (cF : IsCut F m) (cG : IsCut G m)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0) :
    changes F G D m = 1 := by
  classical
  obtain ⟨-, cutF, -, cutG, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
  have hFN := h.span_left
  have hGN := h.span_right
  have hmN : m < N := hFN ▸ cF.1
  refine le_antisymm ?_ ?_
  swap
  · -- some change
    by_contra c
    have c0 : changes F G D m = 0 := by omega
    unfold changes at c0
    obtain ⟨cY, cX⟩ := Nat.add_eq_zero_iff.mp c0
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at cY cX
    set v : ℕ → HField := fun k => if k ≤ m then uA h.right k - uA h.left k else 0 with hv
    have vD : v D ≠ 0 := by
      simp only [hv, ite_eq_left hDm]
      exact sub_ne_zero.mpr (Ne.symm ne)
    refine vD (window_unique h.left hD cF v (fun k hk => ?_) (fun x hx hDx hxm => ?_) D)
    · simp only [hv] at hk
      split_ifs at hk with hkm
      swap
      · exact absurd rfl hk
      have hDk : D ≤ k := by
        by_contra c'
        exact hk (by rw [low k (by omega), sub_self])
      refine ⟨hDk, hkm, ?_⟩
      by_contra c'
      apply hk
      rw [(isInput_uA h.left).support k c', sub_zero]
      refine (isInput_uA h.right).support k fun hm => c' ?_
      exact cY (mem_filter.mpr ⟨hm, hDk, hkm⟩)
    · have e : heat v x = heat (uA h.right) x - heat (uA h.left) x := by
        unfold heat
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun y hy => ?_
        have := mem_range.mp hy
        simp only [hv, ite_eq_left (show y ≤ m by omega), mul_sub]
      have xG : x ∈ boundaryX G := cX (mem_filter.mpr ⟨hx, hDx, hxm⟩)
      rw [e, (isInput_uA h.right).test x xG (by omega),
        (isInput_uA h.left).test x hx (by omega), sub_self]
  -- at most one
  obtain ⟨n, hn⟩ : ∃ n, n = m - D + 1 := ⟨_, rfl⟩
  have hnm : ∀ x : Fin n, D + (x : ℕ) ≤ m := fun x => by have := x.isLt; omega
  have hnN : ∀ x : Fin n, D + (x : ℕ) < N + 1 := fun x => by have := hnm x; omega
  obtain ⟨sqF, cardF⟩ := local_square h.left hFN hn hD hDm cutF cF hnN
  obtain ⟨sqG, -⟩ := local_square h.right hGN hn hD hDm cutG cG hnN
  set u := uS h.left with hu
  set u' := uS (isConnectedSkew_rotate h.left) with hu'
  have one : ∀ {A : Diagram} (hA : IsConnectedSkew A), PowerSeries.constantCoeff (uS hA) = 1 :=
    fun hA => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have c0 : n - 1 < n := by omega
  have units := head_rank_units (K := HField) (n := n) hS u u' (one _) (one _)
    (LA := localL h.left hFN hnN) (LB := localL h.right hGN hnN)
    (SA := localSet n D (boundaryY F)) (PA := localSet n D (boundaryX F))
    (SB := localSet n D (boundaryY G)) (PB := localSet n D (boundaryX G)) (H := ∅) (Z := ∅)
    (c := ⟨n - 1, c0⟩) (by rw [sdiff_empty]; exact sqF) (by rw [sdiff_empty]; exact sqG)
    (by simp) (by rw [card_empty, add_zero]; exact cardF) (by simp)
    (fun c => absurd c (singleton_ne_empty _).symm) (fun c => absurd c (by simp))
    (fun c => absurd c (singleton_ne_empty _).symm)
  have lower := units.2
  have invF : ∀ t < D, coeff t (uS h.right)⁻¹ = coeff t u⁻¹ :=
    coeff_inv_congr (constantCoeff_uS h.right) (constantCoeff_uS h.left) fun t ht => by
      simp only [hu, uS, PowerSeries.coeff_mk, low t ht]
  have invT : ∀ t < D, coeff t (uS (isConnectedSkew_rotate h.right))⁻¹ = coeff t u'⁻¹ :=
    coeff_inv_congr (constantCoeff_uS (isConnectedSkew_rotate h.right))
      (constantCoeff_uS (isConnectedSkew_rotate h.left)) fun t ht => by
        simp only [hu', uS, PowerSeries.coeff_mk,
          uA_rotate_agree h (by omega : D ≤ N) low t ht]
  -- the entries of the difference are the entries of `[X]`
  have entry : ∀ x y : Fin n,
      ((-mulMat n u⁻¹) * localL h.right hGN hnN * (mulMat n u'⁻¹)
          - (-mulMat n u⁻¹) * localL h.left hFN hnN * (mulMat n u'⁻¹)) x y
        = ent h.xM (D + x) (N - (D + y)) := by
    intro x y
    have eF := local_entry h.left hFN hn hD hDm h2 cutF cF hnN u⁻¹ u'⁻¹
      (fun _ _ => rfl) (fun _ _ => rfl) x y
    have eG := local_entry h.right hGN hn hD hDm h2 cutG cG hnN u⁻¹ u'⁻¹ invF invT x y
    have split : ent h.xM (D + x) (N - (D + y))
        = ent (cM h.right hGN) (D + x) (N - (D + y))
          - ent (cM h.left hFN) (D + x) (N - (D + y)) := by
      have := hnm x
      have := hnm y
      simp only [Coequal.xM]
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
        ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]
    rw [split, eF, eG]
    simp only [Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply]
  -- the visible entries have a completion of rank one
  set M : Matrix (Fin n) (Fin n) HField :=
    Matrix.of fun x y => ent h.xM (D + x) (N - (D + y)) with hM
  set W : Matrix (Fin n) (Fin n) HField :=
    vecMulVec (fun x : Fin n => if (x : ℕ) = 0 then (1 : HField) else 0)
      (fun y => M ⟨0, by omega⟩ y) with hW
  have rankW : rectRank W (∅ : Finset (Fin n))ᶜ (∅ : Finset (Fin n))ᶜ ≤ 1 := by
    unfold rectRank
    refine le_trans ?_ (rank_vecMulVec_le
      (fun x : ((∅ : Finset (Fin n))ᶜ : Finset (Fin n)) =>
        if ((x : Fin n) : ℕ) = 0 then (1 : HField) else 0)
      (fun y : ((∅ : Finset (Fin n))ᶜ : Finset (Fin n)) => M ⟨0, by omega⟩ (y : Fin n)))
    exact le_of_eq rfl
  have bound := lower W (fun i j hij _ _ => by
    rw [entry]
    simp only [hW, vecMulVec_apply]
    split_ifs with c
    · have : i = ⟨0, by omega⟩ := Fin.ext c
      rw [one_mul, this]
      rfl
    · rw [zero_mul]
      have := hnm i
      have := hnm j
      have hij' : (i : ℕ) ≤ j := hij
      exact (visible (D + i) (D + j) (by omega) (by omega) (by omega) (by omega)).symm)
  have total := bound.trans rankW
  have image : ∀ (s t : Finset ℕ), ((s.filter fun k => D ≤ k ∧ k ≤ m) \ t).card
      = (localSet n D s \ localSet n D t).card := by
    intro s t
    symm
    refine Finset.card_bij (fun x _ => D + (x : ℕ)) (fun x hx => ?_)
      (fun a _ b _ e => Fin.ext (by omega)) (fun k hk => ?_)
    · obtain ⟨a, b⟩ := mem_sdiff.mp hx
      have := hnm x
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_localSet.mp a, by omega, this⟩,
        fun c => b (mem_localSet.mpr c)⟩
    · obtain ⟨a, b⟩ := mem_sdiff.mp hk
      obtain ⟨h1, h3, h4⟩ := mem_filter.mp a
      have e : D + (k - D) = k := by omega
      refine ⟨⟨k - D, by omega⟩, mem_sdiff.mpr ⟨mem_localSet.mpr ?_, fun c => ?_⟩, e⟩
      · change D + (k - D) ∈ s
        rwa [e]
      · have := mem_localSet.mp c
        change D + (k - D) ∈ t at this
        rw [e] at this
        exact b this
  have eX := image (boundaryX F) (boundaryX G)
  have eY := image (boundaryY G) (boundaryY F)
  unfold changes
  rw [eY, eX]
  exact total

/-- **`lem:lag-corner`.**  On a coequal arrow of lag `D`, let `D ≤ m < 2 D`.  Suppose the visible
difference vanishes on the rows `D < i ≤ m` and the row `D` has its last input at `m`.  Then both
words have a cut after `m`, there is one change on `[D, m]`, and the entire rows `D < i ≤ m`
vanish. -/
theorem lag_corner_complete {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (h2 : m < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0) :
    IsCut F m ∧ IsCut G m ∧ changes F G D m = 1 ∧
      ∀ i, D < i → i ≤ m → ∀ a ≤ N, ent h.xM i a = 0 := by
  obtain ⟨-, cF, cG⟩ := head_cuts h hD hDm h2 low ne visible input last
  have one := head_changes h hD hDm h2 low ne cF cG visible
  exact ⟨cF, cG, one, lag_corner h hD hDm h2 low ne cF one visible input last⟩

end SkewExistenceAyb.Coefficient
