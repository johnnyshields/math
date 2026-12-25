/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Degrees
import SkewExistenceAyb.Boundary.Letters
import SkewRestorationClock.Words.Transform

/-!
# Excluding the cancellation at the intrinsic lag

Formalizes the last step of the index computation in the proof of `lem:first-coefficient` of
`shields-2026-skew-existence-ayb.tex`: the join `P b C` of the prefix and an item, and the degree
count showing that the opening difference cannot equal the intrinsic one at `l = k`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix
open PowerSeries (coeff)

/-! ## The two ordinary degrees of a connected skew Schur function -/

/-- `r(s_A) ≤ |X_A|`. -/
theorem totalDegree_cellSchur_le {A : Diagram} (hA : IsConnectedSkew A) :
    (cellSchur A).totalDegree ≤ (boundaryX A).card := by
  obtain ⟨S⟩ := nonempty_seats hA
  have hcard : (boundaryX A).card = S.rows + 1 := by
    rw [← S.image_x, Finset.card_image_of_injective _ S.x_mono.injective, Finset.card_fin]
  rw [hcard, totalDegree]
  refine Finset.sup_le fun d hd => ?_
  have h : (jtDet S.x S.y).coeff d ≠ 0 := by
    rw [← S.schur_eq]; exact mem_support_iff.mp hd
  have := letterCount_le_of_coeff_jtDet_ne_zero h
  have e : d.sum (fun _ e => e) = letterCount d := by
    change _ = Finsupp.linearCombination ℕ (fun _ : ℕ+ => (1 : ℕ)) d
    rw [Finsupp.linearCombination_apply]
    simp only [smul_eq_mul, mul_one]
  omega

/-- `c(s_A) ≤ N + 1 - |Y_A|`, through the antitranspose. -/
theorem totalDegree_involution_le {A : Diagram} (hA : IsConnectedSkew A) :
    (schurInvolution (cellSchur A)).totalDegree + (boundaryY A).card ≤ span A + 1 := by
  have h := totalDegree_cellSchur_le (isConnectedSkew_antitranspose hA)
  rw [cellSchur_antitranspose] at h
  have hsp : span (antitranspose A) = span A := span_antitranspose
  have hcw := closedWord_wordX_wordY hA
  have e : boundaryX (antitranspose A) = Finset.range (span A + 1) \ boundaryY A := by
    ext k
    simp only [boundaryX, boundaryY, Finset.mem_filter, Finset.mem_sdiff, hsp, Finset.mem_range]
    refine and_congr_right fun hk => ?_
    have hk' : k ≤ span A := by omega
    rw [wordX_antitranspose hA hk']
    have := (hcw.binary_le hk').2
    rcases this with h0 | h1
    · simp [h0, hk]
    · simp [h1, hk]
  have hsub : boundaryY A ⊆ Finset.range (span A + 1) := Finset.filter_subset _ _
  rw [e, Finset.card_sdiff_of_subset hsub, Finset.card_range] at h
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  omega

/-- A diagram of span `N` contains the letter `h_N`, so `N + 1 ≤ r + c`. -/
theorem span_le_degrees {A : Diagram} (hA : IsConnectedSkew A) :
    span A + 1 ≤ (cellSchur A).totalDegree + (schurInvolution (cellSchur A)).totalDegree := by
  obtain ⟨S⟩ := nonempty_seats hA
  exact letter_le_degrees _ (lastLetter hA) (S.pderiv_cellSchur_ne_zero hA)

/-! ## The join `P b C` -/

/-- The word `J = P b C`: the proper interior of `P`, a vacancy, and `C` after its opening. -/
structure JoinOf (J P C : Diagram) (l s : ℕ) : Prop where
  connected : IsConnectedSkew J
  span_eq : span J = l + s
  low : ∀ k < l, wordX J k = wordX P k ∧ wordY J k = wordY P k
  mid : wordX J l = 0 ∧ wordY J l = 0
  high : ∀ k, 1 ≤ k → k ≤ s → wordX J (l + k) = wordX C k ∧ wordY J (l + k) = wordY C k

theorem exists_join {P C : Diagram} (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    {l s : ℕ} (hl : 1 ≤ l) (hPs : span P = l) (hCs : span C = s) : ∃ J, JoinOf J P C l s := by
  have hcp := closedWord_wordX_wordY hP
  have hcc := closedWord_wordX_wordY hC
  have hs : 0 < s := hCs ▸ SkewRestorationClock.Words.span_pos hC
  set X : ℕ → ℤ := fun k => if k < l then wordX P k else if k = l then 0 else wordX C (k - l)
    with hX
  set Y : ℕ → ℤ := fun k => if k < l then wordY P k else if k = l then 0 else wordY C (k - l)
    with hY
  have low : ∀ k < l, X k = wordX P k ∧ Y k = wordY P k := fun k hk => by
    simp only [hX, hY, ite_eq_left hk, and_self]
  have mid : X l = 0 ∧ Y l = 0 := by
    simp [hX, hY]
  have high : ∀ k, 1 ≤ k → X (l + k) = wordX C k ∧ Y (l + k) = wordY C k := fun k hk => by
    have h1 : ¬ l + k < l := by omega
    have h2 : l + k ≠ l := by omega
    simp only [hX, hY, ite_eq_right h1, ite_eq_right h2, Nat.add_sub_cancel_left, and_self]
  have hlow : ∀ k < l, wordHeight X Y k = wordHeight (wordX P) (wordY P) k := fun k hk => by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [(low i (by omega)).1, (low i (by omega)).2]
  have hmid : wordHeight X Y l = 1 := by
    have h := wordHeight_succ X Y (l - 1)
    rw [show l - 1 + 1 = l by omega, mid.1, mid.2, sub_self, add_zero] at h
    rw [h, hlow _ (by omega), ← hPs]
    exact hcp.height_pred
  have hhigh : ∀ k ≤ s, wordHeight X Y (l + k) = wordHeight (wordX C) (wordY C) k := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, hmid, hcc.height_first]
    | succ k ih =>
      rw [← Nat.add_assoc, wordHeight_succ, wordHeight_succ, ih (by omega), Nat.add_assoc,
        (high (k + 1) (by omega)).1, (high (k + 1) (by omega)).2]
  have hword : ClosedWord (l + s) X Y := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · rw [(low 0 (by omega)).1, (low 0 (by omega)).2, wordX_zero, wordY_zero]
      exact ⟨rfl, rfl⟩
    · rw [(high s hs).1, (high s hs).2, ← hCs]
      exact hcc.cap_span
    · rcases lt_trichotomy k l with h | h | h
      · rw [(low k h).1, (low k h).2]
        exact hcp.binary k h1 (by omega)
      · rw [h, mid.1, mid.2]; simp
      · have := high (k - l) (by omega)
        rw [show l + (k - l) = k by omega] at this
        rw [this.1, this.2]
        exact hcc.binary (k - l) (by omega) (by omega)
    · rcases lt_trichotomy k l with h | h | h
      · rw [hlow k h]
        exact hcp.height_pos k (by omega)
      · rw [h, hmid]; exact one_pos
      · rw [show k = l + (k - l) by omega, hhigh _ (by omega)]
        exact hcc.height_pos _ (by omega)
    · rw [hhigh s le_rfl, ← hCs]
      exact hcc.height_span
  obtain ⟨J, hJ, hspan, hw, -⟩ := exists_connectedSkew_of_closedWord hword
  refine ⟨J, hJ, hspan, fun k hk => ?_, ?_, fun k h1 h2 => ?_⟩
  · rw [(hw k (by omega)).1, (hw k (by omega)).2]; exact low k hk
  · rw [(hw l (by omega)).1, (hw l (by omega)).2]; exact mid
  · rw [(hw (l + k) (by omega)).1, (hw (l + k) (by omega)).2]; exact high k h1

namespace JoinOf

variable {J P C : Diagram} {l s : ℕ}

theorem mem_boundaryX (h : JoinOf J P C l s) (hP : span P = l) (hC : span C = s)
    {k : ℕ} :
    k ∈ boundaryX J ↔ (k < l ∧ k ∈ boundaryX P) ∨ ∃ t ∈ boundaryX C, k = l + t := by
  simp only [boundaryX, Finset.mem_filter, Finset.mem_range, h.span_eq, hP, hC]
  constructor
  · rintro ⟨hk, h1⟩
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · exact Or.inl ⟨hkl, by omega, (h.low k hkl).1 ▸ h1⟩
    · rw [hkl, h.mid.1] at h1; exact absurd h1 zero_ne_one
    · refine Or.inr ⟨k - l, ⟨by omega, ?_⟩, by omega⟩
      rw [← (h.high (k - l) (by omega) (by omega)).1, show l + (k - l) = k by omega]
      exact h1
  · rintro (⟨hkl, -, h1⟩ | ⟨t, ⟨ht, h1⟩, rfl⟩)
    · exact ⟨by omega, (h.low k hkl).1.symm ▸ h1⟩
    · have ht0 : t ≠ 0 := fun c => by rw [c, wordX_zero] at h1; exact zero_ne_one h1
      exact ⟨by omega, (h.high t (by omega) (by omega)).1.symm ▸ h1⟩

theorem mem_boundaryY (h : JoinOf J P C l s) (hP : span P = l) (hC : span C = s) {k : ℕ} :
    k ∈ boundaryY J ↔ (k < l ∧ k ∈ boundaryY P)
      ∨ ∃ t ∈ boundaryY C, 1 ≤ t ∧ k = l + t := by
  simp only [boundaryY, Finset.mem_filter, Finset.mem_range, h.span_eq, hP, hC]
  constructor
  · rintro ⟨hk, h1⟩
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · exact Or.inl ⟨hkl, by omega, (h.low k hkl).2 ▸ h1⟩
    · rw [hkl, h.mid.2] at h1; exact absurd h1 zero_ne_one
    · refine Or.inr ⟨k - l, ⟨by omega, ?_⟩, by omega, by omega⟩
      rw [← (h.high (k - l) (by omega) (by omega)).2, show l + (k - l) = k by omega]
      exact h1
  · rintro (⟨hkl, -, h1⟩ | ⟨t, ⟨ht, h1⟩, ht0, rfl⟩)
    · exact ⟨by omega, (h.low k hkl).2.symm ▸ h1⟩
    · exact ⟨by omega, (h.high t ht0 (by omega)).2.symm ▸ h1⟩

/-- Below the join the input is that of `P`. -/
theorem uA_low (h : JoinOf J P C l s) (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    (hPs : span P = l) (hCs : span C = s) {i : ℕ} (hi : i < l) :
    uA h.connected i = uA hP i := by
  obtain ⟨Q, hQ, hQs, hQw, hQu⟩ := exists_prefix h.connected (c := l - 1) (by
    refine ⟨by rw [h.span_eq]; have := SkewRestorationClock.Words.span_pos hC; omega, ?_⟩
    have e : heightB J (l - 1) = heightB P (l - 1) := by
      unfold heightB wordHeight
      refine Finset.sum_congr rfl fun t ht => ?_
      have := Finset.mem_range.mp ht
      rw [(h.low t (by omega)).1, (h.low t (by omega)).2]
    rw [e, ← hPs]
    exact heightB_pred hP)
  rw [← hQu i (by omega)]
  have : uA hQ = uA hP := by
    have hspan : span Q = span P := by omega
    have eq : ∀ k ≤ span Q, wordX P k = wordX Q k ∧ wordY P k = wordY Q k := by
      intro k hk
      rcases Nat.lt_or_ge k l with hkl | hkl
      · rw [(hQw k (by omega)).1, (hQw k (by omega)).2, (h.low k hkl).1, (h.low k hkl).2]
        exact ⟨rfl, rfl⟩
      · have hk' : k = l := by omega
        have e1 := (closedWord_wordX_wordY hQ).cap_span
        have e2 := (closedWord_wordX_wordY hP).cap_span
        rw [hQs] at e1
        rw [hPs] at e2
        rw [show l - 1 + 1 = l by omega] at e1
        rw [hk', e1.1, e1.2, e2.1, e2.2]
        exact ⟨rfl, rfl⟩
    have hX : boundaryX P = boundaryX Q := by
      rw [boundaryX, boundaryX, ← hspan]
      exact Finset.filter_congr fun k hk => by
        rw [(eq k (by have := Finset.mem_range.mp hk; omega)).1]
    have hY : boundaryY P = boundaryY Q := by
      rw [boundaryY, boundaryY, ← hspan]
      exact Finset.filter_congr fun k hk => by
        rw [(eq k (by have := Finset.mem_range.mp hk; omega)).2]
    have hin := isInput_uA hQ
    exact eq_uA hP ⟨fun k hk => hin.support k (hY ▸ hk), hin.head,
      fun k hk hkN => hin.test k (hX ▸ hk) (hspan ▸ hkN)⟩
  rw [this]

/-- **`χ_J = [z^{l+s}] H U_P U_{C*}`**, the numerator of `eq:opening`. -/
theorem chi_eq (h : JoinOf J P C l s) (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    (hPs : span P = l) (hCs : span C = s) :
    chi h.connected = coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC)) := by
  have hJ := h.connected
  have hs : 0 < s := hCs ▸ SkewRestorationClock.Words.span_pos hC
  set v : Fin (s + 1) → HField := fun y => uA hJ (l + y.val) with hv
  set f : Fin (s + 1) → HField := fun x => heat (uA hP) (l + x.val) with hf
  set G := borderM hC hCs with hG
  have hJP : ∀ i < l, uA hJ i = uA hP i := fun i hi => h.uA_low hP hC hPs hCs hi
  have hsplit : ∀ x : ℕ, x ≤ s → heat (uA hJ) (l + x) = heat (uA hP) (l + x)
        + ∑ y ∈ Finset.range (x + 1), hK (x - y) * uA hJ (l + y) := by
    intro x _
    unfold heat
    rw [show l + x + 1 = l + (x + 1) by ring,
      Finset.sum_range_add (fun j => hK (l + x - j) * uA hJ j) l (x + 1),
      Finset.sum_range_add (fun j => hK (l + x - j) * uA hP j) l (x + 1)]
    have e1 : ∑ j ∈ Finset.range l, hK (l + x - j) * uA hJ j
        = ∑ j ∈ Finset.range l, hK (l + x - j) * uA hP j :=
      Finset.sum_congr rfl fun j hj => by rw [hJP j (Finset.mem_range.mp hj)]
    have e2 : ∑ j ∈ Finset.range (x + 1), hK (l + x - (l + j)) * uA hP (l + j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [uA_of_le hP (by omega), mul_zero]
    rw [e1, e2, add_zero]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [show l + x - (l + j) = x - j by omega]
  have hTv : ∀ x : Fin (s + 1), (toep s hS *ᵥ v) x = heat (uA hJ) (l + x.val) - f x := by
    intro x
    have hxs : x.val ≤ s := by have := x.isLt; omega
    rw [hsplit _ hxs, hf]
    have e : (toep s hS *ᵥ v) x
        = ∑ y ∈ Finset.range (x.val + 1), hK (x.val - y) * uA hJ (l + y) := by
      have : v = vec s (PowerSeries.mk fun y => uA hJ (l + y)) := by
        funext y; simp [vec, hv]
      rw [this, toep_mulVec_vec, vec, mul_comm, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hS, PowerSeries.coeff_mk]
      exact mul_comm _ _
    rw [e]
    ring
  have h0Y : (0 : ℕ) ∈ boundaryY C := by simp [boundaryY, wordY_zero]
  have hv0 : v 0 = 0 := by
    refine (isInput_uA hJ).support _ fun hm => ?_
    rcases (h.mem_boundaryY hPs hCs).mp hm with ⟨c, -⟩ | ⟨t, -, ht, e⟩
    · simp at c
    · simp only [Fin.val_zero, Nat.add_zero] at e
      omega
  have hvsupp : ∀ y : Fin (s + 1), y.val ∉ boundaryY C → v y = 0 := by
    intro y hy
    refine (isInput_uA hJ).support _ fun hm => ?_
    rcases (h.mem_boundaryY hPs hCs).mp hm with ⟨c, -⟩ | ⟨t, ht, -, e⟩
    · omega
    · exact hy (by rwa [show y.val = t by omega])
  have hGsupp : ∀ x : Fin (s + 1), x.val ∉ boundaryX C → G 0 x = 0 := by
    intro x hx
    rw [hG, borderM, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      wRev_eq_zero hC hCs hx, (isProperInv_lM hC hCs).col_eq_zero (fun c => hx c.1), mul_zero,
      smul_zero, add_zero]
  have hG0 : ∀ x : Fin (s + 1),
      G 0 x = (chi hC)⁻¹ * uA (isConnectedSkew_rotate hC) (s - x.val) := by
    intro x
    rw [hG, borderM, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      (isProperInv_lM hC hCs).row_eq_zero (y := 0) (by simp), vec_uS_apply, Fin.val_zero,
      uA_zero, one_mul, wRev_apply, zero_add, smul_eq_mul]
  have key : ∑ x, G 0 x * (toep s hS *ᵥ v) x = 0 := by
    have e : ∑ x, G 0 x * (toep s hS *ᵥ v) x = ((G * toep s hS) *ᵥ v) 0 := by
      rw [← mulVec_mulVec]; rfl
    rw [e]
    change (∑ y, (G * toep s hS) 0 y * v y) = 0
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hyY : y.val ∈ boundaryY C
    · rw [hG, borderM_mul_toep hC hCs h0Y hyY]
      by_cases hy0 : y = 0
      · rw [hy0, hv0, mul_zero]
      · rw [one_apply_ne (Ne.symm hy0), zero_mul]
    · rw [hvsupp y hyY, mul_zero]
  have htest : ∀ x : Fin (s + 1), x.val ∈ boundaryX C → x.val ≠ s →
      heat (uA hJ) (l + x.val) = 0 := fun x hx hxs => by
    refine (isInput_uA hJ).test _ ((h.mem_boundaryX hPs hCs).mpr (Or.inr ⟨_, hx, rfl⟩)) ?_
    rw [h.span_eq]; omega
  have hlast : heat (uA hJ) (l + s) = chi hJ := by rw [← h.span_eq]; exact vA_span hJ
  have hsum : ∑ x : Fin (s + 1), G 0 x * (toep s hS *ᵥ v) x
      = (chi hC)⁻¹ * (chi hJ
        - ∑ x : Fin (s + 1), uA (isConnectedSkew_rotate hC) (s - x.val) * f x) := by
    have term : ∀ x : Fin (s + 1), G 0 x * (toep s hS *ᵥ v) x
        = (chi hC)⁻¹ * ((if x = Fin.last s then chi hJ else 0)
          - uA (isConnectedSkew_rotate hC) (s - x.val) * f x) := by
      intro x
      by_cases hx : x.val ∈ boundaryX C
      · rw [hTv x, hG0]
        by_cases hxs : x = Fin.last s
        · rw [ite_eq_left hxs, hxs, Fin.val_last, hlast, Nat.sub_self, uA_zero]; ring
        · have : x.val ≠ s := fun c => hxs (Fin.ext c)
          rw [ite_eq_right hxs, htest x hx this]; ring
      · have h0 := hGsupp x hx
        have hu : uA (isConnectedSkew_rotate hC) (s - x.val) = 0 := by
          rw [hG0] at h0
          exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (chi_ne_zero hC))
        have hxs : x ≠ Fin.last s := fun c => hx (by
          rw [c, Fin.val_last]
          simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hCs]
          exact ⟨by omega, hCs ▸ wordX_span hC⟩)
        rw [h0, hu, ite_eq_right hxs]; ring
    simp only [term]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (Fin.last s),
      ite_eq_left (Finset.mem_univ _)]
  have hcoeff : coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC))
      = ∑ x : Fin (s + 1), uA (isConnectedSkew_rotate hC) (s - x.val) * f x := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show (l + s).succ = l + (s + 1) by omega, Finset.sum_range_add,
      Fin.sum_univ_eq_sum_range (fun x => uA (isConnectedSkew_rotate hC) (s - x)
        * heat (uA hP) (l + x))]
    have e1 : ∑ x ∈ Finset.range l, coeff x (hS * uS hP)
        * coeff (l + s - x) (uS (isConnectedSkew_rotate hC)) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have := Finset.mem_range.mp hx
        rw [uS, uS, PowerSeries.coeff_mk, uA_of_le (isConnectedSkew_rotate hC)
          (by rw [span_rotate, hCs]; omega), mul_zero]
    rw [e1, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_hS_mul_uS, uS, PowerSeries.coeff_mk, mul_comm,
      show l + s - (l + x) = s - x by omega]
    rfl
  rw [hsum] at key
  rw [hcoeff]
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (inv_ne_zero (chi_ne_zero hC)))

end JoinOf

/-! ## The proper determinant of the join -/

private theorem eq_of_strictMono_image {n : ℕ} {f g : Fin n → ℕ} (hf : StrictMono f)
    (hg : StrictMono g) (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
  refine (hf.range_inj_of_wellFoundedLT hg).mp ?_
  have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) h
  simpa using this

/-- `D_J = D_P D_C`, and `J` has `rows(P) + rows(C) + 1` rows. -/
theorem JoinOf.properDet {J P C : Diagram} {l s : ℕ} (h : JoinOf J P C l s)
    (_hC : IsConnectedSkew C) (hPs : span P = l) (hCs : span C = s)
    (SJ : Seats J) (SP : Seats P) (SC : Seats C) :
    SJ.rows = SP.rows + SC.rows ∧ SJ.properDet = SP.properDet * SC.properDet := by
  set X : Fin (SP.rows + (SC.rows + 1)) → ℕ :=
    Fin.append SP.properX (fun i => l + SC.x i) with hX
  have Plt : ∀ i, SP.properX i < l := fun i => hPs ▸ SP.properX_lt i
  have Xmono : StrictMono X := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [hX, Fin.append_left]
        exact SP.properX_mono ((Fin.strictMono_castAdd _).lt_iff_lt.mp hij)
      | right j =>
        simp only [hX, Fin.append_left, Fin.append_right]
        have := Plt i; omega
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.lt_def] at hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
        have := j.isLt; omega
      | right j =>
        simp only [hX, Fin.append_right]
        have : i < j := by
          rw [Fin.lt_def] at hij ⊢; simp only [Fin.val_natAdd] at hij; omega
        have := SC.x_mono this; omega
  have imX : Finset.univ.image X = boundaryX J := by
    ext k
    rw [h.mem_boundaryX hPs hCs, Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        simp only [hX, Fin.append_left]
        exact Or.inl ⟨Plt i, SP.mem_boundaryX.mpr ⟨_, rfl⟩⟩
      | right i =>
        simp only [hX, Fin.append_right]
        exact Or.inr ⟨_, SC.mem_boundaryX.mpr ⟨_, rfl⟩, rfl⟩
    · rintro (⟨hk, hm⟩ | ⟨t, ht, rfl⟩)
      · obtain ⟨i, hi⟩ := SP.mem_boundaryX.mp hm
        have : i ≠ Fin.last SP.rows := fun c => by rw [c, SP.x_last, hPs] at hi; omega
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr this
        exact ⟨Fin.castAdd _ j, Finset.mem_univ _, by simp only [hX, Fin.append_left]; exact hi⟩
      · obtain ⟨i, hi⟩ := SC.mem_boundaryX.mp ht
        exact ⟨Fin.natAdd _ i, Finset.mem_univ _, by simp only [hX, Fin.append_right, hi]⟩
  have hcardX : (boundaryX J).card = SP.rows + (SC.rows + 1) := by
    rw [← imX, Finset.card_image_of_injective _ Xmono.injective, Finset.card_fin]
  have hrows : SJ.rows = SP.rows + SC.rows := by
    have : (boundaryX J).card = SJ.rows + 1 := by
      rw [← SJ.image_x, Finset.card_image_of_injective _ SJ.x_mono.injective, Finset.card_fin]
    omega
  refine ⟨hrows, ?_⟩
  -- the two blocks of the proper square
  set px : Fin (SP.rows + SC.rows) → ℕ :=
    Fin.append SP.properX (fun i => l + SC.properX i) with hpx
  set py : Fin (SP.rows + SC.rows) → ℕ :=
    Fin.append SP.properY (fun i => l + SC.properY i) with hpy
  have Pylt : ∀ i, SP.properY i < l := fun i => hPs ▸ SP.y_lt i.succ
  have Cypos : ∀ i, 1 ≤ SC.properY i := fun i => SC.y_succ_pos i
  have appendMono : ∀ (f : Fin SP.rows → ℕ) (g : Fin SC.rows → ℕ), StrictMono f → StrictMono g →
      (∀ i, f i < l) → (∀ i, l ≤ g i) → StrictMono (Fin.append f g) := by
    intro f g hf hg hfl hgl i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact hf ((Fin.strictMono_castAdd _).lt_iff_lt.mp hij)
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        have := hfl i; have := hgl j; omega
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.lt_def] at hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
        have := j.isLt; omega
      | right j =>
        simp only [Fin.append_right]
        refine hg ?_
        rw [Fin.lt_def] at hij ⊢; simp only [Fin.val_natAdd] at hij; omega
  have pxm : StrictMono px := appendMono _ _ SP.properX_mono
    (fun _ _ hab => Nat.add_lt_add_left (SC.properX_mono hab) l) Plt (fun _ => by omega)
  have pym : StrictMono py := appendMono _ _ SP.properY_mono
    (fun _ _ hab => Nat.add_lt_add_left (SC.properY_mono hab) l) Pylt (fun _ => by omega)
  have eJ : SJ.rows = SP.rows + SC.rows := hrows
  have castm : StrictMono (Fin.cast eJ.symm) := fun _ _ hab => hab
  have imJx : Finset.univ.image SJ.properX = (boundaryX J).erase (l + s) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨?_, SJ.mem_boundaryX.mpr ⟨_, rfl⟩⟩
      have := SJ.properX_lt i
      rw [h.span_eq] at this; omega
    · rintro ⟨hne, hm⟩
      obtain ⟨i, hi⟩ := SJ.mem_boundaryX.mp hm
      have : i ≠ Fin.last SJ.rows := fun c => by rw [c, SJ.x_last, h.span_eq] at hi; omega
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr this
      exact ⟨j, hi⟩
  have imJy : Finset.univ.image SJ.properY = (boundaryY J).erase 0 := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(SJ.y_succ_pos i).ne', SJ.mem_boundaryY.mpr ⟨_, rfl⟩⟩
    · rintro ⟨hne, hm⟩
      obtain ⟨i, hi⟩ := SJ.mem_boundaryY.mp hm
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd (hi.symm.trans SJ.y_zero) hne
      · exact ⟨j, hi⟩
  have ex : SJ.properX ∘ Fin.cast eJ.symm = px := by
    refine eq_of_strictMono_image (SJ.properX_mono.comp castm) pxm ?_
    have e1 : Finset.univ.image (SJ.properX ∘ Fin.cast eJ.symm)
        = Finset.univ.image SJ.properX := by
      rw [← Finset.image_image, Finset.image_univ_of_surjective]
      exact fun x => ⟨Fin.cast eJ x, by simp⟩
    rw [e1, imJx]
    refine (Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_).symm
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_erase, h.mem_boundaryX hPs hCs]
      induction i using Fin.addCases with
      | left i =>
        simp only [hpx, Fin.append_left]
        have := Plt i
        exact ⟨by omega, Or.inl ⟨this, SP.mem_boundaryX.mpr ⟨_, rfl⟩⟩⟩
      | right i =>
        simp only [hpx, Fin.append_right]
        have := SC.properX_lt i
        exact ⟨by omega, Or.inr ⟨_, SC.mem_boundaryX.mpr ⟨_, rfl⟩, rfl⟩⟩
    · rw [Finset.card_image_of_injective _ pxm.injective, Finset.card_fin]
      have hm : l + s ∈ boundaryX J := by
        rw [← h.span_eq]; exact SJ.mem_boundaryX.mpr ⟨_, SJ.x_last⟩
      rw [Finset.card_erase_of_mem hm, hcardX]
      omega
  have ey : SJ.properY ∘ Fin.cast eJ.symm = py := by
    refine eq_of_strictMono_image (SJ.properY_mono.comp castm) pym ?_
    have e1 : Finset.univ.image (SJ.properY ∘ Fin.cast eJ.symm)
        = Finset.univ.image SJ.properY := by
      rw [← Finset.image_image, Finset.image_univ_of_surjective]
      exact fun x => ⟨Fin.cast eJ x, by simp⟩
    rw [e1, imJy]
    refine (Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_).symm
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_erase, h.mem_boundaryY hPs hCs]
      induction i using Fin.addCases with
      | left i =>
        simp only [hpy, Fin.append_left]
        refine ⟨(SP.y_succ_pos i).ne', Or.inl ⟨Pylt i, SP.mem_boundaryY.mpr ⟨_, rfl⟩⟩⟩
      | right i =>
        simp only [hpy, Fin.append_right]
        have := Cypos i
        exact ⟨by omega, Or.inr ⟨_, SC.mem_boundaryY.mpr ⟨_, rfl⟩, this, rfl⟩⟩
    · rw [Finset.card_image_of_injective _ pym.injective, Finset.card_fin]
      have hm : 0 ∈ boundaryY J := SJ.mem_boundaryY.mpr ⟨_, SJ.y_zero⟩
      have hy : (boundaryY J).card = SJ.rows + 1 := by
        rw [← SJ.image_y, Finset.card_image_of_injective _ SJ.y_mono.injective,
          Finset.card_fin]
      rw [Finset.card_erase_of_mem hm, hy]
      omega
  have e1 : SJ.properDet = jtDet px py := by
    rw [Seats.properDet, ← ex, ← ey]
    unfold jtDet
    rw [← det_submatrix_equiv_self (finCongr eJ.symm)]
    rfl
  rw [e1]
  unfold Seats.properDet jtDet
  set M : Matrix (Fin (SP.rows + SC.rows)) (Fin (SP.rows + SC.rows)) Lambda :=
    Matrix.of fun i j => hh ((px i : ℤ) - py j) with hM
  rw [← det_submatrix_equiv_self finSumFinEquiv M]
  have blocks : M.submatrix finSumFinEquiv finSumFinEquiv
      = fromBlocks (Matrix.of fun i j => hh ((SP.properX i : ℤ) - SP.properY j)) 0
        (Matrix.of fun i j => hh (((l + SC.properX i : ℕ) : ℤ) - SP.properY j))
        (Matrix.of fun i j => hh ((SC.properX i : ℤ) - SC.properY j)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [hM, submatrix_apply, of_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, hpx, hpy, Fin.append_left, Fin.append_right,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · have := Plt i
      have := Cypos j
      rw [hh_of_neg (by omega)]
    · congr 1; push_cast; ring
  rw [blocks, det_fromBlocks_zero₁₂]

/-! ## The exclusion -/

/-- **No cancellation at `l = k`.**  `P` the closed prefix of span `l`; `C`, `C'` coequal items
of span `s > l` whose turned inputs first differ at `l`, with a difference involving a letter
from `h_l` on.  Then the opening numerators do not differ by that difference times `χ_C`. -/
theorem no_cancellation {P C C' : Diagram} (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') {l s : ℕ} (hl : 1 ≤ l) (hPs : span P = l)
    (hCs : span C = s) (hCs' : span C' = s) (hsch : cellSchur C = cellSchur C')
    (a : ℕ+) (ha : l ≤ a)
    (hd : dh a (uA (isConnectedSkew_rotate hC) l - uA (isConnectedSkew_rotate hC') l) ≠ 0) :
    coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC))
        - coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC'))
      ≠ (uA (isConnectedSkew_rotate hC) l - uA (isConnectedSkew_rotate hC') l) * chi hC := by
  intro heq
  set Z := uA (isConnectedSkew_rotate hC) l - uA (isConnectedSkew_rotate hC') l with hZ
  have hZ0 : Z ≠ 0 := fun h => hd (by rw [h, dh_zero])
  set φ := algebraMap Lambda HField with hφ
  have inj : Function.Injective φ := IsFractionRing.injective Lambda HField
  obtain ⟨J, hJ⟩ := exists_join hP hC hl hPs hCs
  obtain ⟨J', hJ'⟩ := exists_join hP hC' hl hPs hCs'
  obtain ⟨SJ⟩ := nonempty_seats hJ.connected
  obtain ⟨SJ'⟩ := nonempty_seats hJ'.connected
  obtain ⟨SP⟩ := nonempty_seats hP
  obtain ⟨SC⟩ := nonempty_seats hC
  obtain ⟨SC'⟩ := nonempty_seats hC'
  have hrows : SC.rows = SC'.rows := by
    have h := (coequal_invariants hC hC' hsch).2.2.1
    rw [← SC.image_x, ← SC'.image_x, Finset.card_image_of_injective _ SC.x_mono.injective,
      Finset.card_image_of_injective _ SC'.x_mono.injective, Finset.card_fin,
      Finset.card_fin] at h
    omega
  have hDC : SC.properDet = SC'.properDet := by
    have h1 := SC.pderiv_cellSchur hC
    have h2 := SC'.pderiv_cellSchur hC'
    have hL : lastLetter hC' = lastLetter hC := Subtype.ext (hCs'.trans hCs.symm)
    rw [hL, ← hsch, h1, ← hrows] at h2
    refine mul_left_cancel₀ ?_ h2
    rw [Ne, C_eq_zero]
    exact pow_ne_zero _ (by norm_num)
  obtain ⟨rJ, dJ⟩ := hJ.properDet hC hPs hCs SJ SP SC
  obtain ⟨rJ', dJ'⟩ := hJ'.properDet hC' hPs hCs' SJ' SP SC'
  have rowsJ : SJ.rows = SJ'.rows := by omega
  -- `s_J = ± D_P D_C χ_J`
  have sJ : ∀ {E F : Diagram} (hE : JoinOf E P F l s) (SE : Seats E),
      φ (cellSchur E) = chi hE.connected * φ (MvPolynomial.C ((-1 : ℚ) ^ SE.rows) *
        SE.properDet) := by
    intro E F hE SE
    have h1 := SE.pderiv_cellSchur hE.connected
    have h2 : φ (pderiv (lastLetter hE.connected) (cellSchur E)) ≠ 0 :=
      (map_ne_zero_iff _ inj).mpr (SE.pderiv_cellSchur_ne_zero hE.connected)
    rw [← h1, chi, div_mul_cancel₀ _ h2]
  set σ : Lambda := MvPolynomial.C ((-1 : ℚ) ^ SJ.rows) with hσ
  set β := cellSchur J - cellSchur J' with hβ
  have hχC : chi hC * φ (MvPolynomial.C ((-1 : ℚ) ^ SC.rows) * SC.properDet)
      = φ (cellSchur C) := by
    have h2 : φ (pderiv (lastLetter hC) (cellSchur C)) ≠ 0 :=
      (map_ne_zero_iff _ inj).mpr (SC.pderiv_cellSchur_ne_zero hC)
    rw [← SC.pderiv_cellSchur hC, chi, div_mul_cancel₀ _ h2]
  set τ : Lambda := MvPolynomial.C ((-1 : ℚ) ^ SJ.rows) *
    MvPolynomial.C ((-1 : ℚ) ^ SC.rows) with hτ
  have hτ0 : τ ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;>
    · rw [Ne, C_eq_zero]; exact pow_ne_zero _ (by norm_num)
  have hτsq : τ * τ = 1 := by
    have : ∀ n : ℕ, (MvPolynomial.C ((-1 : ℚ) ^ n) : Lambda) * MvPolynomial.C ((-1 : ℚ) ^ n)
        = 1 := fun n => by
      rw [← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one]
    rw [hτ, mul_mul_mul_comm, this, this, one_mul]
  have hβeq : φ β = φ (τ * SP.properDet * cellSchur C) * Z := by
    have e1 := sJ hJ SJ
    have e2 := sJ hJ' SJ'
    rw [dJ] at e1
    rw [dJ', ← rowsJ, ← hDC] at e2
    rw [hβ, map_sub, e1, e2, hJ.chi_eq hP hC hPs hCs, hJ'.chi_eq hP hC' hPs hCs',
      ← sub_mul, heq, map_mul φ (τ * SP.properDet), ← hχC, hτ]
    have s1 : φ (MvPolynomial.C ((-1 : ℚ) ^ SC.rows))
        * φ (MvPolynomial.C ((-1 : ℚ) ^ SC.rows)) = 1 := by
      rw [← map_mul, ← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one, map_one]
    simp only [map_mul]
    linear_combination -(Z * chi hC * φ (MvPolynomial.C ((-1 : ℚ) ^ SJ.rows))
      * φ SP.properDet * φ SC.properDet) * s1
  -- `Z` is a quotient of polynomials in the letters below `s`
  obtain ⟨TC⟩ := nonempty_seats (isConnectedSkew_rotate hC)
  obtain ⟨TC'⟩ := nonempty_seats (isConnectedSkew_rotate hC')
  set Dstar := TC.properDet * TC'.properDet with hDstar
  have hDstar0 : Dstar ≠ 0 := mul_ne_zero TC.properDet_ne_zero TC'.properDet_ne_zero
  have hZfrac : ∃ z : Lambda, φ z = φ Dstar * Z := by
    have one : ∀ {E : Diagram} (hE : IsConnectedSkew E) (T : Seats E),
        ∃ n : Lambda, φ n = φ T.properDet * uA hE l := by
      intro E hE T
      refine ⟨if l = 0 then T.properDet else ∑ j, if T.y j.succ = l then T.numer j else 0, ?_⟩
      have h0 : φ T.properDet ≠ 0 := T.properDet_map_ne_zero
      rw [uA_eq_input hE T, Seats.input, ite_eq_right (show l ≠ 0 by omega),
        ite_eq_right (show l ≠ 0 by omega), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [mul_div_cancel₀ _ h0]
      · rw [map_zero, mul_zero]
    obtain ⟨n1, h1⟩ := one _ TC
    obtain ⟨n2, h2⟩ := one _ TC'
    refine ⟨n1 * TC'.properDet - n2 * TC.properDet, ?_⟩
    rw [map_sub, map_mul, map_mul, h1, h2, hDstar, map_mul, hZ]
    ring
  obtain ⟨z, hz⟩ := hZfrac
  have hpoly : β * Dstar = τ * SP.properDet * cellSchur C * z := by
    refine inj ?_
    rw [map_mul, map_mul φ (τ * SP.properDet * cellSchur C), hβeq, hz]
    ring
  -- `s_C` is prime and does not divide `D*`
  have hirr : Irreducible (cellSchur C) := by
    rw [cellSchur_of_isConnectedSkew hC]; exact irreducible_schur _ _
  have hdvd : cellSchur C ∣ β := by
    rcases hirr.prime.dvd_or_dvd (show cellSchur C ∣ β * Dstar from
      hpoly ▸ ⟨τ * SP.properDet * z, by ring⟩) with h | h
    · exact h
    exfalso
    obtain ⟨u, hu⟩ := h
    have hu0 : u ≠ 0 := by rintro rfl; exact hDstar0 (by simpa using hu)
    have h0 : Dstar.degreeOf (lastLetter hC) = 0 := by
      refine degreeOf_eq_zero_of_mem_supported (N := s) (show (lastLetter hC : ℕ) = s from hCs) ?_
      have hm : ∀ {E : Diagram} (T : Seats E), span E = s →
          T.properDet ∈ supported ℚ (lettersBelow s) := fun T hE => hE ▸ T.properDet_mem
      exact mul_mem (hm TC (span_rotate.trans hCs)) (hm TC' (span_rotate.trans hCs'))
    rw [hu, degreeOf_mul_eq SC.cellSchur_ne_zero hu0] at h0
    exact mem_vars_iff_degreeOf_ne_zero.mp (SC.lastLetter_mem_vars hC) (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hqZ : φ q = φ (τ * SP.properDet) * Z := by
    have h0 : φ (cellSchur C) ≠ 0 := (map_ne_zero_iff _ inj).mpr SC.cellSchur_ne_zero
    refine mul_left_cancel₀ h0 ?_
    rw [← map_mul, ← hq, hβeq, map_mul φ (τ * SP.properDet)]
    ring
  have hP0 : τ * SP.properDet ≠ 0 := mul_ne_zero hτ0 SP.properDet_ne_zero
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, map_zero] at hqZ
    exact (mul_ne_zero ((map_ne_zero_iff _ inj).mpr hP0) hZ0) hqZ.symm
  -- `q` involves a letter from `h_l` on
  have hqa : pderiv a q ≠ 0 := by
    intro h0
    have h1 := congrArg (dh a) hqZ
    rw [dh_algebraMap, h0, map_zero, dh_mul] at h1
    have hτP : dh a (φ (τ * SP.properDet)) = 0 := by
      have hmem : τ * SP.properDet ∈ supported ℚ (lettersBelow l) := by
        have hD : SP.properDet ∈ supported ℚ (lettersBelow l) := hPs ▸ SP.properDet_mem
        have hC1 : ∀ n : ℕ, (MvPolynomial.C ((-1 : ℚ) ^ n) : Lambda)
            ∈ supported ℚ (lettersBelow l) := fun n => Subalgebra.algebraMap_mem _ _
        exact mul_mem (mul_mem (hC1 _) (hC1 _)) hD
      rw [dh_algebraMap, pderiv_eq_zero_of_notMem_vars fun hv => ?_, map_zero]
      have := mem_supported.mp hmem hv
      simp only [lettersBelow, Set.mem_ofPred_eq] at this
      omega
    rw [hτP, zero_mul, zero_add] at h1
    exact (mul_ne_zero ((map_ne_zero_iff _ inj).mpr hP0) hd) h1.symm
  -- the degree count
  have hdeg1 := letter_le_degrees q a hqa
  have hdegC := span_le_degrees hC
  have hC0 : cellSchur C ≠ 0 := SC.cellSchur_ne_zero
  have hr : β.totalDegree = (cellSchur C).totalDegree + q.totalDegree := by
    rw [hq, totalDegree_mul_of_isDomain hC0 hq0]
  have ωinj : Function.Injective schurInvolution := schurInvolution_involutive.injective
  have ω0 : ∀ p : Lambda, p ≠ 0 → schurInvolution p ≠ 0 := fun p hp h =>
    hp (ωinj (h.trans (map_zero _).symm))
  have hc : (schurInvolution β).totalDegree = (schurInvolution (cellSchur C)).totalDegree
      + (schurInvolution q).totalDegree := by
    rw [hq, map_mul, totalDegree_mul_of_isDomain (ω0 _ hC0) (ω0 _ hq0)]
  have card : ∀ {E : Diagram} (SE : Seats E),
      (boundaryX E).card = SE.rows + 1 ∧ (boundaryY E).card = SE.rows + 1 := fun SE =>
    ⟨by rw [← SE.image_x, Finset.card_image_of_injective _ SE.x_mono.injective, Finset.card_fin],
      by rw [← SE.image_y, Finset.card_image_of_injective _ SE.y_mono.injective,
        Finset.card_fin]⟩
  have r1 := totalDegree_cellSchur_le hJ.connected
  have r2 := totalDegree_cellSchur_le hJ'.connected
  have c1 := totalDegree_involution_le hJ.connected
  have c2 := totalDegree_involution_le hJ'.connected
  rw [(card SJ).1] at r1
  rw [(card SJ').1, ← rowsJ] at r2
  rw [(card SJ).2, hJ.span_eq] at c1
  rw [(card SJ').2, hJ'.span_eq, ← rowsJ] at c2
  have br : β.totalDegree ≤ SJ.rows + 1 := (totalDegree_sub _ _).trans (max_le r1 r2)
  have bc : (schurInvolution β).totalDegree + (SJ.rows + 1) ≤ l + s + 1 := by
    have h := totalDegree_sub (schurInvolution (cellSchur J)) (schurInvolution (cellSchur J'))
    rw [← map_sub, ← hβ] at h
    have := h.trans (max_le (show _ ≤ l + s + 1 - (SJ.rows + 1) by omega)
      (show _ ≤ l + s + 1 - (SJ.rows + 1) by omega))
    omega
  rw [hCs] at hdegC
  omega

end SkewExistenceAyb
