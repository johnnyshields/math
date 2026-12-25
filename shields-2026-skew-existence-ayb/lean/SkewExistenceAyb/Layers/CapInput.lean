/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.CapAmplitude
import SkewExistenceAyb.Layers.StoppedUnion

/-!
# The two coequal end pieces

`lem:cap-input`.  The word `P` is the common prefix of `F` and `G` before the lag `t` followed by
the intersection of their two weak heads, and `Z*` is the same construction on the turned arrow
`G*, F*`, so that `Z` is its turn.  Each input of `F` is that of `P` plus `χ_P` times the solution
of the forced weak system, whence `S[t] = α χ_P` with `α` in the letters of index at most `c`.
The two readings have the same slope, so `P` and `Z` are coequal.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff X)

/-! ### Weak systems -/

/-- The positive positions of `s` through `m`. -/
def upTo (s : Finset ℕ) (m : ℕ) : Finset ℕ := (range (m + 1)).filter fun k => 1 ≤ k ∧ k ∈ s

theorem mem_upTo {s : Finset ℕ} {m k : ℕ} : k ∈ upTo s m ↔ 1 ≤ k ∧ k ≤ m ∧ k ∈ s := by
  unfold upTo
  rw [mem_filter, mem_range]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, by omega, c⟩, fun ⟨a, b, c⟩ => ⟨by omega, a, c⟩⟩

/-- The height of a connected word at `k`, counted on its two supports. -/
theorem height_count {F : Diagram} (hF : IsConnectedSkew F) {k : ℕ} (hk : k < span F) :
    heightB F k = 1 + (upTo (boundaryY F) k).card - (upTo (boundaryX F) k).card := by
  have cw := closedWord_wordX_wordY hF
  have count : ∀ (B : Finset ℕ) (w : ℕ → ℤ), (∀ i ≤ k, w i = if i ∈ B then 1 else 0) →
      ∑ i ∈ range (k + 1), w i = ((upTo B k).card : ℤ) + w 0 := by
    intro B w hw
    have e : upTo B k = ((range k).image (· + 1)).filter (· ∈ B) := by
      ext i
      rw [mem_upTo, mem_filter, mem_image]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨i - 1, mem_range.2 (by omega), by omega⟩, h3⟩
      · rintro ⟨⟨j, hj, rfl⟩, h⟩
        rw [mem_range] at hj
        exact ⟨by omega, by omega, h⟩
    rw [sum_range_succ', e, filter_image, card_image_of_injective _ (add_left_injective 1),
      card_filter, Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [hw (i + 1) (by omega)]
    split_ifs <;> simp
  have memY : ∀ i ≤ k, wordY F i = if i ∈ boundaryY F then 1 else 0 := by
    intro i hi
    have b := (cw.binary_le (k := i) (by omega)).2
    unfold boundaryY
    simp only [mem_filter, mem_range, show i < span F + 1 by omega, true_and]
    rcases b with b | b <;> simp [b]
  have memX : ∀ i ≤ k, wordX F i = if i ∈ boundaryX F then 1 else 0 := by
    intro i hi
    have b := (cw.binary_le (k := i) (by omega)).1
    unfold boundaryX
    simp only [mem_filter, mem_range, show i < span F + 1 by omega, true_and]
    rcases b with b | b <;> simp [b]
  unfold heightB wordHeight
  rw [sum_sub_distrib, count _ _ memY, count _ _ memX, wordY_zero, wordX_zero]
  ring

/-- **A weak system is invertible.**  For a connected word with a cut at `m`, the inputs and the
tests at positive positions through `m` give a square system with nonzero determinant. -/
theorem weak_system {F : Diagram} (hF : IsConnectedSkew F) {m : ℕ} (hm : m < span F)
    (cut : heightB F m = 1) (rhs : ℕ → HField) :
    (∃ w : ℕ → HField, (∀ j, j ∉ upTo (boundaryY F) m → w j = 0) ∧
      ∀ k ∈ upTo (boundaryX F) m, heat w k = rhs k) ∧
    ∀ d : ℕ → HField, d 0 = 0 → (∀ j ≤ m, j ∉ boundaryY F → d j = 0) →
      (∀ k ∈ upTo (boundaryX F) m, heat d k = 0) → ∀ k ≤ m, d k = 0 := by
  set sx := upTo (boundaryX F) m with hsx
  set sy := upTo (boundaryY F) m with hsy
  set n := sx.card with hn
  have hsm : sy.card = n := by
    have h := height_count hF hm
    rw [cut, ← hsx, ← hsy, ← hn] at h
    omega
  set x : Fin n → ℕ := fun i => sx.orderEmbOfFin hn.symm i with hx
  set y : Fin n → ℕ := fun i => sy.orderEmbOfFin hsm i with hy
  have le : ∀ i, y i ≤ x i := by
    intro i
    by_contra hlt
    rw [not_le] at hlt
    have xm := mem_upTo.1 (sx.orderEmbOfFin_mem hn.symm i)
    have c1 := card_filter_le_of hn.symm i (x i) le_rfl
    have c2 := card_filter_ge_of hsm i (x i) hlt
    have cut' : ∀ s : Finset ℕ, (upTo s m).filter (· ≤ x i) = upTo s (x i) := by
      intro s
      ext k
      rw [mem_filter, mem_upTo, mem_upTo]
      have : x i ≤ m := xm.2.1
      constructor
      · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega, h3⟩, h2⟩
    rw [hsx, cut'] at c1
    rw [hsy, cut'] at c2
    have xk : x i < span F := lt_of_le_of_lt xm.2.1 hm
    have pos := (closedWord_wordX_wordY hF).height_pos (x i) xk
    have h := height_count hF xk
    unfold heightB at h
    omega
  have det := jtDet_ne_zero (x := x) (y := y) (sx.orderEmbOfFin hn.symm).strictMono
    (sy.orderEmbOfFin hsm).strictMono le
  set M : Matrix (Fin n) (Fin n) HField :=
    (Matrix.of fun i j : Fin n => hh ((x i : ℤ) - y j)).map (algebraMap Lambda HField) with hM
  have Mdet : M.det ≠ 0 := by
    have := (algebraMap Lambda HField).map_det (Matrix.of fun i j : Fin n => hh ((x i : ℤ) - y j))
    rw [RingHom.mapMatrix_apply] at this
    rw [hM, ← this]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr det
  have image : univ.image y = sy := image_orderEmbOfFin_univ sy hsm
  have inj : Set.InjOn y (univ : Finset (Fin n)) :=
    fun p _ p' _ h => (sy.orderEmbOfFin hsm).injective h
  have imagex : univ.image x = sx := image_orderEmbOfFin_univ sx hn.symm
  -- the heat of a list supported on the inputs
  have heat_eq : ∀ d : ℕ → HField, (∀ j ≤ m, j ∉ sy → d j = 0) → ∀ i,
      heat d (x i) = (M *ᵥ fun j => d (y j)) i := by
    intro d supp i
    have xm := mem_upTo.1 (sx.orderEmbOfFin_mem hn.symm i)
    have xm' : x i ≤ m := xm.2.1
    have entry : ∀ j, M i j * d (y j) = if y j ≤ x i then hK (x i - y j) * d (y j) else 0 := by
      intro j
      simp only [hM, map_apply, of_apply]
      split_ifs with h
      · rw [hh, if_neg (by omega), hK, show ((x i : ℤ) - y j).toNat = x i - y j by omega]
      · rw [hh_of_neg (by omega), map_zero, zero_mul]
    change _ = ∑ j, M i j * d (y j)
    simp only [entry]
    have reindex : ∑ j, (if y j ≤ x i then hK (x i - y j) * d (y j) else 0)
        = ∑ z ∈ sy, if z ≤ x i then hK (x i - z) * d z else 0 := by
      rw [← image, sum_image inj]
    rw [reindex, ← sum_filter]
    unfold heat
    symm
    refine sum_subset (fun z hz => ?_) (fun z hz hz' => ?_)
    · rw [mem_filter] at hz
      exact mem_range.2 (by omega)
    · rw [mem_range] at hz
      have : z ∉ sy := fun h => hz' (mem_filter.2 ⟨h, by omega⟩)
      rw [supp z (by omega) this, mul_zero]
  have xmem : ∀ k ∈ sx, ∃ i, x i = k := by
    intro k hk
    rw [← imagex] at hk
    obtain ⟨i, -, h⟩ := mem_image.1 hk
    exact ⟨i, h⟩
  have ymem : ∀ k ∈ sy, ∃ i, y i = k := by
    intro k hk
    rw [← image] at hk
    obtain ⟨i, -, h⟩ := mem_image.1 hk
    exact ⟨i, h⟩
  constructor
  · set v := M⁻¹ *ᵥ fun i => rhs (x i) with hv
    have Mv : M *ᵥ v = fun i => rhs (x i) := by
      rw [hv, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 Mdet), one_mulVec]
    set w : ℕ → HField := fun j => if h : ∃ i, y i = j then v h.choose else 0 with hw
    have wy : ∀ i, w (y i) = v i := by
      intro i
      have h : ∃ i', y i' = y i := ⟨i, rfl⟩
      simp only [hw, dif_pos h]
      rw [(sy.orderEmbOfFin hsm).injective h.choose_spec]
    have supp : ∀ j, j ∉ sy → w j = 0 := by
      intro j hj
      simp only [hw]
      rw [dif_neg]
      rintro ⟨i, rfl⟩
      exact hj (sy.orderEmbOfFin_mem hsm i)
    refine ⟨w, supp, fun k hk => ?_⟩
    obtain ⟨i, rfl⟩ := xmem k hk
    rw [heat_eq w (fun j _ h => supp j h) i]
    simp only [wy]
    exact congrFun Mv i
  · intro d d0 supp test k hk
    have supp' : ∀ j ≤ m, j ∉ sy → d j = 0 := by
      intro j hj h
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact d0
      exact supp j hj fun c => h (mem_upTo.2 ⟨h0, hj, c⟩)
    have sys : M *ᵥ (fun j => d (y j)) = 0 := by
      funext i
      rw [← heat_eq d supp' i]
      exact test _ (sx.orderEmbOfFin_mem hn.symm i)
    have v := Matrix.eq_zero_of_mulVec_eq_zero Mdet sys
    by_cases h : k ∈ sy
    · obtain ⟨i, rfl⟩ := ymem k h
      exact congrFun v i
    · exact supp' k hk h

theorem dh_heat (ℓ : ℕ+) (u : ℕ → HField) (k : ℕ) :
    dh ℓ (heat u k) = heat (fun j => dh ℓ (u j)) k + if (ℓ : ℕ) ≤ k then u (k - ℓ) else 0 := by
  have series : ∀ u : ℕ → HField, ∀ k, heat u k = coeff k (hS * PowerSeries.mk u) := by
    intro u k
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, heat]
    refine sum_congr rfl fun j _ => ?_
    simp only [hS, PowerSeries.coeff_mk]
    exact mul_comm _ _
  have e : dS ℓ (PowerSeries.mk u) = PowerSeries.mk fun j => dh ℓ (u j) := by
    ext n
    simp only [dS, PowerSeries.coeff_mk]
  have h : dh ℓ (coeff k (hS * PowerSeries.mk u))
      = coeff k (dS ℓ (hS * PowerSeries.mk u)) := by
    rw [dS, PowerSeries.coeff_mk]
  rw [series, series, h, dS_mul, dS_hS, e, map_add, add_comm, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk]

/-! ### One end piece -/

/-- `P` is cut from `F` before `t` and keeps, through its span `t + c`, only inputs of `F` and
all tests of `F`; `F` has cuts before `t` and at `t + c`. -/
structure Cap (F P : Diagram) (t c : ℕ) : Prop where
  pos : 0 < t
  span_P : span P = t + c
  span_F : t + c < span F
  agree : ∀ k < t, wordX P k = wordX F k ∧ wordY P k = wordY F k
  inputs : ∀ k ∈ boundaryY P, k ∈ boundaryY F
  tests : ∀ k, 1 ≤ k → k < t + c → k ∈ boundaryX F → k ∈ boundaryX P
  cut_before : heightB F (t - 1) = 1
  cut_after : heightB F (t + c) = 1

/-- **The intersection calculation.**  The input of `F` is that of `P` plus `χ_P w` through
`t + c`, where `w` vanishes below `t` and involves only the letters of index at most `c`. -/
theorem cap_solve {F P : Diagram} (hF : IsConnectedSkew F) (hP : IsConnectedSkew P) {t c : ℕ}
    (C : Cap F P t c) :
    ∃ w : ℕ → HField, (∀ k < t, w k = 0) ∧ (∀ ℓ : ℕ+, c < (ℓ : ℕ) → ∀ k ≤ t + c, dh ℓ (w k) = 0) ∧
      ∀ k ≤ t + c, uA hF k = uA hP k + chi hP * w k := by
  have htp := C.pos
  have hspan := C.span_F
  have mm : t + c < span F := C.span_F
  obtain ⟨⟨w, wsupp, wtest⟩, uniq⟩ := weak_system hF mm C.cut_after
    (fun k => if k = t + c then -1 else 0)
  have low : ∀ k < t, w k = 0 := by
    have u := (weak_system hF (m := t - 1) (by omega) C.cut_before 0).2 w
      (wsupp 0 (by rw [mem_upTo]; omega))
      (fun j _ h => wsupp j fun c' => h (mem_upTo.1 c').2.2)
      (fun k hk => by
        have h := mem_upTo.1 hk
        rw [wtest k (mem_upTo.2 ⟨h.1, by omega, h.2.2⟩), if_neg (by omega)])
    exact fun k hk => u k (by omega)
  have mP : t + c ∈ boundaryX P := by
    unfold boundaryX
    rw [mem_filter, mem_range, C.span_P, ← C.span_P]
    exact ⟨by omega, by
      unfold wordX
      rw [if_neg (by rw [C.span_P]; omega), if_neg (lt_irrefl _), if_pos rfl]⟩
  have value : ∀ k ≤ t + c, uA hF k = uA hP k + chi hP * w k := by
    intro k hk
    set d : ℕ → HField := fun j => uA hF j - uA hP j - chi hP * w j with hd
    have d0 : d 0 = 0 := by
      simp only [hd]
      rw [uA_zero, uA_zero, low 0 C.pos, mul_zero, sub_self, sub_zero]
    have supp : ∀ j ≤ t + c, j ∉ boundaryY F → d j = 0 := by
      intro j _ hj
      simp only [hd]
      rw [(isInput_uA hF).support j hj, (isInput_uA hP).support j (fun h => hj (C.inputs j h)),
        wsupp j (fun h => hj (mem_upTo.1 h).2.2), mul_zero, sub_zero, sub_zero]
    have test : ∀ j ∈ upTo (boundaryX F) (t + c), heat d j = 0 := by
      intro j hj
      have h := mem_upTo.1 hj
      have split : heat d j = heat (uA hF) j - heat (uA hP) j - chi hP * heat w j := by
        unfold heat
        rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by simp only [hd]; ring
      have tF : heat (uA hF) j = 0 := (isInput_uA hF).test j h.2.2 (by omega)
      rw [split, tF, wtest j hj]
      rcases eq_or_lt_of_le h.2.1 with e | e
      · have v : heat (uA hP) (t + c) = chi hP := by
          have := vA_span hP
          rwa [C.span_P] at this
        rw [e, v, if_pos rfl]; ring
      · have tP : heat (uA hP) j = 0 :=
          (isInput_uA hP).test j (C.tests j h.1 e h.2.2) (by rw [C.span_P]; omega)
        rw [tP, if_neg (by omega)]; ring
    have := uniq d d0 supp test k hk
    simp only [hd] at this
    linear_combination this
  refine ⟨w, low, fun ℓ hℓ k hk => ?_, value⟩
  refine (weak_system hF mm C.cut_after 0).2 (fun j => dh ℓ (w j))
    (by rw [low 0 C.pos, dh_zero])
    (fun j _ h => by rw [wsupp j fun c' => h (mem_upTo.1 c').2.2, dh_zero])
    (fun j hj => ?_) k hk
  have h := mem_upTo.1 hj
  have d := dh_heat ℓ w j
  rw [wtest j hj] at d
  have z : dh ℓ (if j = t + c then (-1 : HField) else 0) = 0 := by
    split_ifs
    · rw [dh_neg, dh_one, neg_zero]
    · exact dh_zero ℓ
  have z' : (if (ℓ : ℕ) ≤ j then w (j - ℓ) else 0) = 0 := by
    split_ifs with c'
    · exact low _ (by omega)
    · rfl
  rw [z, z', add_zero] at d
  exact d.symm

/-! ### The lemma -/

/-- The data of `lem:cap-input`: a coequal pair with true lag `t`, and the two end pieces `P`
and `Z*` cut from the comparisons `F, G` and `G*, F*`. -/
structure CapData (F G P Zs : Diagram) (N t c : ℕ) : Prop where
  pair : Coequal F G N
  left : IsConnectedSkew P
  right : IsConnectedSkew Zs
  room : t + c < N
  lag : uA pair.left t ≠ uA pair.right t
  capF : Cap F P t c
  capG : Cap G P t c
  capFs : Cap (rotate F) Zs t c
  capGs : Cap (rotate G) Zs t c

/-- **`lem:cap-input`.**  `P` and `Z = Zs*` are connected coequal words of span `t + c`, and
`S[t] = α χ_P = α χ_{Z*}` with `α ≠ 0` involving only the letters of index at most `c`.  When row
`t` of the contrast starts no earlier than column `n - t`, `U_P U_{P*} / (U_F U_{F*}) = U_Z / U_P`
below `z^t` and the row is `α U_Z / U_P` there. -/
theorem cap_input {F G P Zs : Diagram} {N t c : ℕ} (D : CapData F G P Zs N t c) :
    Coequal P (rotate Zs) (t + c) ∧
      ∃ α : HField, α ≠ 0 ∧ (∀ ℓ : ℕ+, c < (ℓ : ℕ) → dh ℓ α = 0) ∧
        coeff t (uS D.pair.right * (uS D.pair.left)⁻¹) = α * chi D.left ∧
        coeff t (uS D.pair.right * (uS D.pair.left)⁻¹) = α * chi D.right ∧
        ((∀ a < N - (t + c), ent D.pair.xM t a = 0) →
          (∀ k < t, coeff k (wS D.left * (wS D.pair.left)⁻¹)
              = coeff k (uS (isConnectedSkew_rotate D.right) * (uS D.left)⁻¹)) ∧
          ∀ j < t, ent D.pair.xM t (N - (t + c) + j)
            = α * coeff j (uS (isConnectedSkew_rotate D.right) * (uS D.left)⁻¹)) := by
  have h := D.pair
  have ht := D.capF.pos
  obtain ⟨wF, lF, cF, vF⟩ := cap_solve D.pair.left D.left D.capF
  obtain ⟨wG, lG, cG, vG⟩ := cap_solve D.pair.right D.left D.capG
  obtain ⟨wF', lF', cF', vF'⟩ :=
    cap_solve (isConnectedSkew_rotate D.pair.left) D.right D.capFs
  obtain ⟨wG', lG', cG', vG'⟩ :=
    cap_solve (isConnectedSkew_rotate D.pair.right) D.right D.capGs
  have agree : ∀ k < t, uA D.pair.right k = uA D.pair.left k := fun k hk => by
    rw [vG k (by omega), vF k (by omega), lG k hk, lF k hk]
  set R := uS D.pair.right * (uS D.pair.left)⁻¹ with hR
  have inv : ∀ {A : Diagram} (hA : IsConnectedSkew A), uS hA * (uS hA)⁻¹ = 1 := fun hA =>
    PowerSeries.mul_inv_cancel _ (uS_ne_zero hA)
  -- the first difference of two series with the same leading coefficient below `t`
  have first : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      (∀ k < t, uA hB k = uA hA k) → coeff t (uS hB * (uS hA)⁻¹) = uA hB t - uA hA t := by
    intro A B hA hB low
    have e : uS hB * (uS hA)⁻¹ = 1 + (uS hB - uS hA) * (uS hA)⁻¹ := by
      rw [sub_mul, inv hA]; ring
    have z : ∀ k < t, coeff k (uS hB - uS hA) = 0 := fun k hk => by
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, low k hk, sub_self]
    have one : ∀ k < 1, coeff k ((uS hA)⁻¹ - 1) = 0 := fun k hk => by
      rw [show k = 0 by omega, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        uS, PowerSeries.coeff_mk, uA_zero, inv_one, PowerSeries.coeff_zero_one, sub_self]
    have tail : coeff t ((uS hB - uS hA) * ((uS hA)⁻¹ - 1)) = 0 :=
      coeff_mul_eq_zero_below z one t (by omega)
    rw [mul_sub, mul_one, map_sub, sub_eq_zero] at tail
    rw [e, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, tail, map_sub, uS, uS,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  set α := wG t - wF t with hα
  have value : coeff t R = α * chi D.left := by
    rw [hR, first D.pair.left D.pair.right agree, vG t (by omega), vF t (by omega), hα]
    ring
  -- the same ratio on the turned arrow
  have turned : coeff t R = coeff t (uS (isConnectedSkew_rotate D.pair.left)
      * (uS (isConnectedSkew_rotate D.pair.right))⁻¹) := by
    have w : X ^ (t + 1) ∣ wS D.pair.right - wS D.pair.left :=
      PowerSeries.X_pow_dvd_iff.2 fun k hk => by
        have := D.room
        rw [map_sub, coeff_wS, coeff_wS, paired_input D.pair.left D.pair.right D.pair.schur
          (by rw [D.pair.span_left]; omega), sub_self]
    have e1 := inv (isConnectedSkew_rotate D.pair.right)
    have e2 := inv D.pair.left
    have e : R - uS (isConnectedSkew_rotate D.pair.left)
          * (uS (isConnectedSkew_rotate D.pair.right))⁻¹
        = (wS D.pair.right - wS D.pair.left) * ((uS D.pair.left)⁻¹
          * (uS (isConnectedSkew_rotate D.pair.right))⁻¹) := by
      rw [hR]
      unfold wS
      linear_combination (-(uS D.pair.right * (uS D.pair.left)⁻¹)) * e1
        + (uS (isConnectedSkew_rotate D.pair.left)
            * (uS (isConnectedSkew_rotate D.pair.right))⁻¹) * e2
    have d : X ^ (t + 1) ∣ R - uS (isConnectedSkew_rotate D.pair.left)
        * (uS (isConnectedSkew_rotate D.pair.right))⁻¹ := e ▸ w.mul_right _
    have := PowerSeries.X_pow_dvd_iff.1 d t (by omega)
    rwa [map_sub, sub_eq_zero] at this
  have agree' : ∀ k < t, uA (isConnectedSkew_rotate D.pair.left) k
      = uA (isConnectedSkew_rotate D.pair.right) k := fun k hk => by
    rw [vF' k (by omega), vG' k (by omega), lF' k hk, lG' k hk]
  set α' := wF' t - wG' t with hα'
  have value' : coeff t R = α' * chi D.right := by
    rw [turned, first (isConnectedSkew_rotate D.pair.right)
      (isConnectedSkew_rotate D.pair.left) agree', vF' t (by omega), vG' t (by omega), hα']
    ring
  have const : ∀ ℓ : ℕ+, c < (ℓ : ℕ) → dh ℓ α = 0 := fun ℓ hℓ => by
    rw [hα, sub_eq_add_neg, dh_add, dh_neg, cG ℓ hℓ t (by omega), cF ℓ hℓ t (by omega), neg_zero,
      add_zero]
  have const' : ∀ ℓ : ℕ+, c < (ℓ : ℕ) → dh ℓ α' = 0 := fun ℓ hℓ => by
    rw [hα', sub_eq_add_neg, dh_add, dh_neg, cF' ℓ hℓ t (by omega), cG' ℓ hℓ t (by omega),
      neg_zero, add_zero]
  -- the two slopes agree
  set m : ℕ+ := ⟨t + c, by omega⟩ with hm
  have slope : ∀ {A : Diagram} (hA : IsConnectedSkew A), span A = t + c → dh m (chi hA) = 1 := by
    intro A hA hs
    rw [dh_chi hA (a := m) (by rw [hs]; exact le_rfl), if_pos (by rw [hs]; rfl)]
  have mc : c < (m : ℕ) := by change c < t + c; omega
  have eα : α = α' := by
    have e := congrArg (dh m) (value.symm.trans value')
    rw [dh_mul, dh_mul, const m mc, const' m mc, zero_mul, zero_mul, zero_add, zero_add,
      slope D.left D.capF.span_P, slope D.right D.capFs.span_P, mul_one, mul_one] at e
    exact e
  have α0 : α ≠ 0 := by
    intro c0
    apply D.lag
    have := value
    rw [c0, zero_mul, hR, first D.pair.left D.pair.right agree, sub_eq_zero] at this
    exact this.symm
  have chieq : chi D.left = chi D.right := by
    have := value.symm.trans value'
    rw [← eα] at this
    exact mul_left_cancel₀ α0 this
  have schur : cellSchur P = cellSchur (rotate Zs) := by
    rw [cellSchur_rotate]
    exact cellSchur_eq_of_chi_eq D.left D.right
      (by rw [D.capF.span_P, D.capFs.span_P]) chieq
  have coeq : Coequal P (rotate Zs) (t + c) :=
    ⟨D.left, isConnectedSkew_rotate D.right, schur, D.capF.span_P⟩
  refine ⟨coeq, α, α0, const, value, by rw [value, chieq], fun support => ?_⟩
  have prefP : ∀ k < t, uA coeq.left k = uA h.left k := fun k hk => by
    change uA D.left k = uA D.pair.left k
    rw [vF k (by omega), lF k hk, mul_zero, add_zero]
  have prefZ : ∀ k < t, uA (isConnectedSkew_rotate coeq.right) k
      = uA (isConnectedSkew_rotate h.left) k := by
    intro k hk
    have e : uS (isConnectedSkew_rotate (isConnectedSkew_rotate D.right)) = uS D.right :=
      rotate_rotate_uS D.right
    have e' := congrArg (coeff k) e
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at e'
    change uA (isConnectedSkew_rotate (isConnectedSkew_rotate D.right)) k
      = uA (isConnectedSkew_rotate D.pair.left) k
    rw [e', vF' k (by omega), lF' k hk, mul_zero, add_zero]
  exact cap_amplitude h coeq ht D.room.le agree α value (fun ℓ h1 _ => const ℓ h1) support
    prefP prefZ

end SkewExistenceAyb.Layers
