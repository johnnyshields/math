/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderCompetitor

/-!
# The enlarged words of item 3 and the angular change

`lem:holder-price`, item 3, at a lag above `H`.  The response `[X] f` to `f = U_{G*} g` is the
difference of the two solves of the bare force `g`.  If a slot on the suffix of the holder
occurs only on the other word, its pure force leaves a homogeneous difference on the owner's item
with that slot added.  Otherwise the other word has an item ending with the owner's, at most one
of whose slots the owner lacks, and the impulse at the closing does the same.  In both cases a
word of span `H` or `H + 1` has input `T ^ x U_F` below `z^b`, and the two readings force
`T = 1` below `z^b`.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)

/-! ### The proper solve of a bare force -/

/-- `v` is the proper solution of the force `g` on the word `A` of span `N`. -/
structure Solves (A : Diagram) (N : ℕ) (g v : ℕ → HField) : Prop where
  support : ∀ k, k ∉ boundaryY A → v k = 0
  head : v 0 = 0
  test : ∀ k ∈ boundaryX A, k ≠ N → heat v k = g k

theorem boundary_le {A : Diagram} {k : ℕ} (hk : k ∈ boundaryX A ∨ k ∈ boundaryY A) :
    k ≤ span A := by
  rcases hk with h | h
  all_goals
    have h' := (mem_filter.1 h).1
    rw [mem_range] at h'
    omega

theorem solves_exists {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (g : ℕ → HField) : ∃ v, Solves A N g v := by
  set L := lM hA hN with hL
  have inv := isProperInv_lM hA hN
  set w : Fin (N + 1) → HField := L *ᵥ fun x => g x.val with hw
  set v : ℕ → HField := fun k => if h : k < N + 1 then w ⟨k, h⟩ else 0 with hv
  have zero : ∀ y : Fin (N + 1), ¬(y.val ∈ boundaryY A ∧ y.val ≠ 0) → w y = 0 := fun y hy => by
    change ∑ x, L y x * g x.val = 0
    exact sum_eq_zero fun x _ => by rw [show L y x = 0 from inv.row_eq_zero hy x, zero_mul]
  have val : ∀ y : Fin (N + 1), v y.val = w y := fun y => by
    simp only [hv, dif_pos y.isLt, Fin.eta]
  refine ⟨v, fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
  · simp only [hv]
    split_ifs with h
    · exact zero _ fun c => hk c.1
    · rfl
  · rw [show (0 : ℕ) = ((0 : Fin (N + 1)).val) from rfl, val]
    exact zero _ fun c => c.2 rfl
  have kN : k < N + 1 := by
    have := boundary_le (Or.inl hk)
    omega
  have heat_eq : heat v k = (toep N hS *ᵥ w) ⟨k, kN⟩ := by
    have e : w = vec N (PowerSeries.mk v) := by
      funext y
      rw [vec, PowerSeries.coeff_mk, val]
    rw [e, toep_mulVec_vec, vec, mul_comm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, heat]
    refine sum_congr rfl fun j _ => ?_
    simp only [hS, PowerSeries.coeff_mk]
    exact mul_comm _ _
  rw [heat_eq, hw, mulVec_mulVec]
  change ∑ x, (toep N hS * L) ⟨k, kN⟩ x * g x.val = g k
  rw [sum_eq_single ⟨k, kN⟩]
  · rw [inv.right _ _ hk hkN hk hkN, one_apply_eq, one_mul]
  · intro x _ hx
    by_cases t : x.val ∈ boundaryX A ∧ x.val ≠ N
    · rw [inv.right _ _ hk hkN t.1 t.2, one_apply_ne (Ne.symm hx), zero_mul]
    · have : ∀ y, L y x = 0 := inv.col_eq_zero t
      rw [mul_apply, sum_eq_zero fun y _ => by rw [this y, mul_zero], zero_mul]
  · intro h
    exact absurd (mem_univ _) h

/-- A list supported on the inputs and killed by the tests is its head times the input. -/
theorem homogeneous_eq {A : Diagram} (hA : IsConnectedSkew A) (q : ℕ → HField)
    (supp : ∀ k, k ∉ boundaryY A → q k = 0)
    (test : ∀ k ∈ boundaryX A, k ≠ span A → heat q k = 0) (k : ℕ) : q k = q 0 * uA hA k := by
  have i := isInput_uA hA
  have input : IsInput A (fun k => uA hA k + (q k - q 0 * uA hA k)) := by
    refine ⟨fun j hj => ?_, ?_, fun j hj hne => ?_⟩
    · simp only [supp j hj, i.support j hj, mul_zero, sub_zero, add_zero]
    · simp only [uA_zero]; ring
    · have split : heat (fun k => uA hA k + (q k - q 0 * uA hA k)) j
          = heat (uA hA) j + (heat q j - q 0 * heat (uA hA) j) := by
        unfold heat
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [split, i.test j hj hne, test j hj hne]
      ring
  have h := congrFun (eq_uA hA input) k
  linear_combination h

/-- The difference of two solves of one force vanishes through a cut below which the force
vanishes. -/
theorem solves_cut {A : Diagram} (hA : IsConnectedSkew A) {N c : ℕ} (hN : span A = N)
    (hc : c < N) (cut : heightB A c = 1) {g v : ℕ → HField} (S : Solves A N g v)
    (g0 : ∀ k ≤ c, g k = 0) : ∀ k ≤ c, v k = 0 := by
  refine (weak_system hA (hN ▸ hc) cut 0).2 v S.head (fun j _ h => S.support j h) fun k hk => ?_
  have h := mem_upTo.1 hk
  rw [S.test k h.2.2 (by omega), g0 k h.2.1]

theorem Solves.sub {A : Diagram} {N : ℕ} {g g' v v' : ℕ → HField} (S : Solves A N g v)
    (S' : Solves A N g' v') : Solves A N (fun k => g k - g' k) (fun k => v k - v' k) := by
  refine ⟨fun k hk => by rw [S.support k hk, S'.support k hk, sub_self],
    by rw [S.head, S'.head, sub_self], fun k hk hN => ?_⟩
  have : heat (fun k => v k - v' k) k = heat v k - heat v' k := by
    unfold heat
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [this, S.test k hk hN, S'.test k hk hN]

/-! ### `[X] f` as a difference of solves -/

/-- The response of one individual matrix to `f`, read through the proper inverse. -/
theorem cM_response {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (f : ℕ → HField) {v : ℕ → HField}
    (S : Solves A N (fun k => coeff k ((uS (isConnectedSkew_rotate hA))⁻¹ * PowerSeries.mk f))
      v) {r : ℕ} (hr : r ≤ N) :
    ∑ k ∈ range (N + 1), ent (cM hA hN) r (N - k) * f k
      = -coeff r ((uS hA)⁻¹ * PowerSeries.mk v) := by
  set L := lM hA hN with hL
  have inv := isProperInv_lM hA hN
  set g : PowerSeries HField := (uS (isConnectedSkew_rotate hA))⁻¹ * PowerSeries.mk f with hg
  have Lg : L *ᵥ vec N g = vec N (PowerSeries.mk v) := by
    obtain ⟨v', S'⟩ := solves_exists hA hN (fun k => coeff k g)
    -- the solve of the matrix is the only one
    have uniq : ∀ k, v k = v' k := by
      intro k
      have d := S.sub S'
      have h := homogeneous_eq hA (fun k => v k - v' k) d.support
        (fun j hj hne => by rw [d.test j hj (by omega), sub_self]) k
      rw [S.head, S'.head, sub_self, zero_mul] at h
      exact sub_eq_zero.1 h
    set w : ℕ → HField := fun k => if h : k < N + 1 then (L *ᵥ vec N g) ⟨k, h⟩ else 0 with hw
    have Sw : Solves A N (fun k => coeff k g) w := by
      have zero : ∀ y : Fin (N + 1), ¬(y.val ∈ boundaryY A ∧ y.val ≠ 0) →
          (L *ᵥ vec N g) y = 0 := fun y hy => by
        change ∑ x, L y x * vec N g x = 0
        exact sum_eq_zero fun x _ => by rw [show L y x = 0 from inv.row_eq_zero hy x, zero_mul]
      refine ⟨fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
      · simp only [hw]
        split_ifs with h
        · exact zero _ fun c => hk c.1
        · rfl
      · simp only [hw, dif_pos (Nat.succ_pos N)]
        exact zero _ fun c => c.2 rfl
      have kN : k < N + 1 := by
        have := boundary_le (Or.inl hk)
        omega
      have heat_eq : heat w k = (toep N hS *ᵥ (L *ᵥ vec N g)) ⟨k, kN⟩ := by
        have e : L *ᵥ vec N g = vec N (PowerSeries.mk w) := by
          funext y
          rw [vec, PowerSeries.coeff_mk]
          simp only [hw, dif_pos y.isLt, Fin.eta]
        rw [e, toep_mulVec_vec, vec, mul_comm, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, heat]
        refine sum_congr rfl fun j _ => ?_
        simp only [hS, PowerSeries.coeff_mk]
        exact mul_comm _ _
      rw [heat_eq, mulVec_mulVec]
      change ∑ x, (toep N hS * L) ⟨k, kN⟩ x * coeff x.val g = coeff k g
      rw [sum_eq_single ⟨k, kN⟩]
      · rw [inv.right _ _ hk hkN hk hkN, one_apply_eq, one_mul]
      · intro x _ hx
        by_cases t : x.val ∈ boundaryX A ∧ x.val ≠ N
        · rw [inv.right _ _ hk hkN t.1 t.2, one_apply_ne (Ne.symm hx), zero_mul]
        · have : ∀ y, L y x = 0 := inv.col_eq_zero t
          rw [mul_apply, sum_eq_zero fun y _ => by rw [this y, mul_zero], zero_mul]
      · intro h
        exact absurd (mem_univ _) h
    have eqw : ∀ k, w k = v' k := by
      intro k
      have d := Sw.sub S'
      have h := homogeneous_eq hA (fun k => w k - v' k) d.support
        (fun j hj hne => by rw [d.test j hj (by omega), sub_self]) k
      rw [Sw.head, S'.head, sub_self, zero_mul] at h
      exact sub_eq_zero.1 h
    funext y
    rw [vec, PowerSeries.coeff_mk, uniq, ← eqw]
    simp only [hw, dif_pos y.isLt, Fin.eta]
  have chain : (toep N (uS hA)⁻¹ * L * toep N (uS (isConnectedSkew_rotate hA))⁻¹)
      *ᵥ vec N (PowerSeries.mk f) = vec N ((uS hA)⁻¹ * PowerSeries.mk v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, toep_mulVec_vec, ← hg, Lg, toep_mulVec_vec]
  have h := congrFun chain ⟨r, by omega⟩
  rw [vec] at h
  change _ = coeff r _ at h
  rw [← h]
  change _ = -∑ k : Fin (N + 1), _ * vec N (PowerSeries.mk f) k
  rw [← sum_neg_distrib, ← Fin.sum_univ_eq_sum_range (fun k => ent (cM hA hN) r (N - k) * f k)]
  refine sum_congr rfl fun k _ => ?_
  have kl := k.isLt
  rw [vec, PowerSeries.coeff_mk, ent_of_lt _ (by omega) (by omega), cM_eq hA hN, Matrix.neg_apply,
    submatrix_apply, id_eq,
    show (⟨N - (k : ℕ), by omega⟩ : Fin (N + 1)).rev = k from
      Fin.ext (by simp only [Fin.val_rev]; omega), neg_mul]

theorem uS_coeff_zero {A : Diagram} (hA : IsConnectedSkew A) : constantCoeff (uS hA) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]

/-- **`[X] f` is the difference of the two solves.**  For `f = U_{G*} g` with `g` vanishing
below `y`, the turned inputs agreeing below `D`, `y + D > l` and `F` cut at `l`: through `l` the
response is `U_F⁻¹ (solve of g on F) - U_G⁻¹ (solve of g on G)`. -/
theorem response_difference {F G : Diagram} {N y D l : ℕ} (h : Coequal F G N)
    (g : PowerSeries HField) (g0 : ∀ k < y, coeff k g = 0)
    (turned : ∀ k < D, uA (isConnectedSkew_rotate h.right) k
      = uA (isConnectedSkew_rotate h.left) k)
    (far : l < y + D) (lN : l < N) (cut : heightB F l = 1) {wF wG : ℕ → HField}
    (SF : Solves F N (fun k => coeff k g) wF) (SG : Solves G N (fun k => coeff k g) wG) {r : ℕ}
    (hr : r ≤ l) :
    ∑ k ∈ range (N + 1), ent h.xM r (N - k)
        * coeff k (uS (isConnectedSkew_rotate h.right) * g)
      = coeff r ((uS h.left)⁻¹ * PowerSeries.mk wF)
        - coeff r ((uS h.right)⁻¹ * PowerSeries.mk wG) := by
  set UG := uS (isConnectedSkew_rotate h.right) with hUG
  set UF := uS (isConnectedSkew_rotate h.left) with hUF
  set f : ℕ → HField := fun k => coeff k (UG * g) with hf
  have mkf : PowerSeries.mk f = UG * g := by
    ext k
    rw [PowerSeries.coeff_mk]
  have invF : UF⁻¹ * UF = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hUF, uS_coeff_zero]; exact one_ne_zero)
  have invG : UG⁻¹ * UG = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hUG, uS_coeff_zero]; exact one_ne_zero)
  -- the solves of the two individual matrices
  obtain ⟨vF, SvF⟩ := solves_exists h.left h.span_left
    (fun k => coeff k (UF⁻¹ * PowerSeries.mk f))
  have SG' : Solves G N (fun k => coeff k (UG⁻¹ * PowerSeries.mk f)) wG := by
    have e : UG⁻¹ * PowerSeries.mk f = g := by rw [mkf, ← mul_assoc, invG, one_mul]
    rw [e]
    exact SG
  have rG := cM_response h.right h.span_right f SG' (r := r) (by omega)
  have rF := cM_response h.left h.span_left f SvF (r := r) (by omega)
  -- the correction on `F` begins past the cut
  have corr : ∀ k < y + D, coeff k (UF⁻¹ * PowerSeries.mk f - g) = 0 := by
    have e : UF⁻¹ * PowerSeries.mk f - g = g * (UF⁻¹ * (UG - UF)) := by
      rw [mkf]
      linear_combination g * invF
    rw [e]
    refine coeff_mul_eq_zero_below (a := y) (b := D) g0 fun k hk => ?_
    exact coeff_mul_eq_zero_below (a := 0) (b := D) (fun _ h => absurd h (by omega))
      (fun j hj => by
        rw [map_sub, hUG, hUF, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, turned j hj,
          sub_self]) k (by omega)
  have same : ∀ k ≤ l, vF k = wF k := by
    intro k hk
    have d := SvF.sub SF
    have z := solves_cut h.left h.span_left lN cut d
      (fun j hj => by
        have := corr j (by omega)
        rwa [map_sub] at this) k hk
    exact sub_eq_zero.1 z
  have sameS : coeff r ((uS h.left)⁻¹ * PowerSeries.mk vF)
      = coeff r ((uS h.left)⁻¹ * PowerSeries.mk wF) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, same p.2 (by omega)]
  have split : ∑ k ∈ range (N + 1), ent h.xM r (N - k) * f k
      = ∑ k ∈ range (N + 1), ent (cM h.right h.span_right) r (N - k) * f k
        - ∑ k ∈ range (N + 1), ent (cM h.left h.span_left) r (N - k) * f k := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [ent_xM h (by omega) (by omega), sub_mul]
  change ∑ k ∈ range (N + 1), ent h.xM r (N - k) * f k = _
  rw [split, rG, rF, sameS]
  ring

/-! ### A slot of the other word -/

/-- The bits of the owner's item with one slot added at `z`: an input if `inp`, else an output,
closed by a fall. -/
def slotY (D : Diagram) (H z : ℕ) (inp : Bool) (k : ℕ) : ℤ :=
  if k ≤ H then (if inp = true ∧ k = z then 1 else wordY D k) else 0

def slotX (D : Diagram) (H z : ℕ) (inp : Bool) (k : ℕ) : ℤ :=
  if k ≤ H then (if inp = false ∧ k = z then 0 else wordX D k) else 1

/-- **The enlarged word.**  Adding to a connected word of span `H` a slot it lacks, and a fall,
gives a connected word of span `H + 1`. -/
theorem exists_enlarged {D : Diagram} (hD : IsConnectedSkew D) {H z : ℕ} (hH : span D = H)
    (z0 : 0 < z) (zH : z ≤ H) (inp : Bool)
    (lacks : if inp then wordY D z = 0 else wordX D z = 1) :
    ∃ W : Diagram, IsConnectedSkew W ∧ span W = H + 1 ∧
      (∀ k ≤ H + 1, wordX W k = slotX D H z inp k ∧ wordY W k = slotY D H z inp k) := by
  have cw := closedWord_wordX_wordY hD
  rw [hH] at cw
  have diff : ∀ k ≤ H, slotY D H z inp k - slotX D H z inp k
      = wordY D k - wordX D k + if k = z then 1 else 0 := by
    intro k hk
    unfold slotY slotX
    rw [if_pos hk, if_pos hk]
    by_cases e : k = z
    · rw [if_pos e]
      cases inp
      · have : wordX D k = 1 := by rw [e]; exact lacks
        rw [if_neg (by simp), if_pos ⟨rfl, e⟩, this]; ring
      · have : wordY D k = 0 := by rw [e]; exact lacks
        rw [if_pos ⟨rfl, e⟩, if_neg (by simp), this]; ring
    · rw [if_neg e, if_neg (fun c => e c.2), if_neg (fun c => e c.2), add_zero]
  have height : ∀ k ≤ H, wordHeight (slotX D H z inp) (slotY D H z inp) k
      = wordHeight (wordX D) (wordY D) k + if z ≤ k then 1 else 0 := by
    intro k hk
    unfold wordHeight
    rw [sum_congr rfl fun i hi => diff i (by rw [mem_range] at hi; omega), sum_add_distrib,
      sum_ite_eq' (range (k + 1)) z]
    congr 1
    simp only [mem_range, Nat.lt_succ_iff]
  have word : ClosedWord (H + 1) (slotX D H z inp) (slotY D H z inp) := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · unfold slotY slotX
      rw [if_pos (Nat.zero_le _), if_pos (Nat.zero_le _), if_neg (fun c => by omega),
        if_neg (fun c => by omega)]
      exact ⟨wordY_zero D, wordX_zero D⟩
    · unfold slotY slotX
      rw [if_neg (by omega), if_neg (by omega)]
      exact ⟨rfl, rfl⟩
    · have kH : k ≤ H := by omega
      have b := cw.binary_le (k := k) kH
      unfold slotY slotX
      rw [if_pos kH, if_pos kH]
      constructor
      · split_ifs
        · exact Or.inl rfl
        · exact b.1
      · split_ifs
        · exact Or.inr rfl
        · exact b.2
    · have kH : k ≤ H := by omega
      rw [height k kH]
      rcases lt_or_eq_of_le kH with c | c
      · have := cw.height_pos k c
        split_ifs <;> omega
      · rw [c, cw.height_span, if_pos zH]
        norm_num
    · rw [wordHeight_succ, height H le_rfl, cw.height_span, if_pos zH]
      unfold slotY slotX
      rw [if_neg (by omega), if_neg (by omega)]
      norm_num
  obtain ⟨W, hW, hs, hw, -⟩ := exists_connectedSkew_of_closedWord word
  exact ⟨W, hW, hs, hw⟩

/-- A slot of `G` at `x + z`, with `t ≤ z ≤ H`, which the word `F` lacks: an input if `inp`,
else an output missing from `G`. -/
def AbsentSlot (F G : Diagram) (x H t z : ℕ) (inp : Bool) : Prop :=
  t ≤ z ∧ z ≤ H ∧ if inp then x + z ∈ boundaryY G ∧ x + z ∉ boundaryY F
    else x + z ∉ boundaryX G ∧ x + z ∈ boundaryX F

/-- **The line of a bare force** (`lem:holder-price`, item 3).  A force starting at `x + j`,
`j < b`, whose solve on `G` vanishes below `x`, has a difference of the two solves proportional to
`T ^ x U_F` through `x + j`. -/
theorem bare_line {F G : Diagram} {N x H b j lag : ℕ} {T : PowerSeries HField}
    (h : Coequal F G N) (T0 : constantCoeff T = 1) (jb : j < b) (jH : j ≤ H) (Hlag : H < lag)
    (room : x + H < N) (x1 : 1 ≤ x) (cutl : heightB F (x + H) = 1) (cutx : heightB F (x - 1) = 1)
    (agree : ∀ k < lag, uA h.right k = uA h.left k)
    (turned : ∀ k < lag, uA (isConnectedSkew_rotate h.right) k
      = uA (isConnectedSkew_rotate h.left) k)
    (X' : ℕ → ℕ → HField)
    (subs : ∀ r ≤ x + j, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (visible : ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q) (bx : b ∣ x)
    (g : PowerSeries HField) (g0 : ∀ k < x + j, coeff k g = 0) {wF wG : ℕ → HField}
    (SF : Solves F N (fun k => coeff k g) wF) (SG : Solves G N (fun k => coeff k g) wG)
    (wGlow : ∀ k < x, wG k = 0) :
    ∀ i ≤ j, wF (x + i) - wG (x + i) = (wF x - wG x) * coeff i (T ^ x * uS h.left) := by
  have wFlow : ∀ k < x, wF k = 0 := fun k hk =>
    solves_cut h.left h.span_left (show x - 1 < N by omega) cutx SF
      (fun i hi => g0 i (by omega)) k (by omega)
  -- the response of `f = U_{G*} g`
  set f : ℕ → HField := fun k => coeff k (uS (isConnectedSkew_rotate h.right) * g) with hf
  have fsupp : ∀ k < x + j, f k = 0 := by
    intro k hk
    exact coeff_mul_eq_zero_below (a := 0) (b := x + j) (fun _ h => absurd h (by omega))
      g0 k (by omega)
  have resp : ∀ r ≤ x + H, ∑ k ∈ range (N + 1), ent h.xM r (N - k) * f k
      = coeff r ((uS h.left)⁻¹ * PowerSeries.mk wF)
        - coeff r ((uS h.right)⁻¹ * PowerSeries.mk wG) := fun r hr =>
    response_difference h g g0 turned (by omega) room cutl SF SG hr
  have vanish : ∀ (A : Diagram) (hA : IsConnectedSkew A) (w : ℕ → HField), (∀ k < x, w k = 0) →
      ∀ r < x, coeff r ((uS hA)⁻¹ * PowerSeries.mk w) = 0 := fun A hA w hw r hr =>
    coeff_mul_eq_zero_below (a := 0) (b := x) (fun _ h => absurd h (by omega))
      (fun k hk => by rw [PowerSeries.coeff_mk, hw k hk]) r (by omega)
  have before : ∀ r < x, ∑ k ∈ range (N + 1), ent h.xM r (N - k) * f k = 0 := fun r hr => by
    rw [resp r (by omega), vanish _ h.left wF wFlow r hr, vanish _ h.right wG wGlow r hr,
      sub_self]
  have row := column_row (x := x) (j := j) (b := b) T0 (ent h.xM) X' f
    (fun r hr c hc => subs r (by omega) c hc) visible bx jb fsupp before
  set c := ∑ k ∈ range (N + 1), ent h.xM x (N - k) * f k with hc
  -- the bare difference through `x + b - 1`
  set δ : ℕ → HField := fun k => wF k - wG k with hδ
  have δlow : ∀ k < x, δ k = 0 := fun k hk => by
    simp only [hδ, wFlow k hk, wGlow k hk, sub_self]
  have inv : ∀ (A : Diagram) (hA : IsConnectedSkew A), (uS hA)⁻¹ * uS hA = 1 := fun A hA =>
    PowerSeries.inv_mul_cancel _ (by rw [uS_coeff_zero]; exact one_ne_zero)
  have dvdD : PowerSeries.X ^ (x + j + 1) ∣ PowerSeries.mk δ
      - PowerSeries.C c * (PowerSeries.X ^ x * (T ^ x * uS h.left)) := by
    -- `δ U_F⁻¹ = c z^x T^x` below `z^(x+j+1)`
    have e1 : PowerSeries.X ^ (x + j + 1) ∣ (uS h.left)⁻¹ * PowerSeries.mk δ
        - PowerSeries.C c * (PowerSeries.X ^ x * T ^ x) := by
      refine PowerSeries.X_pow_dvd_iff.2 fun r hr => ?_
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have other : coeff r ((uS h.right)⁻¹ * PowerSeries.mk wG)
          = coeff r ((uS h.left)⁻¹ * PowerSeries.mk wG) := by
        have z : coeff r (((uS h.right)⁻¹ - (uS h.left)⁻¹) * PowerSeries.mk wG) = 0 := by
          have lagU : ∀ k < lag, coeff k ((uS h.right)⁻¹ - (uS h.left)⁻¹) = 0 := by
            have e : (uS h.right)⁻¹ - (uS h.left)⁻¹
                = (uS h.right)⁻¹ * (uS h.left)⁻¹ * (uS h.left - uS h.right) := by
              linear_combination (uS h.right)⁻¹ * (-1) * (inv _ h.left)
                + (uS h.left)⁻¹ * (inv _ h.right)
            rw [e]
            intro k hk
            exact coeff_mul_eq_zero_below (a := 0) (b := lag)
              (fun _ h => absurd h (by omega))
              (fun j hj => by
                rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, agree j hj,
                  sub_self]) k (by omega)
          exact coeff_mul_eq_zero_below (a := lag) (b := x) lagU
            (fun k hk => by rw [PowerSeries.coeff_mk, wGlow k hk]) r (by omega)
        rw [sub_mul, map_sub, sub_eq_zero] at z
        exact z
      have diff : coeff r ((uS h.left)⁻¹ * PowerSeries.mk δ)
          = ∑ k ∈ range (N + 1), ent h.xM r (N - k) * f k := by
        have e : PowerSeries.mk δ = PowerSeries.mk wF - PowerSeries.mk wG := by
          ext k
          simp only [hδ, PowerSeries.coeff_mk, map_sub]
        rw [resp r (by omega), other, e, mul_sub, map_sub]
      rw [diff, sub_eq_zero]
      split_ifs with xr
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le xr
        rw [Nat.add_sub_cancel_left]
        exact row i (by omega)
      · rw [mul_zero]
        exact before r (by omega)
    have e2 : PowerSeries.mk δ - PowerSeries.C c * (PowerSeries.X ^ x * (T ^ x * uS h.left))
        = uS h.left * ((uS h.left)⁻¹ * PowerSeries.mk δ
          - PowerSeries.C c * (PowerSeries.X ^ x * T ^ x)) := by
      linear_combination (-PowerSeries.mk δ) * (inv _ h.left)
    rw [e2]
    exact e1.mul_left _
  have c0 : coeff 0 (T ^ x * uS h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, T0, one_pow, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
  have val : ∀ i ≤ j, δ (x + i) = c * coeff i (T ^ x * uS h.left) := by
    intro i hi
    have h' := PowerSeries.X_pow_dvd_iff.1 dvdD (x + i) (by omega)
    rwa [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, add_comm x i,
      PowerSeries.coeff_X_pow_mul, sub_eq_zero, add_comm i x] at h'
  have cx : δ x = c := by
    have := val 0 (by omega)
    rwa [add_zero, c0, mul_one] at this
  intro i hi
  have := val i hi
  rwa [← cx] at this

/-- `W` is a word of span `H` or `H + 1` whose slots through `H` contain those of the item
`[x, x + H]` of `F`: the slots of the item with at most one added. -/
structure Enlarges (F : Diagram) (x H : ℕ) (W : Diagram) : Prop where
  span_eq : span W = H ∨ span W = H + 1
  outputs : ∀ k ≤ H, k ∈ boundaryX W → x + k ∈ boundaryX F
  inputs : ∀ k ≤ H, x + k ∈ boundaryY F → k ∈ boundaryY W

theorem enlarges_self {F D : Diagram} {x H : ℕ} (I : ItemOf F x H D) : Enlarges F x H D :=
  ⟨Or.inl I.span_eq, fun _ kH => (I.mem_boundaryX kH).1, fun _ kH => (I.mem_boundaryY kH).2⟩

theorem enlarges_slot {F D W : Diagram} {x H z : ℕ} {inp : Bool} (I : ItemOf F x H D)
    (sW : span W = H + 1)
    (wW : ∀ k ≤ H + 1, wordX W k = slotX D H z inp k ∧ wordY W k = slotY D H z inp k) :
    Enlarges F x H W := by
  refine ⟨Or.inr sW, fun k kH hk => ?_, fun k kH hk => ?_⟩
  · have bit := (mem_filter.1 hk).2
    rw [(wW k (by omega)).1] at bit
    unfold slotX at bit
    rw [if_pos kH] at bit
    split_ifs at bit with c
    · exact absurd bit (by norm_num)
    refine (I.mem_boundaryX kH).1 (mem_filter.2 ⟨mem_range.2 ?_, bit⟩)
    rw [I.span_eq]
    omega
  · have m := (I.mem_boundaryY kH).2 hk
    have bit := (mem_filter.1 m).2
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rw [(wW k (by omega)).2]
    unfold slotY
    rw [if_pos kH]
    split_ifs
    · rfl
    · exact bit

/-- **The enlarged word from a homogeneous difference.**  Let two solves of a force starting at
or after `x + b - 1` have a nonzero difference on `[x, x + H]` which is homogeneous on the owner's
item with the slot `z` added.  Then the input of the enlarged word is `T ^ x U_F` below `z^b`. -/
theorem enlarged_input {F G D W : Diagram} {N x H b lag : ℕ} {T : PowerSeries HField}
    (h : Coequal F G N) (I : ItemOf F x H D) (hW : IsConnectedSkew W) (sW : H ≤ span W ∧ span W ≤
      H + 1)
    (T0 : constantCoeff T = 1) (b0 : 0 < b) (bH : b ≤ H) (Hlag : H < lag) (room : x + H < N)
    (agree : ∀ k < lag, uA h.right k = uA h.left k)
    (turned : ∀ k < lag, uA (isConnectedSkew_rotate h.right) k
      = uA (isConnectedSkew_rotate h.left) k)
    (X' : ℕ → ℕ → HField)
    (subs : ∀ r ≤ x + (b - 1), ∀ c ≤ N,
      ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (visible : ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q) (bx : b ∣ x)
    (g : PowerSeries HField) (g0 : ∀ k < x + (b - 1), coeff k g = 0) {wF wG : ℕ → HField}
    (SF : Solves F N (fun k => coeff k g) wF) (SG : Solves G N (fun k => coeff k g) wG)
    (wGlow : ∀ k < x, wG k = 0)
    (supp : ∀ k ≤ H, k ∉ boundaryY W → wF (x + k) - wG (x + k) = 0)
    (test : ∀ k ≤ H, k ∈ boundaryX W → heat wF (x + k) - heat wG (x + k) = 0)
    (nonzero : ∃ m ≤ x + H, wF m - wG m ≠ 0) :
    ∀ i < b, uA hW i = coeff i (T ^ x * uS h.left) := by
  have x1 := I.one_le
  have cutl : heightB F (x + H) = 1 := I.cut_right.2
  have cutx : heightB F (x - 1) = 1 := I.cut_left.2
  have wFlow : ∀ k < x, wF k = 0 := fun k hk =>
    solves_cut h.left h.span_left (show x - 1 < N by omega) cutx SF
      (fun j hj => g0 j (by omega)) k (by omega)
  set c := wF x - wG x with hc
  set δ : ℕ → HField := fun k => wF k - wG k with hδ
  have δlow : ∀ k < x, δ k = 0 := fun k hk => by
    simp only [hδ, wFlow k hk, wGlow k hk, sub_self]
  set q : ℕ → HField := fun k => if k ≤ H then δ (x + k) else 0 with hq
  have value : ∀ i < b, q i = c * coeff i (T ^ x * uS h.left) := by
    intro i hi
    simp only [hq]
    rw [if_pos (by omega)]
    exact bare_line (j := b - 1) h T0 (by omega) (by omega) Hlag room x1 cutl cutx agree turned
      X' subs visible bx g g0 SF SG wGlow i (by omega)
  -- homogeneity on the enlarged word
  have qsupp : ∀ k, k ∉ boundaryY W → q k = 0 := by
    intro k hk
    simp only [hq]
    split_ifs with kH
    swap
    · rfl
    exact supp k kH hk
  have shift : ∀ k ≤ H, heat q k = heat δ (x + k) := by
    intro k hk
    have split := sum_range_add (fun j => hK (x + k - j) * δ j) x (k + 1)
    have zero : ∑ j ∈ range x, hK (x + k - j) * δ j = 0 := sum_eq_zero fun j hj => by
      rw [mem_range] at hj
      rw [δlow j hj, mul_zero]
    rw [zero, zero_add] at split
    unfold heat
    rw [show x + k + 1 = x + (k + 1) by omega, split]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show x + k - (x + j) = k - j by omega]
    simp only [hq]
    rw [if_pos (by omega)]
  have heatδ : ∀ m, heat δ m = heat wF m - heat wG m := fun m => by
    unfold heat
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by simp only [hδ]; ring
  have heatδ : ∀ m, heat δ m = heat wF m - heat wG m := fun m => by
    unfold heat
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by simp only [hδ]; ring
  have qtest : ∀ k ∈ boundaryX W, k ≠ span W → heat q k = 0 := by
    intro k hk hne
    have hk' := (mem_filter.1 hk).1
    rw [mem_range] at hk'
    have kH : k ≤ H := by omega
    rw [shift k kH, heatδ]
    exact test k kH hk
  have hom := homogeneous_eq hW q qsupp qtest
  have q0 : q 0 ≠ 0 := by
    intro e
    have all : ∀ k, q k = 0 := fun k => by rw [hom k, e, zero_mul]
    obtain ⟨m, mH, ne⟩ := nonzero
    refine ne ?_
    change δ m = 0
    by_cases c : m < x
    · exact δlow m c
    have h' := all (m - x)
    simp only [hq] at h'
    rw [if_pos (by omega), show x + (m - x) = m by omega] at h'
    exact h'
  have c0 : coeff 0 (T ^ x * uS h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, T0, one_pow,
      uS_coeff_zero, one_mul]
  have qc : q 0 = c := by rw [value 0 b0, c0, mul_one]
  intro i hi
  have h1 := value i hi
  rw [hom i, qc] at h1
  exact mul_left_cancel₀ (qc ▸ q0) h1

/-- **A slot occurring only on the other word** (`lem:holder-price`, item 3).  Let `F` own the
item `[x, x + H]` with word `D`, let `y ∈ [x + b - 1, x + H]` carry an input (`inp`) or an output
of `G` which `F` lacks, and let the visible triangle be on both `b`-axes.  Then the item with that
slot added is a connected word whose input is `T ^ x U_F` below `z^b`. -/
theorem slot_only_on_other {F G D : Diagram} {N x H b lag y : ℕ} {T : PowerSeries HField}
    (h : Coequal F G N) (I : ItemOf F x H D) (T0 : constantCoeff T = 1)
    (b0 : 0 < b) (bH : b ≤ H) (Hlag : H < lag) (room : x + H < N)
    (agree : ∀ k < lag, uA h.right k = uA h.left k)
    (turned : ∀ k < lag, uA (isConnectedSkew_rotate h.right) k
      = uA (isConnectedSkew_rotate h.left) k)
    (X' : ℕ → ℕ → HField)
    (subs : ∀ r ≤ x + (b - 1), ∀ c ≤ N,
      ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (visible : ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q) (bx : b ∣ x)
    (y1 : x + (b - 1) ≤ y) (xy : x < y) (yH : y ≤ x + H) (inp : Bool)
    (onG : if inp then y ∈ boundaryY G else y ∉ boundaryX G)
    (notF : if inp then y ∉ boundaryY F else y ∈ boundaryX F) :
    ∃ W : Diagram, ∃ hW : IsConnectedSkew W, span W = H + 1 ∧ Enlarges F x H W ∧
      (∀ k ≤ H, k ∈ boundaryY W ↔ x + k ∈ boundaryY F ∨ (inp = true ∧ x + k = y)) ∧
      ∀ i < b, uA hW i = coeff i (T ^ x * uS h.left) := by
  have x1 := I.one_le
  set z := y - x with hz
  have z0 : 0 < z := by omega
  have zH : z ≤ H := by omega
  have yz : x + z = y := by omega
  have cwD := closedWord_wordX_wordY I.connected
  rw [I.span_eq] at cwD
  have memY : ∀ k ≤ H, (wordY D k = 1 ↔ x + k ∈ boundaryY F) := by
    intro k hk
    rw [← I.mem_boundaryY hk]
    unfold boundaryY
    rw [mem_filter, mem_range, I.span_eq]
    exact ⟨fun c => ⟨by omega, c⟩, fun c => c.2⟩
  have memX : ∀ k ≤ H, (wordX D k = 1 ↔ x + k ∈ boundaryX F) := by
    intro k hk
    rw [← I.mem_boundaryX hk]
    unfold boundaryX
    rw [mem_filter, mem_range, I.span_eq]
    exact ⟨fun c => ⟨by omega, c⟩, fun c => c.2⟩
  have lacks : if inp then wordY D z = 0 else wordX D z = 1 := by
    cases inp
    · simp only [Bool.false_eq_true, if_false] at notF ⊢
      exact (memX z zH).2 (by rwa [yz])
    · simp only [if_true] at notF ⊢
      rcases (cwD.binary_le (k := z) zH).2 with c | c
      · exact c
      · exact absurd ((memY z zH).1 c) (by rwa [yz])
  obtain ⟨W, hW, sW, wW⟩ := exists_enlarged I.connected I.span_eq z0 zH inp lacks
  have boundY : ∀ k ≤ H, k ∈ boundaryY W ↔ x + k ∈ boundaryY F ∨ (inp = true ∧ x + k = y) := by
    intro k hk
    have e : k ∈ boundaryY W ↔ slotY D H z inp k = 1 := by
      unfold boundaryY
      rw [mem_filter, mem_range, sW, (wW k (by omega)).2]
      exact ⟨fun c => c.2, fun c => ⟨by omega, c⟩⟩
    rw [e]
    unfold slotY
    rw [if_pos hk]
    split_ifs with c
    · exact ⟨fun _ => Or.inr ⟨c.1, by omega⟩, fun _ => rfl⟩
    · rw [memY k hk]
      exact ⟨Or.inl, fun d => d.resolve_right fun e => c ⟨e.1, by omega⟩⟩
  -- the bare force of the slot and its two solves
  set g : PowerSeries HField := if inp then hS * PowerSeries.X ^ y else -(PowerSeries.X ^ y)
    with hg
  set wG : ℕ → HField := fun k => if inp = true ∧ k = y then 1 else 0 with hwG
  have g0 : ∀ k < y, coeff k g = 0 := by
    intro k hk
    cases inp
    · simp only [hg, Bool.false_eq_true, if_false, map_neg, PowerSeries.coeff_X_pow,
        if_neg (show k ≠ y by omega), neg_zero]
    · simp only [hg, if_true, PowerSeries.coeff_mul_X_pow', if_neg (show ¬y ≤ k by omega)]
  have heatG : ∀ k, heat wG k = if inp then coeff k g else 0 := by
    intro k
    cases inp
    · simp only [Bool.false_eq_true, if_false]
      exact sum_eq_zero fun j _ => by
        simp only [hwG, Bool.false_eq_true, false_and, if_false, mul_zero]
    · simp only [hg, if_true, PowerSeries.coeff_mul_X_pow']
      unfold heat
      simp only [hwG, true_and, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' (range (k + 1)) y]
      by_cases c : y ≤ k
      · rw [if_pos (mem_range.2 (by omega)), if_pos c]
        simp [hS]
      · rw [if_neg (by rw [mem_range]; omega), if_neg c]
  have SG : Solves G N (fun k => coeff k g) wG := by
    refine ⟨fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
    · simp only [hwG]
      split_ifs with c
      · rw [c.1] at onG
        simp only [if_true] at onG
        exact absurd (c.2 ▸ onG) hk
      · rfl
    · simp only [hwG]
      rw [if_neg (fun c => by omega)]
    · rw [heatG]
      cases inp
      · simp only [Bool.false_eq_true, if_false] at onG ⊢
        have : k ≠ y := fun e => onG (e ▸ hk)
        simp only [hg, Bool.false_eq_true, if_false, map_neg, PowerSeries.coeff_X_pow,
          if_neg this, neg_zero]
      · rfl
  obtain ⟨wF, SF⟩ := solves_exists h.left h.span_left (fun k => coeff k g)
  have wGlow : ∀ k < x, wG k = 0 := fun k hk => by
    simp only [hwG]
    rw [if_neg (fun c => by omega)]
  have bitW : ∀ k ≤ H, k ∈ boundaryX W → ¬(inp = false ∧ k = z) ∧ x + k ∈ boundaryX F := by
    intro k kH hk
    have bit := (mem_filter.1 hk).2
    rw [(wW k (by omega)).1] at bit
    unfold slotX at bit
    rw [if_pos kH] at bit
    split_ifs at bit with c1
    · exact absurd bit (by norm_num)
    exact ⟨c1, (memX k kH).1 bit⟩
  have supp : ∀ k ≤ H, k ∉ boundaryY W → wF (x + k) - wG (x + k) = 0 := by
    intro k kH hk
    rw [boundY k kH, not_or] at hk
    have G0 : wG (x + k) = 0 := by
      simp only [hwG]
      rw [if_neg hk.2]
    rw [SF.support _ hk.1, G0, sub_self]
  have test : ∀ k ≤ H, k ∈ boundaryX W → heat wF (x + k) - heat wG (x + k) = 0 := by
    intro k kH hk
    obtain ⟨c1, tF⟩ := bitW k kH hk
    rw [SF.test _ tF (by omega), heatG]
    cases inp
    · simp only [Bool.false_eq_true, if_false, sub_zero]
      have : x + k ≠ y := fun e => c1 ⟨rfl, by omega⟩
      simp only [hg, Bool.false_eq_true, if_false, map_neg, PowerSeries.coeff_X_pow,
        if_neg this, neg_zero]
    · simp only [if_true, sub_self]
  have nonzero : ∃ m ≤ x + H, wF m - wG m ≠ 0 := by
    by_contra c
    push Not at c
    have hz' : heat wF y - heat wG y = 0 := by
      unfold heat
      rw [← sum_sub_distrib]
      refine sum_eq_zero fun j hj => ?_
      rw [mem_range] at hj
      rw [← mul_sub, c j (by omega), mul_zero]
    cases inp
    · simp only [Bool.false_eq_true, if_false] at notF
      rw [SF.test y notF (by omega), heatG] at hz'
      simp only [Bool.false_eq_true, if_false, sub_zero, hg, map_neg, PowerSeries.coeff_X_pow,
        if_true] at hz'
      exact one_ne_zero (neg_eq_zero.1 hz')
    · simp only [if_true] at notF
      have h' := c y yH
      simp only [SF.support y notF, hwG, and_self, if_true, zero_sub] at h'
      exact one_ne_zero (neg_eq_zero.1 h')
  exact ⟨W, hW, sW, enlarges_slot I sW wW, boundY, enlarged_input h I hW ⟨by omega, by omega⟩ T0
    b0 bH Hlag room agree
    turned X' subs
    visible bx g (fun k hk => g0 k (by omega)) SF SG wGlow supp test nonzero⟩

/-- **The slots of the other word lie among the owner's and one more** (`lem:holder-price`,
item 3, second case).  Let `G` vanish below `x + t`, carry from there no label which `F` lacks
except the slot at `x + z`, and let a force starting at or after `x + b - 1` have solves with a
nonzero difference.  Then the item with that slot added has input `T ^ x U_F` below `z^b`. -/
theorem slot_added {F G D : Diagram} {N x H b lag z t : ℕ} {T : PowerSeries HField}
    (h : Coequal F G N) (I : ItemOf F x H D) (T0 : constantCoeff T = 1)
    (b0 : 0 < b) (bH : b ≤ H) (Hlag : H < lag) (room : x + H < N)
    (agree : ∀ k < lag, uA h.right k = uA h.left k)
    (turned : ∀ k < lag, uA (isConnectedSkew_rotate h.right) k
      = uA (isConnectedSkew_rotate h.left) k)
    (X' : ℕ → ℕ → HField)
    (subs : ∀ r ≤ x + (b - 1), ∀ c ≤ N,
      ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (visible : ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q) (bx : b ∣ x)
    (g : PowerSeries HField) (g0 : ∀ k < x + (b - 1), coeff k g = 0) {wF wG : ℕ → HField}
    (SF : Solves F N (fun k => coeff k g) wF) (SG : Solves G N (fun k => coeff k g) wG)
    (z0 : 0 < z) (zH : z ≤ H) (inp : Bool)
    (notF : if inp then x + z ∉ boundaryY F else x + z ∈ boundaryX F)
    (inputs : ∀ k ≤ H, t ≤ k → x + k ∈ boundaryY G →
      x + k ∈ boundaryY F ∨ (inp = true ∧ k = z))
    (outputs : ∀ k ≤ H, t ≤ k → x + k ∈ boundaryX F → ¬(inp = false ∧ k = z) →
      x + k ∈ boundaryX G)
    (start : ∀ k < x + t, wG k = 0 ∧ coeff k g = 0)
    (nonzero : ∃ m ≤ x + H, wF m - wG m ≠ 0) :
    ∃ W : Diagram, ∃ hW : IsConnectedSkew W, span W = H + 1 ∧ Enlarges F x H W ∧
      ∀ i < b, uA hW i = coeff i (T ^ x * uS h.left) := by
  have cwD := closedWord_wordX_wordY I.connected
  rw [I.span_eq] at cwD
  have memY : ∀ k ≤ H, (wordY D k = 1 ↔ x + k ∈ boundaryY F) := by
    intro k hk
    rw [← I.mem_boundaryY hk]
    unfold boundaryY
    rw [mem_filter, mem_range, I.span_eq]
    exact ⟨fun c => ⟨by omega, c⟩, fun c => c.2⟩
  have memX : ∀ k ≤ H, (wordX D k = 1 ↔ x + k ∈ boundaryX F) := by
    intro k hk
    rw [← I.mem_boundaryX hk]
    unfold boundaryX
    rw [mem_filter, mem_range, I.span_eq]
    exact ⟨fun c => ⟨by omega, c⟩, fun c => c.2⟩
  have lacks : if inp then wordY D z = 0 else wordX D z = 1 := by
    cases inp
    · simp only [Bool.false_eq_true, if_false] at notF ⊢
      exact (memX z zH).2 notF
    · simp only [if_true] at notF ⊢
      rcases (cwD.binary_le (k := z) zH).2 with c | c
      · exact c
      · exact absurd ((memY z zH).1 c) notF
  obtain ⟨W, hW, sW, wW⟩ := exists_enlarged I.connected I.span_eq z0 zH inp lacks
  have boundY : ∀ k ≤ H, k ∈ boundaryY W ↔ x + k ∈ boundaryY F ∨ (inp = true ∧ k = z) := by
    intro k hk
    have e : k ∈ boundaryY W ↔ slotY D H z inp k = 1 := by
      unfold boundaryY
      rw [mem_filter, mem_range, sW, (wW k (by omega)).2]
      exact ⟨fun c => c.2, fun c => ⟨by omega, c⟩⟩
    rw [e]
    unfold slotY
    rw [if_pos hk]
    split_ifs with c
    · exact ⟨fun _ => Or.inr c, fun _ => rfl⟩
    · rw [memY k hk]
      exact ⟨Or.inl, fun d => d.resolve_right c⟩
  have wGlow : ∀ k < x, wG k = 0 := fun k hk => (start k (by omega)).1
  have supp : ∀ k ≤ H, k ∉ boundaryY W → wF (x + k) - wG (x + k) = 0 := by
    intro k kH hk
    rw [boundY k kH, not_or] at hk
    have G0 : wG (x + k) = 0 := by
      by_cases c : k < t
      · exact (start _ (by omega)).1
      refine SG.support _ fun d => ?_
      rcases inputs k kH (by omega) d with e | e
      · exact hk.1 e
      · exact hk.2 e
    rw [SF.support _ hk.1, G0, sub_self]
  have test : ∀ k ≤ H, k ∈ boundaryX W → heat wF (x + k) - heat wG (x + k) = 0 := by
    intro k kH hk
    have bit := (mem_filter.1 hk).2
    rw [(wW k (by omega)).1] at bit
    unfold slotX at bit
    rw [if_pos kH] at bit
    split_ifs at bit with c1
    · exact absurd bit (by norm_num)
    have tF := (memX k kH).1 bit
    rw [SF.test _ tF (by omega)]
    by_cases c : k < t
    · have G0 : heat wG (x + k) = 0 := sum_eq_zero fun j hj => by
        rw [mem_range] at hj
        rw [(start j (by omega)).1, mul_zero]
      rw [G0, (start (x + k) (by omega)).2, sub_zero]
    · rw [SG.test _ (outputs k kH (by omega) tF c1) (by omega), sub_self]
  exact ⟨W, hW, sW, enlarges_slot I sW wW, enlarged_input h I hW ⟨by omega, by omega⟩ T0 b0 bH
    Hlag room agree turned X'
    subs visible bx
    g g0 SF SG wGlow supp test nonzero⟩

/-- **The covering item of the other word** (`lem:holder-price`, item 3).  At the exact width,
with the rows of the holder vanishing on later inputs, let every slot of `G` on
`[x + b - 1, x + H]` be a slot of `F`.  Then `G` has an item `[x + t, x + H]` with `t < b - 1`. -/
theorem covering_item_second {F G D : Diagram} {N x H b : ℕ} (h : Coequal F G N)
    (I : ItemOf F x H D) (b1 : 1 < b) (bH : b ≤ H) (room : x + H < N)
    (exact_width : ∀ a e, h.Covers x H a e → a = x ∧ e = x + H)
    (suffix : ∀ i < b, ∀ q < N - (x + H), ent h.xM (x + i) q = 0)
    (inputs : ∀ y, x + (b - 1) ≤ y → y ≤ x + H → y ∈ boundaryY G → y ∈ boundaryY F)
    (outputs : ∀ y, x + (b - 1) ≤ y → y ≤ x + H → y ∈ boundaryX F → y ∈ boundaryX G) :
    ∃ t < b - 1, ∃ E, ItemOf G (x + t) (H - t) E := by
  have x1 := I.one_le
  have cwF := closedWord_wordX_wordY h.left
  have cwG := closedWord_wordX_wordY h.right
  have cwD := closedWord_wordX_wordY I.connected
  have lF : x + H < span F := I.lt_span
  have lG : x + H < span G := by rw [h.span_right]; exact room
  -- the heights of `F` inside the item
  have hF : ∀ k < H, 2 ≤ heightB F (x + k) := by
    intro k hk
    have pos := cwD.height_pos k (by rw [I.span_eq]; exact hk)
    have cut : heightB F (x - 1) = 1 := I.cut_left.2
    have e : heightB F (x + k) = heightB F (x - 1) + wordHeight (wordX D) (wordY D) k := by
      unfold heightB wordHeight
      rw [show x + k + 1 = (x - 1 + 1) + (k + 1) by omega, sum_range_add]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [I.wordX_eq i (by omega), I.wordY_eq i (by omega), show x - 1 + 1 + i = x + i by omega]
    omega
  -- the heights of `G` on the tail exceed the height at the closing
  have split : ∀ (A : Diagram) k, k ≤ x + H → heightB A (x + H)
      = heightB A k + ∑ i ∈ range (x + H - k), (wordY A (k + 1 + i) - wordX A (k + 1 + i)) := by
    intro A k hk
    unfold heightB wordHeight
    rw [show x + H + 1 = (k + 1) + (x + H - k) by omega, sum_range_add]
  have hG : ∀ k, x + (b - 1) - 1 ≤ k → k < x + H → 2 ≤ heightB G k := by
    intro k k1 k2
    have eF := split F k (by omega)
    have eG := split G k (by omega)
    have le : ∑ i ∈ range (x + H - k), (wordY G (k + 1 + i) - wordX G (k + 1 + i))
        ≤ ∑ i ∈ range (x + H - k), (wordY F (k + 1 + i) - wordX F (k + 1 + i)) := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      set y := k + 1 + i with hy
      have bF := cwF.binary_le (k := y) (by omega)
      have bG := cwG.binary_le (k := y) (by omega)
      have inY : wordY G y = 1 → wordY F y = 1 := by
        intro e
        have m := inputs y (by omega) (by omega)
          (mem_filter.2 ⟨mem_range.2 (by omega), e⟩)
        exact (mem_filter.1 m).2
      have inX : wordX F y = 1 → wordX G y = 1 := by
        intro e
        have m := outputs y (by omega) (by omega)
          (mem_filter.2 ⟨mem_range.2 (by omega), e⟩)
        exact (mem_filter.1 m).2
      omega
    have cut : heightB F (x + H) = 1 := I.cut_right.2
    have pos : 0 < heightB G (x + H) := cwG.height_pos _ lG
    have two := hF (k - x) (by omega)
    rw [show x + (k - x) = k by omega] at two
    omega
  obtain ⟨a, e, au, ve, item, he⟩ := exists_covering_item h.right (u := x + (b - 1))
    (v := x + H) (by omega) (by omega) lG fun c c1 c2 hc => by
      have := hG c (by omega) c2
      have := hc.2
      omega
  have heN : e < N := h.span_right ▸ he
  have a1 := item.one_le
  have axl : a < x + (b - 1) := by
    rcases lt_or_eq_of_le au with c | c
    · exact c
    · have c1 : heightB G (a - 1) = 1 := item.cut
      have := hG (a - 1) (by omega) (by omega)
      omega
  have ax : x ≤ a := by
    by_contra c
    obtain ⟨c1, -⟩ := exact_width a e ⟨Or.inr item, heN, by omega, ve⟩
    omega
  have eH : e = x + H := by
    by_contra c
    obtain ⟨E, J⟩ := exists_itemOf h.right item he
    have lt := item.lt
    have extreme := J.extreme_ne_zero h.right h.span_right
    rw [show a + (e - a) = e by omega] at extreme
    apply extreme
    have zF : ent (cM h.left h.span_left) a (N - e) = 0 :=
      cM_eq_zero_of_cut h.left h.span_left I.cut_right (by omega) (by omega) (le_of_lt heN)
    have hX := suffix (a - x) (by omega) (N - e) (by omega)
    rw [show x + (a - x) = a by omega, ent_xM h (by omega) (by omega), zF, sub_zero] at hX
    exact hX
  subst eH
  obtain ⟨E, J⟩ := exists_itemOf h.right item he
  refine ⟨a - x, by omega, E, ?_⟩
  rw [show x + (a - x) = a by omega, show H - (a - x) = x + H - a by omega]
  exact J

/-- The solve of the impulse at the closing of an item, at the opening, is minus the extreme
entry. -/
theorem impulse_opening {A : Diagram} (hA : IsConnectedSkew A) {N x l : ℕ} (hN : span A = N)
    (x1 : 1 ≤ x) (xl : x < l) (lN : l < N) (cutl : IsCut A l) (cutx : heightB A (x - 1) = 1)
    {w : ℕ → HField} (S : Solves A N (fun k => coeff k ((PowerSeries.X : PowerSeries HField) ^ l))
      w) : w x = -ent (cM hA hN) x (N - l) := by
  set f : ℕ → HField := fun k =>
    coeff k (uS (isConnectedSkew_rotate hA) * (PowerSeries.X : PowerSeries HField) ^ l) with hf
  have inv : (uS (isConnectedSkew_rotate hA))⁻¹ * PowerSeries.mk f
      = (PowerSeries.X : PowerSeries HField) ^ l := by
    have e : PowerSeries.mk f
        = uS (isConnectedSkew_rotate hA) * (PowerSeries.X : PowerSeries HField) ^ l := by
      ext n
      rw [PowerSeries.coeff_mk]
    rw [e, ← mul_assoc, PowerSeries.inv_mul_cancel _ (uS_ne_zero _), one_mul]
  have flow : ∀ k < l, f k = 0 := fun k hk =>
    coeff_mul_eq_zero_below (a := 0) (b := l) (fun _ h => absurd h (by omega))
      (fun j hj => by rw [PowerSeries.coeff_X_pow, if_neg (by omega)]) k (by omega)
  have fl : f l = 1 := by
    simp only [hf]
    rw [PowerSeries.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, uS_coeff_zero]
  have R := cM_response hA hN f (v := w) (by rwa [inv]) (r := x) (by omega)
  have lhs : ∑ k ∈ range (N + 1), ent (cM hA hN) x (N - k) * f k
      = ent (cM hA hN) x (N - l) := by
    rw [sum_eq_single l]
    · rw [fl, mul_one]
    · intro k hk kl
      rw [mem_range] at hk
      rcases lt_or_gt_of_ne kl with c | c
      · rw [flow k c, mul_zero]
      · rw [cM_eq_zero_of_cut hA hN cutl (by omega) c (by omega), zero_mul]
    · intro c
      exact absurd (mem_range.2 (by omega)) c
  have wlow : ∀ k < x, w k = 0 := fun k hk =>
    solves_cut hA hN (show x - 1 < N by omega) cutx S
      (fun j hj => by rw [PowerSeries.coeff_X_pow, if_neg (by omega)]) k (by omega)
  have rhs : coeff x ((uS hA)⁻¹ * PowerSeries.mk w) = w x := by
    rw [PowerSeries.coeff_mul, sum_eq_single (0, x)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        uS_coeff_zero, inv_one, one_mul, PowerSeries.coeff_mk]
    · intro p hp ne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have : p.2 < x := by
        rcases lt_or_eq_of_le (show p.2 ≤ x by omega) with c | c
        · exact c
        · exact absurd (Prod.ext (show p.1 = 0 by omega) c) ne
      rw [PowerSeries.coeff_mk, wlow _ this, mul_zero]
    · intro c
      exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) c
  rw [lhs, rhs] at R
  rw [R, neg_neg]

/-- **The pure force of one slot** of `G` at `y`: the input delta if `inp`, else no input at
all. -/
theorem pure_solves {G : Diagram} {N y : ℕ} (y0 : 0 < y) (inp : Bool)
    (onG : if inp then y ∈ boundaryY G else y ∉ boundaryX G) :
    ∃ g : PowerSeries HField, ∃ w : ℕ → HField, Solves G N (fun k => coeff k g) w ∧
      (∀ k < y, coeff k g = 0 ∧ w k = 0) ∧ w y = (if inp then 1 else 0) ∧
      (∀ k, coeff k g = if inp then heat w k else -(if k = y then 1 else 0)) ∧
      (inp = false → ∀ k, w k = 0) := by
  set g : PowerSeries HField := if inp then hS * PowerSeries.X ^ y else -(PowerSeries.X ^ y)
    with hg
  set w : ℕ → HField := fun k => if inp = true ∧ k = y then 1 else 0 with hw
  have heatw : ∀ k, heat w k = if inp then coeff k g else 0 := by
    intro k
    cases inp
    · simp only [Bool.false_eq_true, if_false]
      exact sum_eq_zero fun j _ => by
        simp only [hw, Bool.false_eq_true, false_and, if_false, mul_zero]
    · simp only [hg, if_true, PowerSeries.coeff_mul_X_pow']
      unfold heat
      simp only [hw, true_and, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' (range (k + 1)) y]
      by_cases c : y ≤ k
      · rw [if_pos (mem_range.2 (by omega)), if_pos c]
        simp [hS]
      · rw [if_neg (by rw [mem_range]; omega), if_neg c]
  have low : ∀ k < y, coeff k g = 0 ∧ w k = 0 := by
    intro k hk
    have wk : w k = 0 := by
      simp only [hw]
      rw [if_neg fun c => by omega]
    refine ⟨?_, wk⟩
    cases inp
    · simp only [hg, Bool.false_eq_true, if_false, map_neg, PowerSeries.coeff_X_pow,
        if_neg (show k ≠ y by omega), neg_zero]
    · simp only [hg, if_true, PowerSeries.coeff_mul_X_pow', if_neg (show ¬y ≤ k by omega)]
  have val : ∀ k, coeff k g = if inp then heat w k else -(if k = y then 1 else 0) := by
    intro k
    rw [heatw]
    cases inp
    · simp only [hg, Bool.false_eq_true, if_false, map_neg, PowerSeries.coeff_X_pow]
    · simp only [if_true]
  refine ⟨g, w, ⟨fun k hk => ?_, (low 0 y0).2, fun k hk _ => ?_⟩, low, ?_, val, ?_⟩
  · simp only [hw]
    rw [if_neg]
    rintro ⟨c, rfl⟩
    rw [c] at onG
    exact hk onG
  · rw [heatw]
    cases inp
    · simp only [Bool.false_eq_true, if_false] at onG ⊢
      have ne : k ≠ y := fun e => onG (e ▸ hk)
      simp only [hg, Bool.false_eq_true, if_false, map_neg, PowerSeries.coeff_X_pow, if_neg ne,
        neg_zero]
    · simp only [if_true]
  · cases inp
    · simp only [hw, Bool.false_eq_true, false_and, if_false]
    · simp only [hw, and_self, if_true]
  · intro c k
    simp only [hw, c, Bool.false_eq_true, false_and, if_false]

/-- **At most one slot of the covering item is absent on the owner's** (`lem:holder-price`,
item 3).  The pure force of the later absent slot and the impulse at the closing lie on one line
through `x + b - 1`, and the impulse does not vanish at the earlier absent slot. -/
theorem absent_unique {F G D E : Diagram} {N x H b lag t : ℕ} {T : PowerSeries HField}
    (h : Coequal F G N) (I : ItemOf F x H D) (T0 : constantCoeff T = 1)
    (b1 : 1 < b) (bH : b ≤ H) (Hlag : H < lag) (room : x + H < N)
    (agree : ∀ k < lag, uA h.right k = uA h.left k)
    (turned : ∀ k < lag, uA (isConnectedSkew_rotate h.right) k
      = uA (isConnectedSkew_rotate h.left) k)
    (X' : ℕ → ℕ → HField)
    (subs : ∀ r ≤ x + (b - 1), ∀ c ≤ N,
      ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (visible : ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q) (bx : b ∣ x)
    (tb : t < b - 1) (J : ItemOf G (x + t) (H - t) E)
    (inputs : ∀ y, x + (b - 1) ≤ y → y ≤ x + H → y ∈ boundaryY G → y ∈ boundaryY F)
    (outputs : ∀ y, x + (b - 1) ≤ y → y ≤ x + H → y ∈ boundaryX F → y ∈ boundaryX G)
    {z z' : ℕ} {inp inp' : Bool} (a : AbsentSlot F G x H t z inp)
    (a' : AbsentSlot F G x H t z' inp') : z = z' ∧ inp = inp' := by
  have x1 := I.one_le
  have cutl : IsCut F (x + H) := I.cut_right
  have cutx : heightB F (x - 1) = 1 := I.cut_left.2
  have cutG : IsCut G (x + H) := by
    have c := J.cut_right
    rwa [show x + t + (H - t) = x + H by omega] at c
  have cutt : heightB G (x + t - 1) = 1 := J.cut_left.2
  -- absent slots come before the protected suffix
  have early : ∀ z inp, AbsentSlot F G x H t z inp → z < b - 1 := by
    intro z inp ⟨_, zH, c⟩
    by_contra d
    cases inp
    · simp only [Bool.false_eq_true, if_false] at c
      exact c.1 (outputs _ (by omega) (by omega) c.2)
    · simp only [if_true] at c
      exact c.2 (inputs _ (by omega) (by omega) c.1)
  -- the impulse at the closing
  set g : PowerSeries HField := (PowerSeries.X : PowerSeries HField) ^ (x + H) with hg
  have g0 : ∀ k, k < x + H → coeff k g = 0 := fun k hk => by
    rw [hg, PowerSeries.coeff_X_pow, if_neg (by omega)]
  obtain ⟨wF, SF⟩ := solves_exists h.left h.span_left (fun k => coeff k g)
  obtain ⟨wG, SG⟩ := solves_exists h.right h.span_right (fun k => coeff k g)
  have wGlow : ∀ k < x + t, wG k = 0 := fun k hk =>
    solves_cut h.right h.span_right (show x + t - 1 < N by omega) cutt SG
      (fun j hj => g0 j (by omega)) k (by omega)
  have open' : wG (x + t) ≠ 0 := by
    have cG : IsCut G (x + t + (H - t)) := J.cut_right
    have e : x + t + (H - t) = x + H := by omega
    have w := impulse_opening h.right h.span_right (x := x + t) (l := x + H) (by omega)
      (by omega) room cutG cutt SG
    rw [w, neg_ne_zero]
    have extreme := J.extreme_ne_zero h.right h.span_right
    rwa [e] at extreme
  -- on the covering item the impulse solve is a multiple of its input
  set q : ℕ → HField := fun k => if k ≤ H - t then wG (x + t + k) else 0 with hq
  have shift : ∀ k ≤ H - t, heat q k = heat wG (x + t + k) := by
    intro k hk
    have split := sum_range_add (fun j => hK (x + t + k - j) * wG j) (x + t) (k + 1)
    have zero : ∑ j ∈ range (x + t), hK (x + t + k - j) * wG j = 0 := sum_eq_zero fun j hj => by
      rw [mem_range] at hj
      rw [wGlow j hj, mul_zero]
    rw [zero, zero_add] at split
    unfold heat
    rw [show x + t + k + 1 = x + t + (k + 1) by omega, split]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show x + t + k - (x + t + j) = k - j by omega]
    simp only [hq]
    rw [if_pos (by omega)]
  have hom : ∀ k, q k = q 0 * uA J.connected k := by
    refine homogeneous_eq J.connected q (fun k hk => ?_) fun k hk hne => ?_
    · simp only [hq]
      split_ifs with c
      swap
      · rfl
      exact SG.support _ fun d => hk ((J.mem_boundaryY c).2 d)
    · have kl := boundary_le (A := E) (Or.inl hk)
      rw [J.span_eq] at kl hne
      rw [shift k kl, SG.test _ ((J.mem_boundaryX kl).1 hk) (by omega), g0 _ (by omega)]
  have q0 : q 0 = wG (x + t) := by
    simp only [hq]
    rw [if_pos (Nat.zero_le _), add_zero]
  have main : ∀ z z' inp inp', AbsentSlot F G x H t z inp → AbsentSlot F G x H t z' inp' →
      z ≤ z' → z = z' ∧ inp = inp' := by
    intro z z' inp inp' a a' le
    by_contra ne
    have zb := early z inp a
    have zb' := early z' inp' a'
    obtain ⟨tz, zH, c⟩ := a
    obtain ⟨tz', zH', c'⟩ := a'
    -- the pure force of the later slot
    have onG : if inp' then x + z' ∈ boundaryY G else x + z' ∉ boundaryX G := by
      cases inp' <;> simp only [Bool.false_eq_true, if_false, if_true] at c' ⊢ <;> exact c'.1
    obtain ⟨g2, v, Sv, low, vy, val, vout⟩ := pure_solves (N := N) (by omega : 0 < x + z') inp'
      onG
    obtain ⟨u, Su⟩ := solves_exists h.left h.span_left (fun k => coeff k g2)
    have line2 := bare_line (j := z') h T0 (by omega) zH' Hlag room x1 cutl.2 cutx agree turned
      X' (fun r hr => subs r (by omega)) visible bx g2 (fun k hk => (low k hk).1) Su Sv
      (fun k hk => (low k (by omega)).2)
    have line1 := bare_line (j := b - 1) h T0 (by omega) (by omega) Hlag room x1 cutl.2 cutx
      agree turned X' subs visible bx g (fun k hk => g0 k (by omega)) SF SG
      (fun k hk => wGlow k (by omega))
    have flow : ∀ (w : ℕ → HField) (g' : PowerSeries HField),
        Solves F N (fun k => coeff k g') w → (∀ k < x, coeff k g' = 0) → ∀ k < x, w k = 0 :=
      fun w g' Sw z0 k hk => solves_cut h.left h.span_left (show x - 1 < N by omega) cutx Sw
        (fun j hj => z0 j (by omega)) k (by omega)
    have uF := flow u g2 Su fun k hk => (low k (by omega)).1
    have wFlow := flow wF g SF fun k hk => g0 k (by omega)
    have vlow : ∀ k < x, v k = 0 := fun k hk => (low k (by omega)).2
    have wGx : ∀ k < x, wG k = 0 := fun k hk => wGlow k (by omega)
    -- the line `z^x T^x U_F`
    set ℓ : ℕ → HField := fun k => if x ≤ k then coeff (k - x) (T ^ x * uS h.left) else 0 with hℓ
    have on_line : ∀ (p r : ℕ → HField) (j : ℕ), (∀ k < x, p k = 0) → (∀ k < x, r k = 0) →
        (∀ i ≤ j, p (x + i) - r (x + i) = (p x - r x) * coeff i (T ^ x * uS h.left)) →
        ∀ k ≤ x + j, p k - r k = (p x - r x) * ℓ k := by
      intro p r j p0 r0 line k hk
      simp only [hℓ]
      split_ifs with c
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le c
        rw [Nat.add_sub_cancel_left]
        exact line i (by omega)
      · rw [p0 k (by omega), r0 k (by omega), sub_self, mul_zero]
    have heat_line : ∀ (p r : ℕ → HField) (c : HField) (y : ℕ), (∀ k ≤ y, p k - r k = c * ℓ k) →
        heat p y - heat r y = c * heat ℓ y := by
      intro p r c y line
      unfold heat
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [← mul_sub, line j (by omega)]
      ring
    have L2 := on_line u v z' uF vlow line2
    have L1 := on_line wF wG (b - 1) wFlow wGx line1
    -- the values at the two slots
    have N2 : x + z' ≠ N := by omega
    have N1 : x + z ≠ N := by omega
    have c2 : u x - v x ≠ 0 := by
      intro d
      have zero : ∀ k ≤ x + z', u k - v k = 0 := fun k hk => by rw [L2 k hk, d, zero_mul]
      cases inp'
      · simp only [Bool.false_eq_true, if_false] at c'
        have h0 := heat_line u v 0 (x + z') fun k hk => by rw [zero k hk, zero_mul]
        have hv : heat v (x + z') = 0 := sum_eq_zero fun j _ => by rw [vout rfl, mul_zero]
        rw [zero_mul, Su.test _ c'.2 N2, hv, sub_zero, val] at h0
        simp at h0
      · simp only [if_true] at c'
        have h0 := zero (x + z') le_rfl
        rw [Su.support _ c'.2, vy, if_pos rfl, zero_sub, neg_eq_zero] at h0
        exact one_ne_zero h0
    cases inp
    · -- the earlier slot is an output
      simp only [Bool.false_eq_true, if_false] at c
      have s1 : heat u (x + z) - heat v (x + z) = 0 := by
        rw [Su.test _ c.2 N1]
        cases inp'
        · have zne : z ≠ z' := fun e => ne ⟨e, rfl⟩
          have hv : heat v (x + z) = 0 := sum_eq_zero fun j _ => by rw [vout rfl, mul_zero]
          rw [hv, sub_zero, val]
          simp only [Bool.false_eq_true, if_false]
          rw [if_neg (by omega), neg_zero]
        · rw [val]
          simp only [if_true, sub_self]
      have s1' : heat wF (x + z) - heat wG (x + z) ≠ 0 := by
        rw [SF.test _ c.2 N1, g0 _ (by omega), zero_sub, neg_ne_zero,
          show x + z = x + t + (z - t) by omega, ← shift _ (by omega)]
        have e : heat q (z - t) = q 0 * vA J.connected (z - t) := by
          unfold vA heat
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [hom j]; ring
        rw [e, q0]
        refine mul_ne_zero open' fun d => ?_
        have m := (vA_eq_zero_iff J.connected (by rw [J.span_eq]; omega)).1 d
        have m' := (J.mem_boundaryX (by omega)).1 m
        rw [show x + t + (z - t) = x + z by omega] at m'
        exact c.1 m'
      have h1 := heat_line u v _ (x + z) fun k hk => L2 k (by omega)
      have h2 := heat_line wF wG _ (x + z) fun k hk => L1 k (by omega)
      rw [h1] at s1
      rw [h2, (mul_eq_zero.1 s1).resolve_left c2, mul_zero] at s1'
      exact s1' rfl
    · -- the earlier slot is an input
      simp only [if_true] at c
      have s1 : u (x + z) - v (x + z) = 0 := by
        have v0 : v (x + z) = 0 := by
          by_cases e : z = z'
          · cases inp'
            · exact vout rfl _
            · exact absurd ⟨e, rfl⟩ ne
          · exact (low _ (by omega)).2
        rw [Su.support _ c.2, v0, sub_self]
      have s1' : wF (x + z) - wG (x + z) ≠ 0 := by
        have e : wG (x + z) = wG (x + t) * uA J.connected (z - t) := by
          rw [← q0, ← hom]
          simp only [hq]
          rw [if_pos (by omega), show x + t + (z - t) = x + z by omega]
        rw [SF.support _ c.2, e, zero_sub, neg_ne_zero]
        refine mul_ne_zero open' ((uA_ne_zero_iff J.connected).2 ?_)
        refine (J.mem_boundaryY (by omega)).2 ?_
        rw [show x + t + (z - t) = x + z by omega]
        exact c.1
      rw [L2 _ (by omega)] at s1
      rw [L1 _ (by omega), (mul_eq_zero.1 s1).resolve_left c2, mul_zero] at s1'
      exact s1' rfl
  rcases le_total z z' with le | le
  · exact main z z' inp inp' a a' le
  · obtain ⟨e1, e2⟩ := main z' z inp' inp a' a le
    exact ⟨e1.symm, e2.symm⟩

/-- **The second case** (`lem:holder-price`, item 3).  At the exact width, let every slot of `G`
on `[x + b - 1, x + H]` be a slot of `F`, and, if `G` has an item `[x, x + H]`, let its monic
differ from the owner's.  Then a connected word of span `H` or `H + 1` has input `T ^ x U_F`
below `z^b`. -/
theorem second_case {F G D : Diagram} {N x H b lag : ℕ} {T : PowerSeries HField}
    (h : Coequal F G N) (I : ItemOf F x H D) (T0 : constantCoeff T = 1)
    (b1 : 1 < b) (bH : b ≤ H) (Hlag : H < lag) (room : x + H < N)
    (agree : ∀ k < lag, uA h.right k = uA h.left k)
    (turned : ∀ k < lag, uA (isConnectedSkew_rotate h.right) k
      = uA (isConnectedSkew_rotate h.left) k)
    (X' : ℕ → ℕ → HField)
    (subs : ∀ r ≤ x + (b - 1), ∀ c ≤ N,
      ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (visible : ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q) (bx : b ∣ x)
    (exact_width : ∀ a e, h.Covers x H a e → a = x ∧ e = x + H)
    (suffix : ∀ i < b, ∀ q < N - (x + H), ent h.xM (x + i) q = 0)
    (inputs : ∀ y, x + (b - 1) ≤ y → y ≤ x + H → y ∈ boundaryY G → y ∈ boundaryY F)
    (outputs : ∀ y, x + (b - 1) ≤ y → y ≤ x + H → y ∈ boundaryX F → y ∈ boundaryX G)
    (distinct : ∀ E (J : ItemOf G x H E), chi J.connected ≠ chi I.connected) :
    ∃ W : Diagram, ∃ hW : IsConnectedSkew W, Enlarges F x H W ∧
      ∀ i < b, uA hW i = coeff i (T ^ x * uS h.left) := by
  have x1 := I.one_le
  obtain ⟨t, tb, E, J⟩ := covering_item_second h I b1 bH room exact_width suffix inputs outputs
  have cutl : IsCut F (x + H) := I.cut_right
  have cutx : heightB F (x - 1) = 1 := I.cut_left.2
  have cutG : IsCut G (x + H) := by
    have c := J.cut_right
    rwa [show x + t + (H - t) = x + H by omega] at c
  have cutt : heightB G (x + t - 1) = 1 := J.cut_left.2
  have one : ∀ z z' inp inp', AbsentSlot F G x H t z inp → AbsentSlot F G x H t z' inp' →
      z = z' ∧ inp = inp' := fun z z' inp inp' a a' =>
    absent_unique h I T0 b1 bH Hlag room agree turned X' subs visible bx tb J inputs outputs a a'
  set g : PowerSeries HField := (PowerSeries.X : PowerSeries HField) ^ (x + H) with hg
  have g0 : ∀ k < x + (b - 1), coeff k g = 0 := fun k hk => by
    rw [hg, PowerSeries.coeff_X_pow, if_neg (by omega)]
  obtain ⟨wF, SF⟩ := solves_exists h.left h.span_left (fun k => coeff k g)
  obtain ⟨wG, SG⟩ := solves_exists h.right h.span_right (fun k => coeff k g)
  have start : ∀ k < x + t, wG k = 0 ∧ coeff k g = 0 := fun k hk =>
    ⟨solves_cut h.right h.span_right (show x + t - 1 < N by omega) cutt SG
      (fun j hj => g0 j (by omega)) k (by omega), g0 k (by omega)⟩
  have wFx := impulse_opening h.left h.span_left x1 (show x < x + H by omega) room cutl cutx SF
  -- the two solves differ at the opening
  have nonzero : ∃ m ≤ x + H, wF m - wG m ≠ 0 := by
    refine ⟨x, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos t with t0 | tpos
    · have J' : ItemOf G x H E := by
        rw [t0] at J
        simpa using J
      have cutx' : heightB G (x - 1) = 1 := J'.cut_left.2
      have wGx := impulse_opening h.right h.span_right x1 (show x < x + H by omega) room cutG
        cutx' SG
      have eF := I.extreme h.left h.span_left
      have eG := J'.extreme h.right h.span_right
      rw [wFx, wGx, eF, eG, neg_neg, neg_neg, sub_ne_zero, Ne, _root_.inv_inj]
      exact fun c => distinct E J' c.symm
    · have z : ent (cM h.right h.span_right) x (N - (x + H)) = 0 := by
        refine cM_eq_zero_of_cut h.right h.span_right (c := x + t - 1) ?_ (by omega) (by omega)
          (le_of_lt room)
        exact J.cut_left
      rw [(start x (by omega)).1, sub_zero, wFx]
      have extreme := I.extreme_ne_zero h.left h.span_left
      exact neg_ne_zero.2 extreme
  have inG : ∀ k ≤ H, t ≤ k → x + k ∈ boundaryY G → x + k ∉ boundaryY F →
      AbsentSlot F G x H t k true := fun k kH tk a c => ⟨tk, kH, by
    simp only [if_true]; exact ⟨a, c⟩⟩
  have outF : ∀ k ≤ H, t ≤ k → x + k ∈ boundaryX F → x + k ∉ boundaryX G →
      AbsentSlot F G x H t k false := fun k kH tk a c => ⟨tk, kH, by
    simp only [Bool.false_eq_true, if_false]; exact ⟨c, a⟩⟩
  by_cases absent : ∃ z inp, AbsentSlot F G x H t z inp
  · obtain ⟨z, inp, az⟩ := absent
    obtain ⟨-, zH, az'⟩ := id az
    have notF : if inp then x + z ∉ boundaryY F else x + z ∈ boundaryX F := by
      cases inp
      · simp only [Bool.false_eq_true, if_false] at az' ⊢
        exact az'.2
      · simp only [if_true] at az' ⊢
        exact az'.2
    have z0 : 0 < z := by
      rcases Nat.eq_zero_or_pos z with rfl | p
      swap
      · exact p
      have cwD := closedWord_wordX_wordY I.connected
      have first : wordHeight (wordX D) (wordY D) 0 = 1 := cwD.height_first
      unfold wordHeight at first
      rw [sum_range_one] at first
      have bD := cwD.binary_le (k := 0) (by omega)
      have Y0 : wordY D 0 = 1 := by omega
      have X0 : wordX D 0 = 0 := by omega
      rw [I.wordY_eq 0 (by omega), add_zero] at Y0
      rw [I.wordX_eq 0 (by omega), add_zero] at X0
      cases inp
      · simp only [Bool.false_eq_true, if_false] at notF
        have c := (mem_filter.1 notF).2
        rw [add_zero, X0] at c
        exact absurd c (by norm_num)
      · simp only [if_true] at notF
        refine absurd (mem_filter.2 ⟨mem_range.2 ?_, ?_⟩) notF
        · have := I.lt_span
          omega
        · rw [add_zero]; exact Y0
    obtain ⟨W, hW, -, sW, value⟩ := slot_added (z := z) (t := t) h I T0 (by omega) bH Hlag room
      agree turned X' subs visible bx g g0 SF SG z0 zH inp notF
      (fun k kH tk a => by
        by_cases c : x + k ∈ boundaryY F
        · exact Or.inl c
        obtain ⟨e1, e2⟩ := one _ _ _ _ (inG k kH tk a c) az
        exact Or.inr ⟨e2.symm, e1⟩)
      (fun k kH tk a ne => by
        by_contra c
        obtain ⟨e1, e2⟩ := one _ _ _ _ (outF k kH tk a c) az
        exact ne ⟨e2.symm, e1⟩)
      start nonzero
    exact ⟨W, hW, sW, value⟩
  · -- no slot is absent: the owner's word itself
    refine ⟨D, I.connected, enlarges_self I, enlarged_input h I I.connected
      ⟨le_of_eq I.span_eq.symm, I.span_eq.le.trans (by omega)⟩ T0 (by omega) bH Hlag room agree
        turned X' subs visible bx g g0 SF SG
      (fun k hk => (start k (by omega)).1) ?_ ?_ nonzero⟩
    · intro k kH hk
      have nF : x + k ∉ boundaryY F := fun c => hk ((I.mem_boundaryY kH).2 c)
      have G0 : wG (x + k) = 0 := by
        by_cases c : k < t
        · exact (start _ (by omega)).1
        exact SG.support _ fun d => absent ⟨k, true, inG k kH (by omega) d nF⟩
      rw [SF.support _ nF, G0, sub_self]
    · intro k kH hk
      have tF := (I.mem_boundaryX kH).1 hk
      rw [SF.test _ tF (by omega)]
      by_cases c : k < t
      · have G0 : heat wG (x + k) = 0 := sum_eq_zero fun j hj => by
          rw [mem_range] at hj
          rw [(start j (by omega)).1, mul_zero]
        rw [G0, (start (x + k) (by omega)).2, sub_zero]
      · have tG : x + k ∈ boundaryX G := by
          by_contra d
          exact absent ⟨k, false, outF k kH (by omega) tF d⟩
        rw [SG.test _ tG (by omega), sub_self]

/-! ### The two readings and the angular change -/

/-- The hypotheses of item 3 of `lem:holder-price` on one reading: `F` owns the item at `x`, the
width is exact, the rows of the holder vanish on later inputs, the normalized entries are visible
on the `b`-axes, and an item of `G` on the same interval has a different monic. -/
structure Side (N x H b lag : ℕ) (T : PowerSeries HField) {F G : Diagram} (h : Coequal F G N)
    (D : Diagram) : Prop where
  item : ItemOf F x H D
  room : x + H < N
  agree : ∀ k < lag, uA h.right k = uA h.left k
  turned : ∀ k < lag, uA (isConnectedSkew_rotate h.right) k
    = uA (isConnectedSkew_rotate h.left) k
  normal : ∃ X' : ℕ → ℕ → HField,
    (∀ r ≤ x + (b - 1), ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c) ∧
      ∀ p q, p + q ≤ N → X' p q ≠ 0 → b ∣ p ∧ b ∣ q
  dvd : b ∣ x
  exact_width : ∀ a e, h.Covers x H a e → a = x ∧ e = x + H
  suffix : ∀ i < b, ∀ q < N - (x + H), ent h.xM (x + i) q = 0
  distinct : ∀ E (J : ItemOf G x H E), chi J.connected ≠ chi item.connected

/-- **The enlarged input** (`lem:holder-price`, item 3).  On each reading a connected word of
span `H` or `H + 1` has input `T ^ x U_F` below `z^b`. -/
theorem Side.enlarged {N x H b lag : ℕ} {T : PowerSeries HField} {F G D : Diagram}
    {h : Coequal F G N} (S : Side N x H b lag T h D) (T0 : constantCoeff T = 1) (b1 : 1 < b)
    (bH : b ≤ H) (Hlag : H < lag) :
    ∃ W : Diagram, ∃ hW : IsConnectedSkew W, Enlarges F x H W ∧
      ∀ i < b, uA hW i = coeff i (T ^ x * uS h.left) := by
  obtain ⟨X', subs, visible⟩ := S.normal
  by_cases contained :
      (∀ y, x + (b - 1) ≤ y → y ≤ x + H → y ∈ boundaryY G → y ∈ boundaryY F) ∧
        ∀ y, x + (b - 1) ≤ y → y ≤ x + H → y ∈ boundaryX F → y ∈ boundaryX G
  · exact second_case h S.item T0 b1 bH Hlag S.room S.agree S.turned X' subs visible S.dvd
      S.exact_width S.suffix contained.1 contained.2 S.distinct
  have other : ∃ y, ∃ inp : Bool, x + (b - 1) ≤ y ∧ y ≤ x + H ∧
      (if inp then y ∈ boundaryY G else y ∉ boundaryX G) ∧
      (if inp then y ∉ boundaryY F else y ∈ boundaryX F) := by
    by_contra none
    refine contained ⟨fun y y1 y2 m => ?_, fun y y1 y2 m => ?_⟩
    · by_contra n
      exact none ⟨y, true, y1, y2, by simpa using m, by simpa using n⟩
    · by_contra n
      exact none ⟨y, false, y1, y2, by simpa using n, by simpa using m⟩
  obtain ⟨y, inp, y1, y2, onG, notF⟩ := other
  obtain ⟨W, hW, -, sW, -, value⟩ := slot_only_on_other h S.item T0 (by omega) bH Hlag S.room
    S.agree S.turned X' subs visible S.dvd y1 (by omega) y2 inp onG notF
  exact ⟨W, hW, sW, value⟩

/-- **No angular change below `b`** (`lem:holder-price`, item 3).  The two enlarged inputs, at
`a` and on the turn at `z₀ > a`, force `T = 1` below `z^b`. -/
theorem angular_trivial {N a z₀ H b lag : ℕ} {T : PowerSeries HField} {F G D D' : Diagram}
    {h₁ : Coequal F G N} {h₂ : Coequal (rotate F) (rotate G) N} (S₁ : Side N a H b lag T h₁ D)
    (S₂ : Side N z₀ H b lag T h₂ D') (T0 : constantCoeff T = 1) (a0 : 0 < a) (az : a < z₀)
    (b1 : 1 < b) (bH : b ≤ H) (Hlag : H < lag) : ∀ k, 0 < k → k < b → coeff k T = 0 := by
  obtain ⟨W, hW, E, near⟩ := S₁.enlarged T0 b1 bH Hlag
  obtain ⟨W', hW', E', far⟩ := S₂.enlarged T0 b1 bH Hlag
  have sW := E.span_eq
  have sW' := E'.span_eq
  have room := S₁.room
  refine theta_one hW h₁.left hW' h₂.left T (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    T0]) a0 az (by omega) ?_ (by omega) ?_ near far
  · rw [h₁.span_left]; omega
  · rw [h₂.span_left]; omega

end SkewExistenceAyb.Layers
