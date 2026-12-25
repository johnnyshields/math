/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.InverseSort

/-!
# Undoing the sort

`subsec:reverse-sort`: "Undo the sort.  The static masks return as whole constant classes. …
Consequently the old quotient itself is gridded."

* `ratio_grid_of_repositioned`: if the positions of `A`, `B` are those of `D`, `E` rearranged by
  one involution of each label which commutes with shifts by multiples of `f`, and the ratio of
  `D → E` lies on the `f`-grid, then so does the ratio of `A → B`.
* `unsort_grid`: the same-horizon case.  When each class of positions modulo `f` is moved at all
  its ages on both words or at none, the ratio of the unsorted pair lies on the `f`-grid.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

/-- **A rearrangement of positions which commutes with the grid shifts keeps the grid.** -/
theorem ratio_grid_of_repositioned {A B D E : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur A = cellSchur B) (coDE : cellSchur D = cellSchur E) {N f : ℕ}
    (sA : span A = N) (sD : span D = N)
    (grid : ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hD hE) = 0)
    (π : Label → ℕ → ℕ) (le : ∀ l, ∀ k ≤ N, π l k ≤ N) (inv : ∀ l, ∀ k ≤ N, π l (π l k) = k)
    (zero : ∀ l, π l 0 = 0) (top : ∀ l, π l N = N)
    (shift : ∀ l, ∀ k ≤ N, ∀ m ≤ k, f ∣ m → m ≤ π l k ∧ π l (k - m) = π l k - m)
    (bitA : ∀ l, ∀ k ≤ N, bit A l k = bit D l (π l k))
    (bitB : ∀ l, ∀ k ≤ N, bit B l k = bit E l (π l k)) :
    ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hA hB) = 0 := by
  classical
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  have sE : span E = N := (coequal_invariants hD hE coDE).1.symm.trans sD
  have N0 : 0 < N := sA ▸ (closedWord_wordX_wordY hA).pos
  have lt : ∀ l, ∀ k < N, π l k < N := by
    intro l k hk
    refine lt_of_le_of_ne (le l k hk.le) fun c => ?_
    have := congrArg (π l) c
    rw [inv l k hk.le, top] at this
    omega
  set y : Label → ℕ → HField := fun l k => if k < N then signal hA l (π l k) else 0 with hy
  set x : Label → ℕ → HField := fun l k => if k < N then signal hA l k else 0 with hx
  have sup : ∀ l, ∀ j < span D, bit D l j = 0 → y l j = 0 := by
    intro l j hj h
    rw [sD] at hj
    simp only [hy, ite_eq_left hj]
    refine signal_eq_zero_of_bit hA (sA.symm ▸ lt l j hj) ?_
    rw [bitA l _ (le l j hj.le), inv l j hj.le, h]
  have head : ∀ l, y l 0 = 1 := fun l => by
    simp only [hy, ite_eq_left N0, zero]
    exact signal_zero hA l
  -- the data are a rearrangement of the native coordinates of `A`
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => y .Y j.1) (fun j : outPos D => y .X j.1)) := by
    have mi : ∀ j : inPos D, π .Y j.1 ∈ inPos A ∧ j.1 < N := by
      rintro ⟨j, hj⟩
      obtain ⟨j0, hj⟩ := mem_erase.1 hj
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      have jN : j < N := by
        refine lt_of_le_of_ne (by have := mem_range.1 h1; omega) fun c => ?_
        rw [c, ← sD, wordY_span hD] at h2
        exact zero_ne_one h2
      have pj := lt .Y j jN
      have p0 : π .Y j ≠ 0 := fun c => by
        have := congrArg (π .Y) c
        rw [inv .Y j jN.le, zero] at this
        exact j0 this
      have b : bit A .Y (π .Y j) = 1 := by
        rw [bitA .Y _ (le .Y j jN.le), inv .Y j jN.le]
        exact h2
      exact ⟨mem_erase.2 ⟨p0, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_lt (sA.symm ▸ pj)), b⟩⟩, jN⟩
    have mo : ∀ j : outPos D, π .X j.1 ∈ outPos A ∧ j.1 < N := by
      rintro ⟨j, hj⟩
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
      rw [mem_Ioo, sD] at h1
      have pj := lt .X j h1.2
      have p0 : π .X j ≠ 0 := fun c => by
        have := congrArg (π .X) c
        rw [inv .X j h1.2.le, zero] at this
        omega
      have bD : bit D .X j = 1 := by
        have w : wordX D j ≠ 1 := fun c => h2 (mem_filter.2 ⟨mem_range.2 (by omega), c⟩)
        have b := bit_binary hD .X (k := j) (by omega)
        simp only [bit, SkewRestorationClock.Words.support] at b ⊢
        omega
      have b : bit A .X (π .X j) = 1 := by
        rw [bitA .X _ (le .X j h1.2.le), inv .X j h1.2.le, bD]
      refine ⟨mem_sdiff.2 ⟨mem_Ioo.2 ⟨Nat.pos_of_ne_zero p0, by rw [sA]; exact pj⟩, fun m => ?_⟩,
        h1.2⟩
      have := (mem_filter.1 m).2
      change 1 - wordX A (π .X j) = 1 at b
      rw [this, sub_self] at b
      exact zero_ne_one b
    set e : inPos D ⊕ outPos D → inPos A ⊕ outPos A :=
      Sum.map (fun j => ⟨π .Y j.1, (mi j).1⟩) (fun j => ⟨π .X j.1, (mo j).1⟩) with he
    have einj : Function.Injective e := by
      refine Function.Injective.sumMap (fun a b h => Subtype.ext ?_) fun a b h => Subtype.ext ?_
      · have := congrArg (π .Y) (Subtype.ext_iff.1 h)
        rwa [inv .Y _ (mi a).2.le, inv .Y _ (mi b).2.le] at this
      · have := congrArg (π .X) (Subtype.ext_iff.1 h)
        rwa [inv .X _ (mo a).2.le, inv .X _ (mo b).2.le] at this
    have eq : Sum.elim (fun j : inPos D => y .Y j.1) (fun j : outPos D => y .X j.1)
        = coords hA ∘ e := by
      funext j
      rcases j with j | j
      · simp only [Sum.elim_inl, Function.comp_apply, he, Sum.map_inl, coords, hy,
          ite_eq_left (mi j).2]
        rfl
      · simp only [Sum.elim_inr, Function.comp_apply, he, Sum.map_inr, coords, hy,
          ite_eq_left (mo j).2]
        rfl
    rw [eq]
    exact (coords_algebraicIndependent hA).comp e einj
  obtain ⟨R, R0, zeros, carry⟩ := exists_specialized_ratio hD hE coDE y head
    (fun l j hj => by simp only [hy, ite_eq_right (show ¬j < N by omega)]) sup ind
  have Rgrid : ∀ m ≤ N, ¬f ∣ m → coeff m R = 0 := fun m hm h =>
    (zeros m (sD.symm ▸ hm)).2 (grid m hm h)
  have only : ∀ (g : ℕ → HField) n, n ≤ N → coeff n (R * mk g)
      = ∑ m ∈ (range (n + 1)).filter (f ∣ ·), coeff m R * g (n - m) := by
    intro g n hn
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_filter_of_ne]
    · simp only [coeff_mk]
    intro m hm h
    rw [mem_range] at hm
    by_contra c
    exact h (by rw [Rgrid m (by omega) c, zero_mul])
  -- the multiplier commutes with the rearrangement
  have key : ∀ l, ∀ k ≤ N, coeff k (R * mk (x l)) = coeff (π l k) (R * mk (y l)) := by
    intro l k hk
    have pk := le l k hk
    rw [only _ k hk, only _ _ pk]
    have sets : (range (k + 1)).filter (f ∣ ·) = (range (π l k + 1)).filter (f ∣ ·) := by
      ext m
      simp only [mem_filter, mem_range, Nat.lt_succ_iff]
      refine and_congr_left fun d => ⟨fun h => (shift l k hk m h d).1, fun h => ?_⟩
      have := (shift l _ pk m h d).1
      rwa [inv l k hk] at this
    rw [sets]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_filter, mem_range, Nat.lt_succ_iff, ← show m ≤ π l k ↔ _ from Iff.rfl] at hm
    have mk' : m ≤ k := by
      have := (shift l _ pk m hm.1 hm.2).1
      rwa [inv l k hk] at this
    rw [← (shift l k hk m mk' hm.2).2]
    have km : k - m ≤ N := by omega
    have pkm := le l _ km
    congr 1
    simp only [hx, hy]
    by_cases h : k - m < N
    · rw [ite_eq_left h, ite_eq_left (lt l _ h), inv l _ km]
    · have e : k - m = N := by omega
      rw [ite_eq_right h, e, top, ite_eq_right (lt_irrefl N)]
  have xsig : ∀ l, ∀ k < N, coeff k (R * mk (sig hA l)) = coeff k (R * mk (x l)) := by
    intro l k hk
    refine coeff_mul_congr _ fun j hj => ?_
    rw [coeff_mk, coeff_mk, ← signal_eq_sig]
    simp only [hx, ite_eq_left (show j < N by omega)]
  have h := coequal_of_signals hA hB (sA.trans sB.symm) R R0 (fun l k hk b => ?_) (fun l => ?_)
  · intro j hj d
    rw [h.2 j (sA.symm ▸ hj)]
    exact Rgrid j hj d
  · rw [sA] at hk
    rw [xsig l k hk, key l k hk.le]
    refine carry l _ (sD.symm ▸ le l k hk.le) ?_
    rw [← bitB l k hk.le, b]
  · rw [sA]
    have low : ∀ m < N, coeff m (mk (sig hA l) - mk (x l)) = 0 := fun m hm => by
      rw [map_sub, coeff_mk, coeff_mk, ← signal_eq_sig]
      simp only [hx, ite_eq_left hm, sub_self]
    have h1 := coeff_mul_of_vanishing (G := R) low
    rw [mul_sub, map_sub, R0, one_mul, map_sub, coeff_mk, coeff_mk] at h1
    have z : coeff N (R * mk (x l)) = 0 := by
      rw [key l N le_rfl, top]
      refine carry l N (sD.symm ▸ le_rfl) ?_
      rw [← sE]
      exact bit_span hE l
    rw [z, sub_zero] at h1
    rw [h1]
    simp only [hx, ite_eq_right (lt_irrefl N), sub_zero]

/-- **Undoing a same-horizon sort.**  `D`, `E` are the sorted words of `A → B`, coequal with ratio
on the `f`-grid, `p ∣ f`.  `Cm` is a set of classes of positions modulo `f` of the residue `r₁`
such that on both words the positions moved by the sort are exactly those of `Cm`, that is, each
class has one constant list and the two lists agree.  Then the ratio of `A → B` is on the
`f`-grid. -/
theorem unsort_grid {A B D E : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    (coDE : cellSchur D = cellSchur E) {N p r₁ r₂ f : ℕ} (sA : span A = N) (sD : span D = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * t + r₂ < N) (pf : p ∣ f)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y (k / p * p + r₂))
      else if k < N ∧ k % p = r₂ then max (bit A .Y (k / p * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y (k / p * p + r₂))
      else if k < N ∧ k % p = r₂ then max (bit B .Y (k / p * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    (grid : ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hD hE) = 0)
    (Cm : Finset ℕ) (classesCm : ∀ c ∈ Cm, c < f ∧ c % p = r₁)
    (constA : ∀ k < N, k % p = r₁ → (moved A p r₁ r₂ 0 k ↔ k % f ∈ Cm))
    (constB : ∀ k < N, k % p = r₁ → (moved B p r₁ r₂ 0 k ↔ k % f ∈ Cm)) :
    ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hA hB) = 0 := by
  classical
  have p0 : 0 < p := by omega
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  set Dm := Cm.image (fun c => c / p * p + r₂) with hDm
  have modp : ∀ k, k % f % p = k % p := fun k => Nat.mod_mod_of_dvd k pf
  have res : ∀ m r, r < p → (m * p + r) % p = r ∧ (m * p + r) / p = m := by
    intro m r hr
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ p0, Nat.div_eq_of_lt hr, Nat.zero_add]
  have back : ∀ k r, k % p = r → k / p * p + r = k := fun k r h => h ▸ Nat.div_add_mod' k p
  have inC : ∀ k, k % f ∈ Cm → k % p = r₁ := fun k h => (modp k).symm.trans (classesCm _ h).2
  have inD : ∀ k, k % f ∈ Dm → k % p = r₂ := fun k h => by
    obtain ⟨c, -, e⟩ := mem_image.1 h
    rw [← modp, ← e, (res _ r₂ r₂p).1]
  -- the residues of partners
  have partner_res : ∀ k r r', r < p → r' < p → k % p = r →
      (k / p * p + r') % f = k % f / p * p + r' := by
    intro k r r' _ r'p _
    obtain ⟨g, rfl⟩ := pf
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · simp only [mul_zero, Nat.mod_zero]
    have e1 : k % (p * g) / p = k / p % g := Nat.mod_mul_right_div_self ..
    rw [e1]
    have d := Nat.div_add_mod (k / p) g
    have e2 : k / p * p + r' = (k / p % g * p + r') + p * g * (k / p / g) := by
      conv_lhs => rw [← d]
      ring
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have : (k / p % g + 1) * p ≤ g * p := Nat.mul_le_mul_right p (Nat.mod_lt _ g0)
    rw [add_mul, one_mul, mul_comm g] at this
    omega
  have CD : ∀ k, k % f ∈ Cm → (k / p * p + r₂) % f ∈ Dm := fun k h => by
    rw [partner_res k r₁ r₂ r₁p r₂p (inC k h)]
    exact mem_image_of_mem _ h
  have DC : ∀ k, k % f ∈ Dm → (k / p * p + r₁) % f ∈ Cm := fun k h => by
    rw [partner_res k r₂ r₁ r₂p r₁p (inD k h)]
    obtain ⟨c, hc, e⟩ := mem_image.1 h
    rw [← e, (res _ r₂ r₂p).2, back c r₁ (classesCm c hc).2]
    exact hc
  set σ : ℕ → ℕ := fun k => if k % f ∈ Cm then k / p * p + r₂
    else if k % f ∈ Dm then k / p * p + r₁ else k with hσ
  have σC : ∀ k, k % f ∈ Cm → σ k = k / p * p + r₂ := fun k h => by
    simp only [hσ, ite_eq_left h]
  have σD : ∀ k, k % f ∈ Dm → σ k = k / p * p + r₁ := fun k h => by
    have n : k % f ∉ Cm := fun c => ne ((inC k c).symm.trans (inD k h))
    simp only [hσ, ite_eq_right n, ite_eq_left h]
  have σO : ∀ k, k % f ∉ Cm → k % f ∉ Dm → σ k = k := fun k h1 h2 => by
    simp only [hσ, ite_eq_right h1, ite_eq_right h2]
  have inner : ∀ k ≤ N, k % p = r₁ ∨ k % p = r₂ → k < N := fun k hk h => by
    refine lt_of_le_of_ne hk fun c => ?_
    rw [c] at h
    exact h.elim end₁ end₂
  have Jlt : ∀ k < N, k % p = r₁ → k / p * p + r₂ < N := fun k hk hr => by
    have h1 := (same (k / p)).1 (by rw [Nat.mul_comm, back k r₁ hr]; exact hk)
    rwa [Nat.mul_comm] at h1
  have Ilt : ∀ k < N, k % p = r₂ → k / p * p + r₁ < N := fun k hk hr => by
    have h1 := (same (k / p)).2 (by rw [Nat.mul_comm, back k r₂ hr]; exact hk)
    rwa [Nat.mul_comm] at h1
  have σle : ∀ k ≤ N, σ k ≤ N := fun k hk => by
    by_cases h1 : k % f ∈ Cm
    · rw [σC k h1]
      exact (Jlt k (inner k hk (.inl (inC k h1))) (inC k h1)).le
    by_cases h2 : k % f ∈ Dm
    · rw [σD k h2]
      exact (Ilt k (inner k hk (.inr (inD k h2))) (inD k h2)).le
    rwa [σO k h1 h2]
  have σinv : ∀ k, σ (σ k) = k := fun k => by
    by_cases h1 : k % f ∈ Cm
    · rw [σC k h1, σD _ (CD k h1), (res _ r₂ r₂p).2, back k r₁ (inC k h1)]
    by_cases h2 : k % f ∈ Dm
    · rw [σD k h2, σC _ (DC k h2), (res _ r₁ r₁p).2, back k r₂ (inD k h2)]
    rw [σO k h1 h2, σO k h1 h2]
  have out : ∀ k, k % p ≠ r₁ → k % p ≠ r₂ → σ k = k := fun k h1 h2 =>
    σO k (fun c => h1 (inC k c)) fun c => h2 (inD k c)
  have σshift : ∀ k ≤ N, ∀ m ≤ k, f ∣ m → m ≤ σ k ∧ σ (k - m) = σ k - m := by
    intro k _ m mk' fm
    obtain ⟨t, ht⟩ := fm
    have pm : p ∣ m := pf.trans ⟨t, ht⟩
    obtain ⟨u, hu⟩ := pm
    have modf : (k - m) % f = k % f := by
      conv_rhs => rw [show k = k - m + f * t by omega, Nat.add_mul_mod_self_left]
    have divp : (k - m) / p * p + m = k / p * p := by
      have e : k - m + p * u = k := by omega
      have : k / p = (k - m) / p + u := by
        conv_lhs => rw [← e, Nat.add_mul_div_left _ _ p0]
      rw [this, add_mul, hu, mul_comm u]
    have le : m ≤ k / p * p := by omega
    by_cases h1 : k % f ∈ Cm
    · rw [σC k h1, σC (k - m) (modf.symm ▸ h1)]
      omega
    by_cases h2 : k % f ∈ Dm
    · rw [σD k h2, σD (k - m) (modf.symm ▸ h2)]
      omega
    rw [σO k h1 h2, σO (k - m) (modf.symm ▸ h1) (modf.symm ▸ h2)]
    exact ⟨mk', rfl⟩
  have z1 : (0 : ℕ) % p ≠ r₁ := by rw [Nat.zero_mod]; omega
  have z2 : (0 : ℕ) % p ≠ r₂ := by rw [Nat.zero_mod]; omega
  -- the bits of a word are those of its sorted word, rearranged
  have bits : ∀ (C C' : Diagram), IsConnectedSkew C → span C = N →
      (∀ k ≤ N, bit C' .Y k =
        if k < N ∧ k % p = r₁ then min (bit C .Y k) (bit C .Y (k / p * p + r₂))
        else if k < N ∧ k % p = r₂ then max (bit C .Y (k / p * p + r₁)) (bit C .Y k)
        else bit C .Y k) →
      (∀ k < N, k % p = r₁ → (moved C p r₁ r₂ 0 k ↔ k % f ∈ Cm)) →
      ∀ k ≤ N, bit C .Y k = bit C' .Y (σ k) := by
    intro C C' hC sC C'Y const k hk
    have binary : ∀ j ≤ N, bit C .Y j = 0 ∨ bit C .Y j = 1 := fun j hj =>
      bit_binary hC .Y (by omega)
    have mv : ∀ j < N, j % p = r₁ → (moved C p r₁ r₂ 0 j ↔
        bit C .Y j = 1 ∧ bit C .Y (j / p * p + r₂) = 0) := fun j _ hr => by
      simp only [moved, hr, true_and, Nat.add_zero]
    by_cases h1 : k % f ∈ Cm
    · have hr := inC k h1
      have kN := inner k hk (.inl hr)
      have Jk := Jlt k kN hr
      obtain ⟨a, b⟩ := (mv k kN hr).1 ((const k kN hr).2 h1)
      rw [σC k h1, C'Y _ Jk.le, ite_eq_right fun c => ne (c.2.symm.trans (res _ r₂ r₂p).1),
        ite_eq_left ⟨Jk, (res _ r₂ r₂p).1⟩, (res _ r₂ r₂p).2, back k r₁ hr, a, b]
      rfl
    by_cases h2 : k % f ∈ Dm
    · have hr := inD k h2
      have kN := inner k hk (.inr hr)
      have Ik := Ilt k kN hr
      have Ir : (k / p * p + r₁) % p = r₁ := (res _ r₁ r₁p).1
      obtain ⟨a, b⟩ := (mv _ Ik Ir).1 ((const _ Ik Ir).2 (DC k h2))
      rw [(res _ r₁ r₁p).2, back k r₂ hr] at b
      rw [σD k h2, C'Y _ Ik.le, ite_eq_left ⟨Ik, Ir⟩, (res _ r₁ r₁p).2, back k r₂ hr, a, b]
      rfl
    rw [σO k h1 h2, C'Y k hk]
    split_ifs with c1 c2
    · have Jk := Jlt k c1.1 c1.2
      have n : ¬(bit C .Y k = 1 ∧ bit C .Y (k / p * p + r₂) = 0) := fun c =>
        h1 ((const k c1.1 c1.2).1 ((mv k c1.1 c1.2).2 c))
      have := binary k hk
      have := binary _ Jk.le
      exact (min_eq_left (by omega)).symm
    · have Ik := Ilt k c2.1 c2.2
      have Ir : (k / p * p + r₁) % p = r₁ := (res _ r₁ r₁p).1
      have n : ¬(bit C .Y (k / p * p + r₁) = 1 ∧ bit C .Y k = 0) := fun c => by
        have m : moved C p r₁ r₂ 0 (k / p * p + r₁) := by
          refine (mv _ Ik Ir).2 ⟨c.1, ?_⟩
          rw [(res _ r₁ r₁p).2, back k r₂ c2.2]
          exact c.2
        have h3 := CD _ ((const _ Ik Ir).1 m)
        rw [(res _ r₁ r₁p).2, back k r₂ c2.2] at h3
        exact h2 h3
      have := binary k hk
      have := binary _ Ik.le
      exact (max_eq_right (by omega)).symm
    · rfl
  set π : Label → ℕ → ℕ := fun l k => match l with
    | .Y => σ k
    | .X => k with hπ
  refine ratio_grid_of_repositioned hA hB hD hE co coDE sA sD grid π (fun l k hk => ?_)
    (fun l k _ => ?_) (fun l => ?_) (fun l => ?_) (fun l k hk m mk' fm => ?_)
    (fun l k hk => ?_) (fun l k hk => ?_)
  · cases l
    exacts [hk, σle k hk]
  · cases l
    exacts [rfl, σinv k]
  · cases l
    exacts [rfl, out 0 z1 z2]
  · cases l
    exacts [rfl, out N end₁ end₂]
  · cases l
    exacts [⟨mk', rfl⟩, σshift k hk m mk' fm]
  · cases l
    exacts [(DX k hk).symm, bits A D hA sA DY constA k hk]
  · cases l
    exacts [(EX k hk).symm, bits B E hB sB EY constB k hk]

end SkewExistenceAyb.PhaseCoords.SortForm
