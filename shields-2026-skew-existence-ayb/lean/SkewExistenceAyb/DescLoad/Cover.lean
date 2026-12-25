/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.Turned
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# The positive coverings of a strict entry

A strict entry `[C_A]_{rc}`, `r < c`, is expanded by `eq:local-block` in the positive item that
covers it, and the strict entries of the intrinsic word of that item are expanded again.  The
right gauge of a nested covering with word `D` is `U_{D*} / U_{A*}`.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs
open PowerSeries (coeff)

/-- The positive coverings `[a, b]` of `A`, nested ones included, with intrinsic word `D`. -/
inductive Cover : Diagram → ℕ → ℕ → Diagram → Prop
  | item {A D : Diagram} {a b : ℕ} (pos : IsPositiveItem (wordX A) (wordY A) a b)
      (lt : b < span A) (word : ItemOf A a (b - a) D) : Cover A a b D
  | nest {A D D' : Diagram} {a b a' b' : ℕ} (pos : IsPositiveItem (wordX A) (wordY A) a b)
      (lt : b < span A) (word : ItemOf A a (b - a) D) (inner : Cover D a' b' D') :
      Cover A (a + a') (a + b') D'

namespace Cover

variable {A D : Diagram} {a b : ℕ}

theorem connected (h : Cover A a b D) : IsConnectedSkew D := by
  induction h with
  | item _ _ word => exact word.connected
  | nest _ _ _ _ ih => exact ih

theorem bounds (h : Cover A a b D) : 1 ≤ a ∧ a < b ∧ b < span A ∧ span D = b - a := by
  induction h with
  | item pos lt word => exact ⟨pos.one_le, pos.lt, lt, word.span_eq⟩
  | nest pos lt word _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have := word.span_eq
    have := pos.one_le
    have := pos.lt
    omega

/-- No proper cut lies inside a covering. -/
theorem no_cut (h : Cover A a b D) (k : ℕ) (ak : a ≤ k) (kb : k < b) : ¬ IsCut A k := by
  induction h generalizing k with
  | item pos _ _ =>
    intro cut
    have := pos.above k ak kb
    have h1 := cut.2
    unfold heightB at h1
    omega
  | @nest A D D' a b a' b' pos lt word inner ih =>
    intro cut
    obtain ⟨_, _, h3, _⟩ := inner.bounds
    have := word.span_eq
    have := pos.one_le
    have := pos.lt
    have high := pos.above k (by omega) (by omega)
    have h1 := cut.2
    unfold heightB at h1
    omega

end Cover

/-- The right gauge `U_{D*} / U_{A*}` of a covering with word `D`. -/
noncomputable def coverGauge {A D : Diagram} (hA : IsConnectedSkew A) (hD : IsConnectedSkew D) :
    PowerSeries HField :=
  uS (isConnectedSkew_rotate hD) * (uS (isConnectedSkew_rotate hA))⁻¹

/-- One positive item covers a position with a later position before its end. -/
theorem item_unique {X Y : ℕ → ℤ} {a b a' b' r : ℕ} (h : IsPositiveItem X Y a b)
    (h' : IsPositiveItem X Y a' b') (ar : a ≤ r) (rb : r < b) (ar' : a' ≤ r) (rb' : r < b') :
    a = a' ∧ b = b' := by
  have low : ∀ {a b a' b'}, IsPositiveItem X Y a b → IsPositiveItem X Y a' b' → a ≤ r → r < b →
      a' ≤ r → ¬ a < a' := by
    intro a b a' b' h h' ar rb ar' lt
    have := h.above (a' - 1) (by omega) (by omega)
    have := h'.cut
    omega
  have ea : a = a' := by
    have := low h h' ar rb ar'
    have := low h' h ar' rb' ar
    omega
  refine ⟨ea, ?_⟩
  have ha := h.lt
  have ha' := h'.lt
  by_contra ne
  rcases lt_or_gt_of_ne ne with c | c
  · have := h'.above b (by omega) c
    have := h.ret
    omega
  · have := h.above b' (by omega) c
    have := h'.ret
    omega

/-- **The covering expansion of the strict entries.**  Finitely many coverings `[a_κ, b_κ]`, with
scalars `s_κ` depending on the row alone, such that for `r < c`
`[C_A]_{rc} = ∑_{a_κ ≤ r, c ≤ b_κ} s_κ(r) g_κ[b_κ - c]`, `g_κ = U_{D_κ*} / U_{A*}`. -/
theorem cover_expansion (N : ℕ) : ∀ (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = N),
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (D : ι → Diagram)
      (cov : ∀ κ, Cover A (a κ) (b κ) (D κ)) (s : ι → ℕ → HField),
      ∀ r c, r < c → c ≤ N → kernelEntry hA hN r c
        = ∑ κ, if a κ ≤ r ∧ c ≤ b κ
            then s κ r * coeff (b κ - c) (coverGauge hA (cov κ).connected) else 0 := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro A hA hN
    classical
    set I : Finset (ℕ × ℕ) := (range N ×ˢ range N).filter
      (fun p => IsPositiveItem (wordX A) (wordY A) p.1 p.2) with hI
    have memI : ∀ p ∈ I, IsPositiveItem (wordX A) (wordY A) p.1 p.2 ∧ p.2 < span A := by
      intro p hp
      rw [hI, mem_filter, mem_product, mem_range, mem_range] at hp
      exact ⟨hp.2, by omega⟩
    have word : ∀ p : I, ∃ D, ItemOf A p.1.1 (p.1.2 - p.1.1) D := fun p =>
      exists_itemOf hA (memI _ p.2).1 (memI _ p.2).2
    choose E hE using word
    have small : ∀ p : I, p.1.2 - p.1.1 < N := by
      intro p
      have := (memI _ p.2).1.one_le
      have := (memI _ p.2).1.lt
      have := (memI _ p.2).2
      omega
    have sub := fun p : I => IH _ (small p) (E p) (hE p).connected (hE p).span_eq
    choose ι fι a b D cov s expand using sub
    let own : ∀ p : I, Cover A p.1.1 p.1.2 (E p) := fun p =>
      Cover.item (memI _ p.2).1 (memI _ p.2).2 (hE p)
    let lifted : ∀ (p : I) (κ : ι p),
        Cover A (p.1.1 + a p κ) (p.1.1 + b p κ) (D p κ) := fun p κ =>
      Cover.nest (memI _ p.2).1 (memI _ p.2).2 (hE p) (cov p κ)
    let Ω := Σ p : I, Option (ι p)
    let A' : Ω → ℕ := fun q => q.2.elim q.1.1.1 fun κ => q.1.1.1 + a q.1 κ
    let B' : Ω → ℕ := fun q => q.2.elim q.1.1.2 fun κ => q.1.1.1 + b q.1 κ
    let D' : Ω → Diagram := fun q => q.2.elim (E q.1) (D q.1)
    have cov' : ∀ q : Ω, Cover A (A' q) (B' q) (D' q) := by
      rintro ⟨p, _ | κ⟩
      · exact own p
      · exact lifted p κ
    let S : Ω → ℕ → HField := fun q r => q.2.elim
      (-(coeff (r - q.1.1.1) ((hE q.1).nu hA) * (chi (hE q.1).connected)⁻¹))
      fun κ => ∑ p ∈ range (r - q.1.1.1 + 1), coeff (r - q.1.1.1 - p) ((hE q.1).nu hA)
        * (if a q.1 κ ≤ p then s q.1 κ p else 0)
    refine ⟨Ω, inferInstance, A', B', D', cov', S, fun r c rc cN => ?_⟩
    have pos : ∀ q, 1 ≤ A' q ∧ B' q < N := by
      intro q
      have h := (cov' q).bounds
      omega
    have allzero : (∀ q, ¬ (A' q ≤ r ∧ c ≤ B' q)) → kernelEntry hA hN r c = 0 →
        kernelEntry hA hN r c = ∑ q, if A' q ≤ r ∧ c ≤ B' q
          then S q r * coeff (B' q - c) (coverGauge hA (cov' q).connected) else 0 := by
      intro h z
      rw [z]
      exact (sum_eq_zero fun q _ => ite_eq_right (h q)).symm
    rcases Nat.eq_zero_or_pos r with r0 | r0
    · refine allzero (fun q h => by have := (pos q).1; omega) ?_
      have c1 : c < N + 1 := by omega
      have h := congrFun (congrFun (kernelM_eq hA hN) ⟨r, by omega⟩) ⟨c, c1⟩
      change kernelEntry hA hN r c = _ at h
      rw [h, Matrix.neg_apply, neg_eq_zero, mul_apply]
      refine sum_eq_zero fun x _ => ?_
      rw [mul_apply, sum_eq_zero, zero_mul]
      intro y _
      by_cases y0 : y.val = 0
      · have : lM hA hN y x = 0 :=
          (isProperInv_lM hA hN).row_eq_zero (fun h => h.2 y0) x
        rw [this, mul_zero]
      · have : toep N (uS hA)⁻¹ ⟨r, by omega⟩ y = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          rw [ite_eq_right (by omega)]
        rw [this, zero_mul]
    by_cases cN' : c = N
    · refine allzero (fun q h => by have := (pos q).2; omega) ?_
      have c1 : c < N + 1 := by omega
      have h := congrFun (congrFun (kernelM_eq hA hN) ⟨r, by omega⟩) ⟨c, c1⟩
      change kernelEntry hA hN r c = _ at h
      rw [h, Matrix.neg_apply, neg_eq_zero, mul_apply]
      refine sum_eq_zero fun x _ => ?_
      by_cases xN : x.val = N
      · have : (toep N (uS hA)⁻¹ * lM hA hN) ⟨r, by omega⟩ x = 0 := by
          rw [mul_apply]
          refine sum_eq_zero fun y _ => ?_
          have : lM hA hN y x = 0 :=
            (isProperInv_lM hA hN).col_eq_zero (fun h => h.2 xN) y
          rw [this, mul_zero]
        rw [this, zero_mul]
      · have : toep N (rightUnit hA)⁻¹ x ⟨c, c1⟩ = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          have := x.isLt
          rw [ite_eq_right (by omega)]
        rw [this, mul_zero]
    by_cases cut : ∃ k, r ≤ k ∧ k < c ∧ IsCut A k
    · obtain ⟨k, k1, k2, hk⟩ := cut
      refine allzero (fun q h => (cov' q).no_cut k (by omega) (by omega) hk) ?_
      exact kernelEntry_eq_zero_of_cut hA hN hk k1 k2 cN
    obtain ⟨a0, b0, ar, cb, item, lt⟩ := exists_covering_item hA r0 rc
      (show c < span A by omega) fun k h1 h2 hk => cut ⟨k, h1, h2, hk⟩
    have p0I : (a0, b0) ∈ I := by
      rw [hI, mem_filter, mem_product, mem_range, mem_range]
      have := item.lt
      exact ⟨⟨by omega, by omega⟩, item⟩
    set p0 : I := ⟨(a0, b0), p0I⟩ with hp0
    have a1 : 1 ≤ a0 := item.one_le
    have ab : a0 < b0 := item.lt
    -- only the covering item and its nested coverings contribute
    have only : ∑ q, (if A' q ≤ r ∧ c ≤ B' q
          then S q r * coeff (B' q - c) (coverGauge hA (cov' q).connected) else 0)
        = ∑ o : Option (ι p0), if A' ⟨p0, o⟩ ≤ r ∧ c ≤ B' ⟨p0, o⟩
          then S ⟨p0, o⟩ r * coeff (B' ⟨p0, o⟩ - c) (coverGauge hA (cov' ⟨p0, o⟩).connected)
          else 0 := by
      rw [Fintype.sum_sigma]
      refine Fintype.sum_eq_single p0 fun p ne => sum_eq_zero fun o _ => ite_eq_right fun h => ?_
      have inside : p.1.1 ≤ A' ⟨p, o⟩ ∧ B' ⟨p, o⟩ ≤ p.1.2 := by
        cases o with
        | none => exact ⟨le_rfl, le_rfl⟩
        | some κ =>
          change p.1.1 ≤ p.1.1 + a p κ ∧ p.1.1 + b p κ ≤ p.1.2
          have h1 := (cov p κ).bounds
          have h2 := (hE p).span_eq
          have := (memI _ p.2).1.lt
          omega
      have := item_unique (memI _ p.2).1 item (r := r) (by omega) (by omega) ar (by omega)
      exact ne (Subtype.ext (Prod.ext this.1 this.2))
    rw [only, Fintype.sum_option]
    change _ = (if a0 ≤ r ∧ c ≤ b0
        then -(coeff (r - a0) ((hE p0).nu hA) * (chi (hE p0).connected)⁻¹)
          * coeff (b0 - c) (coverGauge hA (hE p0).connected) else 0)
      + ∑ κ : ι p0, if a0 + a p0 κ ≤ r ∧ c ≤ a0 + b p0 κ
        then (∑ p ∈ range (r - a0 + 1), coeff (r - a0 - p) ((hE p0).nu hA)
          * (if a p0 κ ≤ p then s p0 κ p else 0))
          * coeff (a0 + b p0 κ - c) (coverGauge hA (cov p0 κ).connected) else 0
    rw [ite_eq_left ⟨ar, cb⟩]
    have hw := hE p0
    change ItemOf A a0 (b0 - a0) (E p0) at hw
    change kernelEntry hA hN r c = -(coeff (r - a0) (hw.nu hA) * (chi hw.connected)⁻¹)
        * coeff (b0 - c) (coverGauge hA hw.connected)
      + ∑ κ : ι p0, if a0 + a p0 κ ≤ r ∧ c ≤ a0 + b p0 κ
        then (∑ p ∈ range (r - a0 + 1), coeff (r - a0 - p) (hw.nu hA)
          * (if a p0 κ ≤ p then s p0 κ p else 0))
          * coeff (a0 + b p0 κ - c) (coverGauge hA (cov p0 κ).connected) else 0
    set l := b0 - a0 with hl
    set x := r - a0 with hx
    set y := b0 - c with hy
    have block := hw.local_block hA hN (x := x) (y := y) (by omega) (by omega)
    rw [show a0 + x = r by omega, show a0 + l - y = c by omega] at block
    change kernelEntry hA hN r c = _ at block
    rw [block]
    have mu : coverGauge hA hw.connected = hw.mu hA := rfl
    -- the intrinsic entries, by induction
    have inner : ∀ p ∈ range (x + 1), ∀ q ∈ range (y + 1),
        ent (cM hw.connected hw.span_eq) p q
          = ∑ κ : ι p0, if a p0 κ ≤ p ∧ l - q ≤ b p0 κ
              then s p0 κ p * coeff (b p0 κ - (l - q))
                (coverGauge hw.connected (cov p0 κ).connected) else 0 := by
      intro p hp q hq
      rw [mem_range] at hp hq
      have := expand p0 p (l - q) (show p < l - q by omega) (show l - q ≤ l by omega)
      refine Eq.trans ?_ this
      change _ = ent (cM hw.connected hw.span_eq) p (l - (l - q))
      rw [show l - (l - q) = q by omega]
    have extreme : ∑ p ∈ range (x + 1), ∑ q ∈ range (y + 1),
        coeff (x - p) (hw.nu hA) * coeff (y - q) (hw.mu hA)
          * (if p = 0 ∧ q = 0 then (chi hw.connected)⁻¹ else 0)
        = coeff x (hw.nu hA) * coeff y (hw.mu hA) * (chi hw.connected)⁻¹ := by
      rw [sum_eq_single 0 (fun p _ p0' => sum_eq_zero fun q _ => by
          rw [ite_eq_right (fun h => p0' h.1), mul_zero]) (fun h => absurd (mem_range.2 (by
            omega)) h),
        sum_eq_single 0 (fun q _ q0 => by rw [ite_eq_right (fun h => q0 h.2), mul_zero])
          (fun h => absurd (mem_range.2 (by omega)) h), ite_eq_left ⟨rfl, rfl⟩,
        Nat.sub_zero, Nat.sub_zero]
    simp only [mul_sub, sum_sub_distrib]
    rw [extreme, mu, sub_eq_neg_add]
    congr 1
    · ring
    rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => by rw [inner p hp q hq]]
    simp only [mul_sum]
    rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
    refine sum_congr rfl fun κ _ => ?_
    have bnd := (cov p0 κ).bounds
    have spanE : span (E p0) = l := hw.span_eq
    set d := l - b p0 κ with hd
    -- the product of the two gauges
    have gauge : hw.mu hA * coverGauge hw.connected (cov p0 κ).connected
        = coverGauge hA (cov p0 κ).connected := by
      unfold ItemOf.mu coverGauge
      rw [mul_comm, mul_assoc, ← mul_assoc ((uS (isConnectedSkew_rotate hw.connected))⁻¹),
        PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), one_mul]
    have conv : (∑ q ∈ range (y + 1), coeff (y - q) (hw.mu hA)
          * (if l - q ≤ b p0 κ
            then coeff (b p0 κ - (l - q)) (coverGauge hw.connected (cov p0 κ).connected) else 0))
        = if c ≤ a0 + b p0 κ then coeff (a0 + b p0 κ - c) (coverGauge hA (cov p0 κ).connected)
          else 0 := by
      have cond : ∀ q ∈ range (y + 1), (l - q ≤ b p0 κ ↔ d ≤ q) := fun q hq => by
        rw [mem_range] at hq
        omega
      split_ifs with h
      swap
      · refine sum_eq_zero fun q hq => ?_
        have := mem_range.1 hq
        rw [ite_eq_right (by omega), mul_zero]
      have dy : d ≤ y := by omega
      rw [← gauge, mul_comm (hw.mu hA), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        show a0 + b p0 κ - c = y - d by omega, show y + 1 = d + (y - d + 1) by omega,
        sum_range_add, sum_eq_zero, zero_add]
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [ite_eq_left (by omega), mul_comm, show b p0 κ - (l - (d + k)) = k by omega,
          show y - (d + k) = y - d - k by omega]
      · intro q hq
        rw [mem_range] at hq
        rw [ite_eq_right (by omega), mul_zero]
    have split : ∑ p ∈ range (x + 1), ∑ q ∈ range (y + 1),
          coeff (x - p) (hw.nu hA) * coeff (y - q) (hw.mu hA)
            * (if a p0 κ ≤ p ∧ l - q ≤ b p0 κ
              then s p0 κ p * coeff (b p0 κ - (l - q))
                (coverGauge hw.connected (cov p0 κ).connected) else 0)
        = (∑ p ∈ range (x + 1), coeff (x - p) (hw.nu hA)
            * (if a p0 κ ≤ p then s p0 κ p else 0))
          * ∑ q ∈ range (y + 1), coeff (y - q) (hw.mu hA)
            * (if l - q ≤ b p0 κ
              then coeff (b p0 κ - (l - q)) (coverGauge hw.connected (cov p0 κ).connected)
              else 0) := by
      rw [sum_mul_sum]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      by_cases h1 : a p0 κ ≤ p <;> by_cases h2 : l - q ≤ b p0 κ
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
        ring
      · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
        ring
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]
        ring
      · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]
        ring
    rw [split, conv]
    by_cases h1 : a0 + a p0 κ ≤ r
    · by_cases h2 : c ≤ a0 + b p0 κ
      · rw [ite_eq_left h2, ite_eq_left (show a0 + a p0 κ ≤ r ∧ c ≤ a0 + b p0 κ from ⟨h1, h2⟩)]
      · rw [ite_eq_right h2, mul_zero,
          ite_eq_right (show ¬(a0 + a p0 κ ≤ r ∧ c ≤ a0 + b p0 κ) from fun h => h2 h.2)]
    · have none : ∑ p ∈ range (x + 1), coeff (x - p) (hw.nu hA)
          * (if a p0 κ ≤ p then s p0 κ p else 0) = 0 := by
        refine sum_eq_zero fun p hp => ?_
        rw [mem_range] at hp
        rw [ite_eq_right (by omega), mul_zero]
      rw [none, zero_mul, ite_eq_right (show ¬(a0 + a p0 κ ≤ r ∧ c ≤ a0 + b p0 κ)
        from fun h => h1 h.1)]

end SkewExistenceAyb.DescLoad
