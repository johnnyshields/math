/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.OpposedSystem
import SkewExistenceAyb.Grids.Doubling

/-!
# `eq:four-static` and the opposed selected series on actual signals

`subsec:phase-coordinates`.

* `four_static`: if the ratio `U_B / U_A` is a series `b (z ^ f)` through the span (which
  `lem:port-quotient` gives on a common template), then phase by phase the signals of `B` are `b`
  times those of `A`, and the signals of `A^*` are `b` times those of `B^*`.
* `selected_cross`: for a word whose slots outside `sel` are constant, only the selected products
  remain in the difference `U_A V_{A^*} - V_A U_{A^*} = 0`, by complemented reflection.
* `opposed_selected`: with two selected slots and first selected series `G₁`, the second `K G₁`,
  the opposed series satisfy `H₁ = ∓ K H₂`: they are `1, ±K` in the interchanged order.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction

variable {f : ℕ}

/-- The phases of a product by a series in `T = z ^ f`. -/
theorem coeff_phase_expand_mul (hf : f ≠ 0) (b W : HField⟦X⟧) {r : ℕ}
    (hr : r < f) (a : ℕ) :
    coeff a (phase f (expand f hf b * W) r) = coeff a (b * phase f W r) := by
  have f0 : 0 < f := Nat.pos_of_ne_zero hf
  have e : (a * f + r) / f = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ f0, Nat.div_eq_of_lt hr, Nat.zero_add]
  rw [coeff_phase, coeff_expand_mul_sum hf, e, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have : j * f ≤ a * f := Nat.mul_le_mul_right f (by omega)
  rw [coeff_phase, Nat.sub_mul, Nat.sub_add_comm this]

/-- **`eq:four-static`.**  Through the span, each phase of each signal of `B` is `b(T)` times that
of `A`, and each phase of each signal of `A^*` is `b(T)` times that of `B^*`. -/
theorem four_static {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) (hf : f ≠ 0) (b : HField⟦X⟧)
    (hb : ∀ k ≤ span A, uA hB k = coeff k (expand f hf b * PowerSeries.mk (uA hA))) :
    ∀ r < f, ∀ a, a * f + r ≤ span A →
      coeff a (phase f (PowerSeries.mk (uA hB)) r) = coeff a (b * phase f (PowerSeries.mk (uA hA))
          r) ∧
      coeff a (phase f (PowerSeries.mk (vA hB)) r) = coeff a (b * phase f (PowerSeries.mk (vA hA))
          r) ∧
      coeff a (phase f (PowerSeries.mk (uA (isConnectedSkew_rotate hA))) r)
        = coeff a (b * phase f (PowerSeries.mk (uA (isConnectedSkew_rotate hB))) r) ∧
      coeff a (phase f (PowerSeries.mk (vA (isConnectedSkew_rotate hA))) r)
        = coeff a (b * phase f (PowerSeries.mk (vA (isConnectedSkew_rotate hB))) r) := by
  intro r hr a ha
  set N := span A with hN
  set E := expand f hf b with hE
  -- series agreeing through the span have the same phases there
  have cong : ∀ F G : HField⟦X⟧, (∀ k ≤ N, coeff k F = coeff k (E * G)) →
      coeff a (phase f F r) = coeff a (b * phase f G r) := by
    intro F G h
    rw [← coeff_phase_expand_mul hf b G hr, coeff_phase, coeff_phase, h _ ha]
  have mulcong : ∀ F G H : HField⟦X⟧, (∀ k ≤ N, coeff k F = coeff k G) →
      ∀ k ≤ N, coeff k (H * F) = coeff k (H * G) := by
    intro F G H h k hk
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [h p.2 (by omega)]
  have hU : ∀ k ≤ N, coeff k (PowerSeries.mk (uA hB)) = coeff k (E * PowerSeries.mk (uA hA)) := fun
      k hk => by
    rw [coeff_mk]
    exact hb k hk
  have ratioE : ∀ k ≤ N, coeff k (ratio hA hB) = coeff k E := by
    intro k hk
    have inv : PowerSeries.mk (uA hA) * (PowerSeries.mk (uA hA))⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
    have h1 := mulcong _ _ (PowerSeries.mk (uA hA))⁻¹ hU k hk
    rw [ratio, mul_comm, h1, mul_comm E, ← mul_assoc, mul_comm _ (PowerSeries.mk (uA hA)), inv,
        one_mul]
  have hR : ∀ k ≤ N, coeff k (PowerSeries.mk (uA (isConnectedSkew_rotate hA)))
      = coeff k (E * PowerSeries.mk (uA (isConnectedSkew_rotate hB))) := by
    intro k hk
    set a' := PowerSeries.mk (uA (isConnectedSkew_rotate hA)) with ha'
    set b' := PowerSeries.mk (uA (isConnectedSkew_rotate hB)) with hb'
    have inv : b'⁻¹ * b' = 1 := PowerSeries.inv_mul_cancel _ (by
      rw [hb', constantCoeff_mk, uA_zero]; exact one_ne_zero)
    have h2 : ∀ j ≤ N, coeff j (a' * b'⁻¹) = coeff j E := fun j hj => by
      rw [← ratioE j hj]
      exact (paired_ratio hA hB co hj).symm
    have h3 := mulcong _ _ b' h2 k hk
    rwa [show b' * (a' * b'⁻¹) = a' by rw [mul_left_comm, mul_comm b', inv, mul_one],
      mul_comm b'] at h3
  have hV : ∀ {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D),
      (∀ k ≤ N, coeff k (PowerSeries.mk (uA hD)) = coeff k (E * PowerSeries.mk (uA hC))) →
      ∀ k ≤ N, coeff k (PowerSeries.mk (vA hD)) = coeff k (E * PowerSeries.mk (vA hC)) := by
    intro C D hC hD h k hk
    rw [mk_vA_eq, mk_vA_eq, mulcong _ _ _ h k hk, mul_left_comm]
  exact ⟨cong _ _ hU, cong _ _ (hV hA hB hU), cong _ _ hR,
    cong _ _ (hV (isConnectedSkew_rotate hB) (isConnectedSkew_rotate hA) hR)⟩

/-! ### Complemented reflection -/

/-- The direct signal of the label `l`: the first signal for `Y`, the second for `X`. -/
noncomputable def signal {A : Diagram} (hA : IsConnectedSkew A) : Label → ℕ → HField
  | .Y => uA hA
  | .X => vA hA

theorem signal_zero {A : Diagram} (hA : IsConnectedSkew A) (l : Label) : signal hA l 0 = 1 := by
  cases l
  exacts [vA_zero hA, uA_zero hA]

/-- Below the span a signal is supported on the positions of its label. -/
theorem bit_of_signal_ne {A : Diagram} (hA : IsConnectedSkew A) {l : Label} {k : ℕ}
    (hk : k < span A) (h : signal hA l k ≠ 0) : bit A l k = 1 := by
  have cw := closedWord_wordX_wordY hA
  cases l
  · have : wordX A k = 0 := by
      refine (cw.binary_le hk.le).1.resolve_right fun c => h ?_
      exact vA_test hA (mem_filter.2 ⟨mem_range.2 (by omega), c⟩) (by omega)
    simp [bit, SkewRestorationClock.Words.support, this]
  · have : k ∈ boundaryY A := (uA_ne_zero_iff hA).1 h
    simpa [bit, SkewRestorationClock.Words.support] using (mem_filter.1 this).2

/-- The labeled slot `(l, r)` is constant on the word. -/
def FixedSlot (A : Diagram) (f : ℕ) (l : Label) (r : ℕ) : Prop :=
  ∃ c : ℤ, ∀ k ≤ span A, k % f = r → bit A l k = c

/-- **Complemented reflection**: at the phase of the span, a fixed slot contributes nothing to the
cross product of the direct signal and the opposed signal of the other label, apart from the two
heads. -/
theorem term_fixed {A : Diagram} (hA : IsConnectedSkew A) {L v a : ℕ} (sA : span A = L * f + v)
    (ha : a ≤ L) {l : Label} {i : ℕ} (hi : i ≤ a * f + v) (hs : FixedSlot A f l (i % f)) :
    signal hA l i * signal (isConnectedSkew_rotate hA) l.swap (a * f + v - i)
      = if a * f + v = span A ∧ i = (if l = .Y then 0 else span A) then chi hA else 0 := by
  have hA' := isConnectedSkew_rotate hA
  have sr : span (rotate A) = span A := span_rotate
  have le : a * f + v ≤ span A := by
    rw [sA]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right f ha) v
  have chi' : vA hA' (span A) = chi hA := by rw [← sr, vA_span, chi_rotate]
  have N0 : 0 < span A := (closedWord_wordX_wordY hA).pos
  -- the generic position: both signals nonzero is impossible
  have zero : i < span A → a * f + v - i < span A →
      signal hA l i * signal hA' l.swap (a * f + v - i) = 0 := by
    intro h1 h2
    by_contra c
    obtain ⟨c1, c2⟩ := mul_ne_zero_iff.1 c
    have b1 := bit_of_signal_ne hA h1 c1
    have b2 := bit_of_signal_ne hA' (sr.symm ▸ h2) c2
    rw [bit_rotate hA (by omega), Label.swap_swap] at b2
    have e : span A - (a * f + v - i) = i + (L - a) * f := by
      have : a * f ≤ L * f := Nat.mul_le_mul_right f ha
      rw [Nat.sub_mul]
      omega
    obtain ⟨c, hc⟩ := hs
    rw [e, hc _ (by omega) (Nat.add_mul_mod_self_right _ _ _)] at b2
    rw [hc i (by omega) rfl] at b1
    omega
  cases l
  · -- the label `X`
    simp only [Label.swap, reduceCtorEq, ↓reduceIte]
    rcases (show i < span A ∨ i = span A by omega) with h1 | h1
    · rw [ite_eq_right (by omega)]
      rcases (show a * f + v - i < span A ∨ a * f + v - i = span A by omega) with h2 | h2
      · exact zero h1 h2
      change _ * uA hA' (a * f + v - i) = 0
      rw [h2, uA_of_le hA' (sr ▸ le_rfl), mul_zero]
    have h2 : a * f + v - i = 0 := by omega
    rw [ite_eq_left ⟨by omega, h1⟩, h2]
    change vA hA i * uA hA' 0 = chi hA
    rw [uA_zero, mul_one, h1, vA_span]
  · simp only [Label.swap, ↓reduceIte]
    rcases (show i < span A ∨ i = span A by omega) with h1 | h1
    swap
    · rw [ite_eq_right (by omega)]
      change uA hA i * _ = 0
      rw [h1, uA_of_le hA le_rfl, zero_mul]
    rcases (show a * f + v - i < span A ∨ a * f + v - i = span A by omega) with h2 | h2
    · rw [ite_eq_right (by omega)]
      exact zero h1 h2
    have i0 : i = 0 := by omega
    rw [ite_eq_left ⟨by omega, i0⟩, h2, i0]
    change uA hA 0 * vA hA' (span A) = chi hA
    rw [uA_zero, one_mul, chi']

/-- The two cross products agree: `U_A V_{A^*} = V_A U_{A^*}`. -/
theorem sum_cross {A : Diagram} (hA : IsConnectedSkew A) (n : ℕ) :
    ∑ i ∈ range (n + 1), signal hA .Y i * signal (isConnectedSkew_rotate hA) .X (n - i)
      = ∑ i ∈ range (n + 1), signal hA .X i * signal (isConnectedSkew_rotate hA) .Y (n - i) := by
  have hA' := isConnectedSkew_rotate hA
  have e : PowerSeries.mk (uA hA) * PowerSeries.mk (vA hA') = PowerSeries.mk (vA hA) *
      PowerSeries.mk (uA hA') := by
    rw [mk_vA_eq, mk_vA_eq]
    ring
  have := congrArg (coeff n) e
  simpa only [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, signal] using this

/-- **Only the selected products remain.**  Let the slots outside `sel` be constant.  At the phase
of the span and every age `a` below the top one the selected products of the two cross products
agree.  At the top age the two heads `χ_A` of the slots `(Y, 0)` and `(X, v)` enter, unless both
are fixed or both selected. -/
theorem selected_cross {A : Diagram} (hA : IsConnectedSkew A) {L v a : ℕ}
    (sA : span A = L * f + v) (hv : v < f) (ha : a ≤ L) (sel : Label → ℕ → Prop)
    [∀ l r, Decidable (sel l r)] (fixed : ∀ l r, r < f → ¬sel l r → FixedSlot A f l r)
    (top : a < L ∨ (sel .Y 0 ↔ sel .X v)) :
    (∑ i ∈ range (a * f + v + 1) with sel .Y (i % f),
        signal hA .Y i * signal (isConnectedSkew_rotate hA) .X (a * f + v - i))
      = ∑ i ∈ range (a * f + v + 1) with sel .X (i % f),
          signal hA .X i * signal (isConnectedSkew_rotate hA) .Y (a * f + v - i) := by
  have f0 : 0 < f := by omega
  set n := a * f + v with hn
  have split : ∀ l : Label,
      ∑ i ∈ range (n + 1), signal hA l i * signal (isConnectedSkew_rotate hA) l.swap (n - i)
        = (∑ i ∈ range (n + 1) with sel l (i % f),
            signal hA l i * signal (isConnectedSkew_rotate hA) l.swap (n - i))
          + if n = span A ∧ ¬sel l (if l = .Y then 0 else v) then chi hA else 0 := by
    intro l
    rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun i => sel l (i % f))]
    congr 1
    have key : ∀ i ∈ (range (n + 1)).filter (fun i => ¬sel l (i % f)),
        signal hA l i * signal (isConnectedSkew_rotate hA) l.swap (n - i)
          = if i = (if l = .Y then 0 else span A) then (if n = span A then chi hA else 0)
            else 0 := by
      intro i hi
      rw [mem_filter, mem_range] at hi
      rw [term_fixed hA sA ha (by omega) (fixed l _ (Nat.mod_lt _ f0) hi.2), ite_and]
      split_ifs <;> rfl
    rw [sum_congr rfl key, sum_ite_eq']
    by_cases c : n = span A
    · have Nv : span A % f = v := by
        rw [sA, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
      rw [ite_eq_left c]
      refine if_congr ?_ rfl rfl
      rw [mem_filter, mem_range]
      cases l <;> simp only [reduceCtorEq, ↓reduceIte, Nat.zero_mod, Nv]
      · exact ⟨fun h => ⟨c, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      · exact ⟨fun h => ⟨c, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    · simp [c]
  have h := sum_cross hA n
  have sY := split .Y
  have sX := split .X
  simp only [Label.swap, reduceCtorEq, ↓reduceIte] at sY sX
  rw [sY, sX] at h
  have same : (if n = span A ∧ ¬sel .Y 0 then chi hA else 0)
      = if n = span A ∧ ¬sel .X v then chi hA else 0 := by
    rcases top with t | t
    · have : (a + 1) * f ≤ L * f := Nat.mul_le_mul_right f t
      rw [add_mul, one_mul] at this
      have : n ≠ span A := by omega
      simp [this]
    · simp only [t]
  rw [same] at h
  exact add_right_cancel h

/-! ### The two selected series -/

/-- The phase of the opposed signal which pairs with the direct slot `(l, r)`, `r ≤ v`. -/
noncomputable def opposedSeries {A : Diagram} (hA : IsConnectedSkew A) (f v : ℕ) (l : Label)
    (r : ℕ) : HField⟦X⟧ :=
  phase f (PowerSeries.mk (signal (isConnectedSkew_rotate hA) l.swap)) (v - r)

/-- A direct slot at a phase `r ≤ v` contributes the product of its series with its opposed one. -/
theorem sum_slot {A : Diagram} (hA : IsConnectedSkew A) {v a r : ℕ} (hv : v < f) (hr : r ≤ v)
    (l : Label) :
    ∑ i ∈ range (a * f + v + 1) with i % f = r,
        signal hA l i * signal (isConnectedSkew_rotate hA) l.swap (a * f + v - i)
      = coeff a (phase f (PowerSeries.mk (signal hA l)) r * opposedSeries hA f v l r) := by
  have f0 : 0 < f := by omega
  have rf : r < f := by omega
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have img : (range (a * f + v + 1)).filter (fun i => i % f = r)
      = (range (a + 1)).image (fun t => t * f + r) := by
    ext i
    rw [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hi, hm⟩
      have e : i / f * f + r = i := hm ▸ Nat.div_add_mod' i f
      refine ⟨i / f, mem_range.2 ?_, e⟩
      by_contra c
      have : (a + 1) * f ≤ i / f * f := Nat.mul_le_mul_right f (by omega)
      rw [add_mul, one_mul] at this
      omega
    · rintro ⟨t, ht, rfl⟩
      rw [mem_range] at ht
      have : t * f ≤ a * f := Nat.mul_le_mul_right f (by omega)
      refine ⟨by omega, ?_⟩
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rf]
  rw [img, sum_image fun x _ y _ e => Nat.eq_of_mul_eq_mul_right f0 (by omega)]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  have : t * f ≤ a * f := Nat.mul_le_mul_right f (by omega)
  rw [coeff_phase, opposedSeries, coeff_phase, coeff_mk, coeff_mk, Nat.sub_mul]
  congr 2
  omega

/-- The sign of a label in the difference of the two cross products. -/
noncomputable def labelSign : Label → HField⟦X⟧
  | .Y => 1
  | .X => -1

/-- **The opposed selected series are `1, ±K` in the interchanged order.**  Let exactly the two
slots `(l₁, r₁) ≠ (l₂, r₂)`, `r₁, r₂ ≤ v`, be selected, with series `G₁`, `G₂ = K G₁`, `G₁` having a
nonzero head.  Then the opposed series `H₁`, `H₂` of the two slots satisfy
`H₁ = -(ε₁ ε₂) K H₂` modulo `T ^ L`, with `ε = 1` on the label `Y` and `-1` on the label `X`. -/
theorem opposed_selected {A : Diagram} (hA : IsConnectedSkew A) {L v r₁ r₂ : ℕ} {l₁ l₂ : Label}
    (sA : span A = L * f + v) (hv : v < f) (h1 : r₁ ≤ v) (h2 : r₂ ≤ v)
    (ne : (l₁, r₁) ≠ (l₂, r₂))
    (fixed : ∀ l r, r < f → (l, r) ≠ (l₁, r₁) → (l, r) ≠ (l₂, r₂) → FixedSlot A f l r)
    {K : HField⟦X⟧} (hK : phase f (PowerSeries.mk (signal hA l₂)) r₂ = K * phase f (PowerSeries.mk
        (signal hA l₁)) r₁)
    (head : signal hA l₁ r₁ ≠ 0) :
    (X : HField⟦X⟧) ^ L ∣ opposedSeries hA f v l₁ r₁
      + labelSign l₁ * labelSign l₂ * K * opposedSeries hA f v l₂ r₂ := by
  classical
  set G₁ := phase f (PowerSeries.mk (signal hA l₁)) r₁ with hG
  set G₂ := phase f (PowerSeries.mk (signal hA l₂)) r₂ with hG₂
  set H₁ := opposedSeries hA f v l₁ r₁
  set H₂ := opposedSeries hA f v l₂ r₂
  have total : ∀ a < L,
      coeff a (labelSign l₁ * (G₁ * H₁) + labelSign l₂ * (G₂ * H₂)) = 0 := by
    intro a ha
    set sel : Label → ℕ → Prop := fun l r => (l, r) = (l₁, r₁) ∨ (l, r) = (l₂, r₂) with hsel
    have h := selected_cross hA sA hv ha.le sel
      (fun l r hr h => fixed l r hr (fun c => h (.inl c)) (fun c => h (.inr c))) (.inl ha)
    set t : Label → ℕ → HField := fun l i =>
      signal hA l i * signal (isConnectedSkew_rotate hA) l.swap (a * f + v - i) with ht
    have one : ∀ (l : Label) (r : ℕ), r ≤ v →
        ∑ i ∈ range (a * f + v + 1) with i % f = r, t l i
          = coeff a (phase f (PowerSeries.mk (signal hA l)) r * opposedSeries hA f v l r) :=
      fun l r hr => sum_slot hA hv hr l
    have dec : ∀ l : Label, ∑ i ∈ range (a * f + v + 1) with sel l (i % f), t l i
        = (if l = l₁ then coeff a (G₁ * H₁) else 0) + if l = l₂ then coeff a (G₂ * H₂) else 0 := by
      intro l
      have part : ∀ (l' : Label) (r : ℕ), r ≤ v →
          ∑ i ∈ range (a * f + v + 1) with (l, i % f) = (l', r), t l i
            = if l = l' then coeff a (phase f (PowerSeries.mk (signal hA l')) r * opposedSeries hA
                f v l' r)
              else 0 := by
        intro l' r hr
        split_ifs with c
        · subst c
          rw [← one l r hr]
          exact sum_congr (by simp) fun _ _ => rfl
        · exact sum_eq_zero fun i hi => (c (Prod.ext_iff.1 (mem_filter.1 hi).2).1).elim
      rw [← part l₁ r₁ h1, ← part l₂ r₂ h2, ← sum_union, ← filter_or]
      refine disjoint_filter.2 fun i _ e1 e2 => ne ?_
      rw [← e1, ← e2]
    have hX : (∑ i ∈ range (a * f + v + 1) with sel .Y (i % f), t .Y i)
        = ∑ i ∈ range (a * f + v + 1) with sel .X (i % f), t .X i := h
    rw [dec, dec] at hX
    rw [map_add]
    cases l₁ <;> cases l₂ <;>
      simp only [labelSign, reduceCtorEq, ↓reduceIte, add_zero, zero_add, one_mul, neg_one_mul,
        map_neg] at hX ⊢ <;> linear_combination hX
  have dvd : (X : HField⟦X⟧) ^ L ∣ labelSign l₁ * (G₁ * H₁) + labelSign l₂ * (G₂ * H₂) :=
    X_pow_dvd_iff.2 total
  have unit : G₁ * G₁⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [← coeff_zero_eq_constantCoeff_apply, hG, coeff_phase, zero_mul, zero_add, coeff_mk]
    exact head)
  have sq : labelSign l₁ * labelSign l₁ = 1 := by cases l₁ <;> simp [labelSign]
  have e : H₁ + labelSign l₁ * labelSign l₂ * K * H₂
      = (labelSign l₁ * G₁⁻¹) * (labelSign l₁ * (G₁ * H₁) + labelSign l₂ * (G₂ * H₂)) := by
    rw [hK]
    linear_combination (-(H₁ * G₁ * G₁⁻¹) - 0) * sq + (-H₁) * unit
      + (-(labelSign l₁ * labelSign l₂ * K * H₂)) * unit
  rw [e]
  exact dvd.mul_left _

end SkewExistenceAyb.PhaseCoords
