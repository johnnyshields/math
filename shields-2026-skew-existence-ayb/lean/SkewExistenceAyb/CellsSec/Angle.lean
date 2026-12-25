/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellsSec.Cycle
import SkewExistenceAyb.Slab.Substitution

/-!
# The first angular offset on a center

`eq:center-translate` and the paragraph after it (`sec:centers`): the translated differences of
the rows `P_v` against `T = θ ^ f` force the first offset of `T` onto the grid of the leading
cycle, hence `θ ≡ 1` there.  The equation `eq:center-translate` is a hypothesis.

Positions run over a finite cyclic group `M`; `π : M →+ G` reads the class modulo the least
period `g` of the leading cycle, and `s` is the pitch `f`, with `π s = 0`.
-/

namespace SkewExistenceAyb.CellsSec

open Finset PowerSeries SkewExistenceAyb.Slab

variable {M G K : Type*} [AddCommGroup M] [Finite M] [AddCommGroup G] [Field K] [CharZero K]

/-- The left side of `eq:center-translate`, `∑_{j ≤ v} T[j] (P_{v-j}(x + f + j) - P_{v-j}(x))`,
with the unit position `e`. -/
def translateSum (T : ℕ → K) (P : ℕ → M → K) (e s : M) (v : ℕ) (x : M) : K :=
  ∑ j ∈ range (v + 1), T j * (P (v - j) (x + s + j • e) - P (v - j) x)

/-- **The increments of the leading cycle.**  Let `i` be an offset of `T` with all earlier
positive coefficients zero, and suppose `eq:center-translate` holds at grade `i` on the class
`c`.  Then `T i (B (c + i) - B c) = 0`, where `P 0 = B ∘ π`. -/
theorem mul_increment_eq_zero (π : M →+ G) (hπ : Function.Surjective π) (e s : M)
    (hs : π s = 0) (T : ℕ → K) (P : ℕ → M → K) (B : G → K) (hP : ∀ x, P 0 x = B (π x))
    (hT0 : T 0 = 1) {i : ℕ} (hi : 0 < i) (hlow : ∀ j, 0 < j → j < i → T j = 0) (c : G)
    (heq : ∀ x, π x = c → translateSum T P e s i x = 0) :
    T i * (B (c + i • π e) - B c) = 0 := by
  classical
  have := Fintype.ofFinite M
  have hsum : ∀ x, translateSum T P e s i x
      = (P i (x + s) - P i x) + T i * (P 0 (x + s + i • e) - P 0 x) := by
    intro x
    unfold translateSum
    rw [sum_range_succ, Nat.sub_self]
    congr 1
    rw [sum_eq_single 0]
    · rw [hT0, one_mul, Nat.sub_zero, zero_nsmul, add_zero]
    · intro j hj hj0
      rw [hlow j (Nat.pos_of_ne_zero hj0) (mem_range.mp hj), zero_mul]
    · exact fun h => absurd (mem_range.mpr hi) h
  set S := univ.filter fun x : M => π x = c with hS
  have htr : ∑ x ∈ S, P i (x + s) = ∑ x ∈ S, P i x := by
    refine sum_equiv (Equiv.addRight s) (fun x => ?_) (fun x _ => rfl)
    simp [hS, hs]
  have h0 : ∑ x ∈ S, translateSum T P e s i x = 0 :=
    sum_eq_zero fun x hx => heq x (by simpa [hS] using hx)
  have h1 : ∀ x ∈ S, T i * (P 0 (x + s + i • e) - P 0 x) = T i * (B (c + i • π e) - B c) := by
    intro x hx
    have hx' : π x = c := by simpa [hS] using hx
    rw [hP, hP, map_add, map_add, map_nsmul, hs, add_zero, hx']
  simp only [hsum] at h0
  rw [sum_add_distrib, sum_sub_distrib, htr, sub_self, zero_add, sum_congr rfl h1,
    sum_const, nsmul_eq_mul] at h0
  have hne : S.card ≠ 0 := by
    obtain ⟨x, hx⟩ := hπ c
    exact card_ne_zero.mpr ⟨x, by simpa [hS] using hx⟩
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hne)

/-- **The first offset lies on the grid**, one class omitted: `eq:center-translate` on the
classes `c ≠ -i` of a primitive leading cycle forces `T i = 0` unless `i` is zero in the cycle.
The omitted increment is restored by summing around the cycle. -/
theorem offset_eq_zero [Finite G] (π : M →+ G) (hπ : Function.Surjective π) (e s : M)
    (hs : π s = 0) (T : ℕ → K) (P : ℕ → M → K) {B : G → K} (hB : Primitive B)
    (hP : ∀ x, P 0 x = B (π x)) (hT0 : T 0 = 1) {i : ℕ} (hi : 0 < i)
    (hlow : ∀ j, 0 < j → j < i → T j = 0) (hig : i • π e ≠ 0)
    (heq : ∀ x, π x + i • π e ≠ 0 → translateSum T P e s i x = 0) : T i = 0 := by
  classical
  have := Fintype.ofFinite G
  by_contra hTi
  set t := i • π e
  have hstep : ∀ c, c ≠ -t → B (c + t) = B c := by
    intro c hc
    have h := mul_increment_eq_zero π hπ e s hs T P B hP hT0 hi hlow c fun x hx => by
      refine heq x fun h => hc ?_
      rw [hx] at h
      exact eq_neg_of_add_eq_zero_left h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hTi)
  refine hig (hB t fun c => ?_)
  by_cases hc : c = -t
  swap
  · exact hstep c hc
  have hsum : ∑ x, (B (x + t) - B x) = 0 := by
    have e : ∑ x, B (x + t) = ∑ x, B x := Equiv.sum_comp (Equiv.addRight t) B
    rw [sum_sub_distrib, e, sub_self]
  rw [sum_eq_single (-t) (fun x _ hx => by rw [hstep x hx, sub_self])
    (fun h => absurd (mem_univ _) h)] at hsum
  rw [hc]
  exact sub_eq_zero.mp hsum

/-- **The first offset lies on the grid**, the centered omission: `B` odd about zero and the two
classes `c = 0, -i` omitted. -/
theorem offset_eq_zero_centered [Finite G] (π : M →+ G) (hπ : Function.Surjective π) (e s : M)
    (hs : π s = 0) (T : ℕ → K) (P : ℕ → M → K) {B : G → K} (hB : Primitive B)
    (hodd : ∀ x, B (-x) = -B x) (hP : ∀ x, P 0 x = B (π x)) (hT0 : T 0 = 1) {i : ℕ}
    (hi : 0 < i) (hlow : ∀ j, 0 < j → j < i → T j = 0) (hig : i • π e ≠ 0)
    (heq : ∀ x, π x ≠ 0 → π x + i • π e ≠ 0 → translateSum T P e s i x = 0) : T i = 0 := by
  by_contra hTi
  refine hig (eq_zero_of_centered hB hodd fun c hc0 hc => ?_)
  have h := mul_increment_eq_zero π hπ e s hs T P B hP hT0 hi hlow c fun x hx => by
    refine heq x (hx ▸ hc0) fun h => hc ?_
    rw [hx] at h
    exact eq_neg_of_add_eq_zero_left h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hTi)

/-- **From `T = θ ^ f` to `θ`.**  If `θ(0) = 1`, `f ≠ 0` and the positive coefficients of
`θ ^ f` below `u` vanish, then `θ ≡ 1` below `z ^ u`. -/
theorem oneBelow_of_pow {θ : K⟦X⟧} (hθ : constantCoeff θ = 1) {f u : ℕ} (hf : f ≠ 0)
    (h : ∀ j, 0 < j → j < u → coeff j (θ ^ f) = 0) : OneBelow u θ := by
  refine ⟨hθ, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hnu
    have hbelow : OneBelow n θ := ⟨hθ, fun m hm hmn => ih m hmn hm (hmn.trans hnu)⟩
    have e := (coeff_pow_of_oneBelow hn hbelow f).2
    rw [h n hn hnu] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr hf)

/-- **The angle below a step of the grid.**  If `eq:center-translate` holds at every grade
`0 < v < u` off the class `-v`, and no `0 < v < u` is zero in the cycle, then `θ ≡ 1` below
`z ^ u`, where `T = θ ^ f`. -/
theorem angle_oneBelow [Finite G] (π : M →+ G) (hπ : Function.Surjective π) (e s : M)
    (hs : π s = 0) (P : ℕ → M → K) {B : G → K} (hB : Primitive B)
    (hP : ∀ x, P 0 x = B (π x)) {θ : K⟦X⟧} (hθ : constantCoeff θ = 1) {f u : ℕ} (hf : f ≠ 0)
    (hu : ∀ v, 0 < v → v < u → v • π e ≠ 0)
    (heq : ∀ v, 0 < v → v < u → ∀ x, π x + v • π e ≠ 0 →
      translateSum (fun j => coeff j (θ ^ f)) P e s v x = 0) : OneBelow u θ := by
  refine oneBelow_of_pow hθ hf fun j => ?_
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hju
    exact offset_eq_zero π hπ e s hs (fun j => coeff j (θ ^ f)) P hB hP
      (by rw [coeff_zero_eq_constantCoeff_apply, map_pow, hθ, one_pow]) hj
      (fun m hm hmj => ih m hmj hm (hmj.trans hju)) (hu j hj hju) (heq j hj hju)

/-! ## Non-vacuity -/

/-- The hypotheses of `angle_oneBelow` hold on `ℤ/3` with `θ = 1`, the cycle `oddThree` and all
rows equal to it. -/
theorem angle_witness : OneBelow 3 (1 : ℚ⟦X⟧) := by
  refine angle_oneBelow (AddMonoidHom.id (ZMod 3)) Function.surjective_id 1 0 (map_zero _)
    (fun _ => oddThree) (B := oddThree) oddThree_spec.1 (fun _ => rfl) (map_one _) (f := 1)
    one_ne_zero (fun v hv hv3 => ?_) (fun v hv _ x _ => ?_)
  · interval_cases v <;> decide
  · refine sum_eq_zero fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · change coeff j ((1 : ℚ⟦X⟧) ^ 1) * _ = 0
      rw [one_pow, coeff_one, ite_eq_right hj0.ne', zero_mul]

end SkewExistenceAyb.CellsSec
