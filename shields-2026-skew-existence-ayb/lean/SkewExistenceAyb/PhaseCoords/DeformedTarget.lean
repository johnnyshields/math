/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.SortRegular

/-!
# The deformed target of a sort, and regularity of the multiplier

`subsec:reverse-sort`: under the substitution `(x_I, x_J) ↦ (ε x_I, x_J + x_I)` the deformed target
is not supported on the sorted word while `ε ≠ 0`.  An entry outside the sorted support is `ε`
times a partner entry (or zero), and so is the value of a test outside the sorted tests.  These
relations determine the deformed target, the square system being that of the sorted word at
`ε = 0`.  So it is defined over the local ring and agrees with every solution over an extension;
its value at `ε = 0` is the signal of the sorted word, the multiplier is regular there, and its
value is the actual ratio of the sorted pair.  Grid vanishing of the multiplier passes to the limit.

The heat over `R`, the deformed source signal and the partners are data here.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids

variable {R S : Type} [CommRing R] [CommRing S]

/-- The perturbed proper equations of the sorted target `E`: outside its support an entry is
`lam k` times the entry at `ρ k`, and on its proper tests the heat value is `mu k` times the heat
value at `σ k`. -/
structure IsDeformed (h : ℕ → R) (E : Diagram) (lam mu : ℕ → R) (ρ σ : ℕ → ℕ) (w : ℕ → R) :
    Prop where
  head : w 0 = 1
  top : ∀ k, span E ≤ k → w k = 0
  support : ∀ k, 0 < k → k < span E → k ∉ boundaryY E → w k = lam k * w (ρ k)
  test : ∀ k ∈ boundaryX E, k ≠ span E →
    ∑ j ∈ range (k + 1), h (k - j) * w j = mu k * ∑ j ∈ range (σ k + 1), h (σ k - j) * w j

theorem IsDeformed.map {h : ℕ → R} {E : Diagram} {lam mu : ℕ → R} {ρ σ : ℕ → ℕ} {w : ℕ → R}
    (hw : IsDeformed h E lam mu ρ σ w) (ι : R →+* S) :
    IsDeformed (ι ∘ h) E (ι ∘ lam) (ι ∘ mu) ρ σ (ι ∘ w) where
  head := by simp [hw.head]
  top k hk := by simp [hw.top k hk]
  support k h0 h1 h2 := by simp [hw.support k h0 h1 h2]
  test k hk hkE := by
    have := congrArg ι (hw.test k hk hkE)
    simpa only [map_mul, map_sum, Function.comp_apply] using this

variable (π : R →+* HField) [IsLocalHom π] {h : ℕ → R} {E : Diagram} {lam mu : ℕ → R}
  {ρ σ : ℕ → ℕ} (hh₀ : ∀ n, π (h n) = hK n) (lam0 : ∀ k, π (lam k) = 0)
  (mu0 : ∀ k, π (mu k) = 0)
include hh₀ lam0 mu0

/-- **Regularity of the deformed target.**  The perturbed equations have a solution `w` over `R`;
its value under `π` is the signal of the sorted word; and over every ring under `R` it is the only
solution. -/
theorem exists_deformed (hE : IsConnectedSkew E) :
    ∃ w : ℕ → R, IsDeformed h E lam mu ρ σ w ∧ (∀ k, π (w k) = uA hE k) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (w' : ℕ → S),
        IsDeformed (ι ∘ h) E (ι ∘ lam) (ι ∘ mu) ρ σ w' → w' = ι ∘ w := by
  classical
  set N := span E with hN
  have N0 : 0 < N := (closedWord_wordX_wordY hE).pos
  obtain ⟨St⟩ := nonempty_seats hE
  -- the square system, over an arbitrary ring
  set tests := (boundaryX E).erase N with htests
  set holes := (Ioo 0 N).filter (fun k => k ∉ boundaryY E) with hholes
  have card : Fintype.card (Unit ⊕ holes ⊕ tests) = N := by
    have bX : (boundaryX E).card = St.rows + 1 := by
      rw [← St.image_x, card_image_of_injective _ St.x_mono.injective, card_univ,
        Fintype.card_fin]
    have bY : (boundaryY E).card = St.rows + 1 := by
      rw [← St.image_y, card_image_of_injective _ St.y_mono.injective, card_univ,
        Fintype.card_fin]
    have NX : N ∈ boundaryX E := St.mem_boundaryX.2 ⟨_, St.x_last⟩
    have zY : 0 ∈ boundaryY E := St.mem_boundaryY.2 ⟨0, St.y_zero⟩
    have t : tests.card = St.rows := by rw [htests, card_erase_of_mem NX, bX, Nat.add_sub_cancel]
    have hs : holes.card + St.rows = N - 1 := by
      have e : (Ioo 0 N).filter (fun k => k ∈ boundaryY E) = (boundaryY E).erase 0 := by
        ext k
        rw [mem_filter, mem_Ioo, mem_erase]
        constructor
        · rintro ⟨⟨k0, -⟩, hk⟩
          exact ⟨by omega, hk⟩
        · rintro ⟨k0, hk⟩
          obtain ⟨i, hi⟩ := St.mem_boundaryY.1 hk
          exact ⟨⟨by omega, hi ▸ St.y_lt i⟩, hk⟩
      have := card_filter_add_card_filter_not (s := Ioo 0 N) (fun k => k ∈ boundaryY E)
      rw [e, card_erase_of_mem zY, bY, Nat.card_Ioo] at this
      rw [hholes]
      omega
    have : St.rows ≤ N - 1 := by omega
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe,
      Fintype.card_coe, t]
    omega
  obtain ⟨en⟩ : Nonempty (Unit ⊕ holes ⊕ tests ≃ Fin N) := ⟨Fintype.equivFinOfCardEq card⟩
  -- the rows of the system
  let row : ∀ {T : Type} [CommRing T], (ℕ → T) → (ℕ → T) → (ℕ → T) → (Unit ⊕ holes ⊕ tests) → (ℕ →
      T) → T :=
    fun {T} _ hT lT mT i w =>
      match i with
      | .inl _ => w 0
      | .inr (.inl k) => w k - lT k * w (ρ k)
      | .inr (.inr k) => ∑ j ∈ range (k.1 + 1), hT (k.1 - j) * w j
          - mT k * ∑ j ∈ range (σ k + 1), hT (σ k - j) * w j
  let rhs : ∀ {T : Type} [CommRing T], Unit ⊕ holes ⊕ tests → T :=
    fun {T} _ i => match i with
      | .inl _ => 1
      | _ => 0
  have testLt : ∀ k : tests, k.1 < N := fun k => by
    have := (mem_filter.1 (mem_erase.1 k.2).2).1
    rw [mem_range] at this
    have := (mem_erase.1 k.2).1
    omega
  -- a sequence vanishing from the span on solves the system iff it is deformed
  have iff : ∀ {T : Type} [CommRing T] (hT lT mT : ℕ → T) (w : ℕ → T),
      (∀ k, N ≤ k → w k = 0) →
      ((∀ i, row hT lT mT i w = rhs i) ↔ IsDeformed hT E lT mT ρ σ w) := by
    intro T _ hT lT mT w top
    constructor
    · intro H
      refine ⟨H (.inl ()), top, fun k k0 k1 k2 => ?_, fun k hk hkN => ?_⟩
      · exact sub_eq_zero.1 (H (.inr (.inl ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨k0, k1⟩, k2⟩⟩)))
      · exact sub_eq_zero.1 (H (.inr (.inr ⟨k, mem_erase.2 ⟨hkN, hk⟩⟩)))
    · rintro H (u | k | k)
      · exact H.head
      · have hk := mem_filter.1 k.2
        rw [mem_Ioo] at hk
        exact sub_eq_zero.2 (H.support _ hk.1.1 hk.1.2 hk.2)
      · exact sub_eq_zero.2 (H.test _ (mem_erase.1 k.2).2 (mem_erase.1 k.2).1)
  -- the matrix
  let ev : ∀ {T : Type} [CommRing T], (Fin N → T) → ℕ → T :=
    fun {T} _ v k => if hk : k < N then v ⟨k, hk⟩ else 0
  let mat : ∀ {T : Type} [CommRing T], (ℕ → T) → (ℕ → T) → (ℕ → T) → Matrix (Fin N) (Fin N) T :=
    fun {T} _ hT lT mT => Matrix.of fun a b =>
      row hT lT mT (en.symm a) (ev (Pi.single b 1))
  have lin : ∀ {T : Type} [CommRing T] (hT lT mT : ℕ → T) (v : Fin N → T) (a : Fin N),
      (mat hT lT mT *ᵥ v) a = row hT lT mT (en.symm a) (ev v) := by
    intro T _ hT lT mT v a
    have evs : ∀ k, ev v k = ∑ b, v b * ev (Pi.single b (1 : T)) k := by
      intro k
      simp only [ev]
      split_ifs with hk
      · simp [Pi.single_apply]
      · simp
    have sums : ∀ (c : ℕ → T) (n : ℕ), ∑ j ∈ range n, c j * ev v j
        = ∑ b, v b * ∑ j ∈ range n, c j * ev (Pi.single b (1 : T)) j := by
      intro c n
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [evs, mul_sum]
      exact sum_congr rfl fun b _ => by ring
    simp only [mulVec, dotProduct, mat, of_apply]
    rcases en.symm a with u | k | k <;> simp only [row]
    · rw [evs 0]
      exact sum_congr rfl fun b _ => mul_comm _ _
    · rw [evs k.1, evs (ρ k), mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    · rw [sums (fun j => hT (k.1 - j)), sums (fun j => hT (σ k - j)), mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
  have evtop : ∀ {T : Type} [CommRing T] (v : Fin N → T) k, N ≤ k → ev v k = 0 :=
    fun v k hk => dite_eq_right (by omega)
  -- the value of the matrix under `π` is injective
  set M := mat h lam mu with hM
  have mapM : M.map π = mat (T := HField) hK 0 0 := by
    ext a b
    have e : ev (Pi.single b (1 : HField)) = π ∘ ev (Pi.single b (1 : R)) := by
      funext k
      simp only [ev, Function.comp_apply]
      split_ifs
      · rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      · rw [map_zero]
    rw [map_apply, hM]
    simp only [mat, of_apply, e]
    rcases en.symm a with u | k | k <;>
      simp only [row, Function.comp_apply, map_sub, map_mul, map_sum, hh₀, lam0, mu0,
        Pi.zero_apply]
  have det0 : (M.map π).det ≠ 0 := by
    intro c
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 c
    refine v0 ?_
    have rows : ∀ i, row (T := HField) hK 0 0 i (ev v) = 0 := by
      intro i
      have := congrFun hv (en i)
      rw [mapM, lin, en.symm_apply_apply] at this
      exact this
    -- adding it to the signal gives a second signal
    have inp : IsInput E (fun k => uA hE k + ev v k) := by
      refine ⟨fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
      · rw [(isInput_uA hE).support k hk, zero_add]
        by_cases hkN : k < N
        swap
        · exact evtop v k (by omega)
        have k0 : 0 < k := by
          refine Nat.pos_of_ne_zero fun e => hk ?_
          rw [e]
          exact St.mem_boundaryY.2 ⟨0, St.y_zero⟩
        have := rows (.inr (.inl ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨k0, hkN⟩, hk⟩⟩))
        simpa [row] using this
      · rw [uA_zero, show ev v 0 = 0 from rows (.inl ()), add_zero]
      · have h1 := rows (.inr (.inr ⟨k, mem_erase.2 ⟨hkN, hk⟩⟩))
        simp only [row, Pi.zero_apply, zero_mul, sub_zero] at h1
        have h2 := (isInput_uA hE).test k hk hkN
        simp only [heat] at h2 ⊢
        simp only [mul_add, sum_add_distrib, h1, h2, add_zero]
    have := eq_uA hE inp
    funext b
    have hb := congrFun this b.1
    have : ev v b.1 = 0 := add_left_cancel (hb.trans (add_zero _).symm)
    simpa [ev, b.2] using this
  have unit : IsUnit M.det := by
    refine isUnit_of_map_unit π _ (isUnit_iff_ne_zero.2 ?_)
    rw [RingHom.map_det]
    exact det0
  set v : Fin N → R := M⁻¹ *ᵥ fun a => rhs (en.symm a) with hv
  have sol : IsDeformed h E lam mu ρ σ (ev v) := by
    refine (iff h lam mu _ (evtop v)).1 fun i => ?_
    have : M *ᵥ v = fun a => rhs (en.symm a) := by
      rw [hv, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
    have := congrFun this (en i)
    rwa [hM, lin, en.symm_apply_apply] at this
  refine ⟨ev v, sol, fun k => ?_, fun {S} _ ι w' hw' => ?_⟩
  · have : IsInput E (fun k => π (ev v k)) := by
      refine ⟨fun k hk => ?_, by rw [sol.head, map_one], fun k hk hkN => ?_⟩
      · by_cases hkN : k < N
        swap
        · rw [evtop v k (by omega), map_zero]
        have k0 : 0 < k := by
          refine Nat.pos_of_ne_zero fun e => hk ?_
          rw [e]
          exact St.mem_boundaryY.2 ⟨0, St.y_zero⟩
        rw [sol.support k k0 hkN hk, map_mul, lam0, zero_mul]
      · have := congrArg π (sol.test k hk hkN)
        rw [map_mul, mu0, zero_mul, map_sum] at this
        simpa only [heat, map_mul, hh₀] using this
    exact congrFun (eq_uA hE this) k
  · have wv : w' = ev (fun a : Fin N => w' a) := by
      funext k
      simp only [ev]
      split_ifs with hk
      · rfl
      · exact hw'.top k (by omega)
    have sys : mat (ι ∘ h) (ι ∘ lam) (ι ∘ mu) *ᵥ (fun a : Fin N => w' a)
        = fun a => rhs (en.symm a) := by
      funext a
      rw [lin, ← wv]
      exact (iff _ _ _ w' hw'.top).2 hw' _
    have mapι : mat (ι ∘ h) (ι ∘ lam) (ι ∘ mu) = M.map ι := by
      ext a b
      have e : ev (Pi.single b (1 : S)) = ι ∘ ev (Pi.single b (1 : R)) := by
        funext k
        simp only [ev, Function.comp_apply]
        split_ifs
        · rw [Pi.single_apply, Pi.single_apply]
          split_ifs <;> simp
        · rw [map_zero]
      rw [map_apply, hM]
      simp only [mat, of_apply, e]
      rcases en.symm a with u | k | k <;>
        simp only [row, Function.comp_apply, map_sub, map_mul, map_sum]
    have sys' : M.map ι *ᵥ (ι ∘ v) = fun a => rhs (en.symm a) := by
      funext a
      have : M *ᵥ v = fun a => rhs (en.symm a) := by
        rw [hv, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
      rw [← RingHom.map_mulVec, this]
      have : ∀ i : Unit ⊕ holes ⊕ tests, ι (rhs i) = rhs i := by
        rintro (u | k | k)
        exacts [map_one ι, map_zero ι, map_zero ι]
      exact this _
    have unitι : IsUnit (M.map ι).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact unit.map ι
    have : (fun a : Fin N => w' a) = ι ∘ v := by
      rw [mapι] at sys
      have h1 := congrArg ((M.map ι)⁻¹ *ᵥ ·) (sys.trans sys'.symm)
      simpa only [mulVec_mulVec, nonsing_inv_mul _ unitι, one_mulVec] using h1
    rw [wv, this]
    funext k
    simp only [ev, Function.comp_apply]
    split_ifs
    · rfl
    · rw [map_zero]

/-- **The multiplier of a sort is regular and specializes to the sorted ratio.**  `D` is the sorted
source, `uD` the deformed source signal with value `U_D` at `ε = 0`, and `E` the sorted target.
The multiplier `b` over `R` carries `uD` to the deformed target, its value is `U_E / U_D`, and every
coefficient which vanishes over an extension of `R` vanishes in the sorted ratio. -/
theorem exists_sorted_multiplier {D : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    {uD : ℕ → R} (uD0 : uD 0 = 1)
    (uDval : ∀ k, π (uD k) = uA hD k) :
    ∃ (b : R⟦X⟧) (w : ℕ → R), IsDeformed h E lam mu ρ σ w ∧ b * PowerSeries.mk uD = PowerSeries.mk
        w ∧
      PowerSeries.map π b = ratio hD hE ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S), Function.Injective ι →
        ∀ k, coeff k (PowerSeries.map ι b) = 0 → coeff k (ratio hD hE) = 0 := by
  obtain ⟨w, hw, val, -⟩ := exists_deformed π hh₀ lam0 mu0 hE
  have unit : IsUnit (PowerSeries.mk uD) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_mk, uD0]
    exact isUnit_one
  obtain ⟨b, e⟩ : ∃ b : R⟦X⟧, b * PowerSeries.mk uD = PowerSeries.mk w := by
    obtain ⟨c, hc⟩ := unit.exists_left_inv
    exact ⟨PowerSeries.mk w * c, by rw [mul_assoc, hc, mul_one]⟩
  have mapD : PowerSeries.map π (PowerSeries.mk uD) = PowerSeries.mk (uA hD) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, uDval]
  have mapE : PowerSeries.map π (PowerSeries.mk w) = PowerSeries.mk (uA hE) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, val]
  have value : PowerSeries.map π b = ratio hD hE := by
    have h1 := congrArg (PowerSeries.map π) e
    rw [map_mul, mapD, mapE] at h1
    have inv : PowerSeries.mk (uA hD) * (PowerSeries.mk (uA hD))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [PowerSeries.constantCoeff_mk, uA_zero]
        exact one_ne_zero)
    unfold ratio
    rw [← h1, mul_assoc, inv, mul_one]
  refine ⟨b, w, hw, e, value, fun ι inj k hk => ?_⟩
  rw [PowerSeries.coeff_map] at hk
  rw [← value, PowerSeries.coeff_map, (map_eq_zero_iff ι inj).1 hk, map_zero]

end SkewExistenceAyb.PhaseCoords
