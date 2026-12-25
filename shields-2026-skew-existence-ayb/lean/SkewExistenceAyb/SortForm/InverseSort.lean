/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.TopPrediction

/-!
# `eq:inverse-sort`

`subsec:reverse-sort`.  `A → B` is coequal with ratio on the `p`-grid and `D`, `E` are its sorted
words.  The positions `k` of the residue `r₁` whose bit the sort moved to the partner `J k` satisfy

`Σ_k w_A(k) U_D[J k] V_{D^*}[N - k] = Σ_k w_B(k) U_E[J k] V_{E^*}[N - k]`.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

/-- The list `w_A`: the sort moved the bit of `A` at `k` to the partner position. -/
def moved (A : Diagram) (p r₁ r₂ e k : ℕ) : Prop :=
  k % p = r₁ ∧ bit A .Y k = 1 ∧ bit A .Y ((k / p + e) * p + r₂) = 0

instance (A : Diagram) (p r₁ r₂ e : ℕ) : DecidablePred (moved A p r₁ r₂ e) := fun _ => by
  unfold moved
  infer_instance

/-- The second signal of a turned word is regular at `ε = 0` and does not depend on `ε`. -/
theorem fixed_turned {D : Diagram} (hD : IsConnectedSkew D) {N m : ℕ} (sD : span D = N)
    (hm : m ≤ N) : Fixed N (signal (isConnectedSkew_rotate hD) .X m) := by
  have sD' : span (rotate D) = N := span_rotate.trans sD
  change Fixed N (vA (isConnectedSkew_rotate hD) m)
  rw [vA, heat]
  refine Fixed.sum _ _ fun j hj => ?_
  rw [mem_range] at hj
  refine (fixed_hK (by omega)).mul ?_
  rcases (show j < N ∨ j = N by omega) with h | h
  · exact fixed_signal (isConnectedSkew_rotate hD) sD' .Y h
  · rw [uA_span_le (isConnectedSkew_rotate hD) (by omega)]
    exact Fixed.zero N

/-- **`eq:inverse-sort`.**  `A → B` is coequal with ratio on the `p`-grid; the position of age `t`
on the residue `r₁` is paired with the position of age `t + e` on the residue `r₂`, and `D`, `E`
are the sorted words.  Then the pairings of the two sorted signals with the turned ones over the
moved positions agree. -/
theorem inverse_sort_on_horizons {A B D E : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ e : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (paired : ∀ t, p * (t + e) + r₂ < N → p * t + r₁ < N)
    (zeroB : ∀ k < N, k % p = r₁ → N ≤ (k / p + e) * p + r₂ → bit B .Y k = 0)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k) :
    cellSchur D = cellSchur E ∧ (∑ k ∈ range N, if moved A p r₁ r₂ e k then
        uA hD ((k / p + e) * p + r₂) * signal (isConnectedSkew_rotate hD) .X (N - k) else 0)
      = ∑ k ∈ range N, if moved B p r₁ r₂ e k then
        uA hE ((k / p + e) * p + r₂) * signal (isConnectedSkew_rotate hE) .X (N - k) else 0 := by
  classical
  have N0 : 0 < N := sA ▸ (closedWord_wordX_wordY hA).pos
  set J : ℕ → ℕ := fun k => (k / p + e) * p + r₂ with hJ
  set ε : HField := hK (N + 1) with hε
  have ε0 : ε ≠ 0 := by
    rw [hε, hK, Ne, map_eq_zero_iff _ (IsFractionRing.injective Lambda HField), hPos,
      dite_eq_left (Nat.succ_pos N)]
    exact MvPolynomial.X_ne_zero _
  -- the parameter in its local ring, and the generic heat lifted to it
  obtain ⟨eps, epsv, eps0⟩ : ∃ x : epsRing N, (x : HField) = ε ∧ atZero N x = 0 := by
    refine ⟨algebraMap Lambda (epsRing N) (MvPolynomial.X (N + 1).toPNat'), ?_, ?_⟩
    · rw [hε, hK, hPos, dite_eq_left (Nat.succ_pos N)]
      change algebraMap Lambda HField (MvPolynomial.X (N + 1).toPNat') = _
      congr 2
    · rw [atZero_algebraMap, map_eq_zero_iff _ (IsFractionRing.injective Lambda HField),
        atZeroPoly]
      refine (MvPolynomial.aeval_X _ _).trans ?_
      have : (((N + 1).toPNat' : ℕ+) : ℕ) = N + 1 := by simp
      rw [this, ite_eq_right (by omega), ite_eq_left rfl]
  set ι : epsRing N →+* HField := (epsRing N).val.toRingHom with hι
  have ιinj : Function.Injective ι := Subtype.val_injective
  set π := atZero N with hπ
  set h : ℕ → epsRing N := fun k => algebraMap Lambda (epsRing N) (liftPoly N (hPos k)) with hh
  have hh0 : ∀ k, π (h k) = hK k := fun k => by
    rw [hh, hπ, atZero_algebraMap, atZeroPoly_liftPoly]
    rfl
  have hh1 : ∀ k ≤ N, ι (h k) = hK k := by
    intro k hk
    have : liftPoly N (hPos k) = hPos k := by
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · rw [hPos_zero, map_one]
      · rw [hPos, dite_eq_left k0]
        refine (MvPolynomial.aeval_X _ _).trans (ite_eq_left ?_)
        exact hk
    change algebraMap Lambda HField (liftPoly N (hPos k)) = _
    rw [this]
    rfl
  -- the two deformed words
  have deform : ∀ (C G : Diagram) (hG : IsConnectedSkew G), span G = N →
      ∃ w : ℕ → epsRing N,
        IsDeformed h G (fun k => if moved C p r₁ r₂ e k then eps else 0) (fun _ => 0) J
          (fun _ => 0) w ∧ (∀ k, π (w k) = uA hG k) ∧
        ∀ w' : ℕ → HField, IsDeformed hK G (fun k => if moved C p r₁ r₂ e k then ε else 0)
          (fun _ => 0) J (fun _ => 0) w' → w' = ι ∘ w := by
    intro C G hG sG
    obtain ⟨w, wd, wv, uniq⟩ := exists_deformed π (h := h)
      (lam := fun k => if moved C p r₁ r₂ e k then eps else 0) (mu := fun _ => 0)
      (ρ := J) (σ := fun _ => 0) hh0 (fun k => by
        split_ifs
        exacts [eps0, map_zero _]) (fun _ => map_zero _) hG
    refine ⟨w, wd, wv, fun w' hw' => uniq ι w' ⟨hw'.head, hw'.top, fun k k0 hk hm => ?_,
      fun k hk hkG => ?_⟩⟩
    · rw [hw'.support k k0 hk hm, Function.comp_apply]
      split_ifs
      · rw [show ι eps = ε from epsv]
      · rw [map_zero]
    · have kN : k < N := by
        have := mem_range.1 (mem_filter.1 hk).1
        omega
      have e := hw'.test k hk hkG
      simp only [zero_mul] at e
      simp only [Function.comp_apply, map_zero, zero_mul]
      rw [← e]
      exact sum_congr rfl fun j _ => by rw [hh1 _ (by omega)]
  -- what `top_prediction` needs from a solution, and the form of its sum
  have pred : ∀ (C G : Diagram) (hG : IsConnectedSkew G), span G = N →
      (∀ k < N, moved C p r₁ r₂ e k → bit G .Y k = 0) →
      ∀ x : ℕ → HField, IsDeformed hK G (fun k => if moved C p r₁ r₂ e k then ε else 0)
        (fun _ => 0) J (fun _ => 0) x →
      (∀ k < N, bit G .X k = 0 → coeff k (heatSeries * mk x) = 0) ∧
      coeff N (heatSeries * mk x) = signal (isConnectedSkew_rotate hG) .X N
        + ε * ∑ k ∈ range N, if moved C p r₁ r₂ e k then
            x (J k) * signal (isConnectedSkew_rotate hG) .X (N - k) else 0 := by
    intro C G hG sG empty x hx
    have test : ∀ k < N, bit G .X k = 0 → coeff k (heatSeries * mk x) = 0 := by
      intro k hk hb
      have mem : k ∈ boundaryX G := by
        refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
        simp only [bit, SkewRestorationClock.Words.support] at hb
        omega
      have e := hx.test k mem (by omega)
      simp only [zero_mul] at e
      rw [← e, mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun j _ => ?_
      rw [coeff_mk, heatSeries, coeff_mk, mul_comm]
    refine ⟨test, ?_⟩
    rw [top_prediction hG sG hx.head (fun k hk => hx.top k (sG.trans_le hk)) test, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    by_cases c : moved C p r₁ r₂ e k
    · have k0 : 0 < k := by
        refine Nat.pos_of_ne_zero fun z => ?_
        have := c.1
        rw [z, Nat.zero_mod] at this
        omega
      have b := empty k hk c
      have nm : k ∉ boundaryY G := fun m => by
        have := (mem_filter.1 m).2
        simp only [bit, SkewRestorationClock.Words.support] at b
        omega
      rw [ite_eq_left ⟨k0, b⟩, ite_eq_left c, hx.support k k0 (by omega) nm, ite_eq_left c,
        mul_assoc]
    · rw [ite_eq_right c, mul_zero]
      split_ifs with g
      swap
      · rfl
      have nm : k ∉ boundaryY G := fun m => by
        have := (mem_filter.1 m).2
        have := g.2
        simp only [bit, SkewRestorationClock.Words.support] at this
        omega
      rw [hx.support k g.1 (by omega) nm, ite_eq_right c, zero_mul, zero_mul]
  -- a moved position is empty in the sorted word
  have empty : ∀ (C G : Diagram), IsConnectedSkew C → span C = N →
      (∀ k ≤ N, bit G .Y k =
        if k < N ∧ k % p = r₁ then min (bit C .Y k) (bit C .Y (J k))
        else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
          max (bit C .Y ((k / p - e) * p + r₁)) (bit C .Y k)
        else bit C .Y k) →
      ∀ k < N, moved C p r₁ r₂ e k → bit G .Y k = 0 := by
    intro C G _ _ GY k hk c
    rw [GY k hk.le, ite_eq_left ⟨hk, c.1⟩, c.2.1]
    change min 1 (bit C .Y ((k / p + e) * p + r₂)) = 0
    rw [c.2.2]
    rfl
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  obtain ⟨wD, wDd, wDv, -⟩ := deform A D hD sD
  obtain ⟨wE, -, wEv, uniqE⟩ := deform B E hE sE
  set x : ℕ → HField := ι ∘ wD with hx
  have xd : IsDeformed hK D (fun k => if moved A p r₁ r₂ e k then ε else 0)
      (fun _ => 0) J (fun _ => 0) x := by
    refine ⟨?_, fun k hk => ?_, fun k k0 hk hm => ?_, fun k hk hkD => ?_⟩
    · rw [hx, Function.comp_apply, wDd.head, map_one]
    · rw [hx, Function.comp_apply, wDd.top k hk, map_zero]
    · rw [hx, Function.comp_apply, wDd.support k k0 hk hm, map_mul, Function.comp_apply]
      split_ifs
      · rw [show ι eps = ε from epsv]
      · rw [map_zero]
    · have kN : k < N := by
        have := mem_range.1 (mem_filter.1 hk).1
        omega
      have t := congrArg ι (wDd.test k hk hkD)
      simp only [zero_mul, map_zero, map_sum, map_mul] at t
      rw [zero_mul, ← t]
      exact sum_congr rfl fun j _ => by rw [hh1 _ (by omega)]; rfl
  obtain ⟨testD, topD⟩ := pred A D hD sD (empty A D hA sA DY) x xd
  obtain ⟨x', x'd, same_top⟩ :=
    deformed_transport_on_horizons hA hB hE co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂
    paired zeroB grid DX EX DY EY ε0 (letters_parameter_independent N0) xd.head
    (fun k hk => xd.top k (sD.trans_le hk))
    (fun k k0 hk hb => by
      have nm : k ∉ boundaryY D := fun m => by
        have := (mem_filter.1 m).2
        simp only [bit, SkewRestorationClock.Words.support] at hb
        omega
      rw [xd.support k k0 (by omega) nm]
      simp only [moved, hJ]
      exact (ite_mul _ _ _ _).trans (by rw [zero_mul])) testD
  have x'd' : IsDeformed hK E (fun k => if moved B p r₁ r₂ e k then ε else 0)
      (fun _ => 0) J (fun _ => 0) x' := x'd
  obtain ⟨-, topE⟩ := pred B E hE sE (empty B E hB sB EY) x' x'd'
  have val := uniqE x' x'd'
  rw [topD, val] at same_top
  rw [val, same_top] at topE
  -- everything is regular at `ε = 0`
  have turned : ∀ (G : Diagram) (hG : IsConnectedSkew G), span G = N →
      ∃ v : ℕ → epsRing N, ∀ m ≤ N, ι (v m) = signal (isConnectedSkew_rotate hG) .X m ∧
        π (v m) = signal (isConnectedSkew_rotate hG) .X m := by
    intro G hG sG
    have : ∀ m, ∃ v : epsRing N, m ≤ N → ι v = signal (isConnectedSkew_rotate hG) .X m ∧
        π v = signal (isConnectedSkew_rotate hG) .X m := fun m => by
      by_cases hm : m ≤ N
      · obtain ⟨v, v1, v2⟩ := fixed_turned hG sG hm
        exact ⟨v, fun _ => ⟨v1, v2⟩⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose v hv using this
    exact ⟨v, hv⟩
  obtain ⟨vD, hvD⟩ := turned D hD sD
  obtain ⟨vE, hvE⟩ := turned E hE sE
  set SD : epsRing N := ∑ k ∈ range N, if moved A p r₁ r₂ e k then wD (J k) * vD (N - k) else 0
    with hSD
  set SE : epsRing N := ∑ k ∈ range N, if moved B p r₁ r₂ e k then wE (J k) * vE (N - k) else 0
    with hSE
  have cast : ∀ (C : Diagram) (w v : ℕ → epsRing N) (s : ℕ → HField),
      (∀ m ≤ N, ι (v m) = s m) →
      ι (∑ k ∈ range N, if moved C p r₁ r₂ e k then w (J k) * v (N - k) else 0)
        = ∑ k ∈ range N, if moved C p r₁ r₂ e k then (ι ∘ w) (J k) * s (N - k) else 0 := by
    intro C w v s hv
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [map_mul, hv _ (Nat.sub_le _ _)]
      rfl
    · exact map_zero _
  have cD : ι SD = _ := cast A wD vD _ fun m hm => (hvD m hm).1
  have cE : ι SE = _ := cast B wE vE _ fun m hm => (hvE m hm).1
  have eqK : ι (vD N) + ε * ι SD = ι (vE N) + ε * ι SE := by
    rw [(hvD N le_rfl).1, (hvE N le_rfl).1, cD, cE]
    exact topE
  have eqR : vD N + eps * SD = vE N + eps * SE := by
    refine ιinj ?_
    rw [map_add, map_add, map_mul, map_mul, show ι eps = ε from epsv]
    exact eqK
  have top0 : vD N = vE N := by
    refine ιinj ?_
    have := congrArg π eqR
    rw [map_add, map_add, map_mul, map_mul, eps0, zero_mul, zero_mul, add_zero, add_zero,
      (hvD N le_rfl).2, (hvE N le_rfl).2] at this
    rw [(hvD N le_rfl).1, (hvE N le_rfl).1]
    exact this
  have sums : SD = SE := by
    refine ιinj (mul_left_cancel₀ ε0 ?_)
    rw [top0] at eqK
    exact add_left_cancel eqK
  have zero : ∀ (C G : Diagram) (hG : IsConnectedSkew G) (w v : ℕ → epsRing N),
      (∀ k, π (w k) = uA hG k) →
      (∀ m ≤ N, π (v m) = signal (isConnectedSkew_rotate hG) .X m) →
      π (∑ k ∈ range N, if moved C p r₁ r₂ e k then w (J k) * v (N - k) else 0)
        = ∑ k ∈ range N, if moved C p r₁ r₂ e k then
            uA hG (J k) * signal (isConnectedSkew_rotate hG) .X (N - k) else 0 := by
    intro C G hG w v hw hv
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [map_mul, hw, hv _ (Nat.sub_le _ _)]
    · exact map_zero _
  have := congrArg π sums
  rw [hSD, hSE, zero A D hD wD vD wDv fun m hm => (hvD m hm).2,
    zero B E hE wE vE wEv fun m hm => (hvE m hm).2] at this
  refine ⟨cellSchur_eq_of_chi_eq hD hE (sD.trans sE.symm) ?_, this⟩
  have ev := congrArg ι top0
  rw [(hvD N le_rfl).1, (hvE N le_rfl).1] at ev
  change vA (isConnectedSkew_rotate hD) N = vA (isConnectedSkew_rotate hE) N at ev
  have sDr : span (rotate D) = N := span_rotate.trans sD
  have sEr : span (rotate E) = N := span_rotate.trans sE
  rw [← sDr, vA_span, chi_rotate, sDr, ← sEr, vA_span, chi_rotate] at ev
  exact ev

/-- `eq:inverse-sort` for the case when every receiver has a matching donor. -/
theorem inverse_sort {A B D E : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ e : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * (t + e) + r₂ < N)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k) :
    (∑ k ∈ range N, if moved A p r₁ r₂ e k then
        uA hD ((k / p + e) * p + r₂) * signal (isConnectedSkew_rotate hD) .X (N - k) else 0)
      = ∑ k ∈ range N, if moved B p r₁ r₂ e k then
        uA hE ((k / p + e) * p + r₂) * signal (isConnectedSkew_rotate hE) .X (N - k) else 0 := by
  refine (inverse_sort_on_horizons hA hB hD hE co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂
    (fun t => (same t).mpr) (fun k hk kr no => ?_) grid DX EX DY EY).2
  have back : k / p * p + r₁ = k := kr ▸ Nat.div_add_mod' k p
  have fit := (same (k / p)).mp (by rwa [mul_comm, back])
  rw [mul_comm] at fit
  exact (not_le_of_gt fit no).elim

end SkewExistenceAyb.PhaseCoords.SortForm
