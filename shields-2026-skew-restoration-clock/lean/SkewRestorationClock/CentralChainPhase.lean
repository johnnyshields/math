/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.PureCellSynchronization

/-!
# Phases of the original selected occurrences

Each link uses the full original moved determinant. Its fresh numerator top
has the pivot phase by spectator flatness. The first cap and consecutive
links then pay the actual start of every occurrence, with no use of a
returned chart or an order match to the source's high cells.
-/

namespace SkewRestorationClock

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewMarkedFactor MvPolynomial

private def chainLastSeat (x : ℕ × ℕ) : ℕ := x.1 + x.2 - 2

private theorem chain_last_seat_of_block {n : ℕ} {s e : Fin n} (he : s ≤ e) :
    chainLastSeat (s.val + 1, e.val - s.val + 1) = e.val := by
  have h := Fin.le_def.mp he
  dsimp [chainLastSeat]
  omega

private theorem central_chain_first_phase {η : MarkedInner} {Z : Diagram} {n J K : ℕ}
    {P : Profile n} {L : List (ℕ × ℕ)} (c : ChainCtx η Z P J K L) {y : ℕ × ℕ}
    {l : List (ℕ × ℕ)} (hL : L = y :: l) :
    ∃ k : ℤ, zN P (chainLastSeat y) = k * (η.period.toNat : ℤ) := by
  have hy : y ∈ L := by rw [hL]; exact List.mem_cons_self
  obtain ⟨s, e, hb, rfl⟩ := c.blocks y hy
  have hz := first_hz c.disj c.ord hL
  obtain ⟨Pr, ε, h1, _, hN, hmin⟩ := first_numerator_data P c.prime L c.disj c.div c.comp hb hy hz
  have hm : Chain.win (Chain.moved L (jtFun P)) 0 0
      (s.val + 1 + (e.val - s.val + 1) - 1 - 0) ∈
        Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L := by
    rw [hL]
    exact Chain.mem_chainList_first _ _ _ _
  have hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) →
      (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark c.legal).x i) →
      (pivotSystemOfMark c.legal).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark c.legal).primeExt (cellSchur (η.compose Z)) := by
    intro s hs hns
    have h := c.flat s hs hns _ hm
    rwa [hN] at h
  have helast : Chain.skip (e.val + 1) 0 e.val = e.val := by
    unfold Chain.skip
    split_ifs <;> omega
  have hs0 : Chain.skip (s.val + 1) 0 0 = 0 := by
    unfold Chain.skip
    split_ifs <;> omega
  have hPr : Pr.xi 0 = xN P 0 - zN P e := by
    rw [h1, helast]
    simp only [Fin.val_zero, hs0]
  have hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s.val + 1) s (e.val - s.val + 1) :=
    c.div _ hy
  have hChild := block_top_eq c.legal c.conn P hb hdiv
  have hPar : xN P 0 = P.xi 0 := xN_eq_xi P (a := 0) (by omega)
  have hlt : xN P (s.val + 1) < xN P 0 := xN_lt P (by omega) (by have := s.isLt; omega)
  have hAbove : ((span Z * η.period.toNat + η.width : ℕ) : ℤ) < Pr.xi 0 := by omega
  obtain ⟨j, _, htop⟩ := numerator_top_aligned c.legal c.conn Pr ε hflat hmin hAbove
  have hParent := c.top
  rw [chain_last_seat_of_block hb.le]
  refine ⟨(K : ℤ) - j, ?_⟩
  push_cast at hParent htop
  rw [sub_mul]
  omega

private theorem central_chain_mid_phase {η : MarkedInner} {Z : Diagram} {n J K : ℕ}
    {P : Profile n} {L : List (ℕ × ℕ)} (c : ChainCtx η Z P J K L) {x y : ℕ × ℕ}
    {pre post : List (ℕ × ℕ)} (hL : L = pre ++ x :: y :: post) :
    ∃ k : ℤ, zN P (chainLastSeat y) - zN P (chainLastSeat x) = k * (η.period.toNat : ℤ) := by
  have hx : x ∈ L := by rw [hL]; simp
  have hy : y ∈ L := by rw [hL]; simp
  obtain ⟨hxy, hz⟩ := mid_hz c.disj c.ord hL
  obtain ⟨s, e, hb, rfl⟩ := c.blocks x hx
  obtain ⟨s', e', hb', rfl⟩ := c.blocks y hy
  have hlt : e.val < s'.val := by simp only at hxy; omega
  obtain ⟨Pr, ε, h1, _, hN, hmin⟩ := mid_numerator_data P c.prime L c.disj c.div c.comp hb hb' hlt
    hx hy hz
  have hm : Chain.win (Chain.moved L (jtFun P)) (s.val + 1) (s.val + 1)
      (s'.val + 1 + (e'.val - s'.val + 1) - 1 - (s.val + 1)) ∈
        Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L := by
    rw [hL]
    exact Chain.mem_chainList_mid _ _ _ _ _ _ _
  have hflat : ∀ s : ℕ+, η.period.toNat ≤ (s : ℕ) →
      (∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark c.legal).x i) →
      (pivotSystemOfMark c.legal).Dlt s J (((ε : ℤ) : Lambda) * Pr.schur) ∈
        (pivotSystemOfMark c.legal).primeExt (cellSchur (η.compose Z)) := by
    intro s hs hns
    have h := c.flat s hs hns _ hm
    rwa [hN] at h
  have helast : Chain.skip e.val s.val (e'.val - s.val - 1) = e'.val := by
    have he' := Fin.le_def.mp hb'.le
    have he₀ := Fin.le_def.mp hb.le
    have hse : s.val + 1 ≤ e'.val := by omega
    have hsum : s.val + (e'.val - s.val - 1) + 1 = e'.val := calc
      _ = (e'.val - (s.val + 1)) + (s.val + 1) := by rw [Nat.sub_sub]; omega
      _ = _ := Nat.sub_add_cancel hse
    unfold Chain.skip
    rw [ite_eq_right (by omega), hsum]
  have hs0 : Chain.skip (s'.val + 1) (s.val + 1) 0 = s.val + 1 := by
    unfold Chain.skip
    split_ifs <;> omega
  have hPr : Pr.xi 0 = xN P (s.val + 1) - zN P e' := by
    rw [h1, helast]
    simp only [Fin.val_zero, hs0]
  have hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s.val + 1) s (e.val - s.val + 1) :=
    c.div _ hx
  have hChild := block_top_eq c.legal c.conn P hb hdiv
  have hstrict : zN P e' < zN P e :=
    zN_lt P (by have := Fin.le_def.mp hb'.le; omega) e'.isLt.le
  have hAbove : ((span Z * η.period.toNat + η.width : ℕ) : ℤ) < Pr.xi 0 := by omega
  obtain ⟨j, _, htop⟩ := numerator_top_aligned c.legal c.conn Pr ε hflat hmin hAbove
  rw [chain_last_seat_of_block hb'.le, chain_last_seat_of_block hb.le]
  refine ⟨(span Z : ℤ) - j, ?_⟩
  push_cast at hChild htop
  rw [sub_mul]
  omega

/-- The phase at every selected start follows from the first cap and all
consecutive monic link responses. No source order is used in this induction. -/
theorem central_selected_chain_grid_phase {η : MarkedInner} {Z : Diagram} {n J K : ℕ}
    {P : Profile n} {L : List (ℕ × ℕ)} (c : ChainCtx η Z P J K L) :
    ∀ x ∈ L, ∃ k : ℤ, zN P (chainLastSeat x) = k * (η.period.toNat : ℤ) := by
  let d : ℕ × ℕ := (0, 0)
  have hget (i : ℕ) (hi : i < L.length) :
      ∃ k : ℤ, zN P (chainLastSeat (L.getD i d)) = k * (η.period.toNat : ℤ) := by
    induction i with
    | zero =>
      cases hL : L with
      | nil => simp [hL] at hi
      | cons a l =>
        change ∃ k : ℤ, zN P (chainLastSeat a) = k * (η.period.toNat : ℤ)
        exact central_chain_first_phase c hL
    | succ i ih =>
      obtain ⟨u, hu⟩ := ih (by omega)
      obtain ⟨v, hv⟩ := central_chain_mid_phase c (split_mid L hi d)
      refine ⟨u + v, ?_⟩
      rw [add_mul, ← hu]
      omega
  intro x hx
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
  have he := hget i.val i.isLt
  rw [List.getD_eq_getElem L d i.isLt] at he
  change ∃ k : ℤ, zN P (chainLastSeat (L.get i)) = k * (η.period.toNat : ℤ) at he
  rwa [hi] at he

/-- An actual coequal cell child is at the phase of its complete selected
chain. This consumes the recorded absolute minimum of that same component. -/
theorem central_actual_cell_grid_phase {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D Y : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C))
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior D))
    (hYschur : cellSchur Y = cellSchur η.E) :
    ∃ j : ℤ, minContent Y - minContent D = j * (η.period.toNat : ℤ) := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hmem : x ∈ (edgeComponents (SkewRibbonPeriod.interior C)).biUnion id := by
    rwa [biUnion_edgeComponents]
  obtain ⟨Z, hZ, _⟩ := Finset.mem_biUnion.mp hmem
  have hZcard := (hasDiscreteInterior_iff_singleton_components C).mp hdis Z hZ
  have hZschur : cellSchur (η.compose Z) = cellSchur η.E := by
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hZcard
    rw [η.compose_singleton', cellSchur_translate]
  obtain ⟨L, _, ctx⟩ := pure_cell_chain_context hη hq hC hC₂ hD hwhole hZ hZcard
  obtain ⟨k, hk, rec⟩ := selected_record_complete hD ctx hY (hYschur.trans hZschur.symm)
  obtain ⟨_, s, e, _, _, hb, hxshape, _, hmin, _, _⟩ := rec
  obtain ⟨j, hj⟩ := central_selected_chain_grid_phase ctx k hk
  rw [hxshape, chain_last_seat_of_block hb.le] at hj
  exact ⟨j, hmin.trans hj⟩

end SkewRestorationClock
