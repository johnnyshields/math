/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.GlobalSortedPorts
import SkewExistenceAyb.Grids.SlotCounts
import SkewExistenceAyb.Grids.SlotTransport

/-!
# No port lies over the maximum receiver alone

`subsec:reverse-sort` and `prop:exact-grid`, "Undo the sort". A port of the sorted chart over the
receiver `r₂` of the maximum, with the other port over neither receiver, is a selected donor.
Undoing the sort then grids the original quotient at the exact divisor of the sorted pair, so
that divisor is the padded pitch; but at that pitch both receiver slots are nonconstant and only
one port is left for them. So in the large-exit case one port lies over the receiver `r₁` of the
minimum and the other over neither receiver.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewExistenceAyb.Classification

/-- Exchanging the two support labels of both outers keeps the pair coequal, nonliteral and
primitive. -/
private theorem exists_exchanged_outers {F G : Diagram} (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) {M : ℕ} (sF : span F = M) (sG : span G = M)
    (co : cellSchur F = cellSchur G) (ne : ¬IsTranslate F G) (prim : gridDivisor hF hG = 1) :
    ∃ (F' G' : Diagram) (hF' : IsConnectedSkew F') (hG' : IsConnectedSkew G'),
      span F' = M ∧ span G' = M ∧ cellSchur F' = cellSchur G' ∧ ¬IsTranslate F' G' ∧
      gridDivisor hF' hG' = 1 ∧
      ∀ l, ∀ k ≤ M, bit F' l k = bit F l.swap k ∧ bit G' l k = bit G l.swap k := by
  have swap2 (l : Label) : l.swap.swap = l := by cases l <;> rfl
  obtain ⟨F', hF', sF', bF⟩ := exists_exchanged hF (fun _ => True)
  obtain ⟨G', hG', sG', bG⟩ := exists_exchanged hG (fun _ => True)
  simp only [ite_true, sF, sG] at sF' sG' bF bG
  have placed (W W' : Diagram) (hW : span W = M) (b : ∀ l k, k ≤ M → bit W' l k = bit W l.swap k)
      (l : Label) (r t : ℕ) (r1 : r < 1) (le : 1 * t + r ≤ span F) (_ : span W = span F) :
      bit W' l.swap (1 * t + 0) = bit W l (1 * t + r) := by
    obtain rfl : r = 0 := by omega
    rw [b _ _ (by omega), swap2]
  obtain ⟨co', zeros, -, -⟩ := slot_transport hF hG co (p := 1) (q := 1) (m' := M) one_pos one_pos
    (fun j _ nd => (nd (one_dvd j)).elim) (fun l _ => l.swap) (fun _ _ => 0)
    (fun _ _ _ => one_pos)
    (fun l r l' r' h h' e _ => ⟨by rw [← swap2 l, e, swap2], by omega⟩)
    (fun _ r h _ => by omega) (fun l r t h => by omega) (fun l r t h lt => by omega)
    hF' hG' sF' sG'
    (fun l r t h le => placed F F' sF bF l r t h le rfl)
    (fun l r t h le => placed G G' sG bG l r t h le (sG.trans sF.symm))
    (fun l _ _ _ _ free _ => (free l.swap 0 one_pos ⟨swap2 l, (Nat.mod_one _).symm⟩).elim)
  have same (n : ℕ) (hn : n ≤ M) :
      coeff n (ratio hF' hG') = 0 ↔ coeff n (ratio hF hG) = 0 := by
    simpa only [one_mul] using zeros n (by omega) (by omega)
  have ne' : ¬IsTranslate F' G' := by
    intro tr
    have eq : uA hG' = uA hF' :=
      SkewExistenceAyb.uA_congr hG' hF' (sG'.trans sF'.symm) fun k hk => by
        have w := words_of_isTranslate hF' tr (k := k) (by omega)
        exact ⟨w.1.symm, w.2.symm⟩
    have one : ratio hF' hG' = 1 := by
      rw [ratio, eq]
      exact PowerSeries.mul_inv_cancel _ (by
        rw [constantCoeff_mk, uA_zero]
        exact one_ne_zero)
    obtain ⟨j, j0, jM, nz, -⟩ := exists_first_coeff_ratio hF hG co ne
    exact nz ((same j (by omega)).1 (by rw [one, coeff_one, ite_eq_right (by omega)]))
  have prim' : gridDivisor hF' hG' = 1 := by
    have dvd : gridDivisor hF' hG' ∣ gridDivisor hF hG :=
      dvd_gridDivisor fun j hj nz => by
        rcases Nat.eq_zero_or_pos j with rfl | j0
        · exact dvd_zero _
        exact gridDivisor_dvd j0 (by omega) fun z => nz ((same j (by omega)).1 z)
    exact Nat.dvd_one.1 (prim ▸ dvd)
  refine ⟨F', G', hF', hG', sF', sG', co', ne', prim', fun l k hk => ⟨bF l k hk, bG l k hk⟩⟩

/-- **A port over `r₂` alone forces the padded pitch.** In the sorted chart, suppose the port
`pX` lies over the receiver `r₂` of the maximum and `pY` over neither receiver. Exchanging the
names of the two ports makes `pX` the selected donor, and undoing the sort shows that the exact
divisor of the sorted pair is the padded pitch.

The data about `F`, `G`, `Q` and the ports are those of `SameAgeSorted.exists_ports`; the
parities are those of the layout of `subsec:reverse-sort`. -/
theorem SameAgeSorted.gridDivisor_eq_of_port_over_maximum {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a : ℕ}
    (S : SameAgeSorted P r₁ r₂ a) (h : IsMinimal N P.A P.B P.q) (below : OrientedBelow N)
    (lt : r₂ < r₁) (r₁F : r₁ < P.F - 1) (r₂0 : 0 < r₂)
    (evenq : Even P.q) (odd₁ : Odd r₁) (even₂ : Even r₂)
    (qf : P.q ∣ gridDivisor S.hD S.hE)
    {F G Q : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) {M w : ℕ}
    {pY pX : Label × ℕ} (hQ : IsConnectedSkew Q) (sQ : span Q = gridDivisor S.hD S.hE)
    (pre : ∀ k < gridDivisor S.hD S.hE,
      wordX Q k = wordX (rotate S.E) k ∧ wordY Q k = wordY (rotate S.E) k)
    (sF : span F = M) (sG : span G = M) (coFG : cellSchur F = cellSchur G)
    (neFG : ¬IsTranslate F G) (prim : gridDivisor hF hG = 1) (M0 : 0 < M) (twoM : 2 * M ≤ N)
    (hN : span P.A = M * gridDivisor S.hD S.hE + w) (wf : w < gridDivisor S.hD S.hE)
    (yw : pY.2 ≤ w) (xw : pX.2 ≤ w) (ne : pY ≠ pX) (labY : pY.1 = .Y) (labX : pX.1 = .Y)
    (evenY : Even pY.2) (evenX : Even pX.2) (evenw : Even w)
    (xr : pX.2 % P.q = r₂) (y₁ : pY.2 % P.q ≠ r₁) (y₂ : pY.2 % P.q ≠ r₂)
    (portD : ∀ j ≤ M, bit S.D pY.1 (j * gridDivisor S.hD S.hE + pY.2) = bit F .Y j ∧
      bit S.D pX.1 (j * gridDivisor S.hD S.hE + pX.2) = bit F .X j)
    (portE : ∀ j ≤ M, bit S.E pY.1 (j * gridDivisor S.hD S.hE + pY.2) = bit G .Y j ∧
      bit S.E pX.1 (j * gridDivisor S.hD S.hE + pX.2) = bit G .X j)
    (off : ∀ l : Label, ∀ r < gridDivisor S.hD S.hE, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * gridDivisor S.hD S.hE + w, k % gridDivisor S.hD S.hE = r →
        bit S.D l k = c ∧ bit S.E l k = c)
    (first : ∀ c ∈ classes P.q (gridDivisor S.hD S.hE) r₁,
      classList P.A (span P.A) (gridDivisor S.hD S.hE) P.q r₁ r₂ 0 c 0 =
        classList P.B (span P.A) (gridDivisor S.hD S.hE) P.q r₁ r₂ 0 c 0) :
    gridDivisor S.hD S.hE = P.q := by
  set f := gridDivisor S.hD S.hE with hf
  have shortRoom := P.shortRoom
  have r₁q : r₁ < P.q := by omega
  have r₂q := lt.trans r₁q
  have q0 := Nat.zero_lt_of_lt r₁q
  have f0 : 0 < f := Nat.zero_lt_of_lt wf
  have width : span P.A % P.q = P.F - 1 := by
    rw [P.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have end₁ : span P.A % P.q ≠ r₁ := by rw [width]; omega
  have end₂ : span P.A % P.q ≠ r₂ := by rw [width]; omega
  have same : ∀ t, P.q * t + r₁ < span P.A ↔ P.q * (t + 0) + r₂ < span P.A := by
    intro t
    rw [add_zero, P.spanA]
    have side : r₁ < P.F - 1 ↔ r₂ < P.F - 1 := by omega
    rcases lt_trichotomy t (span C / p) with lo | rfl | hi
    · have step := Nat.mul_le_mul_left P.q (show t + 1 ≤ span C / p by omega)
      rw [mul_add, mul_one] at step
      omega
    · omega
    · have step := Nat.mul_le_mul_left P.q (show span C / p + 1 ≤ t by omega)
      rw [mul_add, mul_one] at step
      omega
  obtain ⟨F', G', hF', hG', sF', sG', co', ne', prim', bits⟩ :=
    exists_exchanged_outers hF hG sF sG coFG neFG prim
  -- the port over `r₂` takes the name of the selected donor
  have unsel : ∀ c ∈ classes P.q f r₁, (Label.Y, donorRes f P.q r₂ 0 c) ≠ pY := by
    intro c hc e
    have cf : c < f := Finset.mem_range.1 (Finset.mem_filter.1 hc).1
    have dlt : partner P.q r₂ 0 c < f := partner_lt_of_same_age qf r₂q cf
    refine y₂ ?_
    rw [← (Prod.ext_iff.1 e).2]
    change (partner P.q r₂ 0 c % f) % P.q = r₂
    rw [Nat.mod_eq_of_lt dlt, partner, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt r₂q]
  have grid := sorted_pair_gridded_of_repartition below h.left h.right S.hD S.hE hF' hG' h.coequal
    (N := span P.A) (p := P.q) (r₁ := r₁) (r₂ := r₂) (e := 0) (f := f) (w := w) (M := M)
    rfl S.spanD S.spanE r₁q r₂q lt.ne' (r₂0.trans lt) r₂0 end₁ end₂ same
    h.toCounterexample.grid S.DX S.EX
    (fun k hk => by simpa using S.DY k hk) (fun k hk => by simpa using S.EY k hk)
    evenq odd₁ even₂ qf f0.ne' wf hN M0 sF' sG' co' (pY := pX) (pX := pY) xw yw labX labY ne.symm
    evenX evenY evenw unsel
    (fun j hj => by
      rw [(bits .Y j hj).1, (bits .X j hj).1]
      exact (portD j hj).symm)
    (fun j hj => by
      rw [(bits .Y j hj).2, (bits .X j hj).2]
      exact (portE j hj).symm)
    (fun l r hr nX nY => off l r hr nY nX) hQ sQ pre ne' prim' twoM first
  have fq : f ∣ P.q := by
    conv_rhs => rw [← h.divisor]
    exact dvd_gridDivisor fun j hj nz => not_not.mp fun nd => nz (grid j hj nd)
  exact Nat.dvd_antisymm fq qf

/-- **The large-exit case: a port over `r₁`.** A minimal counterexample with exit height at least
two has a sorted chart with two ports, one over the receiver `r₁` of the minimum and the other
over neither receiver. No port lies over the receiver `r₂` of the maximum. -/
theorem exists_port_over_minimum_of_large_exit {N p : ℕ} {C C' : Diagram}
    (h : IsMinimal N C C' p) (large : 2 ≤ heightTo C (span C % p + 1))
    (below : OrientedBelow N) :
    ∃ (q : ℕ) (A B : Diagram) (LF LS : List (Option (Label × ℕ)))
      (P : SortPadding N q A B LF LS) (r₁ r₂ a : ℕ) (S : SameAgeSorted P r₁ r₂ a)
      (pY pX : Label × ℕ),
      IsMinimal N P.A P.B P.q ∧ P.q ∣ gridDivisor S.hD S.hE ∧ pY.1 = .Y ∧ pX.1 = .Y ∧
      pY ≠ pX ∧
      (∀ l : Label, ∀ r < gridDivisor S.hD S.hE, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
        ∀ k ≤ span P.A, k % gridDivisor S.hD S.hE = r → bit S.D l k = c ∧ bit S.E l k = c) ∧
      (pY.2 % P.q = r₁ ∧ pX.2 % P.q ≠ r₁ ∧ pX.2 % P.q ≠ r₂ ∨
        pX.2 % P.q = r₁ ∧ pY.2 % P.q ≠ r₁ ∧ pY.2 % P.q ≠ r₂) := by
  classical
  obtain ⟨q₁, A₁, B₁, LF, LS, P, r₁, r₂, a, S, hP, -, lt, r₁F, -, -, -, -, -, r₂0, first, second,
    agree, evenq, oF, odd₁, even₂, positions, ends, k, kN, k₁, k₂, kd⟩ :=
    exists_sorted_chart_of_large_exit h large
  have q0 := Nat.zero_lt_of_lt hP.one_lt
  have shortRoom := P.shortRoom
  have r₁q : r₁ < P.q := by omega
  have r₂q := lt.trans r₁q
  obtain ⟨qf, F, G, Q, hF, hG, M, w, pY, pX, ⟨hQ, sQ, pre⟩,
    ⟨sF, sG, coFG, neFG, prim, M0, twoM⟩, ⟨hN, wf, yw, xw, ne⟩, portD, portE, off,
    ⟨varY, varX⟩, firstAge, undo⟩ :=
    S.exists_ports hP lt r₁q r₂0 (.inl r₁F) first second agree
  set f := gridDivisor S.hD S.hE with hf
  have labY : pY.1 = .Y := (positions _ varY).1
  have labX : pX.1 = .Y := (positions _ varX).1
  have f0 : 0 < f := Nat.zero_lt_of_lt wf
  have res (n : ℕ) : n % f % P.q = n % P.q := Nat.mod_mod_of_dvd _ qf
  -- the difference outside the operands puts one port over neither receiver
  have outside : (pY.2 % P.q ≠ r₁ ∧ pY.2 % P.q ≠ r₂) ∨
      (pX.2 % P.q ≠ r₁ ∧ pX.2 % P.q ≠ r₂) := by
    have outD : bit S.D .Y k = bit P.A .Y k := by
      rw [S.DY k kN, ite_eq_right (fun e => k₁ e.2), ite_eq_right (fun e => k₂ e.2)]
    have outE : bit S.E .Y k = bit P.B .Y k := by
      rw [S.EY k kN, ite_eq_right (fun e => k₁ e.2), ite_eq_right (fun e => k₂ e.2)]
    have port : (Label.Y, k % f) = pY ∨ (Label.Y, k % f) = pX := by
      by_contra! c
      obtain ⟨v, hv⟩ := off .Y (k % f) (Nat.mod_lt _ f0) c.1 c.2
      have z := hv k (by omega) rfl
      exact kd (by rw [← outD, ← outE, z.1, z.2])
    rcases port with o | o
    · rw [← o]
      exact .inl (by simpa only [res] using And.intro k₁ k₂)
    · rw [← o]
      exact .inr (by simpa only [res] using And.intro k₁ k₂)
  -- at the padded pitch both receivers are nonconstant and only one port is free for them
  have fq : f ≠ P.q := by
    intro e
    have mem (r : ℕ) (hr : r = r₁ ∨ r = r₂) : (Label.Y, r) = pY ∨ (Label.Y, r) = pX := by
      by_contra! c
      have rq : r < P.q := by omega
      have rF : r < P.F - 1 := by omega
      have dv : span P.A / P.q = span A₁ / q₁ := by
        rw [P.spanA, Nat.mul_add_div q0, Nat.div_eq_of_lt (show P.F - 1 < P.q by omega), add_zero]
      have le : P.q * (span P.A / P.q) + r ≤ span P.A := by
        rw [dv, P.spanA]
        omega
      have rN : r ≤ span P.A := by omega
      have md : (P.q * (span P.A / P.q) + r) % P.q = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rq]
      have dm : (P.q * (span P.A / P.q) + r) / P.q * P.q = P.q * (span P.A / P.q) := by
        rw [Nat.mul_add_div q0, Nat.div_eq_of_lt rq, add_zero, mul_comm]
      obtain ⟨v, hv⟩ := off .Y r (e.symm ▸ rq) c.1 c.2
      have z := (hv r (rN.trans hN.le) (by rw [e, Nat.mod_eq_of_lt rq])).1
      have t := (hv _ (le.trans hN.le) (by rw [e, md])).1
      have h₁ := ends r₁ (.inl rfl)
      have h₂ := ends r₂ (.inr rfl)
      have at0₁ : bit S.D .Y r = 1 := by
        rw [S.DY r rN, Nat.mod_eq_of_lt rq, Nat.div_eq_of_lt rq, zero_mul, zero_add, zero_add,
          h₁.1, h₂.1, (ends r hr).1]
        simp only [min_self, max_self, ite_self]
      have last : bit S.D .Y (P.q * (span P.A / P.q) + r) = 0 := by
        rw [S.DY _ le, md, dm, h₁.2.2.1, h₂.2.2.1, (ends r hr).2.2.1]
        simp only [min_self, max_self, ite_self]
      omega
    have d₁₂ : (Label.Y, r₁) ≠ (Label.Y, r₂) := fun c => lt.ne' (Prod.mk.inj c).2
    have atRes (z : Label × ℕ) (r : ℕ) (rq : r < P.q) (e : (Label.Y, r) = z) : z.2 % P.q = r := by
      rw [← e, Nat.mod_eq_of_lt rq]
    rcases outside with o | o
    · rcases mem r₁ (.inl rfl) with m₁ | m₁
      · exact o.1 (atRes _ _ r₁q m₁)
      rcases mem r₂ (.inr rfl) with m₂ | m₂
      · exact o.2 (atRes _ _ r₂q m₂)
      exact d₁₂ (m₁.trans m₂.symm)
    · rcases mem r₁ (.inl rfl) with m₁ | m₁
      swap
      · exact o.1 (atRes _ _ r₁q m₁)
      rcases mem r₂ (.inr rfl) with m₂ | m₂
      swap
      · exact o.2 (atRes _ _ r₂q m₂)
      exact d₁₂ (m₁.trans m₂.symm)
  have off' := off
  rw [← hN] at off'
  refine ⟨q₁, A₁, B₁, LF, LS, P, r₁, r₂, a, S, pY, pX, hP, qf, labY, labX, ne, off', ?_⟩
  -- one port is over `r₁`
  have low : pY.2 % P.q = r₁ ∨ pX.2 % P.q = r₁ := by
    by_contra! n
    have qm := Nat.even_iff.1 evenq
    have two : 2 ∣ P.q := Nat.dvd_of_mod_eq_zero qm
    have parity (m : ℕ) (hm : Even (m % P.q)) : Even m := by
      rw [Nat.even_iff, ← Nat.mod_mod_of_dvd m two]
      exact Nat.even_iff.1 hm
    have evenY := parity _ ((positions _ varY).2 n.1)
    have evenX := parity _ ((positions _ varX).2 n.2)
    have evenw : Even w := by
      have Fm := Nat.odd_iff.1 oF
      have sw : span P.A % 2 = w % 2 := by
        have two' : 2 ∣ M * f := dvd_mul_of_dvd_right (two.trans qf) M
        rw [hN, Nat.add_mod, Nat.mod_eq_zero_of_dvd two', zero_add, Nat.mod_mod]
      have sq : span P.A % 2 = 0 := by
        have two' : 2 ∣ P.q * (span A₁ / q₁) := dvd_mul_of_dvd_left two _
        rw [P.spanA, Nat.add_mod, Nat.mod_eq_zero_of_dvd two', zero_add, Nat.mod_mod]
        omega
      exact Nat.even_iff.2 (sw.symm.trans sq)
    by_cases x₂ : pX.2 % P.q = r₂
    · have y : pY.2 % P.q ≠ r₁ ∧ pY.2 % P.q ≠ r₂ := by
        rcases outside with o | o
        · exact o
        · exact (o.2 x₂).elim
      exact fq (S.gridDivisor_eq_of_port_over_maximum hP below lt r₁F r₂0 evenq odd₁ even₂ qf hF hG
        hQ sQ pre sF sG coFG neFG prim M0 twoM hN wf yw xw ne labY labX evenY evenX evenw x₂ y.1
        y.2 portD portE off firstAge)
    · exact fq (undo below evenq odd₁ even₂ labY labX evenY evenX evenw x₂)
  have ne₁₂ := lt.ne
  omega

end SkewExistenceAyb.PhaseCoords.SortForm
