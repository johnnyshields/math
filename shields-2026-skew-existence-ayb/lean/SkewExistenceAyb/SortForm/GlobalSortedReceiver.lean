/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.GlobalSortedPorts

/-!
# A port over the maximum receiver

`subsec:reverse-sort` and `prop:exact-grid`. Suppose a port of the sorted chart lies over the
receiver `r₂` of the maximum and the other port lies off both operands. Then the matching
minimum slot is zero, so undoing the sort splits the list of that port into two disjoint parts
at the two receivers, on each word and on the whole true horizon. The port is not in the first
padded period, and the two initial receiver slots of the padded pair are full.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewExistenceAyb.Classification

/-- **The inverse sort at a port over `r₂`.** Here `f` is a multiple of the padded pitch,
`s ≤ w` is the phase of the port, `F` and `G` carry its two lists, and every other slot of the
sorted pair over a receiver is constant and common to the two words. The partner phase is
`s / q * q + r₁`. -/
theorem SameAgeSorted.receiver_partition {N p : ℕ} {C C' : Diagram}
    {LF LS : List (Option (Label × ℕ))} {P : SortPadding N p C C' LF LS} {r₁ r₂ a : ℕ}
    (S : SameAgeSorted P r₁ r₂ a) (h : IsMinimal N P.A P.B P.q)
    (lt : r₂ < r₁) (r₁F : r₁ < P.F - 1)
    (ends : ∀ r, r = r₁ ∨ r = r₂ → bit P.A .Y r = 1 ∧ bit P.B .Y r = 1 ∧
      bit P.A .Y (P.q * (span P.A / P.q) + r) = 0 ∧
      bit P.B .Y (P.q * (span P.A / P.q) + r) = 0)
    {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) {f M w s : ℕ}
    (qf : P.q ∣ f) (hN : span P.A = M * f + w) (wf : w < f) (sw : s ≤ w) (sr : s % P.q = r₂)
    (sF : span F = M) (sG : span G = M)
    (port : ∀ j ≤ M, bit S.D .Y (j * f + s) = bit F .X j ∧
      bit S.E .Y (j * f + s) = bit G .X j)
    (off : ∀ r < f, r % P.q = r₁ ∨ r % P.q = r₂ → r ≠ s → ∃ c : ℤ,
      ∀ k ≤ M * f + w, k % f = r → bit S.D .Y k = c ∧ bit S.E .Y k = c) :
    P.q ≤ s ∧ s / P.q * P.q + r₁ < w ∧
    (∀ j ≤ M,
      (bit S.D .Y (j * f + (s / P.q * P.q + r₁)) = 0 ∧
        bit S.E .Y (j * f + (s / P.q * P.q + r₁)) = 0) ∧
      (min (bit P.A .Y (j * f + (s / P.q * P.q + r₁))) (bit P.A .Y (j * f + s)) = 0 ∧
        bit P.A .Y (j * f + (s / P.q * P.q + r₁)) + bit P.A .Y (j * f + s) = bit F .X j) ∧
      (min (bit P.B .Y (j * f + (s / P.q * P.q + r₁))) (bit P.B .Y (j * f + s)) = 0 ∧
        bit P.B .Y (j * f + (s / P.q * P.q + r₁)) + bit P.B .Y (j * f + s) = bit G .X j)) ∧
    (∀ j ≤ M, ∀ r, r = r₁ ∨ r = r₂ →
      bit P.A .Y (j * f + r) = 1 ∧ bit P.B .Y (j * f + r) = 1) ∧
    (s ≠ w / P.q * P.q + r₂ → ∀ j ≤ M, ∀ r, r = r₁ ∨ r = r₂ →
      bit P.A .Y (j * f + (w / P.q * P.q + r)) = 0 ∧
        bit P.B .Y (j * f + (w / P.q * P.q + r)) = 0) := by
  have shortRoom := P.shortRoom
  have r₁q : r₁ < P.q := by omega
  have r₂q := lt.trans r₁q
  have q0 := Nat.zero_lt_of_lt r₁q
  have sB : span P.B = span P.A := P.spanB
  have wq : w % P.q = P.F - 1 := by
    have e : span P.A % P.q = P.F - 1 := by
      rw [P.spanA, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rwa [hN, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right qf M), zero_add,
      Nat.mod_mod] at e
  have wdec := Nat.div_add_mod' w P.q
  have sdec := Nat.div_add_mod' s P.q
  set x := s / P.q * P.q with hx
  set y := w / P.q * P.q with hy
  have qx : P.q ∣ x := dvd_mul_left _ _
  have qy : P.q ∣ y := dvd_mul_left _ _
  have xy : x ≤ y := Nat.mul_le_mul_right _ (Nat.div_le_div_right sw)
  have res (n r : ℕ) (qn : P.q ∣ n) (rq : r < P.q) : (n + r) % P.q = r := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd qn, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt rq]
  -- every position used lies on the true horizon
  have fits (j n : ℕ) (hj : j ≤ M) (hn : n < w) : j * f + n < span P.A := by
    have := Nat.mul_le_mul_right f hj
    omega
  have mulF (j : ℕ) : P.q ∣ j * f := dvd_mul_of_dvd_right qf j
  -- the two receivers of one period, before and after the sort
  have sorted (n : ℕ) (qn : P.q ∣ n) (le : n + r₁ < span P.A) :
      (bit S.D .Y (n + r₁) = min (bit P.A .Y (n + r₁)) (bit P.A .Y (n + r₂)) ∧
        bit S.D .Y (n + r₂) = max (bit P.A .Y (n + r₁)) (bit P.A .Y (n + r₂))) ∧
      (bit S.E .Y (n + r₁) = min (bit P.B .Y (n + r₁)) (bit P.B .Y (n + r₂)) ∧
        bit S.E .Y (n + r₂) = max (bit P.B .Y (n + r₁)) (bit P.B .Y (n + r₂))) := by
    have le₂ : n + r₂ < span P.A := by omega
    have base (r : ℕ) (rq : r < P.q) : (n + r) / P.q * P.q = n := by
      obtain ⟨m, rfl⟩ := qn
      rw [Nat.mul_add_div q0, Nat.div_eq_of_lt rq, add_zero, mul_comm]
    have ne : ¬(n + r₂ < span P.A ∧ (n + r₂) % P.q = r₁) := fun c =>
      lt.ne ((res n r₂ qn r₂q).symm.trans c.2)
    have m₁ : n + r₁ < span P.A ∧ (n + r₁) % P.q = r₁ := ⟨le, res n r₁ qn r₁q⟩
    have m₂ : n + r₂ < span P.A ∧ (n + r₂) % P.q = r₂ := ⟨le₂, res n r₂ qn r₂q⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [S.DY _ le.le, ite_eq_left m₁, base r₁ r₁q]
    · rw [S.DY _ le₂.le, ite_eq_right ne, ite_eq_left m₂, base r₂ r₂q]
    · rw [S.EY _ le.le, ite_eq_left m₁, base r₁ r₁q]
    · rw [S.EY _ le₂.le, ite_eq_right ne, ite_eq_left m₂, base r₂ r₂q]
  have binA (n : ℕ) (hn : n ≤ span P.A) : bit P.A .Y n = 0 ∨ bit P.A .Y n = 1 :=
    Grids.bit_binary h.left .Y hn
  have binB (n : ℕ) (hn : n ≤ span P.A) : bit P.B .Y n = 0 ∨ bit P.B .Y n = 1 :=
    Grids.bit_binary h.right .Y (sB.symm ▸ hn)
  -- the list of the port ends in zero
  have tailF : bit F .X M = 0 := by
    have c := (closedWord_wordX_wordY hF).cap_span.2
    rw [sF] at c
    change 1 - wordX F M = 0
    rw [c, sub_self]
  have tailG : bit G .X M = 0 := by
    have c := (closedWord_wordX_wordY hG).cap_span.2
    rw [sG] at c
    change 1 - wordX G M = 0
    rw [c, sub_self]
  have s' : x + r₁ < w := by omega
  -- the partner slot is constant, and its last value is zero
  have partner : ∀ j ≤ M,
      bit S.D .Y (j * f + (x + r₁)) = 0 ∧ bit S.E .Y (j * f + (x + r₁)) = 0 := by
    have pres : (x + r₁) % P.q = r₁ := res x r₁ qx r₁q
    obtain ⟨c, hc⟩ := off (x + r₁) (s'.trans wf) (.inl pres)
      (fun e => lt.ne' (pres.symm.trans (e ▸ sr)))
    have val (j : ℕ) (hj : j ≤ M) : bit S.D .Y (j * f + (x + r₁)) = c ∧
        bit S.E .Y (j * f + (x + r₁)) = c := by
      refine hc _ ?_ ?_
      · have := fits j _ hj s'
        omega
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (s'.trans wf)]
    have le := fits M _ le_rfl s'
    rw [← add_assoc] at le
    have top := sorted (M * f + x) (Nat.dvd_add (mulF M) qx) le
    have eD := (val M le_rfl).1
    have eE := (val M le_rfl).2
    have pM := port M le_rfl
    have at₂ : M * f + s = M * f + x + r₂ := by omega
    rw [at₂, tailF, tailG] at pM
    rw [← add_assoc] at eD eE
    have b₁ := binA _ le.le
    have b₂ := binA (M * f + x + r₂) (by omega)
    have c0 : c = 0 := by
      have t₁ := top.1.1
      have t₂ := top.1.2
      omega
    intro j hj
    exact ⟨(val j hj).1.trans c0, (val j hj).2.trans c0⟩
  have split : ∀ j ≤ M,
      (min (bit P.A .Y (j * f + (x + r₁))) (bit P.A .Y (j * f + s)) = 0 ∧
        bit P.A .Y (j * f + (x + r₁)) + bit P.A .Y (j * f + s) = bit F .X j) ∧
      (min (bit P.B .Y (j * f + (x + r₁))) (bit P.B .Y (j * f + s)) = 0 ∧
        bit P.B .Y (j * f + (x + r₁)) + bit P.B .Y (j * f + s) = bit G .X j) := by
    intro j hj
    have le := fits j _ hj s'
    rw [← add_assoc] at le
    have both := sorted (j * f + x) (Nat.dvd_add (mulF j) qx) le
    have zero := partner j hj
    have pj := port j hj
    have at₂ : j * f + s = j * f + x + r₂ := by omega
    rw [at₂] at pj ⊢
    rw [← add_assoc] at zero ⊢
    rw [both.1.1, both.2.1] at zero
    rw [both.1.2, both.2.2] at pj
    have a₁ := binA _ le.le
    have a₂ := binA (j * f + x + r₂) (by omega)
    have b₁ := binB _ le.le
    have b₂ := binB (j * f + x + r₂) (by omega)
    omega
  -- the two initial receivers
  have r₁w : r₁ < w := by omega
  have le₀ : 0 + r₁ < span P.A := by
    have := fits 0 _ (Nat.zero_le _) r₁w
    omega
  have start := sorted 0 (dvd_zero _) le₀
  simp only [zero_add] at start
  have head₁ := ends r₁ (.inl rfl)
  have head₂ := ends r₂ (.inr rfl)
  have later : P.q ≤ s := by
    by_contra! small
    have x0 : x = 0 := by rw [hx, Nat.div_eq_of_lt small, zero_mul]
    have zero := (partner 0 (Nat.zero_le _)).1
    rw [zero_mul, zero_add, x0, zero_add, start.1.1, head₁.1, head₂.1, min_self] at zero
    exact one_ne_zero zero
  have full : ∀ j ≤ M, ∀ r, r = r₁ ∨ r = r₂ →
      bit P.A .Y (j * f + r) = 1 ∧ bit P.B .Y (j * f + r) = 1 := by
    have const (r : ℕ) (hr : r = r₁ ∨ r = r₂) (j : ℕ) (hj : j ≤ M) :
        bit S.D .Y (j * f + r) = bit S.D .Y r ∧ bit S.E .Y (j * f + r) = bit S.E .Y r := by
      have rw₁ : r < w := by rcases hr with rfl | rfl <;> omega
      have rq : r < P.q := by rcases hr with rfl | rfl <;> omega
      obtain ⟨c, hc⟩ := off r (rw₁.trans wf)
        (by rwa [Nat.mod_eq_of_lt rq]) (fun e => by omega)
      have val (i : ℕ) (hi : i ≤ M) : bit S.D .Y (i * f + r) = c ∧
          bit S.E .Y (i * f + r) = c := by
        refine hc _ ?_ ?_
        · have := fits i _ hi rw₁
          omega
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rw₁.trans wf)]
      have z := val 0 (Nat.zero_le _)
      rw [zero_mul, zero_add] at z
      exact ⟨(val j hj).1.trans z.1.symm, (val j hj).2.trans z.2.symm⟩
    intro j hj r hr
    have le := fits j _ hj r₁w
    have both := sorted (j * f) (mulF j) le
    have c₁ := (const r₁ (.inl rfl) j hj)
    rw [both.1.1, both.2.1, start.1.1, start.2.1, head₁.1, head₂.1, head₁.2.1, head₂.2.1,
      min_self] at c₁
    have a₁ := binA _ le.le
    have a₂ := binA (j * f + r₂) (by omega)
    have b₁ := binB _ le.le
    have b₂ := binB (j * f + r₂) (by omega)
    rcases hr with rfl | rfl <;> omega
  refine ⟨later, s', fun j hj => ⟨partner j hj, split j hj⟩, full, fun last j hj r hr => ?_⟩
  -- the last period, when the port is not there
  have lastPos (r : ℕ) (hr : r = r₁ ∨ r = r₂) :
      P.q * (span P.A / P.q) + r = M * f + (y + r) := by
    have e : span P.A = M * f + y + (P.F - 1) := by omega
    have d : P.q ∣ M * f + y := Nat.dvd_add (mulF M) qy
    have : P.q * (span P.A / P.q) = M * f + y := by
      rw [e]
      obtain ⟨m, hm⟩ := d
      rw [hm, Nat.mul_add_div q0, Nat.div_eq_of_lt (show P.F - 1 < P.q by omega), add_zero]
    omega
  have yw : y + r₁ < w := by omega
  have const (r : ℕ) (hr : r = r₁ ∨ r = r₂) (j : ℕ) (hj : j ≤ M) :
      bit S.D .Y (j * f + (y + r)) = 0 ∧ bit S.E .Y (j * f + (y + r)) = 0 := by
    have rw₁ : y + r < w := by rcases hr with rfl | rfl <;> omega
    have rq : r < P.q := by rcases hr with rfl | rfl <;> omega
    have rs : (y + r) % P.q = r := res y r qy rq
    obtain ⟨c, hc⟩ := off (y + r) (rw₁.trans wf) (by rwa [rs]) (by
      intro e
      rcases hr with rfl | rfl
      · exact lt.ne' (rs.symm.trans (e ▸ sr))
      · exact last e.symm)
    have val (i : ℕ) (hi : i ≤ M) : bit S.D .Y (i * f + (y + r)) = c ∧
        bit S.E .Y (i * f + (y + r)) = c := by
      refine hc _ ?_ ?_
      · have := fits i _ hi rw₁
        omega
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rw₁.trans wf)]
    have le := fits M _ le_rfl yw
    rw [← add_assoc] at le
    have top := sorted (M * f + y) (Nat.dvd_add (mulF M) qy) le
    have e₁ := ends r₁ (.inl rfl)
    have e₂ := ends r₂ (.inr rfl)
    rw [lastPos r₁ (.inl rfl), ← add_assoc] at e₁
    rw [lastPos r₂ (.inr rfl), ← add_assoc] at e₂
    have z := val M le_rfl
    have c0 : c = 0 := by
      rw [← add_assoc] at z
      rcases hr with rfl | rfl
      · rw [top.1.1, e₁.2.2.1, e₂.2.2.1, min_self] at z
        exact z.1.symm
      · rw [top.1.2, e₁.2.2.1, e₂.2.2.1, max_self] at z
        exact z.1.symm
    exact ⟨(val j hj).1.trans c0, (val j hj).2.trans c0⟩
  have le := fits j _ hj yw
  rw [← add_assoc] at le
  have both := sorted (j * f + y) (Nat.dvd_add (mulF j) qy) le
  have z₁ := const r₁ (.inl rfl) j hj
  have z₂ := const r₂ (.inr rfl) j hj
  rw [← add_assoc] at z₁ z₂ ⊢
  rw [both.1.1, both.2.1] at z₁
  rw [both.1.2, both.2.2] at z₂
  have a₁ := binA _ le.le
  have a₂ := binA (j * f + y + r₂) (by omega)
  have b₁ := binB _ le.le
  have b₂ := binB (j * f + y + r₂) (by omega)
  rcases hr with rfl | rfl <;> omega

/-- **The large-exit case with a port over `r₂`.** A minimal counterexample with exit height at
least two has a sorted chart with two ports such that, if the second port is over the receiver
`r₂` of the maximum and the first is over neither receiver, the list of the second port is
split by the inverse sort into two disjoint lists of the padded pair, with a common first
letter on the two words. The outers of the chart are primitive, nonliteral, of span `M` with
`2 * M ≤ N`. -/
theorem exists_receiver_partition_of_large_exit {N p : ℕ} {C C' : Diagram}
    (h : IsMinimal N C C' p) (large : 2 ≤ heightTo C (span C % p + 1)) :
    ∃ (q : ℕ) (A B : Diagram) (LF LS : List (Option (Label × ℕ)))
      (P : SortPadding N q A B LF LS) (r₁ r₂ a : ℕ) (S : SameAgeSorted P r₁ r₂ a)
      (F G : Diagram) (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (M w : ℕ)
      (pY pX : Label × ℕ),
      (IsMinimal N P.A P.B P.q ∧ r₂ < r₁ ∧ r₁ < P.F - 1) ∧
      (span F = M ∧ span G = M ∧ cellSchur F = cellSchur G ∧ ¬IsTranslate F G ∧
        gridDivisor hF hG = 1 ∧ 0 < M ∧ 2 * M ≤ N) ∧
      (span P.A = M * gridDivisor S.hD S.hE + w ∧ w < gridDivisor S.hD S.hE ∧
        P.q ∣ gridDivisor S.hD S.hE ∧ pY.1 = .Y ∧ pX.1 = .Y ∧ pY.2 ≤ w ∧ pX.2 ≤ w ∧
        pY ≠ pX) ∧
      (pX.2 % P.q = r₂ → pY.2 % P.q ≠ r₁ → pY.2 % P.q ≠ r₂ →
        P.q ≤ pX.2 ∧ pX.2 / P.q * P.q + r₁ < w ∧
        (bit P.A .Y (pX.2 / P.q * P.q + r₁) = bit P.B .Y (pX.2 / P.q * P.q + r₁) ∧
          bit P.A .Y pX.2 = bit P.B .Y pX.2) ∧
        (∀ j ≤ M,
          (bit S.D .Y (j * gridDivisor S.hD S.hE + (pX.2 / P.q * P.q + r₁)) = 0 ∧
            bit S.E .Y (j * gridDivisor S.hD S.hE + (pX.2 / P.q * P.q + r₁)) = 0) ∧
          (min (bit P.A .Y (j * gridDivisor S.hD S.hE + (pX.2 / P.q * P.q + r₁)))
              (bit P.A .Y (j * gridDivisor S.hD S.hE + pX.2)) = 0 ∧
            bit P.A .Y (j * gridDivisor S.hD S.hE + (pX.2 / P.q * P.q + r₁)) +
              bit P.A .Y (j * gridDivisor S.hD S.hE + pX.2) = bit F .X j) ∧
          (min (bit P.B .Y (j * gridDivisor S.hD S.hE + (pX.2 / P.q * P.q + r₁)))
              (bit P.B .Y (j * gridDivisor S.hD S.hE + pX.2)) = 0 ∧
            bit P.B .Y (j * gridDivisor S.hD S.hE + (pX.2 / P.q * P.q + r₁)) +
              bit P.B .Y (j * gridDivisor S.hD S.hE + pX.2) = bit G .X j)) ∧
        (∀ j ≤ M, ∀ r, r = r₁ ∨ r = r₂ →
          bit P.A .Y (j * gridDivisor S.hD S.hE + r) = 1 ∧
            bit P.B .Y (j * gridDivisor S.hD S.hE + r) = 1) ∧
        (pX.2 ≠ w / P.q * P.q + r₂ → ∀ j ≤ M, ∀ r, r = r₁ ∨ r = r₂ →
          bit P.A .Y (j * gridDivisor S.hD S.hE + (w / P.q * P.q + r)) = 0 ∧
            bit P.B .Y (j * gridDivisor S.hD S.hE + (w / P.q * P.q + r)) = 0)) := by
  classical
  obtain ⟨q₁, A₁, B₁, LF, LS, P, r₁, r₂, a, S, hP, -, lt, r₁F, -, lagS, -, fa, -, r₂0, first,
    second, agree, -, -, -, -, positions, ends, -⟩ := exists_sorted_chart_of_large_exit h large
  have shortRoom := P.shortRoom
  have r₁q : r₁ < P.q := by omega
  obtain ⟨qf, F, G, -, hF, hG, M, w, pY, pX, -, ⟨sF, sG, coFG, neFG, prim, M0, twoM⟩,
    ⟨hN, wf, yw, xw, ne⟩, portD, portE, off, ⟨varY, varX⟩, -, -⟩ :=
    S.exists_ports hP lt r₁q r₂0 (.inl r₁F) first second agree
  set f := gridDivisor S.hD S.hE with hf
  have labY : pY.1 = .Y := (positions _ varY).1
  have labX : pX.1 = .Y := (positions _ varX).1
  refine ⟨q₁, A₁, B₁, LF, LS, P, r₁, r₂, a, S, F, G, hF, hG, M, w, pY, pX, ⟨hP, lt, r₁F⟩,
    ⟨sF, sG, coFG, neFG, prim, M0, twoM⟩, ⟨hN, wf, qf, labY, labX, yw, xw, ne⟩,
    fun xr y₁ y₂ => ?_⟩
  have out := S.receiver_partition hP lt r₁F ends hF hG qf hN wf xw xr sF sG
    (fun j hj => by
      have d := (portD j hj).2
      have e := (portE j hj).2
      rw [labX] at d e
      exact ⟨d, e⟩)
    (fun r rf rr rs => by
      refine off .Y r rf (fun c => ?_) (fun c => rs (congrArg Prod.snd c))
      have : r = pY.2 := congrArg Prod.snd c
      subst this
      exact rr.elim y₁ y₂)
  obtain ⟨later, s', split, full, last⟩ := out
  -- the partner and the port precede the retained lag
  have lag0 : 0 < P.q * a := by
    refine Nat.pos_of_ne_zero fun z => lagS.differ ?_
    rw [z, uA_zero, uA_zero]
  have fle : f ≤ P.q * a := Nat.le_of_dvd lag0 fa
  have le (n : ℕ) (nw : n ≤ w) : bit P.A .Y n = bit P.B .Y n :=
    agree n (by omega) (by omega) .Y
  exact ⟨later, s', ⟨le _ s'.le, le _ xw⟩, split, full, last⟩

end SkewExistenceAyb.PhaseCoords.SortForm
