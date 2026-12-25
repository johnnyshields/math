/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Transfers
import SkewExistenceAyb.Top.Periods

/-!
# The full period at a later first site

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:all-earlier`, when `q ≠ p`: with `E`
the gcd of `p` and the exponents of the carrier pairs below `p`, every `y^v`, `0 < v < E`, has
period `E` on its whole fitted range, off `E ℤ` when `v = H`.

* `read_mod`: a fitted position is read modulo `p`.
* `full_period`: the theorem.

**Differs from the paper's route.**  Each counted pair is used through `eq:homogeneous-average`
on the classes whose third leg is private, the zero class included; the remaining class follows by
reflection.  The pairs near the far end need no separate argument here, because `q ≥ 2 p` leaves
room for the whole cycle.
-/

namespace SkewExistenceAyb.FullDiagonal

open Function Finset SkewExistenceAyb.Top

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

/-- A fitted position of `y^s` is read modulo `p`, when the `p`-period holds on the whole fitted
range or the position is regular. -/
theorem read_mod (T : TopData N p d H q G x y) (hqp : q ≠ p) {s : ℕ}
    (hreg : YRegular N p d H y s) (hsing : YSingular N p d H q y s) {m : ℤ}
    (hm : ¬d ∣ (s : ℤ) - H ∨ (¬d ∣ m ∧ ¬d ∣ H - s - m)) (h0 : 0 ≤ m) (hH : m ≤ N + H - s) :
    y s m = y s (m % p) := by
  have hp := T.p_pos
  have hHd := T.H_lt
  have hH0 := T.H_nonneg
  have hfive := T.five
  have hdp : d ≤ p := Int.le_of_dvd hp T.d_dvd
  by_cases hmN : m ≤ N
  · refine TopData.y_emod (N := N) (H := H) (y := y) (v := s) hp
      (fun j => ¬d ∣ (s : ℤ) - H ∨ (¬d ∣ j ∧ ¬d ∣ H - s - j)) (fun j c => ?_)
      (fun j hj h0 h1 h2 => ?_) hm h0 hmN hH
    · have h1 : d ∣ c * p := T.d_dvd.mul_left c
      rw [dvd_add_left h1, show H - (s : ℤ) - (j + c * p) = H - s - j - c * p by ring,
        dvd_sub_left h1]
    · rcases hj with h | h
      · exact hsing h j h0 h1 h2 (fun c => hqp c.1) (fun c => hqp c.1)
      · exact hreg j h.1 h.2 h0 h1 h2
  have h1 : y s m = 0 := by
    by_contra h
    have := (T.y_supp _ _ h).2.2.1
    omega
  have h2 : m % p = m - N := by
    obtain ⟨c, hc⟩ := T.p_dvd_N
    rw [show m = (m - N) + p * c by omega, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [h1, h2]
  by_contra h
  have := (T.y_supp _ _ (Ne.symm h)).2.1
  omega

/-- **The full period at a later first site** (`q ≠ p`).  Let `E` be the gcd of `p` and the
exponents of the carrier pairs below `p`.  Then `d ∣ E ∣ p`, `2 E ≤ q`, and every `y^v`,
`0 < v < E`, has period `E` at all fitted positions, off `E ℤ` when `v = H`. -/
theorem full_period (T : TopLists N p d H q G x y) (hqp : q ≠ p) :
    ∃ E : ℤ, 0 < E ∧ AddSubgroup.closure (insert p (countedExponents x N p q))
        = AddSubgroup.zmultiples E ∧ d ∣ E ∧ E ∣ p ∧ 2 * E ≤ q ∧
      ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ i, ((v : ℤ) = H → ¬E ∣ i) → 0 ≤ i → i + E ≤ N →
        i + E ≤ N + H - v → y v (i + E) = y v i := by
  obtain ⟨E, hE0, hE, hdE, hEp, h2E⟩ := T.measured_step (fun h => hqp h.1)
  refine ⟨E, hE0, hE, hdE, hEp, h2E, fun v hv0 hvE i hi hi0 hiN hiH => ?_⟩
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hfive := T.five
  have h2p := T.toTopData.two_mul_le hqp
  have hdE' : d ≤ E := Int.le_of_dvd hE0 hdE
  have hEN : E ∣ N := hEp.trans T.p_dvd_N
  have hEp' : E ≤ p := Int.le_of_dvd hp hEp
  have TE : TopData N p E H q G x y :=
    { T.toTopData with
      d_pos := hE0
      d_dvd := hEp
      H_lt := by omega
      G_periodic := fun i => by
        obtain ⟨c, hc⟩ := hdE
        have := Periodic.int_mul T.G_periodic c i
        simp only [Int.cast_id] at this
        rwa [show i + E = i + c * d by rw [hc]; ring] }
  have hmem : ∀ e ∈ countedExponents x N p q, E ∣ e := fun e he =>
    Int.mem_zmultiples_iff.1 (hE ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem _ he))
  have hcount : ∀ (u : ℕ) (a : ℤ), 0 < u → (u : ℤ) < p → x u a ≠ 0 →
      N - a ∈ countedExponents x N p q ∧ a + u ∈ countedExponents x N p q := fun u a h1 h2 h3 =>
    ⟨⟨u, a, h1, h2, h3, fun h => absurd h hqp, Or.inl rfl⟩,
      ⟨u, a, h1, h2, h3, fun h => absurd h hqp, Or.inr rfl⟩⟩
  have hgrid : ∀ (u : ℕ) (a : ℤ), 0 < u → (u : ℤ) < p → x u a ≠ 0 → E ∣ a ∧ E ∣ (u : ℤ) := by
    intro u a h1 h2 h3
    have c := hcount u a h1 h2 h3
    have ha : E ∣ a := by
      have := hEN.sub (hmem _ c.1)
      rwa [sub_sub_cancel] at this
    refine ⟨ha, ?_⟩
    have := (hmem _ c.2).sub ha
    rwa [add_sub_cancel_left] at this
  have trans := transfers_of_grid TE hqp fun u h1 h2 a ha => Or.inl (hgrid u a h1 h2 ha)
  -- `E ∤ s - H` for the grades `s ≡ v`
  have hvH : (v : ℤ) ≠ H → ∀ s : ℤ, E ∣ (v : ℤ) - s → ¬E ∣ s - H := by
    intro h s hs c
    have h1 : E ∣ (v : ℤ) - H := by
      have := hs.add c
      rwa [sub_add_sub_cancel] at this
    refine h (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)))
  obtain ⟨np, hnp⟩ : ∃ k : ℕ, (k : ℤ) = p := ⟨p.toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ k : ℕ, (k : ℤ) = E := ⟨E.toNat, by omega⟩
  have : NeZero np := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hdvd : n ∣ np := by
    rw [← Int.natCast_dvd_natCast, hn, hnp]
    exact hEp
  obtain ⟨mm, hmm⟩ := hdvd
  have : NeZero mm := ⟨fun h => by
    rw [h, mul_zero] at hmm
    exact NeZero.ne np hmm⟩
  set π := ZMod.castHom (show n ∣ np from ⟨mm, hmm⟩) (ZMod n) with hπ
  set Z : ℕ → ZMod np → K := fun w t => y w t.val with hZ
  have hπ0 : ∀ b : ℤ, π (b : ZMod np) = 0 ↔ E ∣ b := fun b => by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hn]
  have hπeq : ∀ b c : ℤ, π (b : ZMod np) = π (c : ZMod np) ↔ E ∣ c - b := fun b c => by
    rw [map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, hn]
  have hval : ∀ t : ZMod np, ∃ j : ℤ, 0 ≤ j ∧ j < p ∧ (j : ZMod np) = t ∧ (t.val : ℤ) = j := by
    intro t
    refine ⟨t.val, Int.natCast_nonneg _, ?_, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], rfl⟩
    have := t.val_lt
    omega
  have hZr : ∀ s : ℕ, 0 < s → (s : ℤ) < p → ∀ m : ℤ,
      (¬E ∣ (s : ℤ) - H ∨ (¬E ∣ m ∧ ¬E ∣ H - s - m)) → 0 ≤ m → m ≤ N + H - s →
      y s m = Z s (m : ZMod np) := by
    intro s hs0 hsp m hm h0 h1
    rw [read_mod TE hqp (trans s hs0 hsp).1 (trans s hs0 hsp).2 hm h0 h1]
    simp only [hZ]
    rw [ZMod.val_intCast, hnp]
  set w0 : ZMod n := ((H - v : ℤ) : ZMod n) with hw0
  have hπw : ∀ b : ℤ, π (b : ZMod np) = w0 ↔ E ∣ H - v - b := fun b => by
    rw [hw0, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, hn]
  -- one pair, on the classes whose third leg is private
  have pair : ∀ (u : ℕ) (a : ℤ), 0 < u → (u : ℤ) < p → x u a ≠ 0 → ∀ t : ZMod np, π t ≠ w0 →
      Z v (t + ((a + u : ℤ) : ZMod np)) = Z v t := by
    intro u a hu0 hup hx t ht
    obtain ⟨hEa, hEu⟩ := hgrid u a hu0 hup hx
    have hs := T.x_supp u a hx
    have huE : (u : ℤ) + v < p := by
      obtain ⟨c, hc⟩ := hEp.sub hEu
      have : 0 < c := by
        by_contra h
        have : E * c ≤ E * 0 := mul_le_mul_of_nonneg_left (by omega) hE0.le
        omega
      have : E * 1 ≤ E * c := mul_le_mul_of_nonneg_left (by omega) hE0.le
      omega
    set R := u + v with hR
    have hun : n ∣ u := by rwa [← Int.natCast_dvd_natCast, hn]
    have hRmod : R % n = v := by
      obtain ⟨c, hc⟩ := hun
      rw [hR, hc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have key := progression_period (np := np) (n := n) (mm := mm) hmm π t
      (fun w => x w a) a (hn ▸ hEa) Z R (by omega)
      (fun w hw h => by
        rcases Nat.eq_zero_or_pos w with rfl | hw0'
        · exact dvd_zero n
        rw [← Int.natCast_dvd_natCast, hn]
        exact (hgrid w a hw0' (by omega) h).2)
      (fun r hr hrmod t' ht' => ?_) (u := u) (by omega) hx (t := t) rfl
    · rwa [show R - u = v by omega] at key
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun c => by
      rw [c, Nat.zero_mod] at hrmod
      omega
    have hrp : (r : ℤ) < p := by omega
    have hvr : E ∣ (v : ℤ) - r := by
      have h1 : (n : ℤ) ∣ (v : ℤ) - r :=
        Int.ModEq.dvd (Int.natCast_modEq_iff.2 (by
          change r % n = v % n
          rw [hrmod, hRmod, Nat.mod_eq_of_lt (show v < n by omega)]))
      rwa [hn] at h1
    have hEr : ¬E ∣ (r : ℤ) := fun c => by
      have := hvr.add c
      rw [sub_add_cancel] at this
      have := Int.le_of_dvd (by omega) this
      omega
    obtain ⟨j, hj0, hjp, hjt, hjv⟩ := hval t'
    set k : ℤ := N + H - r - a - j with hk
    have hjw : ¬E ∣ H - v - j := fun c => ht (by
      rw [← ht', ← hjt, hπw]
      exact c)
    have hEk : ¬E ∣ k := fun c => hjw (by
      have := ((c.add hEa).sub hEN).sub hvr
      rwa [show k + a - N - ((v : ℤ) - r) = H - v - j by omega] at this)
    have h := T.full_sum r hrp.le a j k (by omega) (by omega) hj0 (by omega) (by omega)
      (by omega) (by omega)
    have h2 : ∀ w ∈ range (r + 1), x w j = 0 := fun w hw => by
      rw [mem_range] at hw
      by_contra c
      have := (T.x_supp w j c).1
      omega
    have h3 : ∀ w ∈ range (r + 1), x w k = 0 := fun w hw => by
      rw [mem_range] at hw
      by_contra c
      rcases Nat.eq_zero_or_pos w with rfl | hw0'
      · exact hEk (hEp.trans (T.x_zero k c))
      · exact hEk (hgrid w k hw0' (by omega) c).1
    have h4 : x r a = 0 := by
      by_contra c
      exact hEr (hgrid r a hr0 hrp c).2
    rw [sum_congr rfl fun w hw => by
      rw [h2 w hw, h3 w hw, zero_mul, zero_mul, add_zero, add_zero], sum_range_succ,
      h4, zero_mul, add_zero] at h
    refine (sum_congr rfl fun w hw => ?_).trans h
    rw [mem_range] at hw
    by_cases hxw : x w a = 0
    · rw [hxw, zero_mul, zero_mul]
    have hEw : E ∣ (w : ℤ) := by
      rcases Nat.eq_zero_or_pos w with rfl | hw0'
      · exact dvd_zero E
      exact (hgrid w a hw0' (by omega) hxw).2
    have hsv : (((r - w : ℕ)) : ℤ) = r - w := by omega
    have c1 : Z (r - w) t' = y (r - w) j := by
      simp only [hZ, hjv]
    have c2 : Z (r - w) (t' + ((a + w : ℤ) : ZMod np)) = y (r - w) (j + a + w) := by
      rw [← hjt, ← Int.cast_add, ← add_assoc]
      refine (hZr (r - w) (by omega) (by omega) _ ?_ (by omega) (by omega)).symm
      by_cases hv : (v : ℤ) = H
      swap
      · refine Or.inl (hvH hv _ ?_)
        have := hvr.add hEw
        rwa [show (v : ℤ) - r + w = v - ((r - w : ℕ) : ℤ) by omega] at this
      refine Or.inr ⟨fun c => hjw ?_, fun c => hjw ?_⟩
      · have := (c.sub hEa).sub hEw
        rw [show j + a + (w : ℤ) - a - w = j by ring] at this
        rw [hv, sub_self, zero_sub]
        exact dvd_neg.2 this
      · have := (c.add hEa).sub hvr
        rwa [show H - ((r - w : ℕ) : ℤ) - (j + a + w) + a - ((v : ℤ) - r) = H - v - j by
          omega] at this
    rw [c1, c2]
  -- one pair, on all the classes the statement needs
  have all : ∀ (u : ℕ) (a : ℤ), 0 < u → (u : ℤ) < p → x u a ≠ 0 → ∀ t : ZMod np,
      ((v : ℤ) = H → π t ≠ 0) → Z v (t + ((a + u : ℤ) : ZMod np)) = Z v t := by
    intro u a hu0 hup hx t ht
    by_cases hw : π t = w0
    swap
    · exact pair u a hu0 hup hx t hw
    have hv : (v : ℤ) ≠ H := fun c => ht c (by rw [hw, hw0, c, sub_self, Int.cast_zero])
    obtain ⟨hEa, hEu⟩ := hgrid u a hu0 hup hx
    have hau : π ((a + u : ℤ) : ZMod np) = 0 := (hπ0 _).2 (hEa.add hEu)
    have odd : ∀ s : ZMod np, Z v (((H - v : ℤ) : ZMod np) - s) = -Z v s := by
      intro s
      obtain ⟨j, hj0, hjp, hjs, hjv⟩ := hval s
      have hsv : ¬E ∣ (v : ℤ) - H := hvH hv v (by rw [sub_self]; exact dvd_zero E)
      have h1 := hZr v hv0 (by omega) (N + H - v - j) (Or.inl hsv) (by omega) (by omega)
      have h2 : Z v s = y v j := by simp only [hZ, hjv]
      rw [T.y_odd, ← h2] at h1
      rw [h1, ← hjs]
      congr 1
      have : (N : ZMod np) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hnp]
        exact T.p_dvd_N
      rw [show N + H - (v : ℤ) - j = (H - v - j) + N by ring, Int.cast_add, this, add_zero,
        ← Int.cast_sub]
    set t' := ((H - v : ℤ) : ZMod np) - t - ((a + u : ℤ) : ZMod np) with ht'
    have hπ1 : π ((H - v : ℤ) : ZMod np) = w0 := by rw [hw0, map_intCast]
    have h1 : π t' ≠ w0 := by
      rw [ht', map_sub, map_sub, hπ1, hw, sub_self, hau, sub_zero]
      intro c
      refine hv (sub_eq_zero.1 ?_).symm
      have h2 : E ∣ H - v := by
        rw [eq_comm, hw0, ZMod.intCast_zmod_eq_zero_iff_dvd, hn] at c
        exact c
      exact Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
    have h := pair u a hu0 hup hx t' h1
    rw [show t' + ((a + u : ℤ) : ZMod np) = ((H - v : ℤ) : ZMod np) - t by rw [ht']; ring,
      show t' = ((H - v : ℤ) : ZMod np) - (t + ((a + u : ℤ) : ZMod np)) by rw [ht']; ring,
      odd, odd, neg_inj] at h
    exact h.symm
  -- the periods form a subgroup containing the counted exponents and `p`
  let S : AddSubgroup (ZMod np) :=
    { carrier := {s | π s = 0 ∧ ∀ t, ((v : ℤ) = H → π t ≠ 0) → Z v (t + s) = Z v t}
      zero_mem' := ⟨map_zero π, fun t _ => by rw [add_zero]⟩
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], fun t ht => by
        rw [← add_assoc, hb.2 _ (by rwa [map_add, ha.1, add_zero]), ha.2 t ht]⟩
      neg_mem' := fun {a} ha => ⟨by rw [map_neg, ha.1, neg_zero], fun t ht => by
        have := ha.2 (t + -a) (by rwa [map_add, map_neg, ha.1, neg_zero, add_zero])
        rwa [neg_add_cancel_right, eq_comm] at this⟩ }
  have hS : (E : ZMod np) ∈ S := by
    have h1 : AddSubgroup.closure (insert p (countedExponents x N p q))
        ≤ S.comap (Int.castAddHom (ZMod np)) := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro e (rfl | ⟨u, a, hu0, hup, hx, -, he⟩)
      · change ((e : ℤ) : ZMod np) ∈ S
        rw [← hnp, Int.cast_natCast, ZMod.natCast_self]
        exact S.zero_mem
      change (e : ZMod np) ∈ S
      obtain ⟨hEa, hEu⟩ := hgrid u a hu0 hup hx
      rcases he with rfl | rfl
      swap
      · exact ⟨(hπ0 _).2 (hEa.add hEu), all u a hu0 hup hx⟩
      have hb : x u (N - u - a) ≠ 0 := by
        rw [T.x_odd]
        exact neg_ne_zero.2 hx
      have e : N - a = N - u - a + u := by ring
      rw [e]
      refine ⟨(hπ0 _).2 (e ▸ hEN.sub hEa), all u _ hu0 hup hb⟩
    rw [hE, AddSubgroup.zmultiples_le] at h1
    exact h1
  -- read the two values
  have key := hS.2 (i : ZMod np) (fun h c => hi h ((hπ0 i).1 c))
  rw [← Int.cast_add] at key
  have read : ∀ m, 0 ≤ m → m ≤ N + H - v → ((v : ℤ) = H → ¬E ∣ m) → y v m = Z v (m : ZMod np) := by
    intro m h0 h1 hm
    refine hZr v hv0 (by omega) m ?_ h0 h1
    by_cases hv : (v : ℤ) = H
    swap
    · exact Or.inl (hvH hv v (by rw [sub_self]; exact dvd_zero E))
    refine Or.inr ⟨hm hv, fun c => hm hv ?_⟩
    rwa [hv, sub_self, zero_sub, dvd_neg] at c
  rw [read i hi0 (by omega) hi, read (i + E) (by omega) hiH (fun h c => hi h (by
    have := c.sub (dvd_refl E)
    rwa [add_sub_cancel_right] at this))]
  exact key

end SkewExistenceAyb.FullDiagonal
