/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropProjectedFirstSite
import SkewExistenceAyb.Cases.WholeLayer
import SkewExistenceAyb.Placements.TwoOffsetsStatement

/-!
# The physical samples and blanks of `subsec:no-drop`

`shields-2026-skew-existence-ayb.tex`, `subsec:no-drop`, the triple `(m - Q, n + j, Q + u - j)`,
`0 < u < b`, `1 ≤ j ≤ H + c`, `j ≠ u`.  From the projected periods on the box of the first total,
every field of `Placements.ShorterLists` follows on the changed tables `substXY φ X'`,
`substXY φ Y'`.  `ShorterLists` itself is a predicate on the unchanged `h.turn.xM`; undoing the
change of variable is not done here.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.FullDiagonal SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open Finset

/-! ## What the changes of variable keep -/

/-- The properties of the two tables used below. -/
private def Good (N m n Q : ℕ) (x : ℕ → HField) (X Y : ℕ → ℕ → HField) : Prop :=
  (∀ i j, X i j = -X j i) ∧ (∀ i j, Y i j = -Y j i) ∧
  (∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N, polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0) ∧
  (∀ i j, i + j < m → X i j = 0) ∧ (∀ i j, i + j < n → Y i j = 0) ∧
  (∀ i < Q, ∀ j, X i j = 0) ∧ ∀ i j, i + j = m → X i j = x i

private theorem substXY_skew {φ : PowerSeries HField} {M : ℕ → ℕ → HField}
    (hM : ∀ i j, M i j = -M j i) (i j : ℕ) : substXY φ M i j = -substXY φ M j i := by
  rw [substXY, substXY, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [hM]
  ring

private theorem good_subst {N m n Q : ℕ} {x : ℕ → HField} {X Y : ℕ → ℕ → HField}
    (g : Good N m n Q x X Y) {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : PowerSeries.coeff 1 φ = 1) : Good N m n Q x (substXY φ X) (substXY φ Y) := by
  obtain ⟨sX, sY, pol, vX, vY, rows, diag⟩ := g
  refine ⟨substXY_skew sX, substXY_skew sY, ?_, fun i j c => substXY_eq_zero vX c,
    fun i j c => substXY_eq_zero vY c, fun i hi j => substXY_row rows hi j,
    fun i j c => (substXY_diag h0 h1 vX c).trans (diag i j c)⟩
  intro a ha b hb c hc
  exact polarized_subst (φ := φ) h0 X Y (N := N) pol (a := a) (b := b) (c := c) ha hb hc

/-- **The changed tables** of an entry of `subsec:no-drop`: skew, `eq:polarized`, the two lowest
totals, the vanishing rows below the lag and the unchanged lowest diagonal. -/
private theorem good_changed {F B : Diagram} {N m n Q t q₀ : ℕ} {h : Coequal F B N}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t Q q₀) {X' Y' : ℕ → ℕ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y') {φ : PowerSeries HField}
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1) :
    Good N m n Q (fun i => ent h.xM i (m - i)) (substXY φ X') (substXY φ Y') := by
  -- TODO-COPIED: the rows below the lag, from the private `entry_pivot` of `Cases.WholeLayer`.
  have rows : ∀ i < Q, ∀ j, ent h.xM i j = 0 := by
    obtain ⟨D', -, -, hu, hune, rows, -⟩ := h.exists_pivot_row cutWindow pair.not_same
    have e : D' = Q := by
      rcases lt_trichotomy D' Q with c | c | c
      · exact absurd (data.lag_eq D' c) hune
      · exact c
      · exact absurd (hu Q c) data.lag_ne
    subst e
    intro i hi j
    by_cases c : j ≤ N
    · exact rows i hi j c
    · exact dite_eq_right fun c' => c (by omega)
  have base : Good N m n Q (fun i => ent h.xM i (m - i)) (ent h.xM) (ent h.turn.xM) := by
    refine ⟨h.ent_skew, h.turn.ent_skew, fun a ha b hb c hc => h.polarized ha hb hc,
      fun i j c => ?_, fun i j c => ?_, rows, fun i j c => by
        change ent h.xM i j = ent h.xM i (m - i)
        rw [show m - i = j by omega]⟩
    · have := data.mN
      exact data.vX i j (by omega) (by omega) c
    · have := data.nN
      exact data.vY i j (by omega) (by omega) c
  refine good_subst ?_ h0 h1
  induction ch with
  | refl => exact base
  | step θ r hr _ ih =>
    exact good_subst ih (constantCoeff_shift θ r) (coeff_one_shift θ hr)

/-! ## The triple `(m - Q, n + j, Q + u - j)` -/

private theorem sum_one {L p₀ : ℕ} {f : ℕ → HField} (hp : p₀ ≤ L)
    (h : ∀ p ≤ L, p ≠ p₀ → f p = 0) : ∑ p ∈ range (L + 1), f p = f p₀ :=
  sum_eq_single p₀ (fun p hp' ne => h p (by have := mem_range.1 hp'; omega) ne)
    fun c => absurd (mem_range.2 (by omega)) c

/-- **The identity of the triple** `(m - Q, n + j, Q + u - j)`, `0 < u < b`, `j ≠ u`, with
the caps of `Q = b` cancelled by the two partner values. -/
private theorem triple {N m n Q b p d : ℕ} {x : ℕ → HField} {X Y : ℕ → ℕ → HField}
    (g : Good N m n Q x X Y) {G : ℤ → HField}
    (Gper : Function.Periodic G d) (db : d ∣ b) (bQ : b ≤ Q)
    (nm : n ≤ m) (room : 2 * Q + p ≤ m) (p0 : 0 < p) (bp : b ∣ p) (pQ : p ∣ Q)
    (HQ : m - n < Q)
    (xQ : x Q ≠ 0) (xgrid : ∀ i ≤ m, x i ≠ 0 → p ∣ i)
    (y0 : ∀ i ≤ n, 0 < m - n → Y i (n - i) = G (i + (m - n : ℕ)))
    (cap : ∀ I J, I ≤ m → J ≤ m → m < I + J → I + J < m + b → X I J ≠ 0 →
      Q = b ∧ (I = Q ∨ J = Q))
    (per : ∀ v I : ℕ, 0 < v → v < b → (v = m - n → ¬b ∣ I) → v ≤ I + (m - n) → I + b ≤ m →
      I + b ≤ n + v → Y I (n + v - I) = Y (I + b) (n + v - (I + b)))
    {u j : ℕ} (u0 : 0 < u) (ub : u < b) (j0 : 0 < j) (ju : j ≠ u) (jp : j < p)
    (jN : n + j ≤ N) (mN : m ≤ N) :
    Y (n + j - Q) (Q + u - j) + (if j ≤ u then Y (u - j) (n + j) else 0) = 0 := by
  obtain ⟨sX, sY, pol, vX, vY, rows, diag⟩ := g
  have bp' : b ≤ p := Nat.le_of_dvd p0 bp
  have pQ' : p ≤ Q := Nat.le_of_dvd (by omega) pQ
  -- the entries of positive cost through `u` are caps
  have caps : ∀ I J, m < I + J → I + J ≤ m + u → X I J ≠ 0 → Q = b ∧ (I = Q ∨ J = Q) := by
    intro I J lo hi ne
    refine cap I J ?_ ?_ lo (by omega) ne
    · by_contra c
      exact ne (by rw [sX, rows J (by omega), neg_zero])
    · by_contra c
      exact ne (rows I (by omega) J)
  have zero : ∀ I J, m < I + J → I + J ≤ m + u → I ≠ Q → J ≠ Q → X I J = 0 := by
    intro I J lo hi a c
    by_contra ne
    rcases (caps I J lo hi ne).2 with e | e
    exacts [a e, c e]
  -- the leading entries at the two further sites vanish
  have far : ∀ I J, I + J = m → (I = n + j ∨ I = Q + u - j) → X I J = 0 := by
    intro I J e which
    rcases which with rfl | rfl
    · rw [sX, rows J (by omega), neg_zero]
    · rw [diag _ _ e]
      by_contra ne
      have dv := xgrid _ (by omega) ne
      have h1 : (p : ℤ) ∣ ((Q + u - j : ℕ) : ℤ) := by exact_mod_cast dv
      have h2 : (p : ℤ) ∣ (Q : ℤ) := by exact_mod_cast pQ
      have h3 := dvd_sub h1 h2
      rw [show ((Q + u - j : ℕ) : ℤ) - Q = (u : ℤ) - j by omega] at h3
      have := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega)
      omega
  have farT : ∀ I J, I + J = m → (J = n + j ∨ J = Q + u - j) → X I J = 0 := by
    intro I J e which
    rw [sX, far J I (by omega) which, neg_zero]
  -- a term of a half coefficient vanishes off the costs `[0, u]`
  have term : ∀ I J K L : ℕ, I + J + K + L = m + n + u →
      (m ≤ I + J → I + J ≤ m + u → X I J = 0) → X I J * Y K L = 0 := by
    intro I J K L e hx
    by_cases lo : I + J < m
    · rw [vX I J lo, zero_mul]
    by_cases hi : m + u < I + J
    · rw [vY K L (by omega), mul_zero]
    rw [hx (by omega) (by omega), zero_mul]
  have off : ∀ I J, I ≠ Q → J ≠ Q → (I + J = m → X I J = 0) → m ≤ I + J → I + J ≤ m + u →
      X I J = 0 := by
    intro I J a c lead lo hi
    rcases lo.lt_or_eq with lt | eq
    exacts [zero I J lt hi a c, lead eq.symm]
  have eq := pol (m - Q) (by omega) (n + j) jN (Q + u - j) (by omega)
  have s1 : ∑ q ∈ range (n + j + 1), X (m - Q) q * Y (n + j - q) (Q + u - j)
      = X (m - Q) Q * Y (n + j - Q) (Q + u - j) := by
    refine sum_one (p₀ := Q) (f := fun q => X (m - Q) q * Y (n + j - q) (Q + u - j))
      (by omega) fun q hq ne => term _ _ _ _ (by omega) fun lo hi => ?_
    exact off _ _ (by omega) ne (fun e => absurd e (by omega)) lo hi
  have s2 : ∑ q ∈ range (m - Q + 1), X q (n + j) * Y (Q + u - j) (m - Q - q)
      = X Q (n + j) * Y (Q + u - j) (m - Q - Q) := by
    refine sum_one (p₀ := Q) (f := fun q => X q (n + j) * Y (Q + u - j) (m - Q - q))
      (by omega) fun q hq ne => term _ _ _ _ (by omega) fun lo hi => ?_
    exact off _ _ ne (by omega) (fun e => farT _ _ e (Or.inl rfl)) lo hi
  have s3 : ∑ q ∈ range (Q + u - j + 1), X (n + j) q * Y (Q + u - j - q) (m - Q)
      = if j ≤ u then X (n + j) Q * Y (u - j) (m - Q) else 0 := by
    have key : ∀ q ≤ Q + u - j, q ≠ Q → X (n + j) q * Y (Q + u - j - q) (m - Q) = 0 := by
      intro q hq ne
      refine term _ _ _ _ (by omega) fun lo hi => ?_
      exact off _ _ (by omega) ne (fun e => far _ _ e (Or.inl rfl)) lo hi
    split_ifs with c
    · rw [sum_one (p₀ := Q) (f := fun q => X (n + j) q * Y (Q + u - j - q) (m - Q)) (by omega)
        key, show Q + u - j - Q = u - j by omega]
    · exact sum_eq_zero fun q hq => by
        have := mem_range.1 hq
        exact key q (by omega) (by omega)
  have s4 : ∑ q ∈ range (n + j + 1), X q (Q + u - j) * Y (m - Q) (n + j - q) = 0 := by
    refine sum_eq_zero fun q hq => term _ _ _ _ (by have := mem_range.1 hq; omega) fun lo hi => ?_
    rcases lo.lt_or_eq with lt | e
    · exact zero _ _ lt hi (by omega) (by omega)
    · exact farT _ _ e.symm (Or.inr rfl)
  have s5 : ∑ q ∈ range (m - Q + 1), X (Q + u - j) q * Y (m - Q - q) (n + j) = 0 := by
    refine sum_eq_zero fun q hq => term _ _ _ _ (by have := mem_range.1 hq; omega) fun lo hi => ?_
    rcases lo.lt_or_eq with lt | e
    · exact zero _ _ lt hi (by omega) (by omega)
    · exact far _ _ e.symm (Or.inr rfl)
  have s6 : ∑ q ∈ range (Q + u - j + 1), X q (m - Q) * Y (n + j) (Q + u - j - q)
      = if j ≤ u then X Q (m - Q) * Y (n + j) (u - j) else 0 := by
    have key : ∀ q ≤ Q + u - j, q ≠ Q → X q (m - Q) * Y (n + j) (Q + u - j - q) = 0 := by
      intro q hq ne
      refine term _ _ _ _ (by omega) fun lo hi => ?_
      exact off _ _ ne (by omega) (fun e => absurd e (by omega)) lo hi
    split_ifs with c
    · rw [sum_one (p₀ := Q) (f := fun q => X q (m - Q) * Y (n + j) (Q + u - j - q)) (by omega)
        key, show Q + u - j - Q = u - j by omega]
    · exact sum_eq_zero fun q hq => by
        have := mem_range.1 hq
        exact key q (by omega) (by omega)
  -- the two partner values of a cap
  have capz : X (n + j) Q * ((if j ≤ u then Y (u - j) (m - Q) else 0)
      - Y (Q + u - j) (m - Q - Q)) = 0 := by
    by_cases ne : X (n + j) Q = 0
    · rw [ne, zero_mul]
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    by_cases hi : m + u < n + j + Q
    · rw [vY (Q + u - j) _ (by omega)]
      split_ifs
      exacts [vY _ _ (by omega), rfl]
    have Qb := (caps (n + j) Q (by omega) (by omega) ne).1
    have jlt : j < u := by omega
    rw [ite_eq_left (by omega : j ≤ u), show Q + u - j = u - j + Q by omega]
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v + Q = u - j + (m - n) := ⟨u - j + (m - n) - Q, by omega⟩
    have e1 : n + v - (u - j) = m - Q := by omega
    have e2 : n + v - (u - j + Q) = m - Q - Q := by omega
    rcases Nat.eq_zero_or_pos v with v0 | v0
    · have H0 : 0 < m - n := by omega
      have a := y0 (u - j) (by omega) H0
      have c := y0 (u - j + Q) (by omega) H0
      rw [show n - (u - j) = m - Q by omega] at a
      rw [show n - (u - j + Q) = m - Q - Q by omega] at c
      rw [a, c]
      obtain ⟨k, hk⟩ : d ∣ Q := Qb ▸ db
      rw [show ((u - j + Q : ℕ) : ℤ) + (m - n : ℕ)
          = ((u - j : ℕ) : ℤ) + (m - n : ℕ) + (k : ℤ) * d by
        rw [Nat.cast_add, hk]; push_cast; ring]
      exact (Gper.int_mul k _).symm
    · have := per v (u - j) v0 (by omega) (fun vH dv => by
        have := Nat.le_of_dvd (by omega : 0 < u - j) dv
        omega) (by omega) (by omega) (by omega)
      rwa [← Qb, e1, e2] at this
  unfold polTerm at eq
  rw [s1, s2, s3, s4, s5, s6] at eq
  have xa : X (m - Q) Q ≠ 0 := by
    rw [sX, diag Q (m - Q) (by omega)]
    exact neg_ne_zero.2 xQ
  refine (mul_eq_zero.1 (show X (m - Q) Q * (Y (n + j - Q) (Q + u - j)
    + if j ≤ u then Y (u - j) (n + j) else 0) = 0 from ?_)).resolve_left xa
  rw [sX Q (n + j), sX Q (m - Q), sY (n + j) (u - j)] at eq
  split_ifs at eq capz ⊢ <;> linear_combination eq - capz

/-! ## The fields of `ShorterLists` -/

set_option maxHeartbeats 1000000 in
/-- **`eq:shorter-lists` on the changed tables.**  The conclusion lists, in order, the fields of
`Placements.ShorterLists h (m - n) b c d Fu` with `ent h.turn.xM` replaced by
`substXY φ Y'`.  `hstep` and `hG` are the fields `hd` and `g_blank` of the carrier of
`Cases.WholeLayer`, which `TopLists` does not retain. -/
theorem noDrop_shorter_fields_with_chain_and_cap {F B : Diagram} {m c n Q t q₀ p d : ℕ}
    {h : Coequal F B (m + c)}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t Q q₀) (c0 : 0 < c) (nm : n ≤ m)
    {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField} {G : ℤ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n)))
    (hstep : m - n + 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField),
      b ∣ p ∧
      (Q = p → StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % p)) (m - n : ℕ) d b) ∧
      (Q = p → ∀ E : ℕ,
        AddSubgroup.closure (insert (p : ℤ) (projectedExponents (substXY φ X') m p)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ∀ u : ℕ, 0 < u → u < b → ∀ i : ℤ, boxX X' m φ u i = 0) ∧
      0 < c ∧ m - n + 2 * c + 3 ≤ d ∧ d ∣ b ∧ (c ≤ m + c ∧ b ∣ m + c - c) ∧
      (∀ i j, i + j + (m - n + c) < m + c → substXY φ Y' i j = 0) ∧
      (∀ u < b, ∀ i : ℕ, 0 < i → u ≤ m - n + c + i → i + (m - n + c) < m + c + u →
        (u = m - n → ¬b ∣ i) → i ≤ m + c →
        substXY φ Y' i (m + c + u - (m - n + c) - i) = Fu u i) ∧
      (∀ u < b, ∀ z : ZMod b, Fu u (u - (m - n : ℕ) - z) = -Fu u z) ∧
      Function.Periodic (Fu 0) (d : ZMod b) ∧
      (∀ s : ZMod b, Function.Periodic (Fu 0) s → d ∣ s.val) ∧
      (∀ z : ℤ, -((m - n + c : ℕ) : ℤ) ≤ z → z ≤ c → Fu 0 z = 0) ∧
      (∀ u < m - n + c, ∀ z : ℤ,
        ((u : ℤ) - (m - n + c : ℕ) ≤ z ∧ z ≤ -1) ∨ ((u : ℤ) - (m - n : ℕ) < z ∧ z ≤ c)
          ∨ (u < m - n ∧ (u : ℤ) - (m - n : ℕ) ≤ z ∧ z ≤ 0) →
        (u = m - n → ¬(b : ℤ) ∣ z) → Fu u z = 0) := by
  have p0 : 0 < p := by exact_mod_cast T.p_pos
  have d0 : 0 < d := by exact_mod_cast T.d_pos
  have dp : d ∣ p := by exact_mod_cast T.d_dvd
  have pm : p ∣ m := by exact_mod_cast T.p_dvd_N
  have pQ : p ∣ Q := by exact_mod_cast T.p_dvd_q
  have pQ' : p ≤ Q := by exact_mod_cast T.p_le_q
  have room : 2 * Q + p ≤ m := by exact_mod_cast T.room
  have Hd : m - n < d := by exact_mod_cast T.H_lt
  have good := good_changed pair data ch h0 h1
  -- the two branches of the projected period
  obtain ⟨b, b0, db, bp, cap, per', chain, projected⟩ : ∃ b : ℕ, 0 < b ∧ d ∣ b ∧ b ∣ p ∧
      (∀ I J, I ≤ m → J ≤ m → m < I + J → I + J < m + b → substXY φ X' I J ≠ 0 →
        Q = b ∧ (I = Q ∨ J = Q)) ∧
      (∀ v : ℕ, 0 < v → v < b → ∀ i : ℤ, (v = m - n → ¬(b : ℤ) ∣ i) → 0 ≤ i → i + b ≤ m →
        i + b ≤ m + (m - n : ℕ) - v →
        boxY Y' m φ (m - n) v (i + b) = boxY Y' m φ (m - n) v i) ∧
      (Q = p → StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % p)) (m - n : ℕ) d b) ∧
      (Q = p → ∀ E : ℕ,
        AddSubgroup.closure (insert (p : ℤ) (projectedExponents (substXY φ X') m p)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) := by
    by_cases Qp : Q = p
    · subst Qp
      obtain ⟨E, g, g0, dg, gE, Ep, gen, hchain, caps, -, per, van⟩ :=
        noDrop_projected_firstSite_with_chain T
      have gp : g ∣ Q := gE.trans Ep
      refine ⟨g, g0, dg, gp, (fun I J hI hJ lo hi ne => ?_), per, (fun _ => hchain), ?_⟩
      · have gQ : g ≤ Q := Nat.le_of_dvd p0 gp
        have entry : boxX X' m φ (I + J - m) ((m : ℤ) - I) = substXY φ X' I J := by
          rw [boxX, ite_eq_left (by omega), show ((m : ℤ) - ((m : ℤ) - I)).toNat = I by omega,
            show ((m : ℤ) - I + ((I + J - m : ℕ) : ℤ)).toNat = J by omega]
        rw [← entry] at ne
        rcases gQ.lt_or_eq with lt | eq
        · exact absurd (van lt _ (by omega) (by omega) _) ne
        have Eg : E = g := Nat.dvd_antisymm (eq ▸ Ep) gE
        refine ⟨eq.symm, ?_⟩
        rcases caps (I + J - m) (by omega) (by omega) _ ne with e | e <;> omega
      · intro _ E' gen'
        have mem : (E' : ℤ) ∈ AddSubgroup.zmultiples (E : ℤ) := by
          rw [← gen, gen']
          exact AddSubgroup.mem_zmultiples _
        have div : E ∣ E' := by
          have := Int.mem_zmultiples_iff.mp mem
          exact_mod_cast this
        exact gE.trans div
    · have two : 2 * p ≤ Q := by
        obtain ⟨k, hk⟩ := pQ
        have : 1 < k := by
          rcases k with _ | _ | k
          · omega
          · omega
          · omega
        rw [hk, mul_comm 2 p]
        exact Nat.mul_le_mul_left p this
      obtain ⟨E, E0, -, dE, Ep, -, -, van, per⟩ := noDrop_projected_period T two
      exact ⟨E, E0, dE, Ep, fun I J hI hJ lo hi ne => absurd (van I J hI hJ lo hi) ne,
        per, (fun eq => (Qp eq).elim), fun eq => (Qp eq).elim⟩
  have projectedBlank : b < Q → ∀ u : ℕ, 0 < u → u < b → ∀ i : ℤ,
      boxX X' m φ u i = 0 := by
    intro small u u0 ub i
    by_contra ne
    have inside : 0 ≤ i ∧ i ≤ m ∧ i + u ≤ m := by
      by_contra out
      exact ne (by rw [boxX, ite_eq_right out])
    let I : ℕ := ((m : ℤ) - i).toNat
    let J : ℕ := (i + u).toNat
    have v : substXY φ X' I J ≠ 0 := by
      intro zero
      apply ne
      rw [boxX, ite_eq_left inside]
      exact zero
    have bad := cap I J (by dsimp [I]; omega) (by dsimp [J]; omega)
      (by dsimp [I, J]; omega) (by dsimp [I, J]; omega) v
    omega
  have : NeZero b := ⟨b0.ne'⟩
  have bp' : b ≤ p := Nat.le_of_dvd p0 bp
  have db' : d ≤ b := Nat.le_of_dvd b0 db
  have bm : b ∣ m := bp.trans pm
  have bQ : b ∣ Q := bp.trans pQ
  obtain ⟨sX, sY, -, vX, vY, rows, diag⟩ := good
  -- the projected period in the exponents
  have per : ∀ v I : ℕ, 0 < v → v < b → (v = m - n → ¬b ∣ I) → v ≤ I + (m - n) → I + b ≤ m →
      I + b ≤ n + v →
      substXY φ Y' I (n + v - I) = substXY φ Y' (I + b) (n + v - (I + b)) := by
    intro v I v0 vb cls lo hi hi'
    have e := per' v v0 vb ((m : ℤ) - I - b) (fun vH dv => cls vH (by
      have bm' : (b : ℤ) ∣ m := by exact_mod_cast bm
      have := dvd_sub (dvd_sub bm' (dvd_refl (b : ℤ))) dv
      rw [show (m : ℤ) - b - ((m : ℤ) - I - b) = I by ring] at this
      exact_mod_cast this)) (by omega) (by omega) (by omega)
    rw [boxY, boxY, ite_eq_left (by omega), ite_eq_left (by omega),
      show ((m : ℤ) - ((m : ℤ) - I - b + b)).toNat = I by omega,
      show ((m : ℤ) - I - b + b + v - (m - n : ℕ)).toNat = n + v - I by omega,
      show ((m : ℤ) - ((m : ℤ) - I - b)).toNat = I + b by omega,
      show ((m : ℤ) - I - b + v - (m - n : ℕ)).toNat = n + v - (I + b) by omega] at e
    exact e
  have y0 : ∀ i ≤ n, (m - n = 0 → ¬p ∣ i) →
      substXY φ Y' i (n - i) = G (i + (m - n : ℕ)) := by
    intro i hi cls
    have e := T.y_zero ((m : ℤ) - i) (by omega) (by omega) (fun H0 dv => cls (by omega) (by
      have pm' : (p : ℤ) ∣ m := by exact_mod_cast pm
      have := dvd_sub pm' dv
      rw [sub_sub_cancel] at this
      exact_mod_cast this))
    rw [boxY, ite_eq_left (by omega), show ((m : ℤ) - ((m : ℤ) - i)).toNat = i by omega,
      show ((m : ℤ) - i + ((0 : ℕ) : ℤ) - (m - n : ℕ)).toNat = n - i by omega] at e
    have mG : G ((m : ℤ) - i) = G (-(i : ℤ)) := by
      have dm : (d : ℤ) ∣ m := by exact_mod_cast dp.trans pm
      obtain ⟨k, hk⟩ := dm
      rw [show (m : ℤ) - i = -(i : ℤ) + k * d by rw [hk]; ring]
      exact T.G_periodic.int_mul k _
    rw [e, mG, show -(i : ℤ) = ((m - n : ℕ) : ℤ) - (i + (m - n : ℕ)) by ring, T.G_odd, neg_neg]
  have xgrid : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → p ∣ i := by
    intro i hi ne
    have e : boxX X' m φ 0 ((m : ℤ) - i) = ent h.xM i (m - i) := by
      rw [boxX, ite_eq_left (by omega), show ((m : ℤ) - ((m : ℤ) - i)).toNat = i by omega,
        show ((m : ℤ) - i + ((0 : ℕ) : ℤ)).toNat = m - i by omega, diag i (m - i) (by omega)]
    have dv := T.x_zero _ (e ▸ ne)
    have pm' : (p : ℤ) ∣ m := by exact_mod_cast pm
    have := dvd_sub pm' dv
    rw [sub_sub_cancel] at this
    exact_mod_cast this
  -- the sample and the blank of the triple
  have tri : ∀ u j : ℕ, 0 < u → u < b → 0 < j → j ≠ u → j ≤ m - n + c →
      substXY φ Y' (n + j - Q) (Q + u - j)
        + (if j ≤ u then substXY φ Y' (u - j) (n + j) else 0) = 0 := by
    intro u j u0 ub j0 ju jc
    exact triple (N := m + c) (good_changed pair data ch h0 h1) (G := G) T.G_periodic db
      (Nat.le_of_dvd (by omega) bQ) nm room p0 bp pQ (by omega) data.activeX xgrid
      (fun i hi H0 => y0 i hi fun e => by omega) cap per u0 ub j0 ju (by omega) (by omega)
      (by omega)
  -- the lists
  let lead : ZMod b → HField := fun z => G ((z.val : ℤ) + (m - n : ℕ))
  let rep : ℕ → ZMod b → ℕ := fun u z => u - (m - n) + (z - ((u - (m - n) : ℕ) : ZMod b)).val
  let Fu : ℕ → ZMod b → HField := fun u z =>
    if u = 0 then lead z
    else if u = m - n ∧ z = 0 then 0
    else substXY φ Y' (rep u z) (n + u - rep u z)
  have leadInt : ∀ i : ℤ, lead (i : ZMod b) = G (i + (m - n : ℕ)) := by
    intro i
    have e : ((((i : ZMod b)).val : ℕ) : ℤ) = i % b := ZMod.val_intCast i
    have dvd : (d : ℤ) ∣ i % b - i := by
      have : (b : ℤ) ∣ i % b - i := (Int.mod_modEq i b).symm.dvd
      exact (show (d : ℤ) ∣ b by exact_mod_cast db).trans this
    obtain ⟨k, hk⟩ := dvd
    change G (_ + _) = _
    rw [e, show i % b + ((m - n : ℕ) : ℤ) = i + (m - n : ℕ) + k * d by
      linear_combination hk]
    exact T.G_periodic.int_mul k _
  have Fu0 : Fu 0 = lead := funext fun z => ite_eq_left rfl
  -- every fitted sample is the value of the list
  have fit : ∀ u I : ℕ, 0 < u → u < b → u - (m - n) ≤ I → I ≤ m → I ≤ n + u →
      (u = m - n → ¬b ∣ I) → Fu u I = substXY φ Y' I (n + u - I) := by
    intro u I u0 ub lo hm hn cls
    have z0 : ¬(u = m - n ∧ (I : ZMod b) = 0) := fun ⟨e, z⟩ =>
      cls e ((ZMod.natCast_eq_zero_iff _ _).1 z)
    have val : ((I : ZMod b) - ((u - (m - n) : ℕ) : ZMod b)).val = (I - (u - (m - n))) % b := by
      rw [← Nat.cast_sub lo, ZMod.val_natCast]
    obtain ⟨k, hk⟩ : ∃ k, I = rep u I + k * b := by
      refine ⟨(I - (u - (m - n))) / b, ?_⟩
      change I = u - (m - n) + _ + _
      rw [val]
      have := Nat.mod_add_div (I - (u - (m - n))) b
      rw [mul_comm] at this
      omega
    have replo : u - (m - n) ≤ rep u I := Nat.le_add_right _ _
    have step : ∀ l, rep u I + l * b ≤ I →
        substXY φ Y' (rep u I) (n + u - rep u I)
          = substXY φ Y' (rep u I + l * b) (n + u - (rep u I + l * b)) := by
      intro l
      induction l with
      | zero => intro _; rw [zero_mul, add_zero]
      | succ l ih =>
        intro le
        have e : rep u I + (l + 1) * b = rep u I + l * b + b := by ring
        rw [e] at le ⊢
        rw [ih (by omega)]
        refine per u _ u0 ub (fun uH dv => cls uH ?_) (by omega) (by omega) (by omega)
        have : b ∣ (k - l) * b := dvd_mul_left _ _
        have e' : I = rep u I + l * b + (k - l) * b := by
          have lk : l ≤ k := by
            by_contra c
            have := Nat.mul_le_mul_right b (show k ≤ l by omega)
            omega
          rw [add_assoc, ← add_mul, Nat.add_sub_cancel' lk]
          exact hk
        rw [e']
        exact dvd_add dv this
    change (if u = 0 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right z0, step k (le_of_eq hk.symm), ← hk]
  -- `eq:shorter-lists`: the reflection
  have refl : ∀ u < b, ∀ z : ZMod b, Fu u (u - (m - n : ℕ) - z) = -Fu u z := by
    intro u ub z
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rw [Fu0]
      have e1 : ((0 : ℕ) : ZMod b) - ((m - n : ℕ) : ZMod b) - z
          = ((-((m - n : ℕ) : ℤ) - (z.val : ℤ) : ℤ) : ZMod b) := by
        push_cast [ZMod.natCast_zmod_val]
        ring
      have e2 : z = (((z.val : ℕ) : ℤ) : ZMod b) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [e1, leadInt]
      conv_rhs => rw [e2, leadInt]
      rw [show -((m - n : ℕ) : ℤ) - (z.val : ℤ) + (m - n : ℕ)
          = ((m - n : ℕ) : ℤ) - ((z.val : ℤ) + (m - n : ℕ)) by ring, T.G_odd]
    by_cases ex : u = m - n ∧ z = 0
    · obtain ⟨uH, rfl⟩ := ex
      have : Fu u 0 = 0 := by
        change (if u = 0 then _ else _) = _
        rw [ite_eq_right (by omega), ite_eq_left ⟨uH, rfl⟩]
      rw [← uH, sub_self, sub_zero, this, neg_zero]
    -- a fitted representative and its mirror
    set I := rep u z with hI
    have Iz : (I : ZMod b) = z := by
      rw [hI]
      change (((u - (m - n) + _ : ℕ)) : ZMod b) = z
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have Ilt : I < u - (m - n) + b :=
      Nat.add_lt_add_left (ZMod.val_lt _) _
    have Ilo : u - (m - n) ≤ I := Nat.le_add_right _ _
    have cls : u = m - n → ¬b ∣ I := fun uH dv =>
      ex ⟨uH, by rw [← Iz]; exact (ZMod.natCast_eq_zero_iff _ _).2 dv⟩
    have cls' : u = m - n → ¬b ∣ n + u - I := by
      intro uH dv
      refine cls uH ?_
      have e : n + u - I = m - I := by omega
      rw [e] at dv
      have := Nat.dvd_sub bm dv
      rwa [Nat.sub_sub_self (by omega : I ≤ m)] at this
    have mirror : (u : ZMod b) - ((m - n : ℕ) : ZMod b) - z = ((n + u - I : ℕ) : ZMod b) := by
      have e : (n + u - I) + I + (m - n) = m + u := by omega
      have e' := congrArg (Nat.cast : ℕ → ZMod b) e
      push_cast [(ZMod.natCast_eq_zero_iff m b).2 bm] at e'
      rw [← Iz]
      linear_combination -e'
    rw [mirror, fit u _ u0 ub (by omega) (by omega) (by omega) cls', ← Iz,
      fit u I u0 ub Ilo (by omega) (by omega) cls, sY,
      show n + u - (n + u - I) = I by omega]
  -- the value at a class given by an integer
  have cong : ∀ (i : ℤ) (I : ℕ), (b : ℤ) ∣ i - I → (i : ZMod b) = (I : ZMod b) := by
    intro i I dv
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (I : ℤ) i b).2 dv
    rw [Int.cast_natCast] at this
    exact this.symm
  have bmZ : (b : ℤ) ∣ m := by exact_mod_cast bm
  have bQZ : (b : ℤ) ∣ Q := by exact_mod_cast bQ
  -- the value of the list at `j - H`, read at the exponent `n - Q + j`
  have atj : ∀ u j : ℕ, 0 < u → u < b → 0 < j → j ≤ m - n + c →
      (u = m - n → ¬(b : ℤ) ∣ (j : ℤ) - (m - n : ℕ)) →
      Fu u (((j : ℤ) - (m - n : ℕ) : ℤ) : ZMod b) = substXY φ Y' (n + j - Q) (Q + u - j) := by
    intro u j u0 ub j0 jc cls
    have bQ' : b ≤ Q := Nat.le_of_dvd (by omega) bQ
    have dv : (b : ℤ) ∣ (j : ℤ) - (m - n : ℕ) - ((n + j - Q : ℕ) : ℤ) := by
      rw [show (j : ℤ) - (m - n : ℕ) - ((n + j - Q : ℕ) : ℤ) = (Q : ℤ) - m by omega]
      exact dvd_sub bQZ bmZ
    rw [cong _ _ dv, fit u _ u0 ub (by omega) (by omega) (by omega) (fun uH bd => cls uH (by
      have := dvd_add dv (show (b : ℤ) ∣ ((n + j - Q : ℕ) : ℤ) by exact_mod_cast bd)
      rwa [sub_add_cancel] at this)),
      show n + u - (n + j - Q) = Q + u - j by omega]
  -- the physical samples beyond the box
  have beyond : ∀ u j : ℕ, 0 < u → u < b → m - n < j → j < u → j ≤ m - n + c →
      substXY φ Y' (n + j) (u - j) = Fu u ((n + j : ℕ) : ZMod b) := by
    intro u j u0 ub jH ju jc
    have e := tri u j u0 ub (by omega) (by omega) jc
    rw [ite_eq_left (by omega : j ≤ u), sY (u - j)] at e
    have a := atj u j u0 ub (by omega) jc (fun uH => by omega)
    have cls : (((j : ℤ) - (m - n : ℕ) : ℤ) : ZMod b) = ((n + j : ℕ) : ZMod b) := by
      refine cong _ _ ?_
      rw [show (j : ℤ) - (m - n : ℕ) - ((n + j : ℕ) : ℤ) = -(m : ℤ) by omega]
      exact dvd_neg.2 bmZ
    rw [← cls, a]
    linear_combination -e
  have blank : ∀ u j : ℕ, 0 < u → u < b → u < j → j ≤ m - n + c →
      (u = m - n → ¬(b : ℤ) ∣ (j : ℤ) - (m - n : ℕ)) →
      Fu u (((j : ℤ) - (m - n : ℕ) : ℤ) : ZMod b) = 0 := by
    intro u j u0 ub uj jc cls
    have e := tri u j u0 ub (by omega) (by omega) jc
    rw [ite_eq_right (by omega : ¬j ≤ u), add_zero] at e
    rw [atj u j u0 ub (by omega) jc cls, e]
  have blankR : ∀ u : ℕ, 0 < u → u < b → ∀ z : ℤ, (u : ℤ) - (m - n : ℕ) < z → z ≤ c →
      (u = m - n → ¬(b : ℤ) ∣ z) → Fu u z = 0 := by
    intro u u0 ub z lo hi cls
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = z + (m - n : ℕ) := ⟨(z + (m - n : ℕ)).toNat, by omega⟩
    have e : z = (j : ℤ) - (m - n : ℕ) := by omega
    rw [e]
    exact blank u j u0 ub (by omega) (by omega) (e ▸ cls)
  refine ⟨b, Fu, bp, chain, projected, projectedBlank, c0, hstep, db,
    ⟨by omega, by rwa [Nat.add_sub_cancel]⟩,
    fun i j lt => vY i j (by omega), ?_, refl, ?_, ?_, ?_, ?_⟩
  · intro u ub i i0 lo hi cls iN
    rw [show m + c + u - (m - n + c) - i = n + u - i by omega]
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rw [Fu0, Nat.add_zero, y0 i (by omega) (fun H0 dv => cls H0.symm
        (dvd_trans bp dv))]
      exact ((leadInt i).trans (by rfl)).symm.trans (by rw [Int.cast_natCast])
    by_cases low : i < u - (m - n)
    · -- the second exponent is past the box: the skew mate
      have a := beyond u (u - i) u0 ub (by omega) (by omega) (by omega)
      rw [show u - (u - i) = i by omega, show n + (u - i) = n + u - i by omega] at a
      have mirror : ((n + u - i : ℕ) : ZMod b) = (u : ZMod b) - (m - n : ℕ) - (i : ZMod b) := by
        have e : (n + u - i) + i + (m - n) = m + u := by omega
        have e' := congrArg (Nat.cast : ℕ → ZMod b) e
        push_cast [(ZMod.natCast_eq_zero_iff m b).2 bm] at e' ⊢
        linear_combination e'
      rw [sY, a, mirror, refl u ub, neg_neg]
    by_cases high : m < i
    · have a := beyond u (i - n) u0 ub (by omega) (by omega) (by omega)
      rw [show n + (i - n) = i by omega, show u - (i - n) = n + u - i by omega] at a
      exact a
    exact (fit u i u0 ub (by omega) (by omega) (by omega) cls).symm
  · intro z
    rw [Fu0]
    have e1 : z + (d : ZMod b) = (((z.val : ℤ) + d : ℤ) : ZMod b) := by
      push_cast [ZMod.natCast_zmod_val]
      ring
    rw [e1, leadInt,
      show (z.val : ℤ) + d + (m - n : ℕ) = (z.val : ℤ) + (m - n : ℕ) + d by ring]
    exact T.G_periodic _
  · intro s per
    rw [Fu0] at per
    have G_per : Function.Periodic G (s.val : ℤ) := by
      intro x
      have a := per (((x - (m - n : ℕ) : ℤ)) : ZMod b)
      have e : (((x - (m - n : ℕ) : ℤ)) : ZMod b) + s
          = (((x - (m - n : ℕ) : ℤ) + s.val : ℤ) : ZMod b) := by
        rw [Int.cast_add (x - (m - n : ℕ)), Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [e, leadInt, leadInt] at a
      rwa [show x - (m - n : ℕ) + (s.val : ℤ) + (m - n : ℕ) = x + s.val by ring,
        sub_add_cancel] at a
    exact_mod_cast T.G_least _ G_per
  · intro z lo hi
    rw [Fu0, leadInt]
    exact hG _ (by omega) (by omega)
  · intro u uH z cond nb
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · rw [Fu0, leadInt]
      exact hG _ (by omega) (by omega)
    have ub : u < b := by omega
    have mirror : ∀ w : ℤ, (u : ZMod b) - (m - n : ℕ) - (w : ZMod b)
        = (((u : ℤ) - (m - n : ℕ) - w : ℤ) : ZMod b) := by
      intro w
      push_cast
      ring
    -- every point of the blanks is in `(u - H, c]` or reflects into it
    by_cases right : (u : ℤ) - (m - n : ℕ) < z ∧ z ≤ c
    · exact blankR u u0 ub z right.1 right.2 nb
    have left : (u : ℤ) - (m - n : ℕ) < (u : ℤ) - (m - n : ℕ) - z ∧
        (u : ℤ) - (m - n : ℕ) - z ≤ c ∨ u < m - n ∧ z = (u : ℤ) - (m - n : ℕ) := by
      omega
    have key : ∀ w : ℤ, (u : ℤ) - (m - n : ℕ) < w → w ≤ c → z = (u : ℤ) - (m - n : ℕ) - w →
        Fu u z = 0 := by
      intro w lo hi e
      have zero := blankR u u0 ub w lo hi (fun uH' dv => nb uH' (by
        rw [e, show (u : ℤ) - (m - n : ℕ) - w = -w by omega]
        exact dvd_neg.2 dv))
      rw [e, ← mirror, refl u ub, zero, neg_zero]
    rcases left with ⟨a, b'⟩ | ⟨a, e⟩
    · exact key _ a b' (by ring)
    · exact key 0 (by omega) (by omega) (by rw [sub_zero]; exact e)

/-- The original stable-chain fields, projected from the same certified selection. -/
theorem noDrop_shorter_fields_with_chain {F B : Diagram} {m c n Q t q₀ p d : ℕ}
    {h : Coequal F B (m + c)}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t Q q₀) (c0 : 0 < c) (nm : n ≤ m)
    {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField} {G : ℤ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n)))
    (hstep : m - n + 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField),
      b ∣ p ∧
      (Q = p → StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % p)) (m - n : ℕ) d b) ∧
      0 < c ∧ m - n + 2 * c + 3 ≤ d ∧ d ∣ b ∧ (c ≤ m + c ∧ b ∣ m + c - c) ∧
      (∀ i j, i + j + (m - n + c) < m + c → substXY φ Y' i j = 0) ∧
      (∀ u < b, ∀ i : ℕ, 0 < i → u ≤ m - n + c + i → i + (m - n + c) < m + c + u →
        (u = m - n → ¬b ∣ i) → i ≤ m + c →
        substXY φ Y' i (m + c + u - (m - n + c) - i) = Fu u i) ∧
      (∀ u < b, ∀ z : ZMod b, Fu u (u - (m - n : ℕ) - z) = -Fu u z) ∧
      Function.Periodic (Fu 0) (d : ZMod b) ∧
      (∀ s : ZMod b, Function.Periodic (Fu 0) s → d ∣ s.val) ∧
      (∀ z : ℤ, -((m - n + c : ℕ) : ℤ) ≤ z → z ≤ c → Fu 0 z = 0) ∧
      (∀ u < m - n + c, ∀ z : ℤ,
        ((u : ℤ) - (m - n + c : ℕ) ≤ z ∧ z ≤ -1) ∨ ((u : ℤ) - (m - n : ℕ) < z ∧ z ≤ c)
          ∨ (u < m - n ∧ (u : ℤ) - (m - n : ℕ) ≤ z ∧ z ≤ 0) →
        (u = m - n → ¬(b : ℤ) ∣ z) → Fu u z = 0) := by
  obtain ⟨b, Fu, bp, chain, projected, cap, rest⟩ :=
    noDrop_shorter_fields_with_chain_and_cap pair data c0 nm ch h0 h1 T hstep hG
  exact ⟨b, Fu, bp, chain, rest⟩

/-- The shorter-list fields, projected from the same stable-chain selection. -/
theorem noDrop_shorter_fields {F B : Diagram} {m c n Q t q₀ p d : ℕ} {h : Coequal F B (m + c)}
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t Q q₀) (c0 : 0 < c) (nm : n ≤ m)
    {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField} {G : ℤ → HField}
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n)))
    (hstep : m - n + 2 * c + 3 ≤ d)
    (hG : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) :
    ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField),
      b ∣ p ∧ 0 < c ∧ m - n + 2 * c + 3 ≤ d ∧ d ∣ b ∧ (c ≤ m + c ∧ b ∣ m + c - c) ∧
      (∀ i j, i + j + (m - n + c) < m + c → substXY φ Y' i j = 0) ∧
      (∀ u < b, ∀ i : ℕ, 0 < i → u ≤ m - n + c + i → i + (m - n + c) < m + c + u →
        (u = m - n → ¬b ∣ i) → i ≤ m + c →
        substXY φ Y' i (m + c + u - (m - n + c) - i) = Fu u i) ∧
      (∀ u < b, ∀ z : ZMod b, Fu u (u - (m - n : ℕ) - z) = -Fu u z) ∧
      Function.Periodic (Fu 0) (d : ZMod b) ∧
      (∀ s : ZMod b, Function.Periodic (Fu 0) s → d ∣ s.val) ∧
      (∀ z : ℤ, -((m - n + c : ℕ) : ℤ) ≤ z → z ≤ c → Fu 0 z = 0) ∧
      (∀ u < m - n + c, ∀ z : ℤ,
        ((u : ℤ) - (m - n + c : ℕ) ≤ z ∧ z ≤ -1) ∨ ((u : ℤ) - (m - n : ℕ) < z ∧ z ≤ c)
          ∨ (u < m - n ∧ (u : ℤ) - (m - n : ℕ) ≤ z ∧ z ≤ 0) →
        (u = m - n → ¬(b : ℤ) ∣ z) → Fu u z = 0) := by
  obtain ⟨b, Fu, bp, _, width, step, db, span, reach, lists, reflect, per, least, blank,
    lower⟩ := noDrop_shorter_fields_with_chain pair data c0 nm ch h0 h1 T hstep hG
  exact ⟨b, Fu, bp, width, step, db, span, reach, lists, reflect, per, least, blank, lower⟩

end SkewExistenceAyb.OneShort
