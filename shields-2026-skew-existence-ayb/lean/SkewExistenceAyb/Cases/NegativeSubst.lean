/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeLift

/-!
# A common change of variable above the age keeps the data of `subsec:negative-ages`

The change `z + θ z^{s+1}` of both arrays, at an order `s` with `r ≤ s` and `q ≤ s`, moves `X`
only at the totals from `m + s` and `Y` only at the totals from `n + s`.  The data of the induction
(`Data`) are read below those totals, so they persist (`Data.subst`).
-/

namespace SkewExistenceAyb.Induction

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M : ℕ}

/-- The layers of cost below `s` of the changed array are those of `Y`. -/
theorem layer_subst (D : Data X Y m n p q l r t M) (θ : HField) {s : ℕ} (s1 : 1 ≤ s) {u c : ℕ}
    (us : u < s) :
    Guard.layer (substXY (shift θ s) Y) n u c = Guard.layer Y n u c := by
  unfold Guard.layer
  split_ifs with h
  · exact substXY_eq_of_lt θ s1 D.guard.belowY (by omega)
  · rfl

/-- **The data persist** under the change of variable of order `s ≥ max r q`. -/
theorem subst (D : Data X Y m n p q l r t M) (θ : HField) {s : ℕ} (rs : r ≤ s) (qs : q ≤ s) :
    Data (substXY (shift θ s) X) (substXY (shift θ s) Y) m n p q l r t M := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have s1 : 1 ≤ s := by omega
  have h0 := constantCoeff_shift θ s
  have h1 := coeff_one_shift θ s1
  have G := D.guard
  have nm := G.nm
  have tn := D.tn
  have bX := G.belowX
  have bY := G.belowY
  have diagX : ∀ i j, i + j = m → substXY (shift θ s) X i j = X i j :=
    fun i j ij => substXY_diag h0 h1 bX ij
  have diagY : ∀ i j, i + j = n → substXY (shift θ s) Y i j = Y i j :=
    fun i j ij => substXY_diag h0 h1 bY ij
  have lowY : ∀ i j, i + j < n + s → substXY (shift θ s) Y i j = Y i j :=
    fun i j ij => substXY_eq_of_lt θ s1 bY ij
  have lowX : ∀ i j, i + j < m + s → substXY (shift θ s) X i j = X i j :=
    fun i j ij => substXY_eq_of_lt θ s1 bX ij
  have skY' : ∀ i j, substXY (shift θ s) Y i j = -substXY (shift θ s) Y j i :=
    fun i j => substXY_skew _ _ G.skY i j
  have rowY' : ∀ j, substXY (shift θ s) Y 0 j = 0 := fun j => by
    have := G.rows 0 one_pos j
    exact substXY_row_zero _ _ (fun j => G.rows 0 one_pos j) j
  have guard : Guard (substXY (shift θ s) X) (substXY (shift θ s) Y) m n 1 p :=
    { skX := substXY_skew _ _ G.skX
      skY := skY'
      rowX := fun j => substXY_row_zero _ _ G.rowX j
      pol := fun a ha b hb c hc => polarized_subst (φ := shift θ s) h0 _ _ G.pol ha hb hc
      belowX := fun i j ij => substXY_eq_zero bX ij
      belowY := fun i j ij => substXY_eq_zero bY ij
      rows := fun i hi j => by
        obtain rfl : i = 0 := by omega
        exact rowY' j
      nm := G.nm
      v_pos := G.v_pos
      room := G.room
      p_dvd := G.p_dvd
      three := G.three
      supp := fun x xm ne => G.supp x xm (by
        rwa [diagX x (m - x) (by omega)] at ne)
      gen := by
        rw [← G.gen]
        congr 1
        ext z
        simp only [Set.mem_ofPred_eq]
        refine exists_congr fun x => and_congr_right fun xm => ?_
        rw [diagX x (m - x) (by omega)] }
  have gcd : NegativeGcd (substXY (shift θ s) Y) n p q l :=
    { dvd_q := D.gcd.dvd_q
      dvd_p := D.gcd.dvd_p
      dvd_n := D.gcd.dvd_n
      grid := fun u uq I J ij ne => D.gcd.grid u uq I J ij (by
        rwa [lowY I J (by omega)] at ne) }
  have eqg : ∀ k, NegativeGcd (substXY (shift θ s) Y) n p q k ↔ NegativeGcd Y n p q k :=
    fun k => ⟨fun g => ⟨g.dvd_q, g.dvd_p, g.dvd_n, fun u uq I J ij ne =>
      g.grid u uq I J ij (by rwa [lowY I J (by omega)])⟩,
      fun g => ⟨g.dvd_q, g.dvd_p, g.dvd_n, fun u uq I J ij ne =>
      g.grid u uq I J ij (by rwa [lowY I J (by omega)] at ne)⟩⟩
  have leadq' : ∀ d, substXY (shift θ s) Y d (n - d) ≠ 0 → q ∣ d := by
    intro d ne
    rcases le_or_gt d n with c | c
    · rw [diagY d (n - d) (by omega)] at ne
      exact D.leadq d ne
    · rw [Nat.sub_eq_zero_of_le c.le, skY', rowY', neg_zero] at ne
      exact absurd rfl ne
  exact
    { guard := guard
      gcd := gcd
      greatest := fun k hk => D.greatest k ((eqg k).1 hk)
      pol := fun a ha b hb c hc => polarized_subst (φ := shift θ s) h0 _ _ D.pol ha hb hc
      mM := D.mM
      lower := fun i j h1' h2' => by
        rw [lowX i j (by omega)]
        exact D.lower i j h1' h2'
      qH := D.qH
      qn := D.qn
      qp := D.qp
      qt := D.qt
      lead := by
        rw [diagY (n - t) t (by omega)]
        exact D.lead
      room := D.room
      tn := D.tn
      same := fun u uq => by
        rw [D.layer_subst θ s1 (by omega), D.layer_subst θ s1 (by omega)]
        exact D.same u uq
      gen := by
        have hs : {x : ℤ | ∃ j : ℕ, j < p ∧ substXY (shift θ s) Y (n - j) j ≠ 0 ∧ (j : ℤ) = x}
            = {x : ℤ | ∃ j : ℕ, j < p ∧ Y (n - j) j ≠ 0 ∧ (j : ℤ) = x} := by
          ext z
          simp only [Set.mem_ofPred_eq]
          refine exists_congr fun j => and_congr_right fun jp => and_congr_left fun _ => ?_
          rw [diagY (n - j) j (by omega)]
        rw [hs]
        exact D.gen
      eta := D.eta
      bound := D.bound
      leadq := leadq'
      base := by
        have hs : {x : ℤ | ∃ j : ℕ, j ≤ n ∧ substXY (shift θ s) Y j (n - j) ≠ 0 ∧ (j : ℤ) = x}
            = {x : ℤ | ∃ j : ℕ, j ≤ n ∧ Y j (n - j) ≠ 0 ∧ (j : ℤ) = x} := by
          ext z
          simp only [Set.mem_ofPred_eq]
          refine exists_congr fun j => and_congr_right fun jn => and_congr_left fun _ => ?_
          rw [diagY j (n - j) (by omega)]
        rw [hs]
        exact D.base }

end Data

end SkewExistenceAyb.Induction
