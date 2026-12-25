/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowJointCharges
import SkewExistenceAyb.History.Regular

/-!
# `subsec:lag-row`: the `L`-mean of the leading difference

The linked equations at the scores below `R` carry no post and no simultaneous pair, so the current
table has the step `L = gcd(P, y : A_{l,y} ≠ 0, l < R)` on the true sites `1 ≤ i < R`.  A grid
argument `y s` with `L < y ≤ R` has `L` consecutive regular splits, over which the leading
difference of `eq:short-joint` sums to zero.  The tested grade is not assumed fitted, and no value
is given to a simultaneous site.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **The linked lists through the score `R - 1`**, on the true sites `[1, R - 1]` of a regular
split. -/
theorem current_lists_of_arrays (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v R τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ : ℤ} (aR : m / s < R)
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ R γ)
    (grid : ∀ u u', u + u' ≤ (R - 1) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    LinkedLists (m / s) (Q / s) (p / s) (R - 1) (R - 1 - m / s) 1 ((R - 1 : ℕ) : ℤ) l'
      (fun j y => if j ≤ R - 1 - m / s then score X (m / s) s j y else 0)
      (table Y n v s τ) := by
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, Pa, large, sites, _, anchor, generate, _⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  set a := m / s with ha
  have as : a * s = m := Nat.div_mul_cancel sm
  have vs : v < s := by exact_mod_cast split.vs
  have p0 := LD.p_pos
  have Qm : Q < m := by omega
  set W := R - 1 - a with hW
  have aW : a + W = R - 1 := by omega
  set A : ℕ → ℕ → HField := fun j y => if j ≤ W then score X a s j y else 0 with hA
  have lead : ∀ y, A 0 y = leadScore h m s y := by
    intro y
    simp only [hA, ite_eq_left (Nat.zero_le W)]
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · have z : leadScore h m s 0 = 0 := ite_eq_right (by omega)
      rw [z]
      unfold score
      split_ifs
      · rw [Nat.zero_mul, H.X_row]
      · rfl
    · exact (leadScore_eq_score H sm y0).symm
  have inA : ∀ j y, A j y ≠ 0 → j ≤ W ∧ y < a + j ∧ score X a s j y ≠ 0 := by
    intro j y ne
    simp only [hA] at ne
    split_ifs at ne with c
    · refine ⟨c, ?_, ne⟩
      by_contra big
      exact ne (ite_eq_right big)
    · exact absurd rfl ne
  have pos : ∀ j y, score X a s j y ≠ 0 → 0 < y := by
    intro j y ne
    refine Nat.pos_of_ne_zero fun c => ne ?_
    subst c
    unfold score
    split_ifs
    · rw [Nat.zero_mul, H.X_row]
    · rfl
  have Rtot : (n : ℤ) + ((N : ℤ) - n) = (R : ℤ) * s + γ := split.total
  have RN : R * s ≤ N := by
    have g := split.γ0
    have : ((R * s : ℕ) : ℤ) ≤ N := by
      rw [Nat.cast_mul]
      omega
    exact_mod_cast this
  have aWN : (a + W) * s ≤ N := (Nat.mul_le_mul_right s (by omega)).trans RN
  have bounds := regular_bounds split
  rw [show (n : ℤ) + ((N : ℤ) - n) = N by ring] at bounds
  have sz : (0 : ℤ) < s := by exact_mod_cast s0
  have τ0 := split.τ0
  have σ0 := split.σ0
  have τs := split.τs
  have σs := split.σs
  have Rl : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
  -- `l'` is at least `R - 2`
  have lR : (R : ℤ) - 2 ≤ l' := by
    have big : ((R : ℤ) - 3) * s < l' * s := by
      have e₁ : ((R : ℤ) - 3) * s = (R : ℤ) * s - 3 * s := by ring
      have es := split.es
      have g := split.γ0
      have v0 := split.v0
      have t := split.split
      omega
    have := lt_of_mul_lt_mul_right big sz.le
    omega
  -- the true sites contain `[1, R - 1]`
  have Bge : (R : ℤ) - 1 ≤ ((N : ℤ) - τ) / s := by
    rw [Int.le_ediv_iff_mul_le sz]
    have : ((R * s : ℕ) : ℤ) ≤ N := by exact_mod_cast RN
    push_cast at this
    have e : ((R : ℤ) - 1) * s = (R : ℤ) * s - s := by ring
    omega
  refine
    { P_pos := P0, q_pos := q0, P_dvd := Pq, large := large, total := aW
      H_lo := by norm_num, H_hi := le_rfl, B_le := by omega, length := by omega
      sites := fun j y ne => ⟨pos j y (inA j y ne).2.2, (inA j y ne).2.1⟩
      mirror := fun j y _ _ ne => ?_
      anchor := by rw [lead]; exact anchor
      anchor_only := fun j j0 jP => ?_
      repeats := fun y _ yq ne => absurd (by
        rw [lead]
        exact leadScore_eq_zero_below data s0 sQ yq) ne
      generate := fun f fq act => generate (fun y _ yq ne => absurd
        (leadScore_eq_zero_below data s0 sQ yq) ne) f fq fun y qy ne =>
          act y qy (by rwa [lead])
      equation := fun w wW y y0 yw i i0 il iB iu => ?_ }
  · obtain ⟨jW, yj, sc⟩ := inA j y ne
    simp only [hA, ite_eq_left jW]
    rw [score_skew H (pos j y sc) yj]
    exact neg_ne_zero.2 sc
  · simp only [hA]
    split_ifs with jW
    · refine score_anchor_eq_zero s0 sp LD.p_dvd pQ Qm pre.2 j0 jP ?_
      have := Nat.mul_le_mul_right s (show a + j ≤ a + W by omega)
      rw [add_mul, as] at this
      omega
    · rfl
  · obtain ⟨i, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, (Int.toNat_of_nonneg i0).symm⟩
    have γeq : ∃ g : ℕ, y * s + (i * s + τ) + g = n + v + (a + w) * s ∧
        (g : ℤ) = ((a : ℤ) + w + l' - y - i) * s + σ := by
      have nn : 0 ≤ ((a : ℤ) + w + l' - y - i) * s + σ :=
        add_nonneg (mul_nonneg (by omega) sz.le) σ0.le
      refine ⟨(((a : ℤ) + w + l' - y - i) * s + σ).toNat, ?_, Int.toNat_of_nonneg nn⟩
      have : ((y * s + (i * s + τ)
          + (((a : ℤ) + w + l' - y - i) * s + σ).toNat : ℕ) : ℤ)
          = ((n + v + (a + w) * s : ℕ) : ℤ) := by
        push_cast [Int.toNat_of_nonneg nn]
        linear_combination -split.split
      exact_mod_cast this
    obtain ⟨g, total, gz⟩ := γeq
    have gσ : ¬s ∣ g := by
      intro d
      have d' : (s : ℤ) ∣ (σ : ℤ) := by
        have c : (s : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.2 d
        rw [gz] at c
        exact (Int.dvd_add_right (dvd_mul_left _ _)).1 c
      have := Int.le_of_dvd σ0 d'
      omega
    have nτ : ¬s ∣ τ := fun d => by
      have := Nat.le_of_dvd (by exact_mod_cast τ0) d
      have : τ < s := by exact_mod_cast τs
      omega
    have yN : y * s ≤ N := (Nat.mul_le_mul_right s (show y ≤ a + W by omega)).trans aWN
    have βN : i * s + τ ≤ N := by
      have := (Int.le_ediv_iff_mul_le sz).1 (show (i : ℤ) ≤ ((N : ℤ) - τ) / s by omega)
      have : ((i * s + τ : ℕ) : ℤ) ≤ N := by
        push_cast
        omega
      exact_mod_cast this
    have gN : g ≤ N := by
      have le : (a : ℤ) + w + l' - y - i ≤ ((N : ℤ) - σ) / s := by
        have := bounds.2.1
        have h1 : l' - ((N : ℤ) - σ) / s ≤ 1 := this
        omega
      have := (Int.le_ediv_iff_mul_le sz).1 le
      have : (g : ℤ) ≤ N := by
        rw [gz]
        omega
      exact_mod_cast this
    have e := table_equation_regular (a := a) (w := w) (v := v) (s := s) (τ := τ) (i := i)
      (y := y) H as s0 vs y0 (fun u u' le => grid u u' (le.trans (by
        have := Nat.mul_le_mul_right s (show a + w ≤ R - 1 by omega)
        omega))) total nτ gσ yN βN gN
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) e
    have : j ≤ W := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans wW
    simp only [hA, ite_eq_left this]

/-- The grid sites `y` of the direct incidences at the scores below `R`. -/
noncomputable def earlierSites (X : ℕ → ℕ → HField) (R s : ℕ) : Finset ℕ :=
  (range R).filter fun y => ∃ l < R, y ≤ l ∧ X (y * s) ((l - y) * s) ≠ 0

/-- `L = gcd(P, y : A_{l,y} ≠ 0, l < R)`. -/
noncomputable def earlierGcd (X : ℕ → ℕ → HField) (R s P : ℕ) : ℕ :=
  ((earlierSites X R s).gcd id).gcd P

/-- `L` divides the argument of every direct incidence below the score `R`. -/
theorem earlierGcd_dvd (X : ℕ → ℕ → HField) {R s P : ℕ} :
    ∀ l < R, ∀ z ≤ l, X (z * s) ((l - z) * s) ≠ 0 → earlierGcd X R s P ∣ z := by
  intro l lR z zl ne
  exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (mem_filter.2
    ⟨mem_range.2 (by omega), l, lR, zl, ne⟩))

/-- **The `L`-mean of the leading difference** (`lead`).  Every grid argument `y s` with
`L < y ≤ R` has regular splits at each private residue over which the leading difference of the
tested grade `v` sums to zero. -/
theorem leadingMean_of_arrays (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v R γ e y : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (Ly : earlierGcd X R s (p / s) < y) (yR : y ≤ R)
    {z : ZMod s} (z0 : z ≠ 0) (zt : z ≠ (n : ZMod s) + v) :
    LeadingMean X Y N n R s e v y z := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, large, _⟩ := leadScore_facts data LD pQ low mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  set L := earlierGcd X R s (p / s) with hL
  have LP : L ∣ p / s := Nat.gcd_dvd_right _ _
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos LP P0
  have : NeZero L := ⟨L0.ne'⟩
  have Lle : L ≤ p / s := Nat.le_of_dvd P0 LP
  have Pq' : p / s ≤ Q / s := Nat.le_of_dvd q0 Pq
  -- the residues of the split
  set τ := z.val with hτ
  have τs : τ < s := ZMod.val_lt z
  have τ0 : 0 < τ := Nat.pos_of_ne_zero fun c => z0 ((ZMod.val_eq_zero z).1 c)
  have τz : (τ : ZMod s) = z := ZMod.natCast_zmod_val z
  set σ := ((n : ZMod s) + v - z).val with hσ
  have σs : σ < s := ZMod.val_lt _
  have σ0 : 0 < σ := Nat.pos_of_ne_zero fun c =>
    zt (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 c)).symm
  have σz : (σ : ZMod s) = (n : ZMod s) + v - z := ZMod.natCast_zmod_val _
  have dvd : (s : ℤ) ∣ (n : ℤ) + v - τ - σ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [τz, σz]
    ring
  obtain ⟨k, hk⟩ := dvd
  have split : RegularSplit s n ((N : ℤ) - n) v k τ σ R γ :=
    { s_pos := by exact_mod_cast s0
      v0 := by omega
      vs := by exact_mod_cast vs
      e0 := by omega
      es := by omega
      γ0 := by omega
      γs := by exact_mod_cast γs
      total := by
        have c : (N : ℤ) = (R : ℤ) * s + γ := by exact_mod_cast NR
        omega
      split := by
        have c : (s : ℤ) * k = k * s := by ring
        omega
      τ0 := by exact_mod_cast τ0
      τs := by exact_mod_cast τs
      σ0 := by exact_mod_cast σ0
      σs := by exact_mod_cast σs }
  have linked := current_lists_of_arrays data LD pQ low mN pre s0 sp aR split
    (fun u u' le => grid u u' (le.trans (by
      have := Nat.mul_le_mul_right s (show R - 1 ≤ R by omega)
      have : (R - 1) * s + s = R * s := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      omega)))
  -- the sites of `L` are sites of the lists
  have sites : ∀ w ∈ earlierSites X R s, ∃ j ≤ R - 1 - m / s,
      (fun j y => if j ≤ R - 1 - m / s then score X (m / s) s j y else 0) j (m / s + j - w)
        ≠ 0 := by
    intro w hw
    obtain ⟨_, c, cR, wc, ne⟩ := mem_filter.1 hw
    have w0 : 0 < w := Nat.pos_of_ne_zero fun k => ne (by rw [k, zero_mul, H.X_row])
    have wlt : w < c := by
      refine lt_of_le_of_ne wc fun k => ne ?_
      rw [k, Nat.sub_self, zero_mul, H.X_skew, H.X_row, neg_zero]
    have ac : m / s ≤ c := by
      by_contra small
      refine ne (H.X_below _ _ ?_)
      rw [← add_mul, Nat.add_sub_cancel' wc, ← as]
      exact Nat.mul_lt_mul_of_pos_right (by omega) s0
    refine ⟨c - m / s, by omega, ?_⟩
    have jc : m / s + (c - m / s) = c := by omega
    have jW : c - m / s ≤ R - 1 - m / s := by omega
    simp only [ite_eq_left jW, score, jc]
    rw [ite_eq_left (show c - w < c by omega), Nat.sub_sub_self wc, H.X_skew]
    exact neg_ne_zero.2 ne
  rcases eq_or_lt_of_le yR with rfl | ylt
  · exact leadingMean_of_split (by omega) es le_rfl (by
      have := Nat.mul_le_mul_right s (show 2 ≤ y by omega)
      omega) NR nN (fun _ => 0) (Or.inl (by
        rw [Nat.sub_self, zero_mul, H.X_skew, H.X_row, neg_zero])) z0
  set d := R - y with hd
  have b_read : ∀ j < L, _ := fun j (jL : j < L) =>
    grid_current_short_L_reads (L₀ := L) (y := y) (i := d + 1 + j) (R := R) linked
      (earlierSites X R s) sites hL yR (by omega) (by omega)
  have RN : R * s ≤ N := by omega
  have nge : (R - 1) * s ≤ n := by
    have : (R - 1) * s + s = R * s := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega
  refine ⟨L, L0, fun j => (d + 1 + j) * s + τ, fun j jL => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show (d + 1 + j) * s + τ ≤ N
    have := Nat.mul_le_mul_right s (show d + 1 + j + 1 ≤ R by omega)
    rw [Nat.succ_mul] at this
    omega
  · show d * s + v ≤ (d + 1 + j) * s + τ + e
    have := Nat.mul_le_mul_right s (show d + 1 ≤ d + 1 + j by omega)
    rw [Nat.succ_mul] at this
    omega
  · have big := Nat.mul_le_mul_right s (show d + 1 + j + 1 ≤ d + (R - 1) by omega)
    have e₁ : (d + 1 + j + 1) * s = (d + 1 + j) * s + s := Nat.succ_mul _ _
    have e₂ : (d + (R - 1)) * s = d * s + (R - 1) * s := add_mul _ _ _
    show (d + 1 + j) * s + τ ≤ d * s + (n + v)
    omega
  · push_cast [ZMod.natCast_self]
    rw [τz]
    ring
  set E := tableExt (table Y n v s τ) 1 (p / s) 0 with hE
  set U := gridPeriodicLift E L with hU
  have rows : ∀ j ∈ range L, X (y * s) ((R - y) * s) *
      (cycleY Y n v (((d + 1 + j) * s + τ : ℕ) : ℤ)
        - cycleY Y n v ((((d + 1 + j) * s + τ : ℕ) : ℤ) - ((R - y) * s : ℕ)))
      = X (y * s) ((R - y) * s) *
        (U (((d + 1 : ℕ) : ZMod L) + j) - U (((d + 1 : ℕ) : ZMod L) + j - d)) := by
    intro j hj
    have r := b_read j (mem_range.1 hj)
    dsimp only at r
    rw [← hd] at r ⊢
    rw [r.1, r.2, Nat.cast_add (d + 1) j]
  rw [sum_congr rfl rows, ← mul_sum]
  -- `L` consecutive sites are the whole `L`-cycle
  have cycle : ∀ c : ZMod L, ∑ j ∈ range L, U (c + j) = ∑ x, U x := by
    intro c
    rw [← Fin.sum_univ_eq_sum_range (fun j => U (c + (j : ZMod L))) L]
    obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    clear_value U L
    subst hL'
    exact Fintype.sum_equiv (Equiv.addLeft c) _ U (fun x =>
      congrArg (fun w => U (c + w)) (ZMod.natCast_zmod_val (n := L' + 1) x))
  rw [sum_sub_distrib, cycle]
  have second : ∑ j ∈ range L, U (((d + 1 : ℕ) : ZMod L) + j - d) = ∑ x, U x := by
    rw [← cycle (((d + 1 : ℕ) : ZMod L) - d)]
    exact sum_congr rfl fun j _ => by rw [sub_add_eq_add_sub]
  rw [second, sub_self, mul_zero]

/-- **`eq:charged-window` for the high protected choice with a genuine simultaneous list.**  `clean`,
`lead` and `y ≥ 2` follow from the choice `L < y`; only `below` is left from the mixed test. -/
theorem window_zero_high_offJoint (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e κ g : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J < R * s + (κ + g) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (κ + g - 1) f)
    (zero : ZeroCompleted n R f)
    (S : Finset ℕ) (S_le : ∀ I ∈ S, I ≤ N) (hg : g = (S.gcd id).gcd s)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0)
    (before : ∀ I ∈ S, ∀ u < κ, postOnly X R s γ u I ≠ 0 → (I : ZMod s) = u)
    (choice : ∀ y, y * s ∈ S → earlierGcd X R s (p / s) < y ∧
      (¬earlierGcd X R s (p / s) ∣ y ∨ R - earlierGcd X R s (p / s) < y))
    (below : ∀ β < g,
      (∀ I ∈ S, ∀ v < κ + β, ∀ x,
        ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0) →
      ∀ y, y * s ∈ S → Y (y * s) ((R - y) * s) ≠ 0 → ∀ u ∈ Ioc γ (κ + β),
        n + (κ + β - u) = R * s → ∀ w, γ < w → w < u → postCoeff X R s w (y * s) = 0) :
    ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
  have H := arrayFacts data pre
  refine window_zero_offJoint H large γs es gs gκ sum_le γκ NR nN grid rows low f read zero S S_le
    hg counted before (fun I hI gridI => ?_)
    (fun y hy => protected_clean H (earlierGcd_dvd X) (choice y hy).2)
    (fun β βg y hy z z0 zt => ?_) below
  · have P0 := (leadScore_facts data LD pQ lowm mN (Nat.pos_of_ne_zero (NeZero.ne s)) sp).1
    have L0 : 0 < earlierGcd X R s (p / s) := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
    obtain ⟨y, rfl⟩ := gridI
    rw [mul_comm s y] at hI ⊢
    have := (choice y hI).1
    exact Nat.mul_le_mul_right s (by omega)
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have yR : y ≤ R := by
    by_contra c
    have t := Nat.mul_le_mul_right s (show R + 1 ≤ y by omega)
    rw [add_mul, one_mul] at t
    have := S_le _ hy
    omega
  exact leadingMean_of_arrays data LD pQ lowm mN pre sp aR γs es (by omega) NR nN grid
    (choice y hy).1 yR z0 zt

end SkewExistenceAyb.History
