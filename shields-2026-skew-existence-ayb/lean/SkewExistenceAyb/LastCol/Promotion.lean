/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.SkewSums
import SkewExistenceAyb.LastCol.Corners
import SkewExistenceAyb.LastCol.OneIncrease
import SkewExistenceAyb.LastCol.Separation

/-!
# The promotion step of `subsec:row-promotion`

At a source `z` with successor `z'`, the entries of the direct difference at reaches above
`c mod z` whose indices lie on the `z`-axes lie on the `z'`-axes.

The hypotheses are the ordered identity `eq:direct-row` with its third group already removed, on
the classes `h ≢ -v (mod z)`, and for the column index the mirror `eq:direct-mirror`.  The proof
is the induction on the displacement, with the individual separation on the single-sum classes and
`lem:skew-sums` on the paired square.
-/

namespace SkewExistenceAyb.LastCol

open Finset SkewExistenceAyb.Slab

variable {K : Type*} [Field K] {b d c e z z' : ℕ} {Q : ℕ → ZMod b → K} {X : ℤ → ℤ → K}

/-- One sum of `eq:direct-row`: `∑_w [X]_{J+δ-w,J} Δ_{J+δ-w} P_w(t-e)`. -/
def directSum (e : ℕ) (Q : ℕ → ZMod b → K) (X : ℤ → ℤ → K) (δ J t : ℤ) : K :=
  ∑ w ∈ range b, X (J + δ - w) J
    * (Q w (((t - e : ℤ) : ZMod b) + ((J + δ - w : ℤ) : ZMod b)) - Q w ((t - e : ℤ) : ZMod b))

/-- The inputs of the promotion step.  `miss` is the diagonal cell of the paired square at which
the equation may be missing. -/
structure DirectTests (b c e z : ℕ) (Q : ℕ → ZMod b → K) (X : ℤ → ℤ → K) (miss : ℤ) : Prop where
  /-- Lag: no entry at reach `b` or more. -/
  near : ∀ x J, X x J ≠ 0 → J - x < b
  /-- Both indices lie on the `z`-axes at reaches above `c mod z`. -/
  axes : ∀ x J : ℤ, 1 ≤ J → J ≤ b → X x J ≠ 0 → ((c % z : ℕ) : ℤ) < J - x →
    (z : ℤ) ∣ x ∧ (z : ℤ) ∣ c - J
  /-- `eq:direct-row` with the third group removed. -/
  row : ∀ δ J t : ℤ, -(b : ℤ) ≤ δ → δ < -((c % z : ℕ) : ℤ) → 1 ≤ J → J ≤ b → 1 ≤ t → t ≤ b →
    (z : ℤ) ∣ c - J → ¬(z : ℤ) ∣ t - e + c + δ → ¬(J = miss ∧ t = miss) →
    directSum e Q X δ J t + directSum e Q X δ t J = 0
  miss_axis : (z : ℤ) ∣ c - miss

/-- The representative in `[1, b]` of a residue. -/
private def rep (b : ℕ) (s : ZMod b) : ℤ := ((s - 1).val : ℤ) + 1

private lemma rep_pos (s : ZMod b) : 1 ≤ rep b s := by simp [rep]

private lemma rep_le [NeZero b] (s : ZMod b) : rep b s ≤ b := by
  have := (s - 1).val_lt
  unfold rep
  omega

private lemma cast_rep [NeZero b] (s : ZMod b) : ((rep b s : ℤ) : ZMod b) = s := by
  simp [rep]

private lemma rep_cast [NeZero b] {J : ℤ} (J1 : 1 ≤ J) (Jb : J ≤ b) :
    rep b (J : ZMod b) = J := by
  have h : ((J : ZMod b) - 1) = ((J - 1 : ℤ) : ZMod b) := by push_cast; ring
  unfold rep
  rw [h, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

variable [CharZero K] {miss : ℤ}

/-- **The individual vanishing**, by induction on the displacement: each product of
`eq:direct-row` vanishes on the classes off `-v`, where `v = c + δ (mod z)`. -/
theorem individual [NeZero b] (hzb : z ∣ b) (T : DirectTests b c e z Q X miss) (δ : ℤ)
    (hδ : δ < -((c % z : ℕ) : ℤ)) :
    ∀ J : ℤ, 1 ≤ J → J ≤ b → (z : ℤ) ∣ c - J → ∀ w < b, X (J + δ - w) J ≠ 0 → ∀ h : ℤ,
      ¬(z : ℤ) ∣ h + c + δ →
      Q w ((h : ZMod b) + ((J + δ - w : ℤ) : ZMod b)) = Q w (h : ZMod b) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction hn : (δ + b).toNat using Nat.strong_induction_on generalizing δ with
  | _ n ih =>
    intro J J1 Jb Jz w₀ w₀b ne₀ h₀ adm₀
    have low : -(b : ℤ) ≤ δ := by
      have := T.near _ _ ne₀
      omega
    -- an active row lies on the `z`-axis
    have active : ∀ J : ℤ, 1 ≤ J → J ≤ b → ∀ w : ℤ, 0 ≤ w → X (J + δ - w) J ≠ 0 →
        (z : ℤ) ∣ J + δ - w ∧ (z : ℤ) ∣ c - J := fun J J1 Jb w w0 ne =>
      T.axes _ _ J1 Jb ne (by omega)
    have vdvd : ∀ J : ℤ, 1 ≤ J → J ≤ b → ∀ w : ℤ, 0 ≤ w → X (J + δ - w) J ≠ 0 →
        (z : ℤ) ∣ c + δ - w := by
      intro J J1 Jb w w0 ne
      obtain ⟨h1, h2⟩ := active J J1 Jb w w0 ne
      have := Int.dvd_add h1 h2
      convert this using 1
      ring
    -- the earlier displacement gives the invariance of the smaller grades
    have lower : ∀ J : ℤ, 1 ≤ J → J ≤ b → ∀ w w' : ℕ, w < b → w' < w →
        (z : ℤ) ∣ c + δ - w' → X (J + δ - w) J ≠ 0 → ∀ h : ℤ, ¬(z : ℤ) ∣ h + c + δ →
        Q w' ((h : ZMod b) + ((J + δ - w : ℤ) : ZMod b)) = Q w' (h : ZMod b) := by
      intro J J1 Jb w w' wb ww hw' ne h adm
      have hw := vdvd J J1 Jb w (by omega) ne
      have diff : (z : ℤ) ∣ (w : ℤ) - w' := by
        have := Int.dvd_sub hw' hw
        convert this using 1
        ring
      have row : J + (δ - w + w') - (w' : ℤ) = J + δ - w := by ring
      have := ih ((δ - w + w' + b).toNat) (by
          have := T.near _ _ ne
          omega) (δ - w + w') (by omega) rfl J J1 Jb (active J J1 Jb w (by omega) ne).2
        w' (by omega)
        (by rwa [row]) h (fun hh => adm (by
          have := Int.dvd_add hh diff
          convert this using 1
          ring))
      rwa [row] at this
    have vw₀ := vdvd J J1 Jb w₀ (by omega) ne₀
    have off : ∀ h h' : ℤ, ((h' : ZMod b) - h) ∈ H b z → ¬(z : ℤ) ∣ h + c + δ →
        ¬(z : ℤ) ∣ h' + c + δ := by
      intro h h' hm hh hh'
      rw [← Int.cast_sub, mem_H hzb] at hm
      apply hh
      have := Int.dvd_sub hh' hm
      convert this using 1
      ring
    by_cases pair : (z : ℤ) ∣ h₀ - (c - e)
    swap
    · -- a single sum: `t` is off the second axis
      set S : Set (ZMod b) := {y | y - (h₀ : ZMod b) ∈ H b z} with hS
      have shiftH : ∀ w : ℕ, X (J + δ - w) J ≠ 0 → ((J + δ - w : ℤ) : ZMod b) ∈ H b z :=
        fun w ne => (mem_H hzb _).2 (active J J1 Jb w (by omega) ne).1
      classical
      let σ : ℕ → ZMod b := fun w =>
        if X (J + δ - w) J = 0 then 0 else ((J + δ - w : ℤ) : ZMod b)
      have σH : ∀ w, σ w ∈ H b z := by
        intro w
        simp only [σ]
        split_ifs with h
        exacts [zero_mem _, shiftH w h]
      have eq : ∀ y ∈ S, ∑ w ∈ range b, X (J + δ - w) J * (Q w (y + σ w) - Q w y) = 0 := by
        intro y hy
        set t : ℤ := rep b (y + e) with ht
        have te : ((t - e : ℤ) : ZMod b) = y := by
          rw [Int.cast_sub, ht, cast_rep, Int.cast_natCast, add_sub_cancel_right]
        have m : ((t - e : ℤ) : ZMod b) - h₀ ∈ H b z := by rwa [te]
        have adm := off h₀ (t - e) m adm₀
        have tc : ¬(z : ℤ) ∣ c - t := by
          intro h
          apply pair
          rw [← Int.cast_sub, mem_H hzb] at m
          have := dvd_neg.2 (Int.dvd_add m h)
          convert this using 1
          ring
        have zero : directSum e Q X δ t J = 0 := by
          refine sum_eq_zero fun w _ => ?_
          rw [show X (t + δ - w) t = 0 from by_contra fun ne =>
            tc (T.axes _ _ (rep_pos _) (rep_le _) ne (by omega)).2, zero_mul]
        have := T.row δ J t low hδ J1 Jb (rep_pos _) (rep_le _) Jz (fun h => adm (by
          convert h using 1)) (fun h => tc (h.2.symm ▸ T.miss_axis))
        rw [zero, add_zero, directSum] at this
        rw [← this]
        refine sum_congr rfl fun w _ => ?_
        rw [te]
        simp only [σ]
        split_ifs with h
        · rw [h, zero_mul, zero_mul]
        · rfl
      have main := separate_grades (W := range b) (S := S) (a := fun w => X (J + δ - w) J)
        (σ := σ) (P := Q) (fun w _ y hy => by
          rw [hS, Set.mem_ofPred_eq, add_sub_right_comm]
          exact add_mem hy (σH w)) eq (fun w hw w' _ ww ne' y hy => by
          simp only [σ]
          split_ifs with h
          · rw [add_zero]
          have hw' := vdvd J J1 Jb w' (by omega) ne'
          have te : (((y.val : ℕ) : ℤ) : ZMod b) = y := by
            rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          have := lower J J1 Jb w w' (mem_range.1 hw) ww hw' h (y.val : ℕ)
            (off h₀ _ (by rwa [te]) adm₀)
          rwa [te] at this)
      have := main w₀ (mem_range.2 w₀b) ne₀ (h₀ : ZMod b) (by
        rw [hS, Set.mem_ofPred_eq, sub_self]
        exact zero_mem _)
      have h := (mul_eq_zero.1 this).resolve_left ne₀
      simp only [σ, ite_eq_right ne₀] at h
      exact sub_eq_zero.1 h
    · -- the paired square, indexed by `J = c + i`, `t = c + j`
      classical
      set G := H b z with hG
      set Jx : G → ℤ := fun i => rep b ((c : ZMod b) + (i : ZMod b)) with hJx
      have Jc : ∀ i : G, (z : ℤ) ∣ c - Jx i := by
        intro i
        rw [← mem_H hzb, Int.cast_sub, hJx]
        simp only [cast_rep, Int.cast_natCast, sub_add_cancel_left]
        exact neg_mem i.2
      have mem : ∀ y : ℤ, (z : ℤ) ∣ y → (y : ZMod b) ∈ G := fun y h => (mem_H hzb _).2 h
      set r : ZMod b := (c : ZMod b) - e with hr
      let a : (Fin b)ᵒᵈ → G → K := fun w i =>
        X (Jx i + δ - (OrderDual.ofDual w).val) (Jx i)
      let F : (Fin b)ᵒᵈ → G → K := fun w y => Q (OrderDual.ofDual w).val (r + (y : ZMod b))
      let cc : (Fin b)ᵒᵈ → G := fun w =>
        if h : (z : ℤ) ∣ c + δ - (OrderDual.ofDual w).val then
          ⟨((c + δ - (OrderDual.ofDual w).val : ℤ) : ZMod b), mem _ h⟩ else 0
      have grade : ∀ w i, a w i ≠ 0 → (z : ℤ) ∣ c + δ - (OrderDual.ofDual w).val :=
        fun w i ne => vdvd _ (rep_pos _) (rep_le _) _ (by omega) ne
      have shiftc : ∀ w i, a w i ≠ 0 → ((i + cc w : G) : ZMod b)
          = ((Jx i + δ - (OrderDual.ofDual w).val : ℤ) : ZMod b) := by
        intro w i ne
        simp only [cc, dite_eq_left (grade w i ne), AddSubgroup.coe_add, hJx]
        push_cast [cast_rep]
        ring
      have Dval : ∀ w i j, diffMatrix (a w) (F w) (cc w) i j
          = X (Jx i + δ - (OrderDual.ofDual w).val) (Jx i)
            * (Q (OrderDual.ofDual w).val (((Jx j - e : ℤ) : ZMod b)
                  + ((Jx i + δ - (OrderDual.ofDual w).val : ℤ) : ZMod b))
              - Q (OrderDual.ofDual w).val ((Jx j - e : ℤ) : ZMod b)) := by
        intro w i j
        have jr : ((Jx j - e : ℤ) : ZMod b) = r + (j : ZMod b) := by
          rw [Int.cast_sub, hJx, hr]
          simp only [cast_rep, Int.cast_natCast]
          ring
        unfold diffMatrix
        by_cases ne : a w i = 0
        · rw [ne, zero_mul]
          exact (mul_eq_zero_of_left ne _).symm
        rw [jr, ← shiftc w i ne]
        congr 2
        simp only [F, AddSubgroup.coe_add]
        congr 1
        ring
      have sumD : ∀ i j, ∑ w, diffMatrix (a w) (F w) (cc w) i j
          = directSum e Q X δ (Jx i) (Jx j) := by
        intro i j
        unfold directSum
        rw [← Fin.sum_univ_eq_sum_range]
        exact Fintype.sum_equiv OrderDual.ofDual _ _ fun w => Dval w i j
      have i₀m : ((miss - c : ℤ) : ZMod b) ∈ G := mem _ (by
        have := dvd_neg.2 T.miss_axis
        rwa [neg_sub] at this)
      have idx : ∀ i : G, Jx i = miss → i = ⟨_, i₀m⟩ := by
        intro i h
        refine Subtype.ext ?_
        change (i : ZMod b) = ((miss - c : ℤ) : ZMod b)
        rw [← h, hJx]
        push_cast [cast_rep]
        ring
      have paired : ∀ y : G, ∀ h : ℤ, (h : ZMod b) = r + y → ¬(z : ℤ) ∣ h + c + δ := by
        intro y h hy
        refine off h₀ h ?_ adm₀
        have p : (h₀ : ZMod b) - r ∈ G := by
          have := mem _ pair
          push_cast at this
          exact this
        have := sub_mem y.2 p
        rw [hy]
        convert this using 1
        ring
      have main := skew_sum_eq_zero (G := G) a F cc (⟨_, i₀m⟩ : G) (fun i j ne => by
          rw [sum_add_distrib, sumD, sumD]
          have jr : ((Jx j - e : ℤ) : ZMod b) = r + (j : ZMod b) := by
            rw [Int.cast_sub, hJx, hr]
            simp only [cast_rep, Int.cast_natCast]
            ring
          refine T.row δ (Jx i) (Jx j) low hδ (rep_pos _) (rep_le _) (rep_pos _) (rep_le _)
            (Jc i) (fun h => paired j _ jr (by convert h using 1)) fun h => ne ?_
          rw [idx i h.1, idx j h.2]) (fun w v wv s hs i j => by
          unfold diffMatrix
          by_cases ne : a v i = 0
          · rw [ne, zero_mul, zero_mul]
          have inv : ∀ s ∈ shiftGroup (a w) (cc w), ∀ y : G, F v (y + s) = F v y := by
            intro s hs
            induction hs using AddSubgroup.closure_induction with
            | mem x hx =>
              obtain ⟨i', ne', rfl⟩ := hx
              intro y
              have te : (((r + (y : ZMod b)).val : ℤ) : ZMod b) = r + (y : ZMod b) := by
                rw [Int.cast_natCast, ZMod.natCast_zmod_val]
              have vw : (OrderDual.ofDual v).val < (OrderDual.ofDual w).val := wv
              have := lower (Jx i') (rep_pos _) (rep_le _) _ _ (OrderDual.ofDual w).isLt vw
                (grade v i ne) ne' _ (paired y _ te)
              rw [te] at this
              simp only [F]
              rw [AddSubgroup.coe_add G y, shiftc w i' ne', ← add_assoc]
              exact this
            | zero => intro y; rw [add_zero]
            | add x x' _ _ hx hx' => intro y; rw [← add_assoc, hx', hx]
            | neg x _ hx =>
              intro y
              have := hx (y + -x)
              rwa [neg_add_cancel_right, eq_comm] at this
          rw [show j + s + i + cc v = j + i + cc v + s by abel, inv s hs, inv s hs])
      set iJ : G := ⟨((J - c : ℤ) : ZMod b), mem _ (by
        have := dvd_neg.2 Jz
        rwa [neg_sub] at this)⟩ with hiJ
      have JiJ : Jx iJ = J := by
        have : (c : ZMod b) + (iJ : ZMod b) = (J : ZMod b) := by
          simp only [hiJ]
          push_cast
          ring
        rw [hJx]
        simp only [this, rep_cast J1 Jb]
      set jh : G := ⟨(h₀ : ZMod b) - r, by
        have := mem _ pair
        push_cast at this
        exact this⟩ with hjh
      have := main (OrderDual.toDual ⟨w₀, w₀b⟩) iJ jh
      have shift := shiftc (OrderDual.toDual ⟨w₀, w₀b⟩) iJ (by
        simp only [a, OrderDual.ofDual_toDual, JiJ]
        exact ne₀)
      unfold diffMatrix at this
      simp only [a, F, OrderDual.ofDual_toDual, JiJ] at this shift
      have h := (mul_eq_zero.1 this).resolve_left ne₀
      rw [sub_eq_zero] at h
      have e1 : r + (jh : ZMod b) = h₀ := by simp only [hjh]; ring
      rw [e1, add_assoc jh, AddSubgroup.coe_add, ← add_assoc, e1, shift] at h
      exact h

/-- **Row promotion.**  A nonzero entry on a column `1 ≤ J ≤ b` at a reach above `c mod z` has its
row on the successor `z'`. -/
theorem promote_row [NeZero b] {x J : ℤ} (hQ : SlabLists b d c e Q) (dz : d ∣ z) (hzb : z ∣ b)
    (hs : IsSucc c e Q z z') (T : DirectTests b c e z Q X miss) (J1 : 1 ≤ J) (Jb : J ≤ b)
    (ne : X x J ≠ 0) (reach : ((c % z : ℕ) : ℤ) < J - x) : (z' : ℤ) ∣ x := by
  have hzpos : 0 < z := Nat.pos_of_dvd_of_pos hzb hQ.b_pos
  obtain ⟨xz, Jz⟩ := T.axes x J J1 Jb ne reach
  have xH : (x : ZMod b) ∈ H b z := (mem_H hzb _).2 xz
  rw [← mem_H hs.dvd_b]
  refine hs.least _ xH fun u hu s adm => ?_
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · exact hQ.lead_mem (H_mono dz xH) s
  have hub : u < b := lt_of_lt_of_le hu (Nat.le_of_dvd hQ.b_pos hzb)
  -- the reach is at least `z` above the remainder
  have far : ((c % z : ℕ) : ℤ) + z ≤ J - x := by
    have h1 : (z : ℤ) ∣ J - x - ((c % z : ℕ) : ℤ) := by
      have h2 : (z : ℤ) ∣ (c : ℤ) - ((c % z : ℕ) : ℤ) := by
        rw [← Nat.cast_sub (Nat.mod_le _ _)]
        exact Int.natCast_dvd_natCast.2 (Nat.dvd_sub_mod c)
      have := Int.dvd_sub (Int.dvd_sub h2 Jz) xz
      convert this using 1
      ring
    have := Int.le_of_dvd (by omega) h1
    omega
  set δ : ℤ := u - (J - x) with hδ
  have row : J + δ - (u : ℤ) = x := by omega
  have inv : ∀ t : ZMod b, t + (u : ZMod b) ∉ H b z → Q u (t + (x : ZMod b)) = Q u t := by
    intro t ht
    have tv : (((t.val : ℕ) : ℤ) : ZMod b) = t := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have := individual hzb T δ (by omega) J J1 Jb Jz u hub (by rwa [row]) (t.val : ℕ)
      (fun h => ht (by
        have e1 : (z : ℤ) ∣ ((t.val : ℕ) : ℤ) + u := by
          have := Int.dvd_sub h (Int.dvd_sub Jz (dvd_neg.2 xz))
          convert this using 1
          omega
        have := (mem_H hzb _).2 e1
        rwa [Int.cast_add, tv, Int.cast_natCast] at this))
    rwa [row, tv] at this
  by_cases hs' : s + (u : ZMod b) ∈ H b z
  swap
  · exact inv s hs'
  -- the class `-u`, reflected from `c - e`
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  have ru : ¬(z : ℤ) ∣ (c : ℤ) - e + u := by
    intro h
    refine adm ⟨h, ?_⟩
    have := sub_mem hs' ((mem_H hzb _).2 h)
    convert this using 1
    rw [hr]
    push_cast
    ring
  have off : r - (u : ZMod b) - s - x + u ∉ H b z := by
    intro h
    refine ru ((mem_H hzb _).1 ?_)
    have := add_mem (add_mem h xH) hs'
    convert this using 1
    rw [hr]
    push_cast
    ring
  have nb : ¬(((c : ℤ) - e + u : ℤ) : ZMod b) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => ru ((Int.natCast_dvd_natCast.2 hzb).trans h)
  have sk := fun t => hQ.skew u t hu0 hub (fun h => nb h.1)
  have := inv _ off
  rw [sub_add_cancel] at this
  rw [sk s, show r - (u : ZMod b) - s - x = r - u - (s + x) by ring, sk (s + x), neg_inj] at this
  exact this.symm

/-- **`eq:direct-corners`.**  Along the chain of sources `d = t_0 | … | t_{k+1} = b`, a nonzero
entry `0 < x ≤ J < b` has reach `c mod t_i` with `t_i ∣ x`.  The inputs are the direct visible
support on `d`, `eq:direct-row` without its third group at every source, the mirror
`eq:direct-mirror`, and the vanishing of the column `b` above reach `c mod d`. -/
theorem direct_corners_of_rows [NeZero b] {t : ℕ → ℕ} {k : ℕ} {miss : ℕ → ℤ}
    (hQ : SlabLists b d c e Q) (t0 : t 0 = d) (tlast : t (k + 1) = b)
    (succ : ∀ i ≤ k, IsSucc c e Q (t i) (t (i + 1)))
    (near : ∀ x J, X x J ≠ 0 → J - x < b)
    (base : ∀ x J : ℤ, 1 ≤ J → J < b → x ≤ J → X x J ≠ 0 → (d : ℤ) ∣ x ∧ (d : ℤ) ∣ c - J)
    (edge : ∀ x : ℤ, ((c % d : ℕ) : ℤ) < b - x → X x b = 0)
    (mirror : ∀ x J : ℤ, 1 ≤ J → J < b → X x J ≠ 0 → ((c % d : ℕ) : ℤ) < J - x →
      (b : ℤ) ∣ c - J ∨ ∃ x' J' : ℤ, X x' J' ≠ 0 ∧ J' - x' = J - x ∧ (b : ℤ) ∣ x' - (c -
        J) ∧ 1 ≤ J' ∧ J' ≤ b)
    (rows : ∀ i ≤ k, ∀ δ J s : ℤ, -(b : ℤ) ≤ δ → δ < -((c % t i : ℕ) : ℤ) → 1 ≤ J → J ≤ b →
      1 ≤ s → s ≤ b → (t i : ℤ) ∣ c - J → ¬(t i : ℤ) ∣ s - e + c + δ →
      ¬(J = miss i ∧ s = miss i) → directSum e Q X δ J s + directSum e Q X δ s J = 0)
    (miss_axis : ∀ i ≤ k, (t i : ℤ) ∣ c - miss i)
    {x J : ℕ} (hx : 0 < x) (hxJ : x ≤ J) (J0 : J < b) (ne : X x J ≠ 0) :
    ∃ i ≤ k, J = x + c % t i ∧ t i ∣ x := by
  -- the chain
  have chain : ∀ i ≤ k + 1, d ∣ t i ∧ t i ∣ b := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨t0 ▸ dvd_rfl, t0 ▸ hQ.d_dvd⟩
    | succ i ih =>
      intro hi
      have s := succ i (by omega)
      exact ⟨(ih (by omega)).1.trans s.dvd, s.dvd_b⟩
  have mono : ∀ m n : ℕ, m ∣ n → c % m ≤ c % n := fun m n h => by
    rw [← Nat.mod_mod_of_dvd c h]
    exact Nat.mod_le _ _
  -- the axes at every source
  have axes : ∀ i ≤ k + 1, ∀ x J : ℤ, 1 ≤ J → J ≤ b → X x J ≠ 0 →
      ((c % t i : ℕ) : ℤ) < J - x → (t i : ℤ) ∣ x ∧ (t i : ℤ) ∣ c - J := by
    intro i
    induction i with
    | zero =>
      intro _ x J J1 Jb ne reach
      rw [t0] at reach ⊢
      rcases Jb.lt_or_eq with h | rfl
      · exact base x J J1 h (by omega) ne
      · exact absurd (edge x reach) ne
    | succ i ih =>
      intro hi x J J1 Jb ne reach
      have hik : i ≤ k := by omega
      have T : DirectTests b c e (t i) Q X (miss i) :=
        ⟨near, ih (by omega), rows i hik, miss_axis i hik⟩
      have s := succ i hik
      have le := mono _ _ s.dvd
      have low := mono _ _ (chain i (by omega)).1
      have reach' : ((c % t i : ℕ) : ℤ) < J - x := by omega
      have promote := fun (x J : ℤ) (J1 : 1 ≤ J) (Jb : J ≤ b) (ne : X x J ≠ 0)
          (reach : ((c % t i : ℕ) : ℤ) < J - x) =>
        promote_row hQ (chain i (by omega)).1 (chain i (by omega)).2 s T J1 Jb ne reach
      refine ⟨promote x J J1 Jb ne reach', ?_⟩
      rcases Jb.lt_or_eq with h | rfl
      · rcases mirror x J J1 h ne (by omega) with on | ⟨x', J', ne', same, per, J1', Jb'⟩
        · exact (Int.natCast_dvd_natCast.2 s.dvd_b).trans on
        have := Int.dvd_sub (promote x' J' J1' Jb' ne' (by omega))
          ((Int.natCast_dvd_natCast.2 s.dvd_b).trans per)
        convert this using 1
        ring
      · exact absurd (edge x (by omega)) ne
  refine direct_corners (X := fun x J : ℕ => X x J) (t := t) (b := b) (c := c) (k := k) tlast
    (fun x J x0 xJ Jb ne => ?_) (fun i hik x J x0 xJ Jb ne _ _ reach => ?_) hx hxJ J0 ne
  · have := base x J (by omega) (by exact_mod_cast Jb) (by exact_mod_cast xJ) ne
    rw [t0]
    exact ⟨Int.natCast_dvd_natCast.1 this.1, this.2⟩
  · have s := succ i hik
    have reach' : ((c % t i : ℕ) : ℤ) < (J : ℤ) - x := by
      rw [← Nat.cast_sub xJ]
      exact_mod_cast reach
    have T : DirectTests b c e (t i) Q X (miss i) :=
      ⟨near, axes i (by omega), rows i hik, miss_axis i hik⟩
    have promote := fun (x J : ℤ) (J1 : 1 ≤ J) (Jb : J ≤ b) (ne : X x J ≠ 0)
        (reach : ((c % t i : ℕ) : ℤ) < J - x) =>
      promote_row hQ (chain i (by omega)).1 (chain i (by omega)).2 s T J1 Jb ne reach
    have J1 : (1 : ℤ) ≤ J := by omega
    have Jlt : (J : ℤ) < b := by exact_mod_cast Jb
    refine ⟨Int.natCast_dvd_natCast.1 (promote x J J1 Jlt.le ne reach'), ?_⟩
    rcases mirror x J J1 Jlt ne (by
      have := mono _ _ (chain i (by omega)).1
      omega) with on | ⟨x', J', ne', same, per, J1', Jb'⟩
    · exact (Int.natCast_dvd_natCast.2 s.dvd_b).trans on
    have := Int.dvd_sub (promote x' J' J1' Jb' ne' (by omega))
      ((Int.natCast_dvd_natCast.2 s.dvd_b).trans per)
    convert this using 1
    ring

/-! ### A witness -/

/-- The inputs of `direct_corners_of_rows` hold together with a nonzero entry on the
  column `J = 5`:
`b = 10`, `d = c = 5`, the lists of `one_increase_nonvacuous`, the entry at `(0, 5)`. -/
theorem directTests_nonvacuous :
    ∃ X : ℤ → ℤ → ℚ, X 0 5 ≠ 0 ∧ DirectTests 10 5 0 5 oneLists X 5 := by
  refine ⟨fun x J => if x = 0 ∧ J = 5 then 1 else 0, by norm_num, ?_⟩
  have supp : ∀ x J : ℤ, (if x = 0 ∧ J = 5 then (1 : ℚ) else 0) ≠ 0 → x = 0 ∧ J = 5 :=
    fun x J h => by_contra fun hh => h (ite_eq_right hh)
  have zero : ∀ δ J s : ℤ,
      directSum 0 oneLists (fun x J => if x = 0 ∧ J = 5 then (1 : ℚ) else 0) δ J s = 0 := by
    intro δ J s
    refine sum_eq_zero fun w _ => ?_
    dsimp only
    by_cases h : J + δ - w = 0
    · rw [h, Int.cast_zero, add_zero, sub_self, mul_zero]
    · rw [ite_eq_right (fun hh => h hh.1), zero_mul]
  refine ⟨fun x J h => ?_, fun x J _ _ h _ => ?_, fun δ J s _ _ _ _ _ _ _ _ _ => ?_, by norm_num⟩
  · obtain ⟨rfl, rfl⟩ := supp x J h
    norm_num
  · obtain ⟨rfl, rfl⟩ := supp x J h
    norm_num
  · rw [zero, zero, add_zero]

/-- The hypotheses of `direct_corners_of_rows` hold together with a nonzero entry `0 < x ≤ J < b`:
`b = 10`, `d = c = 5`, `k = 0`, the entries at `(0, 5)`, `(5, 5)` and `(10, 10)`. -/
theorem direct_corners_of_rows_nonvacuous :
    ∃ X : ℤ → ℤ → ℚ, X 5 5 ≠ 0 ∧ (∀ x J, X x J ≠ 0 → J - x < 10) ∧
      (∀ x J : ℤ, 1 ≤ J → J < 10 → x ≤ J → X x J ≠ 0 → (5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ 5 - J) ∧
      (∀ x : ℤ, ((5 % 5 : ℕ) : ℤ) < 10 - x → X x 10 = 0) ∧
      (∀ x J : ℤ, 1 ≤ J → J < 10 → X x J ≠ 0 → ((5 % 5 : ℕ) : ℤ) < J - x →
        (10 : ℤ) ∣ 5 - J ∨ ∃ x' J' : ℤ, X x' J' ≠ 0 ∧ J' - x' = J - x ∧ (10 : ℤ) ∣ x' -
          (5 - J) ∧ 1 ≤ J' ∧ J' ≤ 10) ∧
      (∀ δ J s : ℤ, δ < 0 → directSum 0 oneLists X δ J s = 0) := by
  refine ⟨fun x J => if x = 0 ∧ J = 5 ∨ x = 5 ∧ J = 5 ∨ x = 10 ∧ J = 10 then 1 else 0,
    by norm_num, ?_⟩
  have supp : ∀ x J : ℤ,
      (if x = 0 ∧ J = 5 ∨ x = 5 ∧ J = 5 ∨ x = 10 ∧ J = 10 then (1 : ℚ) else 0) ≠ 0 →
      x = 0 ∧ J = 5 ∨ x = 5 ∧ J = 5 ∨ x = 10 ∧ J = 10 :=
    fun x J h => by_contra fun hh => h (ite_eq_right hh)
  refine ⟨fun x J h => ?_, fun x J _ _ _ h => ?_, fun x h => ?_, fun x J _ J10 h reach => ?_,
    fun δ J s hδ => ?_⟩
  · have := supp x J h
    omega
  · have := supp x J h
    omega
  · dsimp only
    rw [ite_eq_right]
    omega
  · rcases supp x J h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨0, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · omega
  · refine sum_eq_zero fun w _ => ?_
    dsimp only
    by_cases h : J + δ - w = 0
    · rw [h, Int.cast_zero, add_zero, sub_self, mul_zero]
    · rw [ite_eq_right, zero_mul]
      omega

end SkewExistenceAyb.LastCol
