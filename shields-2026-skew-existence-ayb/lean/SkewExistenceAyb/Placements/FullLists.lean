/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.FullWords
import SkewExistenceAyb.Placements.FullInduction

/-!
# The lists of a full first diagonal

The lists of period `g` of the opposite comparison `Y = h.turn.xM` (`eq:full-lists`,
`eq:stable-reflection`), their reflections and least period from the two words, and
`eq:transfer-difference` in exactly these lists.  The period of the arms is the conclusion of the
stable step (`hper`, `hY`).
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Top SkewGluing

variable {F G : Diagram} {N n g H : ℕ} (h : Coequal F G N) {φ : PowerSeries HField}
  (hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0)

/-- The stable step of the opposite comparison, with what is needed of the span. -/
structure Stable (n g H : ℕ) (h : Coequal F G N)
    (hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0)
    (φ : PowerSeries HField) : Prop where
  span : N = n + H
  H_lt : H < g
  dvd : g ∣ N
  five : 5 * g ≤ N
  entries : ∀ a b, a ≤ N → b ≤ N → a + b < n + g →
    substXY φ (SkewExistenceAyb.ent h.turn.xM) a b = SkewExistenceAyb.ent h.turn.xM a b
  period : ∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
    i + g ≤ N + (H : ℕ) - v → yList h φ H v (i + g) = yList h φ H v i
  /-- The period of the leading list off the grid. -/
  leading : ∀ I, g ≤ I → I + g ≤ N → ¬g ∣ I →
    (h.turn.board H hreach).arm 0 I = (h.turn.board H hreach).arm 0 (I + g)

/-- The list of grade `u` on `ℤ/g`, read on the third strip; zero on the grid at grades `0` and
`H`. -/
noncomputable def stableList (g H : ℕ) (h : Coequal F G N)
    (hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0) (u : ℕ)
    (r : ZMod g) : HField :=
  if r = 0 ∧ (u = H ∨ u = 0) then 0 else (h.turn.board H hreach).arm u (2 * g + r.val)

variable {h hreach}

/-- The arm at any position from `g` on is the list at its residue. -/
theorem arm_eq_stableList [NeZero g] (S : Stable n g H h hreach φ) {u I : ℕ} (hu : u < g)
    (hgI : g ≤ I) (hI : I ≤ N) (hex : u = H ∨ u = 0 → ¬g ∣ I) :
    (h.turn.board H hreach).arm u I = stableList g H h hreach u (I : ZMod g) := by
  have chain : ∀ k J, g ≤ J → J + k * g ≤ N → (u = H ∨ u = 0 → ¬g ∣ J) →
      (h.turn.board H hreach).arm u J = (h.turn.board H hreach).arm u (J + k * g) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro J h1 h2 h3
      rw [Nat.succ_mul] at h2 ⊢
      rw [arm_translate h hreach S.span S.entries S.period S.leading hu h1 (by omega) S.dvd h3,
        ih (J + g) (by omega) (by omega) (fun e c => h3 e ((Nat.dvd_add_left dvd_rfl).1 c))]
      congr 1
      omega
  have hv : (I : ZMod g).val = I % g := ZMod.val_natCast _ _
  have h5 := S.five
  have hm := Nat.mod_lt I (Nat.pos_of_ne_zero (NeZero.ne g))
  have hd := Nat.div_add_mod I g
  have nex : ¬((I : ZMod g) = 0 ∧ (u = H ∨ u = 0)) := fun c =>
    hex c.2 ((ZMod.natCast_eq_zero_iff _ _).1 c.1)
  have nex' : u = H ∨ u = 0 → ¬g ∣ 2 * g + I % g := fun e c => by
    refine hex e ?_
    rw [Nat.dvd_add_right (dvd_mul_left g 2)] at c
    exact Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_dvd_of_lt c hm)
  rw [stableList, ite_eq_right nex, hv]
  rcases Nat.lt_or_ge (I / g) 2 with hq | hq
  · have q1 : 1 ≤ I / g := (Nat.one_le_div_iff (Nat.pos_of_ne_zero (NeZero.ne g))).2 hgI
    have e : 2 * g + I % g = I + 1 * g := by
      have : I / g = 1 := by omega
      rw [this, mul_one] at hd
      omega
    rw [e]
    exact chain 1 I hgI (by omega) hex
  · have e : 2 * g + I % g + (I / g - 2) * g = I := by
      have : (I / g - 2) * g + 2 * g = g * (I / g) := by
        rw [← add_mul, Nat.sub_add_cancel hq, mul_comm]
      omega
    have c := chain (I / g - 2) (2 * g + I % g) (by omega) (by omega) nex'
    rw [e] at c
    exact c.symm

/-- **The reflection of the lists** (`eq:stable-reflection`): `f_u(u - H - w) = -f_u(w)`.  For
`H > 0` the leading list is blank at `-H`. -/
theorem stableList_reflect [NeZero g] (S : Stable n g H h hreach φ)
    (hblank : 0 < H → stableList g H h hreach 0 (-(H : ZMod g)) = 0) {u : ℕ} (hu : u < g)
    (w : ZMod g) :
    stableList g H h hreach u ((u : ZMod g) - H - w) = -stableList g H h hreach u w := by
  have h5 := S.five
  have hHg := S.H_lt
  have hw := ZMod.val_lt w
  have grid : u = H ∨ u = 0 → stableList g H h hreach u 0 = 0 := fun e => by
    rw [stableList, ite_eq_left ⟨rfl, e⟩]
  have other : u = H ∨ u = 0 → stableList g H h hreach u ((u : ZMod g) - H) = 0 := by
    intro e
    by_cases c : (u : ZMod g) - H = 0
    · rw [c]
      exact grid e
    rcases e with e | e
    · exact absurd (by rw [e, sub_self]) c
    have h0 : 0 < H := Nat.pos_of_ne_zero fun h0 => c (by rw [e, h0, sub_self])
    have z : (u : ZMod g) - H = -(H : ZMod g) := by rw [e, Nat.cast_zero, zero_sub]
    rw [z]
    subst e
    exact hblank h0
  by_cases ex : (w = 0 ∨ w = (u : ZMod g) - H) ∧ (u = H ∨ u = 0)
  · obtain ⟨c | c, e⟩ := ex
    · rw [c, sub_zero, other e, grid e, neg_zero]
    · rw [c, sub_self, other e, grid e, neg_zero]
  set i := 2 * g + w.val with hi
  set j := N + u - H - i with hj
  have ci : (i : ZMod g) = w := by
    rw [hi, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have cN : (N : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd
  have cj : (j : ZMod g) = (u : ZMod g) - H - w := by
    rw [hj, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, cN, ci, zero_add]
  have ni : u = H ∨ u = 0 → ¬g ∣ i := fun e c => by
    refine ex ⟨Or.inl ?_, e⟩
    rw [← ci]
    exact (ZMod.natCast_eq_zero_iff _ _).2 c
  have nj : u = H ∨ u = 0 → ¬g ∣ j := fun e c => by
    refine ex ⟨Or.inr ?_, e⟩
    have c0 : (j : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 c
    rw [c0] at cj
    linear_combination cj
  have a := arm_eq_stableList S (u := u) (I := i) hu (by omega) (by omega) ni
  have b := arm_eq_stableList S (u := u) (I := j) hu (by omega) (by omega) nj
  have sk := (h.turn.board H hreach).arm_skew (u := u) (i := j) (j := i)
    (show j + i + H = N + u by omega)
  rw [a, b, ci, cj] at sk
  exact sk

/-- **The leading list has a least period** `d ∣ g`, and with `H < d` satisfies `Leading`. -/
theorem exists_leading [NeZero g] (S : Stable n g H h hreach φ)
    (hblank : 0 < H → stableList g H h hreach 0 (-(H : ZMod g)) = 0) :
    ∃ (d : ℕ) (hdg : d ∣ g) (B : ZMod d → HField), 0 < d ∧
      (∀ r, stableList g H h hreach 0 r = B (ZMod.castHom hdg (ZMod d) r)) ∧
      (H < d → Leading hdg B (stableList g H h hreach) H) := by
  classical
  set f := stableList g H h hreach 0 with hf
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have ex : ∃ d : ℕ, 0 < d ∧ Function.Periodic f (d : ZMod g) :=
    ⟨g, g0, fun r => by rw [ZMod.natCast_self, add_zero]⟩
  set d := Nat.find ex with hd
  obtain ⟨d0, per⟩ := Nat.find_spec ex
  have dmin : ∀ m : ℕ, Function.Periodic f (m : ZMod g) → d ∣ m := by
    intro m hm
    have pr : Function.Periodic f ((m % d : ℕ) : ZMod g) := by
      have e : ((m % d : ℕ) : ZMod g) = m - (m / d : ℕ) * (d : ZMod g) := by
        have := congrArg (Nat.cast : ℕ → ZMod g) (Nat.mod_add_div m d)
        push_cast at this
        linear_combination this
      rw [e]
      exact hm.sub_period (per.nat_mul _)
    refine Nat.dvd_of_mod_eq_zero ?_
    by_contra c
    exact Nat.find_min ex (Nat.mod_lt m d0) ⟨Nat.pos_of_ne_zero c, pr⟩
  have hdg : d ∣ g := dmin g (fun r => by rw [ZMod.natCast_self, add_zero])
  have : NeZero d := ⟨d0.ne'⟩
  set B : ZMod d → HField := fun s => f (s.val : ZMod g) with hB
  have lead : ∀ r, f r = B (ZMod.castHom hdg (ZMod d) r) := by
    intro r
    have e : (ZMod.castHom hdg (ZMod d) r).val = r.val % d := by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
    change f r = f _
    rw [e]
    have hr : ((r.val % d : ℕ) : ZMod g) + (r.val / d : ℕ) * (d : ZMod g) = r := by
      have := congrArg (Nat.cast : ℕ → ZMod g) (Nat.mod_add_div r.val d)
      push_cast [ZMod.natCast_zmod_val] at this ⊢
      linear_combination this
    have := per.nat_mul (r.val / d) ((r.val % d : ℕ) : ZMod g)
    rw [hr] at this
    exact this
  refine ⟨d, hdg, B, d0, lead, fun hH => ⟨hH, lead, fun i => ?_, ?_, fun p hp => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := ZMod.castHom_surjective hdg i
    have e : (-(H : ZMod d) - ZMod.castHom hdg (ZMod d) r)
        = ZMod.castHom hdg (ZMod d) (((0 : ℕ) : ZMod g) - H - r) := by
      rw [map_sub, map_sub, map_natCast, map_natCast, Nat.cast_zero, zero_sub]
    rw [e, ← lead, ← lead]
    exact stableList_reflect S hblank g0 r
  · have := lead 0
    rw [map_zero] at this
    rw [← this, hf, stableList, ite_eq_left ⟨rfl, Or.inr rfl⟩]
  · have hpv : ((p.val : ℕ) : ZMod d) = p := ZMod.natCast_zmod_val p
    have pr : Function.Periodic f (p.val : ZMod g) := by
      intro r
      rw [lead, lead r, map_add, map_natCast, hpv, add_comm]
      exact hp _
    rw [← hpv]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (dmin _ pr)

/-- The difference of the individual entries of the root at the translates `y`, `y + g`. -/
noncomputable def rootDiff (g H : ℕ) (h : Coequal F G N)
    (hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0) (T : ℕ)
    (y : ℤ) : HField :=
  (h.turn.board H hreach).ent y (y + T) - (h.turn.board H hreach).ent (y + g) (y + g + T)

/-- **`eq:transfer-difference`** in the lists of the two words, at the reaches `1 ≤ T ≤ g` and a
window start `x` with `x + h` and `x + T` off the grid, `h = t - H`, `1 ≤ t < g`, for a root with
no item wider than `g`. -/
theorem transfer_lists [NeZero g] (S : Stable n g H h hreach φ)
    (hblank : 0 < H → stableList g H h hreach 0 (-(H : ZMod g)) = 0)
    (hshort : ∀ (y : ℤ) (R : ℕ), g < R → (h.turn.board H hreach).ent y (y + R) = 0)
    {x : ℤ} {T t I J : ℕ} (hT : 0 < T) (hTg : T ≤ g) (ht : 0 < t) (htg : t < g)
    (hI : (I : ℤ) = x + t - H) (hJ : (J : ℤ) = x + T) (hgI : g ≤ I) (hIg : I + g + g ≤ N)
    (hgJ : g ≤ J) (hJg : J + g + g ≤ N) (hIoff : ¬g ∣ I) (hJoff : ¬g ∣ J) :
    ∑ u ∈ Finset.range (g - T + 1),
      ((stableList g H h hreach u ((x : ZMod g) + ((t : ZMod g) - H))
          - stableList g H h hreach u ((t : ZMod g) - H + u))
          * rootDiff g H h hreach (T + u) (x - u)
        + (stableList g H h hreach u ((x : ZMod g) + T - H + u)
          + stableList g H h hreach u ((t : ZMod g) - H + u))
          * rootDiff g H h hreach (T + u) (x + ((t : ℤ) - H))) = 0 := by
  have h5 := S.five
  have hHg := S.H_lt
  have key := transfer_difference h hreach S.span S.H_lt S.dvd S.entries S.period S.leading
    hshort hT hTg ht htg hI hJ hgI hIg hJg hIoff hJoff
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) key
  have hu' := Finset.mem_range.1 hu
  have ug : u < g := by omega
  have cN : (N : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd
  have cI : (I : ZMod g) = (x : ZMod g) + ((t : ZMod g) - H) := by
    have := congrArg (Int.cast : ℤ → ZMod g) hI
    push_cast at this
    linear_combination this
  have cJ : (J : ZMod g) = (x : ZMod g) + T := by
    have := congrArg (Int.cast : ℤ → ZMod g) hJ
    push_cast at this
    linear_combination this
  have toff : ¬g ∣ N - t := fun c => by
    have := Nat.dvd_sub S.dvd c
    rw [show N - (N - t) = t by omega] at this
    exact absurd (Nat.le_of_dvd ht this) (by omega)
  have Joff : ¬g ∣ N - J := fun c => by
    have := Nat.dvd_sub S.dvd c
    rw [show N - (N - J) = J by omega] at this
    exact hJoff this
  have a1 : (h.turn.board H hreach).arm u I
      = stableList g H h hreach u ((x : ZMod g) + ((t : ZMod g) - H)) := by
    rw [arm_eq_stableList S ug hgI (by omega) (fun _ => hIoff), cI]
  have a2 : (h.turn.board H hreach).arm u (N - t)
      = -stableList g H h hreach u ((t : ZMod g) - H + u) := by
    rw [arm_eq_stableList S ug (by omega) (by omega) (fun _ => toff),
      ← stableList_reflect S hblank ug]
    congr 1
    rw [Nat.cast_sub (by omega), cN]
    ring
  have a3 : (h.turn.board H hreach).arm u (N - J)
      = -stableList g H h hreach u ((x : ZMod g) + T - H + u) := by
    rw [arm_eq_stableList S ug (by omega) (by omega) (fun _ => Joff),
      ← stableList_reflect S hblank ug]
    congr 1
    rw [Nat.cast_sub (by omega), cN, cJ]
    ring
  have e1 : (x - u : ℤ) + (T + u : ℕ) = J := by
    push_cast
    omega
  have e2 : (x - u : ℤ) + g = x + g - u := by ring
  have e3 : (x + g - u : ℤ) + (T + u : ℕ) = (J + g : ℕ) := by
    push_cast
    omega
  have e4 : x + ((t : ℤ) - H) = I := by omega
  have e5 : (I : ℤ) + (T + u : ℕ) = (J : ℤ) + t - H + u := by
    push_cast
    omega
  have e6 : (I : ℤ) + g = (I + g : ℕ) := by push_cast; ring
  have e7 : ((I + g : ℕ) : ℤ) + (T + u : ℕ) = ((J + g : ℕ) : ℤ) + t - H + u := by
    push_cast
    omega
  simp only [rootDiff, e1, e2, e3, e4, e5, e6, e7, a1, a2, a3]
  ring

/-- `Stable` holds on actual words, degenerately: for `G` the half turn of `F` the opposite
comparison is `F` against itself, so every list vanishes. -/
theorem stable_self {F : Diagram} {N g : ℕ} (hF : IsConnectedSkew F) (hN : span F = N)
    (hg : 0 < g) (hdvd : g ∣ N) (h5 : 5 * g ≤ N) :
    ∃ (h : Coequal F (SkewGluing.rotate F) N)
      (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0),
      Stable N g 0 h hreach PowerSeries.X := by
  let h : Coequal F (SkewGluing.rotate F) N :=
    ⟨hF, isConnectedSkew_rotate hF, (cellSchur_rotate F).symm, hN⟩
  have cm : ∀ (E : Diagram) (hE : IsConnectedSkew E) (hEN : span E = N), E = F →
      cM hE hEN = cM hF hN := by
    rintro E hE hEN rfl
    rfl
  have hX : h.turn.xM = 0 := by
    rw [Coequal.xM]
    exact sub_eq_zero.2 (cm _ _ _ (SkewGluing.rotate_rotate (D := F)))
  have z : ∀ i j, SkewExistenceAyb.ent h.turn.xM i j = 0 := fun i j => by
    unfold SkewExistenceAyb.ent
    rw [hX]
    split_ifs <;> rfl
  have sz : ∀ a b, substXY PowerSeries.X (SkewExistenceAyb.ent h.turn.xM) a b = 0 := fun a b => by
    unfold substXY
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [z, mul_zero]
  have arm : ∀ u i, (h.turn.board 0 fun i j _ => z i j).arm u i = 0 := fun u i => by
    change armF (SkewExistenceAyb.ent h.turn.xM) N 0 u i = 0
    unfold armF
    split_ifs
    exacts [z _ _, rfl]
  have y : ∀ v i, yList h PowerSeries.X 0 v i = 0 := fun v i => by
    unfold yList
    split_ifs
    exacts [sz _ _, rfl]
  exact ⟨h, fun i j _ => z i j, rfl, hg, hdvd, h5, fun a b _ _ _ => (sz a b).trans (z a b).symm,
    fun v _ _ i _ _ _ _ => (y _ _).trans (y _ _).symm,
    fun I _ _ _ => (arm _ _).trans (arm _ _).symm⟩

end SkewExistenceAyb.Placements
