/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.PairDescent
import SkewExistenceAyb.Placements.TwoOffsetsStatement
import SkewExistenceAyb.Placements.Relocation
import SkewExistenceAyb.Placements.RootPlacement
import SkewExistenceAyb.Placements.CellSteps

/-!
# The descending comparison at natural heads

`lem:two-offsets`, the natural-head case, through the comparison at `d` of every reach above `c`.

* `entryAt`: the individual entry of reach `T` at an integer start.
* `pairIdent_at`, `pairIdent_of_lists`: `eq:shifted-upper` between two starts of the window.
* `pairReloc_of_heads`: every start below `N - c` moves into the window.
* `natural_compared`: the comparison, on both headings.

The lists are those of `ShorterLists`.  At the grid sites of grade `H`, where they give nothing,
the value multiplies a difference of two entries which vanishes: of one entry with itself at the
shifted position, and at the column by the comparison at reach `T + H` or by the cut before
`Q`.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Induction
  SkewExistenceAyb.FullDiagonal SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix
  Finset

variable {d b : ℕ}

/-- The individual entry of the word on `[z, z + T]`, zero outside the word. -/
noncomputable def entryAt {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ}
    (hN : SkewGluing.span A = N) (T z : ℕ) : HField :=
  if z + T ≤ N then SkewExistenceAyb.ent (cM hA hN) z (N - (z + T)) else 0

theorem entryAt_eq {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ}
    (hN : SkewGluing.span A = N) {T z : ℕ} (le : z + T ≤ N) :
    entryAt hA hN T z = SkewExistenceAyb.ent (cM hA hN) z (N - (z + T)) :=
  ite_eq_left le

theorem entryAt_turn {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ}
    (hN : SkewGluing.span A = N) (hA' : IsConnectedSkew (rotate A))
    (hN' : SkewGluing.span (rotate A) = N) {T y : ℕ} (le : y + T ≤ N) :
    entryAt hA' hN' T y = entryAt hA hN T (N - y - T) := by
  rw [entryAt_eq hA' hN' le, entryAt_eq hA hN (by omega),
    show cM hA' hN' = (cM hA hN)ᵀ from cM_rotate hA hN hN', Placements.ent_transpose]
  congr 1
  · omega
  · omega

/-- **Every start below `N - c` moves into the window**, from the natural heads of the word and
of its turn. -/
theorem pairReloc_of_heads {A : Diagram} (hA : IsConnectedSkew A) {N Q c : ℕ}
    (hN : SkewGluing.span A = N) (H₁ : NaturalHead A N Q c b)
    (H₂ : NaturalHead (rotate A) N Q c b) (bQ : b ≤ Q) (dvd : b ∣ Q) (cb : c < b)
    (room : 2 * Q + 3 * b + c ≤ N) : PairReloc N b c (entryAt hA hN) := by
  intro T cT small z zN
  have Q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have open_ : ∀ z < b, entryAt hA hN T z = entryAt hA hN T (Q + z) := fun z zb => by
    rw [entryAt_eq hA hN (by omega), entryAt_eq hA hN (by omega)]
    exact relocate_open hA hN H₁ zb cT (by omega)
  have close : ∀ z, N < z + T + b → z + T ≤ N → Q ≤ z →
      entryAt hA hN T z = entryAt hA hN T (z - Q) := fun z h1 h2 h3 => by
    rw [entryAt_eq hA hN h2, entryAt_eq hA hN (by omega)]
    exact relocate_close hA hN H₂ (by omega) cT h3 h2
  by_cases low : z < b
  · refine ⟨Q + z, ⟨by omega, by omega⟩, by rw [Nat.cast_add, Q0, zero_add], (open_ z low).symm⟩
  by_cases inside : z + T + b ≤ N
  · exact ⟨z, ⟨by omega, inside⟩, rfl, rfl⟩
  have zQ : Q ≤ z := by omega
  have cast : ((z - Q : ℕ) : ZMod b) = z := by rw [Nat.cast_sub zQ, Q0, sub_zero]
  by_cases fit : z + T ≤ N
  · exact ⟨z - Q, ⟨by omega, by omega⟩, cast, (close z (by omega) fit zQ).symm⟩
  -- out of the word: the moved interval crosses the after-cut of the turned head
  have zero : entryAt hA hN T z = 0 := ite_eq_right (by omega)
  have zero' : entryAt hA hN T (z - Q) = 0 := by
    have hA' := isConnectedSkew_rotate hA
    have hN' : SkewGluing.span (rotate A) = N := span_rotate.trans hN
    by_cases f : z - Q + T ≤ N
    swap
    · exact ite_eq_right f
    have t := entryAt_turn hA' hN' (isConnectedSkew_rotate hA')
      (span_rotate.trans hN') (T := T) (y := z - Q) f
    have e : entryAt (isConnectedSkew_rotate hA') (span_rotate.trans hN') T (z - Q)
        = entryAt hA hN T (z - Q) := by
      rw [entryAt_eq _ _ f, entryAt_eq _ _ f]
      have r1 : cM (isConnectedSkew_rotate hA') (span_rotate.trans hN')
          = (cM hA' hN')ᵀ := cM_rotate hA' hN' (span_rotate.trans hN')
      have r2 : cM hA' hN' = (cM hA hN)ᵀ := cM_rotate hA hN hN'
      rw [r1, r2, Matrix.transpose_transpose]
    rw [← e, t, entryAt_eq hA' hN' (by omega)]
    have cut : IsCut (rotate A) (Q + c) := ⟨by rw [hN']; omega, H₂.cut_after⟩
    exact cM_eq_zero_of_cut hA' hN' cut (by omega) (by omega) (by omega)
  by_cases far : z - Q + T + b ≤ N
  · exact ⟨z - Q, ⟨by omega, far⟩, cast, by rw [zero, zero']⟩
  have twice := close (z - Q) (by omega) (by omega) (by omega)
  refine ⟨z - Q - Q, ⟨by omega, by omega⟩, ?_, by rw [← twice, zero, zero']⟩
  rw [Nat.cast_sub (by omega), Q0, sub_zero, cast]

/-- **The class before the word is zero**, by the cut before the natural head. -/
theorem pairZero_of_head {A : Diagram} (hA : IsConnectedSkew A) {N Q c : ℕ} [NeZero b]
    (hN : SkewGluing.span A = N) (H₁ : NaturalHead A N Q c b) (bQ : b ≤ Q) (dvd : b ∣ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (large : ∀ T z, b + c < T → entryAt hA hN T z = 0) :
    PairZero N b c (entryAt hA hN) := by
  intro T t t0 tb tT
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  set z₀ := ((t : ZMod b) - T).val with hz₀
  have z₀b : z₀ < b := ZMod.val_lt _
  have cz : (z₀ : ZMod b) = (t : ZMod b) - T := ZMod.natCast_zmod_val _
  rcases lt_or_ge (b + c) T with big | small
  · exact ⟨z₀, by omega, cz, large T z₀ big⟩
  have Q0 : ((Q - b : ℕ) : ZMod b) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_sub dvd dvd_rfl)
  -- the interval from `Q - b + z₀` crosses the cut before `Q`
  have long : b ≤ z₀ + T := by
    have e : ((z₀ + T - t : ℕ) : ZMod b) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cz]
      ring
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  refine ⟨Q - b + z₀, by omega, by rw [Nat.cast_add, Q0, zero_add, cz], ?_⟩
  by_cases f : Q - b + z₀ + T ≤ N
  swap
  · exact ite_eq_right f
  rw [entryAt_eq hA hN f]
  have cut : IsCut A (Q - 1) := ⟨by omega, H₁.cut_before⟩
  exact cM_eq_zero_of_cut hA hN cut (by omega) (by omega) f

/-- What a domain of a comparison reads off the lists: its entries, its arms and the derivative
condition. -/
structure ListDomain [NeZero b] (B : Board HField) (F : ℕ → ZMod b → HField) (N h c : ℕ)
    (C : ℕ → ℕ → HField) : Prop where
  l_eq : B.l = N
  e_eq : B.e = h
  ent : ∀ T z : ℕ, B.ent (z : ℤ) ((z + T : ℕ) : ℤ) = C T z
  neg : ∀ (x : ℤ) (T : ℕ), x < 0 → B.ent x (x + T) = 0
  arm_open : ∀ u < b, ∀ i : ℕ, b ≤ i + h → i + h < N → (u = h - c → ¬b ∣ i) → B.arm u i = F u i
  arm_close : ∀ u < b, ∀ k : ℕ, 0 < k → k + b ≤ N → k + u ≠ h →
    (u = h - c → (k : ZMod b) ≠ c) → B.arm u (N - k) = -F u ((k : ZMod b) - h + u)
  deriv : ∀ a a' x x' k, B.X a x = B.X a' x' → B.deriv a x k = B.deriv a' x' k

/-- **`eq:shifted-upper` between two starts of the window** at one reach, when the arms of grade at
least `b` contribute equally to the two. -/
theorem pairIdent_at [NeZero b] {B : Board HField} {F : ℕ → ZMod b → HField}
    {N h c : ℕ} {C : ℕ → ℕ → HField} (D : ListDomain B F N h c C) (h0 : 0 < h) (hb : h < b)
    (cp : 0 < c) (cb : c < b) (hc : c ≤ h) {T : ℕ} (T0 : 0 < T) (y y' : ℕ)
    (wy : InWindow N b T y) (wy' : InWindow N b T y') (same : (y : ZMod b) = y') (r : ZMod b)
    (priv : (y : ZMod b) + r ≠ 0)
    (grid : (y : ZMod b) + T = c → ∀ v : ℕ, v = y ∨ v = y' →
      C (T + (h - c)) ((v : ℤ) + shift h r).toNat
        = gridFix C T (h - c) ((h : ℤ) + shift h r).toNat)
    (tail : ∀ u, b ≤ u →
      B.arms (y : ℤ) T ((h : ℤ) + shift h r).toNat ((y : ℤ) + shift h r).toNat (y + T) u
        = B.arms (y' : ℤ) T ((h : ℤ) + shift h r).toNat ((y' : ℤ) + shift h r).toNat (y' + T) u) :
    ∑ u ∈ range b,
      ((F u ((y : ZMod b) + r) - F u (r + u)) * (C (T + u) (y - u) - C (T + u) (y' - u))
        + (F u ((y : ZMod b) + T - h + u) + F u (r + u))
          * (C (T + u) ((y : ℤ) + shift h r).toNat
            - C (T + u) ((y' : ℤ) + shift h r).toNat)) = 0 := by
  obtain ⟨Bl, Be, ent, neg, arm_open, arm_close, deriv⟩ := D
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have wy1 := wy.1
  have wy2 := wy.2
  have wy1' := wy'.1
  have wy2' := wy'.2
  set s := shift h r with hs
  have sr : ((s : ℤ) : ZMod b) = r := cast_shift h0 r
  have s1 : -(h : ℤ) < s := by rw [hs]; unfold shift; omega
  have s2 : (h : ℤ) + s ≤ b := by
    have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
    rw [hs]; unfold shift; omega
  set t := ((h : ℤ) + s).toNat with ht
  have tc : (t : ℤ) = h + s := by omega
  have t0 : 0 < t := by omega
  have tb : t ≤ b := by omega
  have arms : ∀ v : ℕ, InWindow N b T v → (v : ZMod b) = y → (v = y ∨ v = y') → ∀ I : ℕ,
      (I : ℤ) = v + s →
      GridArms B (b - 1) v T t I (v + T) (fun u => F u ((y : ZMod b) + r))
        (fun u => F u (r + u)) (fun u => F u ((y : ZMod b) + T - h + u)) ∧
      (I : ZMod b) = (y : ZMod b) + r ∧ ¬b ∣ I := by
    intro v wv vy vv I hI
    have wv1 := wv.1
    have wv2 := wv.2
    have cI : (I : ZMod b) = (y : ZMod b) + r := by
      have c' := congrArg (Int.cast : ℤ → ZMod b) hI
      push_cast at c'
      rw [c', sr, vy]
    have offI : ¬b ∣ I := fun d' => priv (by
      rw [← cI]
      exact (ZMod.natCast_eq_zero_iff _ _).2 d')
    have tr : (t : ZMod b) = h + r := by
      have c' := congrArg (Int.cast : ℤ → ZMod b) tc
      push_cast at c'
      rw [c', sr]
    refine ⟨⟨by rw [Be]; omega, rfl, by omega, by omega, fun u ug => ?_, fun u ug => ?_,
      fun u ug => ?_⟩, cI, offI⟩
    · rw [arm_open u (by omega) I (by omega) (by omega) fun _ => offI, cI]
    · by_cases axis : t + u = h
      · -- the two entries it multiplies are the same
        refine mul_eq_zero_of_right _ ?_
        have e1 : (I : ℤ) = (v : ℤ) - u := by omega
        have e2 : ((v + T : ℕ) : ℤ) + t - B.e + u = ((v + T : ℕ) : ℤ) := by
          rw [Be]; omega
        rw [e1, e2, sub_self]
      refine mul_eq_zero_of_left ?_ _
      rw [Bl, arm_close u (by omega) t t0 (by omega) axis fun uH c' => axis ?_, tr,
        show (h : ZMod b) + r - h + u = r + u by ring, neg_add_cancel]
      have : t = c := by
        have e := congrArg ZMod.val c'
        rcases Nat.lt_or_ge t b with lt | ge
        · rwa [ZMod.val_natCast_of_lt lt, ZMod.val_natCast_of_lt cb] at e
        · rw [show t = b by omega, ZMod.natCast_self, ZMod.val_zero,
            ZMod.val_natCast_of_lt cb] at e
          rw [show t = b by omega, ZMod.natCast_self] at c'
          exact absurd (Nat.le_of_dvd cp ((ZMod.natCast_eq_zero_iff _ _).1 c'.symm)) (by omega)
      omega
    · by_cases onGrid : u = h - c ∧ ((v + T : ℕ) : ZMod b) = c
      swap
      · refine mul_eq_zero_of_left ?_ _
        have e : ((v + T : ℕ) : ZMod b) - h + u = (y : ZMod b) + T - h + u := by
          rw [Nat.cast_add, vy]
        rw [Bl, arm_close u (by omega) (v + T) (by omega) (by omega) (by omega)
          fun uH c' => onGrid ⟨uH, c'⟩, e, neg_add_cancel]
      -- the column is on the grid: the difference it multiplies vanishes
      refine mul_eq_zero_of_right _ ?_
      have yc : (y : ZMod b) + T = c := by rw [← vy, ← Nat.cast_add]; exact onGrid.2
      have g' := grid yc v vv
      have tn : ((h : ℤ) + s).toNat = t := by omega
      have In : ((v : ℤ) + s).toNat = I := by omega
      rw [In] at g'
      have e1 : ((v + T : ℕ) : ℤ) + t - B.e + u = ((I + (T + u) : ℕ) : ℤ) := by
        rw [Be]; push_cast; omega
      rw [e1, ent, onGrid.1, g']
      unfold gridFix
      rw [sub_eq_zero]
      split_ifs with le
      · rw [← ent]
        congr 1 <;> push_cast <;> omega
      · rw [show (t : ℤ) - T - ((h - c : ℕ) : ℤ)
            = (t : ℤ) - ((T + (h - c) : ℕ) : ℤ) by push_cast; ring]
        have := neg ((t : ℤ) - ((T + (h - c) : ℕ) : ℤ)) (T + (h - c)) (by omega)
        rwa [sub_add_cancel] at this
  set I := ((y : ℤ) + s).toNat with hI
  set I' := ((y' : ℤ) + s).toNat with hI'
  have Ic : (I : ℤ) = y + s := by omega
  have Ic' : (I' : ℤ) = y' + s := by omega
  obtain ⟨A₁, c1, off1⟩ := arms y wy rfl (Or.inl rfl) I Ic
  obtain ⟨A₂, c2, off2⟩ := arms y' wy' same.symm (Or.inr rfl) I' Ic'
  have entry : B.X I (B.l - (y + T)) = B.X I' (B.l - (y' + T)) := by
    by_cases tl : T ≤ t
    · have at_ : ∀ v J : ℕ, v + T ≤ N → (J : ℤ) = v + s →
          B.arm (t - T) J = B.X J (B.l - (v + T)) := fun v J f e => by
        unfold Board.arm armF
        rw [Be, ite_eq_left (by omega), show B.l + (t - T) - h - J = B.l - (v + T) by omega]
      have tTb : t - T < b := by omega
      rw [← at_ y I (by omega) Ic, ← at_ y' I' (by omega) Ic',
        arm_open _ tTb I (by omega) (by omega) fun _ => off1,
        arm_open _ tTb I' (by omega) (by omega) fun _ => off2, c1, c2]
    · rw [B.reach _ _ (by rw [Be, Bl]; omega), B.reach _ _ (by rw [Be, Bl]; omega)]
  have quad : quadPart B.X I (B.l - (y + T)) (B.l - t)
      = quadPart B.X I' (B.l - (y' + T)) (B.l - t) := by
    by_cases Th : T ≤ h
    · rw [B.quadPart_eq_arms (m := h - T) (by rw [Be, Bl]; omega),
        B.quadPart_eq_arms (m := h - T) (by rw [Be, Bl]; omega)]
      refine congrArg Neg.neg ?_
      have e1 : ∀ v < b, B.arm v I = B.arm v I' := fun v vb => by
        rw [A₁.start v (by omega), A₂.start v (by omega)]
      by_cases ex : (y : ZMod b) + T = c ∧ T ≤ c
      swap
      · have e2 : ∀ v < b, v ≤ h - T →
            B.arm v (B.l - (y + T)) = B.arm v (B.l - (y' + T)) := fun v vb vm => by
          have off : ∀ k : ℕ, (k : ZMod b) = (y : ZMod b) + T → v = h - c → (k : ZMod b) ≠ c :=
            fun k e vH c' => ex ⟨e.symm.trans c', by omega⟩
          rw [Bl, arm_close v vb (y + T) (by omega) (by omega) (by omega)
              (off _ (Nat.cast_add _ _)),
            arm_close v vb (y' + T) (by omega) (by omega) (by omega)
              (off _ (by rw [Nat.cast_add, same])),
            Nat.cast_add, Nat.cast_add, same]
        refine sum_congr rfl fun u hu => ?_
        have um := mem_range.1 hu
        rw [e1 u (by omega), e2 u (by omega) (by omega), e2 (h - T - u) (by omega) (by omega)]
      -- the column is on the grid at both placements: the two exceptional terms cancel by
      -- skewness
      obtain ⟨yc, Tc⟩ := ex
      have e2 : ∀ v < b, v ≠ h - c →
          B.arm v (B.l - (y + T)) = B.arm v (B.l - (y' + T)) := fun v vb vH => by
        rw [Bl, arm_close v vb (y + T) (by omega) (by omega) (by omega) fun e => absurd e vH,
          arm_close v vb (y' + T) (by omega) (by omega) (by omega) fun e => absurd e vH,
          Nat.cast_add, Nat.cast_add, same]
      have ey : (y : ZMod b) = ((c - T : ℕ) : ZMod b) := by
        rw [Nat.cast_sub Tc]
        linear_combination yc
      have tr : (t : ZMod b) = h + r := by
        have c' := congrArg (Int.cast : ℤ → ZMod b) tc
        push_cast at c'
        rw [c', sr]
      have axis : t + (c - T) ≠ h := fun a => priv (by
        have a' := congrArg (Nat.cast : ℕ → ZMod b) a
        rw [Nat.cast_add, tr] at a'
        rw [ey]
        linear_combination a')
      have skew0 : B.arm (c - T) I + B.arm (c - T) (B.l - t) = 0 := by
        rw [A₁.start _ (by omega), Bl, arm_close _ (by omega) t t0 (by omega) axis fun eH c' => ?_,
          tr, show (h : ZMod b) + r - h + (c - T : ℕ) = (y : ZMod b) + r by rw [ey]; ring,
          add_neg_cancel]
        refine axis ?_
        have : t = c := by
          have e := congrArg ZMod.val c'
          rcases Nat.lt_or_ge t b with lt | ge
          · rwa [ZMod.val_natCast_of_lt lt, ZMod.val_natCast_of_lt cb] at e
          · rw [show t = b by omega, ZMod.natCast_self, ZMod.val_zero,
              ZMod.val_natCast_of_lt cb] at e
            rw [show t = b by omega, ZMod.natCast_self] at c'
            exact absurd (Nat.le_of_dvd cp ((ZMod.natCast_eq_zero_iff _ _).1 c'.symm))
              (by omega)
        omega
      set J := B.l - (y + T) with hJ
      set J' := B.l - (y' + T) with hJ'
      set K := B.l - t with hK
      set Δ := B.arm (h - c) J - B.arm (h - c) J' with hΔ
      have term : ∀ u ∈ range (h - T + 1),
          (B.arm u I * B.arm (h - T - u) J + B.arm u I * B.arm (h - T - u) K
              + B.arm u J * B.arm (h - T - u) K)
            - (B.arm u I' * B.arm (h - T - u) J' + B.arm u I' * B.arm (h - T - u) K
              + B.arm u J' * B.arm (h - T - u) K)
          = (if u = c - T then B.arm (c - T) I * Δ else 0)
            + (if u = h - c then Δ * B.arm (c - T) K else 0) := by
        intro u hu
        have um := mem_range.1 hu
        have first : B.arm u I * B.arm (h - T - u) J - B.arm u I' * B.arm (h - T - u) J'
            = if u = c - T then B.arm (c - T) I * Δ else 0 := by
          rw [← e1 u (by omega)]
          split_ifs with eu
          · rw [eu, show h - T - (c - T) = h - c by omega, hΔ]
            ring
          · rw [e2 (h - T - u) (by omega) (by omega), sub_self]
        have third : B.arm u J * B.arm (h - T - u) K - B.arm u J' * B.arm (h - T - u) K
            = if u = h - c then Δ * B.arm (c - T) K else 0 := by
          split_ifs with eu
          · rw [eu, show h - T - (h - c) = c - T by omega, hΔ]
            ring
          · rw [e2 u (by omega) eu, sub_self]
        rw [← first, ← third, e1 u (by omega)]
        ring
      rw [← sub_eq_zero, ← sum_sub_distrib, sum_congr rfl term, sum_add_distrib,
        sum_ite_eq', sum_ite_eq', ite_eq_left (mem_range.2 (by omega)),
        ite_eq_left (mem_range.2 (by omega)), mul_comm Δ, ← add_mul, skew0, zero_mul]
    · rw [B.quadPart_eq_zero (by rw [Be, Bl]; omega),
        B.quadPart_eq_zero (by rw [Be, Bl]; omega)]
  have key := root_identity_tail B (g := b - 1) (T := T) (fun u gu => tail u (by omega))
    t0 (by omega) A₁ A₂ (deriv _ _ _ _ _ entry) quad
  rw [show b - 1 + 1 = b by omega] at key
  refine Eq.trans (sum_congr rfl fun u hu => ?_) key
  have ub := mem_range.1 hu
  have first : ∀ v : ℕ, b ≤ v → B.ent ((v : ℤ) - u) ((v + T : ℕ) : ℤ) = C (T + u) (v - u) := by
    intro v bv
    rw [← ent, show v - u + (T + u) = v + T by omega,
      show ((v - u : ℕ) : ℤ) = (v : ℤ) - u by omega]
  have second : ∀ v J : ℕ, (J : ℤ) = v + s →
      B.ent (J : ℤ) (((v + T : ℕ) : ℤ) + t - B.e + u) = C (T + u) J := by
    intro v J e
    rw [← ent, show ((J + (T + u) : ℕ) : ℤ) = ((v + T : ℕ) : ℤ) + t - B.e + u by
      rw [Be]; push_cast; omega]
  rw [first y wy1, first y' wy1', second y I Ic, second y' I' Ic']

/-- `pairIdent_at` above the width, where no entry survives beyond the reach `b + c`. -/
theorem pairIdent_of_lists [NeZero b] {B : Board HField} {F : ℕ → ZMod b → HField}
    {N h c : ℕ} {C : ℕ → ℕ → HField} (D : ListDomain B F N h c C) (h0 : 0 < h) (hb : h < b)
    (cp : 0 < c) (cb : c < b) (hc : c ≤ h) (large : ∀ T z, b + c < T → C T z = 0) :
    PairIdent F N h c C := by
  intro T cT y y' wy wy' same r priv grid
  refine pairIdent_at D h0 hb cp cb hc (by omega) y y' wy wy' same r priv grid fun u bu => ?_
  have high : ∀ (x : ℤ) (T' : ℕ), b + c < T' → B.ent x (x + T') = 0 := by
    intro x T' big
    rcases lt_or_ge x 0 with x0 | x0
    · exact D.neg x T' x0
    obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le x0
    rw [show (z : ℤ) + (T' : ℤ) = ((z + T' : ℕ) : ℤ) by push_cast; ring, D.ent]
    exact large T' z big
  have zero : ∀ v : ℕ, InWindow N b T v → ∀ I : ℕ, (I : ℤ) = v + shift h r →
      B.arms (v : ℤ) T ((h : ℤ) + shift h r).toNat I (v + T) u = 0 := by
    intro v wv I hI
    have s1 : -(h : ℤ) < shift h r := by unfold shift; omega
    have tc : ((((h : ℤ) + shift h r).toNat : ℕ) : ℤ) = h + shift h r := by omega
    have z : ∀ x z : ℤ, z = x + ((T + u : ℕ) : ℤ) → B.ent x z = 0 := fun x z e => by
      rw [e]
      exact high x (T + u) (by omega)
    unfold Board.arms
    rw [z ((v : ℤ) - u) (v + T : ℕ) (by push_cast; ring),
      z I (((v + T : ℕ) : ℤ) + ((h : ℤ) + shift h r).toNat - B.e + u)
        (by rw [D.e_eq, tc, hI]; push_cast; ring),
      z ((((h : ℤ) + shift h r).toNat : ℤ) - T - u) (((h : ℤ) + shift h r).toNat : ℕ)
        (by push_cast; ring),
      z ((B.l : ℤ) - ((h : ℤ) + shift h r).toNat)
        ((B.l : ℤ) - ((h : ℤ) + shift h r).toNat + T + u) (by push_cast; ring)]
    ring
  have s1 : -(h : ℤ) < shift h r := by unfold shift; omega
  have := wy.1
  have := wy'.1
  rw [zero y wy _ (by omega), zero y' wy' _ (by omega)]

/-- The leading list of `ShorterLists` as `Columns.Lists` on `ℤ/d`. -/
theorem shorter_lists {F G : Diagram} {N H c d : ℕ} [NeZero d] [NeZero b] {h : Coequal F G N}
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu) :
    ∃ B : ZMod d → HField, Lists S.dvd B Fu c (H + c) ∧ B 0 = 0 := by
  have hdb := S.dvd
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have db : d ≤ b := Nat.le_of_dvd b0 hdb
  have c0 := S.width
  have step := S.step
  -- the leading list on `ℤ/d`
  set B : ZMod d → HField := fun z => Fu 0 (z.val : ZMod b) with hB
  have lead : ∀ r : ZMod b, Fu 0 r = B (ZMod.castHom hdb (ZMod d) r) := by
    intro r
    have e : ZMod.castHom hdb (ZMod d) r = (r.val : ZMod d) := by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val]
    have m : ((r.val : ZMod d)).val = r.val % d := ZMod.val_natCast d r.val
    change Fu 0 r = Fu 0 (((ZMod.castHom hdb (ZMod d) r).val : ℕ) : ZMod b)
    rw [e, m]
    have := (S.lead_period.nat_mul (r.val / d)) ((r.val % d : ℕ) : ZMod b)
    rw [← this]
    congr 1
    have := congrArg (Nat.cast : ℕ → ZMod b) (Nat.mod_add_div r.val d)
    rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at this
    rw [mul_comm]
    exact this.symm
  have val : ∀ z : ZMod d, ZMod.castHom hdb (ZMod d) (z.val : ZMod b) = z := fun z => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have L : Lists hdb B Fu c (H + c) := by
    refine ⟨c0, by omega, by omega, by omega, lead, fun i => ?_, ?_, fun p per => ?_⟩
    · obtain ⟨z, rfl⟩ := ZMod.castHom_surjective hdb i
      have e : (c : ZMod d) - (H + c : ℕ) - ZMod.castHom hdb (ZMod d) z
          = ZMod.castHom hdb (ZMod d) ((0 : ℕ) - H - z) := by
        rw [map_sub, map_sub, map_natCast, map_natCast, Nat.cast_zero, Nat.cast_add]
        ring
      rw [e, ← lead, ← lead, S.reflect 0 b0]
    · have e : (c : ZMod d) = ZMod.castHom hdb (ZMod d) ((c : ℤ) : ZMod b) := by
        rw [Int.cast_natCast, map_natCast]
      rw [e, ← lead]
      exact S.lead_blank c (by push_cast; omega) le_rfl
    · have pv : p.val < d := ZMod.val_lt p
      have per' : Function.Periodic (Fu 0) (p.val : ZMod b) := fun r => by
        rw [lead, lead, map_add, val, add_comm, per]
      have dv := S.lead_least _ per'
      rw [ZMod.val_natCast_of_lt (by omega : p.val < b)] at dv
      exact (ZMod.val_eq_zero p).1 (Nat.eq_zero_of_dvd_of_lt dv pv)
  have B0 : B 0 = 0 := by
    have := S.lead_blank 0 (by omega) (by omega)
    rw [Int.cast_zero] at this
    change Fu 0 (((0 : ZMod d).val : ℕ) : ZMod b) = 0
    rwa [ZMod.val_zero, Nat.cast_zero]
  exact ⟨B, L, B0⟩

/-- **The two domains of a coequal pair read the shorter lists.** -/
theorem natural_domains {F G : Diagram} {N H c d : ℕ} [NeZero d] [NeZero b]
    (h : Coequal F G N) {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu) :
    ListDomain (h.turn.board (H + c) S.reach) Fu N (H + c) c (entryAt h.left h.span_left) ∧
    ListDomain (h.turn.rot.board (H + c) (Placements.reach_rot S.reach)) (fun u z => -Fu u z) N
      (H + c) c (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) := by
  have hr := S.reach
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have db : d ≤ b := Nat.le_of_dvd b0 S.dvd
  have c0 := S.width
  have step := S.step
  have cb : c < b := by omega
  have hb : H + c < b := by omega
  have h0 : 0 < H + c := by omega
  have HcH : H + c - c = H := by omega
  have arm_open : ∀ u < b, ∀ i : ℕ, b ≤ i + (H + c) → i + (H + c) < N → (u = H → ¬b ∣ i) →
      (h.turn.board (H + c) hr).arm u i = Fu u i := by
    intro u ub i h1 h2 off
    change armF (SkewExistenceAyb.ent h.turn.xM) N (H + c) u i = _
    rw [armF, ite_eq_left (by omega)]
    exact S.lists u ub i (by omega) (by omega) (by omega) off (by omega)
  have arm_close : ∀ u < b, ∀ k : ℕ, 0 < k → k + b ≤ N → k + u ≠ H + c →
      (u = H → (k : ZMod b) ≠ c) →
      (h.turn.board (H + c) hr).arm u (N - k)
        = -Fu u ((k : ZMod b) - (H + c : ℕ) + u) := by
    intro u ub k k0 kN axis off
    have cast : ((((k : ℤ) - (H + c : ℕ) + u : ℤ)) : ZMod b)
        = (k : ZMod b) - (H + c : ℕ) + u := by push_cast; ring
    rcases lt_or_gt_of_ne axis with low | high
    · -- the partner is before the word: a blank
      have z : Fu u ((k : ZMod b) - (H + c : ℕ) + u) = 0 := by
        rw [← cast]
        refine S.lower_blank u (by omega) _ (Or.inl ⟨by push_cast; omega, by push_cast; omega⟩)
          fun uH => ?_
        intro d'
        have e : (k : ℤ) - (H + c : ℕ) + u = (k : ℤ) - c := by push_cast; omega
        rw [e] at d'
        have := Int.eq_zero_of_abs_lt_dvd d' (by rw [abs_lt]; omega)
        omega
      rw [z, neg_zero]
      change armF (SkewExistenceAyb.ent h.turn.xM) N (H + c) u (N - k) = 0
      rw [armF, ite_eq_right (by omega)]
    set j := k + u - (H + c) with hj
    have sk := (h.turn.board (H + c) hr).arm_skew (u := u) (i := N - k) (j := j)
      (show N - k + j + (H + c) = N + u by omega)
    have cj : (j : ZMod b) = (k : ZMod b) - (H + c : ℕ) + u := by
      rw [hj, Nat.cast_sub (by omega), Nat.cast_add]
      ring
    rw [sk, ← cj]
    congr 1
    change armF (SkewExistenceAyb.ent h.turn.xM) N (H + c) u j = _
    rw [armF, ite_eq_left (by omega)]
    refine S.lists u ub j (by omega) (by omega) (by omega) (fun uH d' => ?_) (by omega)
    refine off uH ?_
    have e := (ZMod.natCast_eq_zero_iff _ _).2 d'
    rw [cj, uH, Nat.cast_add] at e
    linear_combination e
  -- the two domains carry these entries
  have ent1 : ∀ T z : ℕ, (h.turn.board (H + c) hr).ent (z : ℤ) ((z + T : ℕ) : ℤ)
      = entryAt h.left h.span_left T z := by
    intro T z
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) z ((N : ℤ) - ((z + T : ℕ) : ℤ)) = _
    unfold cint entryAt
    by_cases f : z + T ≤ N
    · rw [ite_eq_left (by omega), ite_eq_left f, Int.toNat_natCast,
        show ((N : ℤ) - ((z + T : ℕ) : ℤ)).toNat = N - (z + T) by omega]
    · rw [ite_eq_right (by omega), ite_eq_right f]
  have neg : ∀ (hr' : ∀ i j, i + j + (H + c) < N → SkewExistenceAyb.ent h.turn.xM i j = 0)
      (x : ℤ) (T : ℕ), x < 0 → (h.turn.board (H + c) hr').ent x (x + T) = 0 := by
    intro hr' x T x0
    change cint _ x ((N : ℤ) - (x + T)) = 0
    unfold cint
    exact ite_eq_right (by omega)
  set Br := h.turn.rot.board (H + c) (Placements.reach_rot hr) with hBr
  have entr : ∀ x j : ℤ, Br.ent x j = (h.turn.board (H + c) hr).ent (N - j) (N - x) :=
    fun x j => ent_board_rot x j
  have ent2 : ∀ T z : ℕ, Br.ent (z : ℤ) ((z + T : ℕ) : ℤ)
      = entryAt (isConnectedSkew_rotate h.left) h.span_leftT T z := by
    intro T z
    rw [entr]
    by_cases f : z + T ≤ N
    · rw [entryAt_turn h.left h.span_left _ _ f, ← ent1,
        show (N : ℤ) - ((z + T : ℕ) : ℤ) = ((N - z - T : ℕ) : ℤ) by omega,
        show (N : ℤ) - (z : ℤ) = ((N - z - T + T : ℕ) : ℤ) by omega]
    · rw [show entryAt (isConnectedSkew_rotate h.left) h.span_leftT T z = 0 from
        ite_eq_right f]
      have := neg hr ((N : ℤ) - ((z + T : ℕ) : ℤ)) T (by omega)
      rwa [show (N : ℤ) - ((z + T : ℕ) : ℤ) + T = (N : ℤ) - z by push_cast; ring] at this
  have negr : ∀ (x : ℤ) (T : ℕ), x < 0 → Br.ent x (x + T) = 0 := by
    intro x T x0
    change cint _ x ((N : ℤ) - (x + T)) = 0
    unfold cint
    exact ite_eq_right (by omega)
  have ar : ∀ u i, Br.arm u i = -(h.turn.board (H + c) hr).arm u i := board_arm_rot h.turn hr
  refine ⟨⟨rfl, rfl, ent1, neg hr,
    fun u ub i h1 h2 off => arm_open u ub i h1 h2 (by rwa [HcH] at off),
    fun u ub k k0 kb ax off => arm_close u ub k k0 kb ax (by rwa [HcH] at off),
    fun _ _ _ _ _ e => h.turn.board_deriv_congr hr e⟩,
    ⟨rfl, rfl, ent2, negr,
      fun u ub i h1 h2 off => by rw [ar, arm_open u ub i h1 h2 (by rwa [HcH] at off)],
      fun u ub k k0 kb ax off => by rw [ar, arm_close u ub k k0 kb ax (by rwa [HcH] at off)],
      fun _ _ _ _ _ e => h.turn.rot.board_deriv_congr _ e⟩⟩

/-- What the natural heads and the lists give the comparison on pairs: relocation, the zero
classes and the identity, on both headings. -/
theorem natural_data {F G : Diagram} {N H c d Q : ℕ} [NeZero d] [NeZero b]
    (h : Coequal F G N) {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (H₁ : NaturalHead F N Q c b) (H₂ : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (large : ∀ T z, b + c < T → entryAt h.left h.span_left T z = 0) :
    PairReloc N b c (entryAt h.left h.span_left) ∧
    PairReloc N b c (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) ∧
    PairZero N b c (entryAt h.left h.span_left) ∧
    PairZero N b c (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) ∧
    (∀ T z, b + c < T → entryAt (isConnectedSkew_rotate h.left) h.span_leftT T z = 0) ∧
    PairIdent Fu N (H + c) c (entryAt h.left h.span_left) ∧
    PairIdent Fu N (H + c) c (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) := by
  have hr := S.reach
  have hdb := S.dvd
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have db : d ≤ b := Nat.le_of_dvd b0 hdb
  have c0 := S.width
  have step := S.step
  have cb : c < b := by omega
  have hb : H + c < b := by omega
  have span : (N : ZMod d) = c := by
    have e : ((N - c : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hdb.trans S.span.2)
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  obtain ⟨B, L, -⟩ := shorter_lists S
  -- the arms of the domain are the lists
  have hF := h.left
  have hN := h.span_left
  have h0 : 0 < H + c := L.h_pos
  have HcH : H + c - c = H := by omega
  have large' : ∀ T z, b + c < T →
      entryAt (isConnectedSkew_rotate h.left) h.span_leftT T z = 0 := by
    intro T z big
    by_cases f : z + T ≤ N
    swap
    · exact ite_eq_right f
    rw [entryAt_turn h.left h.span_left _ _ f]
    exact large T _ big
  have rel := pairReloc_of_heads h.left h.span_left H₁ H₂ bQ dvd cb room
  have H₁' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  have rel' := pairReloc_of_heads (isConnectedSkew_rotate h.left) h.span_leftT H₂ H₁' bQ dvd cb
    room
  obtain ⟨D, Dr⟩ := natural_domains h S
  have ident : PairIdent Fu N (H + c) c (entryAt h.left h.span_left) :=
    pairIdent_of_lists D h0 hb L.c_pos cb (Nat.le_add_left c H) large
  have identr : PairIdent (fun u z => -Fu u z) N (H + c) c
      (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) :=
    pairIdent_of_lists Dr h0 hb L.c_pos cb (Nat.le_add_left c H) large'
  have ident' : PairIdent Fu N (H + c) c
      (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) := by
    intro T cT y y' wy wy' same r priv grid
    have o := identr T cT y y' wy wy' same r priv grid
    rw [← neg_eq_zero, ← sum_neg_distrib] at o
    refine Eq.trans (sum_congr rfl fun u _ => ?_) o
    ring
  have rel0 := pairZero_of_head h.left h.span_left H₁ bQ dvd room large
  have rel0' := pairZero_of_head (isConnectedSkew_rotate h.left) h.span_leftT H₂ bQ dvd room
    large'
  exact ⟨rel, rel', rel0, rel0', large', ident, ident'⟩

/-- **The comparison at `d` of every reach above `c`, at natural heads**, on the word and on its
turn, from the measurements `ShorterLists` and no entry of reach above `b + c`. -/
theorem natural_compared {F G : Diagram} {N H c d Q : ℕ} [NeZero d] [NeZero b]
    (h : Coequal F G N) {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (H₁ : NaturalHead F N Q c b) (H₂ : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (large : ∀ T z, b + c < T → entryAt h.left h.span_left T z = 0) :
    ∀ T, c < T → PairCompared S.dvd N c (entryAt h.left h.span_left) T ∧
      PairCompared S.dvd N c (entryAt (isConnectedSkew_rotate h.left) h.span_leftT) T := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have db : d ≤ b := Nat.le_of_dvd b0 S.dvd
  have c0 := S.width
  have step := S.step
  have span : (N : ZMod d) = c := by
    have e : ((N - c : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (S.dvd.trans S.span.2)
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  obtain ⟨B, L, B0⟩ := shorter_lists S
  obtain ⟨rel, rel', rel0, rel0', large', ident, ident'⟩ :=
    natural_data h S H₁ H₂ bQ dvd room large
  exact compared_pairs L B0 (by omega) (by omega) (Nat.le_add_left c H) span (by omega) rel rel'
    rel0 rel0' large large' ident ident' (fun T y f => entryAt_turn h.left h.span_left _ _ f)

end SkewExistenceAyb.Placements
