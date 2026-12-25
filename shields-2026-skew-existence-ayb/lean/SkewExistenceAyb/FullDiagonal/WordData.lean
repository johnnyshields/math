/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.WindowWords
import SkewExistenceAyb.Placements.FullWords
import SkewExistenceAyb.Top.Lists
import SkewExistenceAyb.Boundary.Width

/-!
# The lists and the idempotence relation of two words

Supplies hypotheses of `reading_of_words` (`shields-2026-skew-existence-ayb.tex`,
`subsec:full-read`) from the words of `sec:top`.

* `large_of_short`: when no proper item of the first word is wider than `g`, the individual
  entries of reach larger than `g` vanish.
* `wordLists_of_stable`: `WordLists` from the lists of the stable step.
* `idem_of_words`: at `H = 0`, `(B_x + B_{x+T}) (c(x) - c(x')) = 0`, from compensated idempotence.
-/

namespace SkewExistenceAyb.FullDiagonal

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Top SkewGluing Matrix
open SkewRestorationClock.Words
open PowerSeries (coeff)

variable {d g H N n : ℕ} [NeZero g] {A B : Diagram} {h : Coequal A B N}
  {hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.xM i j = 0}
  {F : ℕ → ZMod g → HField}

/-- **No item wider than `g`**: every proper positive item of `A` has width at most `g`. -/
def ShortItems (A : Diagram) (g : ℕ) : Prop :=
  ∀ a b, IsPositiveItem (wordX A) (wordY A) a b → b < span A → b - a ≤ g

omit [NeZero g] in
/-- The individual entry is the kernel entry of the first word. -/
theorem entry_eq {T : ℕ} {y : ℤ} (hy : Valid N T y) :
    entry h hreach T y
      = SkewExistenceAyb.ent (cM h.left h.span_left) y.toNat (N - y.toNat - T) := by
  unfold Valid at hy
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) y ((N : ℤ) - (y + T)) = _
  unfold cint
  rw [ite_eq_left (by omega), show ((N : ℤ) - (y + T)).toNat = N - y.toNat - T by omega]

omit [NeZero g] in
/-- **The reaches larger than `g`**, without long items. -/
theorem large_of_short (short : ShortItems A g) (T : ℕ) (y : ℤ) (hT : g < T)
    (hy : Valid N T y) : entry h hreach T y = 0 := by
  rw [entry_eq hy]
  unfold Valid at hy
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hy.1
  rw [Int.toNat_natCast]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · exact ent_cM_row_zero h.left h.span_left _
  rcases eq_or_lt_of_le (show u + T ≤ N by omega) with e | e
  · rw [show N - u - T = 0 by omega]
    exact ent_cM_col_zero h.left h.span_left _
  by_contra c
  rw [show N - u - T = N - (u + T) by omega] at c
  obtain ⟨a, b, ha, hb, item, hbs⟩ :=
    exists_item_of_cM_ne_zero h.left h.span_left (u := u) (v := u + T) hu (by omega) e c
  have := short a b item hbs
  omega

/-! ## The lists -/

omit [NeZero g] in
/-- The one-step period of a list, iterated between two fitted positions congruent mod `g`. -/
theorem list_congr {y : ℕ → ℤ → HField}
    (hper : ∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
      i + g ≤ N + (H : ℕ) - v → y v (i + g) = y v i)
    {v : ℕ} (hv0 : 0 < v) (hv : v < g) {i j : ℤ} (hij : (g : ℤ) ∣ j - i)
    (hex : v = H → ¬(g : ℤ) ∣ i) (hi0 : 0 ≤ i) (hiN : i ≤ N) (hiH : i ≤ N + H - v)
    (hj0 : 0 ≤ j) (hjN : j ≤ N) (hjH : j ≤ N + H - v) : y v j = y v i := by
  have hg : (0 : ℤ) < g := by omega
  have key : ∀ (k : ℕ) (i : ℤ), (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + k * g ≤ N →
      i + k * g ≤ N + H - v → y v (i + k * g) = y v i := by
    intro k
    induction k with
    | zero => intro i _ _ _ _; simp
    | succ k ih =>
      intro i hex hi0 h1 h2
      have e : i + ((k + 1 : ℕ) : ℤ) * g = i + k * g + g := by push_cast; ring
      rw [e] at h1 h2 ⊢
      have h0 : 0 ≤ (k : ℤ) * g := mul_nonneg (Int.natCast_nonneg _) hg.le
      rw [hper v hv0 hv _ (fun q c => hex q (by
        have := c.sub (dvd_mul_left (g : ℤ) k)
        rwa [add_sub_cancel_right] at this)) (by omega) h1 (by omega),
        ih i hex hi0 (by omega) (by omega)]
  obtain ⟨c, hc⟩ := hij
  rcases le_or_gt 0 c with h0 | h0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have e : j = i + k * g := by linear_combination hc
    rw [e]
    exact key k i hex hi0 (e ▸ hjN) (e ▸ hjH)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -c by omega)
    have e : i = j + k * g := by rw [← hk]; linear_combination -hc
    rw [e]
    refine (key k j (fun q c' => hex q ?_) hj0 (e ▸ hiN) (e ▸ hiH)).symm
    rw [e]
    exact c'.add (dvd_mul_left (g : ℤ) k)

/-- **The profiles of the lists of the stable step.**  With `y^v` the lists of the pair, their
periods `g` and the substitution trivial below `g` on the opposite array: the lists of the pair are
profiles on `ℤ / g`, with blanks, reflection and leading profile `B₀`. -/
theorem profiles_of_stable {F₁ G₁ : Diagram} (hp : Coequal F₁ G₁ N) {φ : PowerSeries HField}
    (hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent hp.turn.xM i j = 0) (hH : N = n + H)
    (hY : ∀ a b, a ≤ N → b ≤ N → a + b < n + g →
      substXY φ (SkewExistenceAyb.ent hp.turn.xM) a b = SkewExistenceAyb.ent hp.turn.xM a b)
    (hper : ∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
      i + g ≤ N + (H : ℕ) - v → yList hp φ H v (i + g) = yList hp φ H v i)
    {p q : ℤ} {G₀ : ℤ → HField} {x : ℕ → ℤ → HField}
    (T : TopLists N p d H q G₀ x (yList hp φ H)) (hdg : d ∣ g) (hgp : (g : ℤ) ∣ p)
    (hN : 3 * g ≤ N) :
    ∃ (B₀ : ZMod d → HField) (F : ℕ → ZMod g → HField),
      (∀ u < g, ∀ i : ℕ, u ≤ i + H → i ≤ N → ((i : ZMod g) ≠ 0 ∨ u ≠ H) →
        (hp.turn.board H hr).arm u i = F u i) ∧
      (∀ u < H, ∀ z : ℤ, (u : ℤ) - H ≤ z → z ≤ 0 → F u z = 0) ∧
      (∀ u < g, ∀ z : ZMod g, F u ((u : ZMod g) - H - z) = -F u z) ∧
      (∀ z, F 0 z = B₀ (ZMod.castHom hdg (ZMod d) z)) ∧
      (∀ i, B₀ (-H - i) = -B₀ i) ∧ (∀ k ≤ H, B₀ (-(k : ZMod d)) = 0) ∧
      (∀ s, (∀ j, B₀ (j + s) = B₀ j) → s = 0) ∧ H < d ∧ (N : ZMod g) = 0 := by
  have hd0 : 0 < d := by exact_mod_cast T.d_pos
  have hHd : H < d := by exact_mod_cast T.H_lt
  have hg0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have : NeZero d := ⟨hd0.ne'⟩
  have hdg' : d ≤ g := Nat.le_of_dvd hg0 hdg
  have hHg : H < g := by omega
  have hgN : (g : ℤ) ∣ N := hgp.trans T.p_dvd_N
  have hdN : (d : ℤ) ∣ N := T.d_dvd.trans T.p_dvd_N
  have hNg : (N : ZMod g) = 0 := by
    rw [← Int.cast_natCast (R := ZMod g) N, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hgN
  -- the leading profile
  set B₀ : ZMod d → HField := fun w => -G₀ (-(w.val : ℤ)) with hB₀
  have hBG : ∀ k : ℤ, B₀ (k : ZMod d) = -G₀ (-k) := fun k => by
    have e : (d : ℤ) ∣ -((k : ZMod d).val : ℤ) - -k := by
      rw [ZMod.val_intCast, neg_sub_neg, Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    simp only [hB₀]
    rw [T.toTopData.G_congr e]
  -- representatives away from the ends
  set rep : ZMod g → ℕ := fun z => z.val + g with hrep
  have hrepz : ∀ z, ((rep z : ℕ) : ZMod g) = z := fun z => by
    simp only [hrep, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hrepb : ∀ z, g ≤ rep z ∧ rep z < 2 * g := fun z => by
    have := z.val_lt
    simp only [hrep]
    omega
  set F : ℕ → ZMod g → HField := fun u z =>
    if u = 0 then B₀ (ZMod.castHom hdg (ZMod d) z)
    else if u = H ∧ z = 0 then 0 else yList hp φ H u ((N - rep z : ℕ) : ℤ) with hF
  have cdvd : ∀ (a b : ℤ), (a : ZMod g) = (b : ZMod g) → (g : ℤ) ∣ b - a := fun a b e =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  -- a list at a fitted position is the profile
  have read : ∀ u, 0 < u → u < g → ∀ j : ℤ, 0 ≤ j → j ≤ N → j ≤ N + H - u →
      (u = H → ¬(g : ℤ) ∣ j) → ∀ z : ZMod g, (j : ZMod g) = -z →
      yList hp φ H u j = F u z := by
    intro u hu0 hu j j0 jN jH hex z hz
    have hz0 : u = H → z ≠ 0 := fun e c => hex e (by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hz, c, neg_zero])
    simp only [hF]
    rw [ite_eq_right hu0.ne', ite_eq_right fun c => hz0 c.1 c.2]
    have := hrepb z
    refine (list_congr hper hu0 hu (i := j) (j := ((N - rep z : ℕ) : ℤ)) ?_ hex j0 jN jH
      (by omega) (by omega) (by omega)).symm
    refine cdvd _ _ ?_
    rw [hz, Int.cast_natCast, Nat.cast_sub (by omega), hNg, hrepz, zero_sub]
  have W : (∀ u < g, ∀ i : ℕ, u ≤ i + H → i ≤ N → ((i : ZMod g) ≠ 0 ∨ u ≠ H) →
        (hp.turn.board H hr).arm u i = F u i) ∧
      (∀ u < H, ∀ z : ℤ, (u : ℤ) - H ≤ z → z ≤ 0 → F u z = 0) ∧
      (∀ u < g, ∀ z : ZMod g, F u ((u : ZMod g) - H - z) = -F u z) := by
    refine ⟨fun u hu i h1 h2 hex => ?_, fun u hu z z1 z2 => ?_, fun u hu z => ?_⟩
    · rw [arm_eq_yList hp hr hH hY hu (by omega) (by omega)]
      have e : ((N - i : ℕ) : ℤ) = N - i := by omega
      have off : u = H → ¬(g : ℤ) ∣ ((N - i : ℕ) : ℤ) := fun q c => by
        refine hex.resolve_right (not_not.2 q) ?_
        rw [← Int.cast_natCast (R := ZMod g) i, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := hgN.sub c
        rwa [e, sub_sub_cancel] at this
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · have hF0 : F 0 (i : ZMod g) = B₀ ((i : ℤ) : ZMod d) := by
          simp only [hF, ite_true]
          rw [map_natCast, Int.cast_natCast]
        rw [hF0, hBG, T.y_zero _ (by omega) (by omega) (fun q c => ?_)]
        · rw [e]
          congr 1
          exact T.toTopData.G_congr (by
            rwa [sub_neg_eq_add, sub_add_cancel])
        · exact off (by exact_mod_cast q.symm) (hgp.trans c)
      refine read u hu0 hu _ (by omega) (by omega) (by omega) off (i : ZMod g) ?_
      rw [Int.cast_natCast, Nat.cast_sub (by omega), hNg, zero_sub]
    · rcases Nat.eq_zero_or_pos u with rfl | hu0
      · have : F 0 (z : ZMod g) = B₀ ((z : ℤ) : ZMod d) := by
          simp only [hF, ite_true]
          rw [map_intCast]
        rw [this, hBG, T.G_blank (-z) (by omega) (by omega), neg_zero]
      have hug : u < g := by omega
      have zero : yList hp φ H u (-z) = 0 := by
        by_contra c
        have := (T.y_supp u _ c).2.1
        omega
      rw [← read u hu0 hug (-z) (by omega) (by omega) (by omega) (fun q => by omega)
        (z : ZMod g) (by rw [Int.cast_neg])]
      exact zero
    · have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg _
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · simp only [hF, ite_true]
        rw [map_sub, map_sub, map_natCast, map_natCast, Nat.cast_zero, zero_sub]
        have := hBG
        have odd : ∀ i : ZMod d, B₀ (-H - i) = -B₀ i := fun i => by
          obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
          rw [show (-(H : ZMod d) - (k : ZMod d)) = ((-H - k : ℤ) : ZMod d) by push_cast; ring,
            hBG, hBG, show -(-(H : ℤ) - k) = H - -k by ring, T.G_odd]
        exact odd _
      by_cases c : u = H ∧ z = 0
      · have e : (u : ZMod g) - H - z = 0 := by rw [c.1, c.2, sub_self, sub_zero]
        have h0 : F u 0 = 0 := by
          simp only [hF]
          rw [ite_eq_right hu0.ne', ite_eq_left (show u = H ∧ True from ⟨c.1, trivial⟩)]
        rw [e, c.2, h0, neg_zero]
      have hz := hrepb z
      have zr := hrepz z
      -- the reflected position of the representative of `z`
      have off : u = H → ¬(g : ℤ) ∣ ((N - rep z : ℕ) : ℤ) := fun q c' => by
        refine c ⟨q, ?_⟩
        have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 c'
        rwa [Int.cast_natCast, Nat.cast_sub (by omega), hNg, zr, zero_sub, neg_eq_zero] at h1
      have h1 : F u z = yList hp φ H u ((N - rep z : ℕ) : ℤ) := by
        simp only [hF]
        rw [ite_eq_right hu0.ne', ite_eq_right c]
      have refl := T.y_odd u ((N - rep z : ℕ) : ℤ)
      rw [← h1] at refl
      rw [← refl]
      refine (read u hu0 hu _ (by omega) (by omega) (by omega) (fun q c' => ?_) _ ?_).symm
      · refine off q ?_
        have h2 := (hgN.add (show (g : ℤ) ∣ (H : ℤ) - u by
          rw [show (H : ℤ) - u = 0 by omega]; exact dvd_zero _)).sub c'
        rwa [show (N : ℤ) + (H - u) - ((N : ℤ) + H - u - ((N - rep z : ℕ) : ℤ))
          = ((N - rep z : ℕ) : ℤ) by ring] at h2
      rw [Int.cast_sub, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (by omega), hNg, zr]
      ring
  refine ⟨B₀, F, W.1, W.2.1, W.2.2, fun z => ?_, fun i => ?_, fun k hk => ?_, fun s hs => ?_, hHd, hNg⟩
  · simp only [hF, ite_true]
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    rw [show (-(H : ZMod d) - (k : ZMod d)) = ((-H - k : ℤ) : ZMod d) by push_cast; ring,
      hBG, hBG, show -(-(H : ℤ) - k) = H - -k by ring, T.G_odd]
  · rw [show -(k : ZMod d) = ((-(k : ℤ) : ℤ) : ZMod d) by push_cast; ring, hBG, neg_neg,
      T.G_blank k (by omega) (by omega), neg_zero]
  · have per : Function.Periodic G₀ (s.val : ℤ) := fun j => by
      have h1 := hs ((-(j + (s.val : ℤ)) : ℤ) : ZMod d)
      have e : (((-(j + (s.val : ℤ)) : ℤ)) : ZMod d) + s = (((-j : ℤ)) : ZMod d) := by
        rw [Int.cast_neg, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg]
        ring
      rw [e, hBG, hBG, neg_neg, neg_neg, neg_inj] at h1
      exact h1.symm
    have h2 := Int.natCast_dvd_natCast.1 (T.G_least _ per)
    have h3 := Nat.eq_zero_of_dvd_of_lt h2 s.val_lt
    exact (ZMod.val_eq_zero s).1 h3

/-! ## The idempotence relation -/

omit [NeZero g] in
private theorem ent_mul (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) {i j : ℕ}
    (hi : i < N + 1) (hj : j < N + 1) :
    SkewExistenceAyb.ent (P * Q) i j
      = ∑ k ∈ range (N + 1), SkewExistenceAyb.ent P i k * SkewExistenceAyb.ent Q k j := by
  rw [ent_of_lt _ hi hj, mul_apply, ← Fin.sum_univ_eq_sum_range
    (fun k => SkewExistenceAyb.ent P i k * SkewExistenceAyb.ent Q k j)]
  refine sum_congr rfl fun k _ => ?_
  rw [ent_of_lt P hi k.2, ent_of_lt Q k.2 hj]

/-- **`WordLists` from the lists of the stable step**, when no proper item of the first word is
wider than `g`. -/
theorem wordLists_of_stable {F₁ G₁ : Diagram} (hp : Coequal F₁ G₁ N) {φ : PowerSeries HField}
    (hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent hp.turn.xM i j = 0) (hH : N = n + H)
    (hY : ∀ a b, a ≤ N → b ≤ N → a + b < n + g →
      substXY φ (SkewExistenceAyb.ent hp.turn.xM) a b = SkewExistenceAyb.ent hp.turn.xM a b)
    (hper : ∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
      i + g ≤ N + (H : ℕ) - v → yList hp φ H v (i + g) = yList hp φ H v i)
    {p q : ℤ} {G₀ : ℤ → HField} {x : ℕ → ℤ → HField}
    (T : TopLists N p d H q G₀ x (yList hp φ H)) (hdg : d ∣ g) (hgp : (g : ℤ) ∣ p)
    (hN : 3 * g ≤ N) (short : ShortItems F₁ g) :
    ∃ (B₀ : ZMod d → HField) (F : ℕ → ZMod g → HField),
      WordLists hp.turn hr F ∧ (∀ z, F 0 z = B₀ (ZMod.castHom hdg (ZMod d) z)) ∧
      (∀ i, B₀ (-H - i) = -B₀ i) ∧ (∀ k ≤ H, B₀ (-(k : ZMod d)) = 0) ∧
      (∀ s, (∀ j, B₀ (j + s) = B₀ j) → s = 0) ∧ H < d ∧ (N : ZMod g) = 0 := by
  obtain ⟨B₀, F, arms, pad, refl, rest⟩ := profiles_of_stable hp hr hH hY hper T hdg hgp hN
  exact ⟨B₀, F, ⟨large_of_short short, arms, pad, refl⟩, rest⟩

/-- **Compensated idempotence, read on the entries** at `H = 0`: the two families of
`[C] M_{W_1} [Y] + [Y] M_{W_1} [C] = 0` at the interval `[x, x + T]`, `T ≥ 1`. -/
theorem idem_entries (h : Coequal A B N) (lower : ∀ i j, i + j < N → SkewExistenceAyb.ent h.xM i j = 0)
    {x T : ℕ} (hT : 0 < T) (hxT : x + T ≤ N) :
    ∑ v ∈ range (N - x - T + 1),
        SkewExistenceAyb.ent (cM h.left h.span_left) x (N - x - T - v)
          * ∑ u ∈ range (v + 1), coeff (v - u) (wS h.left * hS)
            * SkewExistenceAyb.ent h.xM (x + T + u) (N - x - T)
      + ∑ v ∈ range (x + 1),
          SkewExistenceAyb.ent (cM h.left h.span_left) (x - v) (N - x - T)
            * ∑ u ∈ range (v + 1), coeff (v - u) (wS h.left * hS)
              * SkewExistenceAyb.ent h.xM x (N - x + u) = 0 := by
  set C := cM h.left h.span_left with hC
  set M := hankelW N (wS h.left) * toep N hS with hM
  set b := N - x - T with hb
  set w : ℕ → HField := fun m => coeff m (wS h.left * hS) with hw
  have hx : x < N + 1 := by omega
  have hbN : b < N + 1 := by omega
  have Ment : ∀ k < N + 1, ∀ l < N + 1,
      SkewExistenceAyb.ent M k l = if k + l ≤ N then w (N - k - l) else 0 := by
    intro k hk l hl
    have e : M = (toep N (wS h.left * hS)).submatrix Fin.rev id := by
      rw [hM, ← toep_mul]
      unfold hankelW
      rfl
    rw [ent_of_lt _ hk hl, e, submatrix_apply, id_eq]
    have er : (Fin.rev (⟨k, hk⟩ : Fin (N + 1))).val = N - k := by
      simp only [Fin.val_rev]
      omega
    simp only [toep, of_apply, Fin.le_def, er]
    by_cases c : k + l ≤ N
    · rw [ite_eq_left (show l ≤ N - k by omega), ite_eq_left c]
    · rw [ite_eq_right (show ¬l ≤ N - k by omega), ite_eq_right c]
  have zero : ∀ i j, i + j < N → SkewExistenceAyb.ent h.xM i j = 0 := lower
  -- the identity at the entry `(x, b)`
  have key : SkewExistenceAyb.ent (C * M * h.xM) x b + SkewExistenceAyb.ent (h.xM * M * C) x b
      + SkewExistenceAyb.ent (h.xM * M * h.xM) x b = 0 := by
    have := congrArg (fun P => SkewExistenceAyb.ent P x b) h.compensated_idempotence
    rw [ent_of_lt _ hx hbN, ent_of_lt _ hx hbN, Matrix.add_apply, Matrix.add_apply,
      Matrix.neg_apply, ← ent_of_lt h.xM hx hbN, zero x b (by omega), neg_zero] at this
    rw [ent_of_lt _ hx hbN, ent_of_lt _ hx hbN, ent_of_lt _ hx hbN]
    exact this
  have triple : ∀ P Q R : Matrix (Fin (N + 1)) (Fin (N + 1)) HField,
      SkewExistenceAyb.ent (P * Q * R) x b
        = ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), SkewExistenceAyb.ent P x k
          * SkewExistenceAyb.ent Q k l * SkewExistenceAyb.ent R l b := by
    intro P Q R
    rw [ent_mul _ _ hx hbN]
    rw [sum_congr rfl fun l hl => by
      rw [ent_mul P Q hx (mem_range.1 hl), sum_mul]]
    rw [sum_comm]
  have third : SkewExistenceAyb.ent (h.xM * M * h.xM) x b = 0 := by
    rw [triple]
    refine sum_eq_zero fun k hk => sum_eq_zero fun l hl => ?_
    rw [mem_range] at hk hl
    rw [Ment k hk l hl]
    by_cases c1 : x + k < N
    · rw [zero x k c1, zero_mul, zero_mul]
    by_cases c2 : l + b < N
    · rw [zero l b c2, mul_zero]
    rw [ite_eq_right (show ¬k + l ≤ N by omega), mul_zero, zero_mul]
  have first : SkewExistenceAyb.ent (C * M * h.xM) x b
      = ∑ v ∈ range (N - x - T + 1), SkewExistenceAyb.ent C x (b - v)
          * ∑ u ∈ range (v + 1), w (v - u) * SkewExistenceAyb.ent h.xM (x + T + u) b := by
    rw [triple, ← sum_range_reflect]
    have inner : ∀ j ∈ range (N + 1),
        ∑ l ∈ range (N + 1), SkewExistenceAyb.ent C x (N + 1 - 1 - j)
            * SkewExistenceAyb.ent M (N + 1 - 1 - j) l * SkewExistenceAyb.ent h.xM l b
          = if x + T ≤ j then SkewExistenceAyb.ent C x (N - j)
              * ∑ u ∈ range (j - x - T + 1),
                w (j - x - T - u) * SkewExistenceAyb.ent h.xM (x + T + u) b else 0 := by
      intro j hj
      rw [mem_range] at hj
      rw [show N + 1 - 1 - j = N - j by omega]
      have step : ∀ l ∈ range (N + 1), SkewExistenceAyb.ent C x (N - j)
            * SkewExistenceAyb.ent M (N - j) l * SkewExistenceAyb.ent h.xM l b
          = SkewExistenceAyb.ent C x (N - j)
            * (if l ≤ j then w (j - l) * SkewExistenceAyb.ent h.xM l b else 0) := by
        intro l hl
        rw [mem_range] at hl
        rw [Ment (N - j) (by omega) l hl]
        by_cases c : l ≤ j
        · rw [ite_eq_left (show N - j + l ≤ N by omega), ite_eq_left c,
            show N - (N - j) - l = j - l by omega, mul_assoc]
        · rw [ite_eq_right (show ¬N - j + l ≤ N by omega), ite_eq_right c]
          simp
      rw [sum_congr rfl step, ← mul_sum]
      have shift := sum_shift (p0 := x + T) (n := N) (m := j - x - T + 1)
        (f := fun l => if l ≤ j then w (j - l) * SkewExistenceAyb.ent h.xM l b else 0)
        (fun l hl ne => by
          have h1 : l ≤ j := by
            by_contra c
            exact ne (ite_eq_right c)
          have h2 : N ≤ l + b := by
            by_contra c
            exact ne (by rw [ite_eq_left h1, zero l b (by omega), mul_zero])
          omega)
      rw [shift]
      split_ifs with c
      · congr 1
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        rw [ite_eq_left (show x + T + u ≤ N by omega), ite_eq_left (show x + T + u ≤ j by omega),
          show j - (x + T + u) = j - x - T - u by omega]
      · refine mul_eq_zero_of_right _ (sum_eq_zero fun u _ => ?_)
        split_ifs <;> first | rfl | omega
    rw [sum_congr rfl inner]
    rw [sum_shift (p0 := x + T) (n := N) (m := N - x - T + 1) (fun j hj ne => by
      have : x + T ≤ j := by
        by_contra c
        exact ne (ite_eq_right c)
      omega)]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    rw [ite_eq_left (show x + T + v ≤ N by omega), ite_eq_left (show x + T ≤ x + T + v by omega),
      show N - (x + T + v) = b - v by omega, show x + T + v - x - T = v by omega]
  have second : SkewExistenceAyb.ent (h.xM * M * C) x b
      = ∑ v ∈ range (x + 1), SkewExistenceAyb.ent C (x - v) b
          * ∑ u ∈ range (v + 1), w (v - u) * SkewExistenceAyb.ent h.xM x (N - x + u) := by
    rw [triple]
    rw [sum_shift (p0 := N - x) (n := N) (m := x + 1) (fun k hk ne => by
      have : N ≤ x + k := by
        by_contra c
        exact ne (sum_eq_zero fun l _ => by rw [zero x k (by omega), zero_mul, zero_mul])
      omega)]
    have inner : ∀ u ∈ range (x + 1),
        (if N - x + u ≤ N then ∑ l ∈ range (N + 1), SkewExistenceAyb.ent h.xM x (N - x + u)
            * SkewExistenceAyb.ent M (N - x + u) l * SkewExistenceAyb.ent C l b else 0)
          = ∑ v ∈ range (x + 1), if u ≤ v then
              SkewExistenceAyb.ent C (x - v) b
                * (w (v - u) * SkewExistenceAyb.ent h.xM x (N - x + u)) else 0 := by
      intro u hu
      rw [mem_range] at hu
      rw [ite_eq_left (show N - x + u ≤ N by omega), ← sum_range_reflect
        (fun v => if u ≤ v then SkewExistenceAyb.ent C (x - v) b
          * (w (v - u) * SkewExistenceAyb.ent h.xM x (N - x + u)) else 0)]
      have step : ∀ l ∈ range (N + 1), SkewExistenceAyb.ent h.xM x (N - x + u)
            * SkewExistenceAyb.ent M (N - x + u) l * SkewExistenceAyb.ent C l b
          = if l ≤ x - u then SkewExistenceAyb.ent C l b
              * (w (x - u - l) * SkewExistenceAyb.ent h.xM x (N - x + u)) else 0 := by
        intro l hl
        rw [mem_range] at hl
        rw [Ment (N - x + u) (by omega) l hl]
        by_cases c : l ≤ x - u
        · rw [ite_eq_left (show N - x + u + l ≤ N by omega), ite_eq_left c,
            show N - (N - x + u) - l = x - u - l by omega]
          ring
        · rw [ite_eq_right (show ¬N - x + u + l ≤ N by omega), ite_eq_right c]
          simp
      rw [sum_congr rfl step]
      rw [← sum_subset (range_mono (show x + 1 ≤ N + 1 by omega)) fun l _ hl => by
        rw [mem_range] at hl
        exact ite_eq_right (by omega)]
      refine sum_congr rfl fun l hl => ?_
      rw [mem_range] at hl
      by_cases c : l ≤ x - u
      · rw [ite_eq_left c, ite_eq_left (show u ≤ x + 1 - 1 - l by omega),
          show x - (x + 1 - 1 - l) = l by omega, show x + 1 - 1 - l - u = x - u - l by omega]
      · rw [ite_eq_right c, ite_eq_right (show ¬u ≤ x + 1 - 1 - l by omega)]
    rw [sum_congr rfl inner, sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [mem_filter, mem_range]
    omega
  rw [first, second, third, add_zero] at key
  exact key

/-- `idem_of_words` at placements only `g` away from both ends. -/
theorem idem_of_words_near [NeZero d] {h : Coequal A B N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (W : WordLists h hreach F) (hdg : d ∣ g) (B₀ : ZMod d → HField)
    (hF0 : ∀ z, F 0 z = B₀ (ZMod.castHom hdg (ZMod d) z)) (hN : (N : ZMod g) = 0) {T : ℕ}
    (hT1 : 1 ≤ T) (hTg : T ≤ g) (ih : ∀ T', T < T' → T' ≤ g → Same hdg N (entry h hreach) T')
    (y y' : ℤ) (iy : (g : ℤ) ≤ y ∧ y + T + g ≤ N)
    (iy' : (g : ℤ) ≤ y' ∧ y' + T + g ≤ N) (e : (y : ZMod g) = (y' : ZMod g))
    (hx : ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0)
    (hxT : ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0) :
    (B₀ (ZMod.castHom hdg (ZMod d) (y : ZMod g))
      + B₀ (ZMod.castHom hdg (ZMod d) (y : ZMod g) + T))
        * (entry h hreach T y - entry h hreach T y') = 0 := by
  have hg0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  set w : ℕ → HField := fun m => coeff m (wS h.left * hS) with hw
  set c := entry h hreach with hc
  -- the identity at a placement, with the profiles
  set α : ℕ → ZMod g → HField := fun v z => ∑ u ∈ range (v + 1), w (v - u) * F u (z + T + u)
    with hα
  set β : ℕ → ZMod g → HField := fun v z => ∑ u ∈ range (v + 1), w (v - u) * F u z with hβ
  have eq : ∀ z : ℤ, ((g : ℤ) ≤ z ∧ z + T + g ≤ N) → (z : ZMod g) = (y : ZMod g) →
      ∑ v ∈ range (g - T + 1),
        (c (T + v) z * α v (y : ZMod g) + c (T + v) (z - v) * β v (y : ZMod g)) = 0 := by
    intro z iz ez
    obtain ⟨x, hx'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
    subst hx'
    have H0 := idem_entries h (fun i j hij => hreach i j (by omega)) (x := x) (T := T) (by omega)
      (by omega)
    have zc : (x : ZMod g) = (y : ZMod g) := by rwa [Int.cast_natCast] at ez
    have big : ∀ T' (a : ℤ), g < T' → 0 ≤ a → a + T' ≤ N → c T' a = 0 := fun T' a h1 h2 h3 =>
      W.large T' a h1 ⟨h2, h3⟩
    have cent : ∀ v : ℕ, v ≤ N - x - T →
        SkewExistenceAyb.ent (cM h.left h.span_left) x (N - x - T - v) = c (T + v) x := by
      intro v hv
      rw [hc, entry_eq (by unfold Valid; omega), Int.toNat_natCast,
        show N - x - (T + v) = N - x - T - v by omega]
    have cent' : ∀ v : ℕ, v ≤ x → SkewExistenceAyb.ent (cM h.left h.span_left) (x - v) (N - x - T)
        = c (T + v) ((x : ℤ) - v) := by
      intro v hv
      rw [hc, entry_eq (by unfold Valid; omega), show ((x : ℤ) - v).toNat = x - v by omega,
        show N - (x - v) - (T + v) = N - x - T by omega]
    have arm : ∀ i j u : ℕ, i + j = N + u → u < g → u ≤ i → i ≤ N →
        ((i : ZMod g) ≠ 0 ∨ u ≠ 0) → SkewExistenceAyb.ent h.xM i j = F u (i : ZMod g) := by
      intro i j u e1 hu h1 h2 hp
      rw [← W.arms u hu i (by omega) (by omega) hp]
      change _ = armF (SkewExistenceAyb.ent h.xM) N 0 u i
      rw [armF, ite_eq_left (by omega), show N + u - 0 - i = j by omega]
    have offx : (x : ZMod g) ≠ 0 := fun q => hx (by rw [← zc, q, map_zero])
    have offxT : ((x + T : ℕ) : ZMod g) ≠ 0 := fun q => hxT (by
      rw [Nat.cast_add, zc] at q
      have := congrArg (ZMod.castHom hdg (ZMod d)) q
      rwa [map_add, map_natCast, map_zero] at this)
    -- truncate both families at the reach `g`
    have S1 : ∑ v ∈ range (N - x - T + 1),
          SkewExistenceAyb.ent (cM h.left h.span_left) x (N - x - T - v)
            * ∑ u ∈ range (v + 1), coeff (v - u) (wS h.left * hS)
              * SkewExistenceAyb.ent h.xM (x + T + u) (N - x - T)
        = ∑ v ∈ range (g - T + 1), c (T + v) x * α v (y : ZMod g) := by
      rw [← sum_subset (range_mono (show g - T + 1 ≤ N - x - T + 1 by omega)) fun v hv hv' => by
        rw [mem_range] at hv hv'
        rw [cent v (by omega), big (T + v) x (by omega) (by omega) (by omega), zero_mul]]
      refine sum_congr rfl fun v hv => ?_
      rw [mem_range] at hv
      rw [cent v (by omega)]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      have hp : (((x + T + u : ℕ)) : ZMod g) ≠ 0 ∨ u ≠ 0 := by
        rcases Nat.eq_zero_or_pos u with rfl | h'
        · exact Or.inl (by rwa [Nat.add_zero])
        · exact Or.inr h'.ne'
      rw [arm (x + T + u) (N - x - T) u (by omega) (by omega) (by omega) (by omega) hp,
        Nat.cast_add, Nat.cast_add, zc]
    have S2 : ∑ v ∈ range (x + 1),
          SkewExistenceAyb.ent (cM h.left h.span_left) (x - v) (N - x - T)
            * ∑ u ∈ range (v + 1), coeff (v - u) (wS h.left * hS)
              * SkewExistenceAyb.ent h.xM x (N - x + u)
        = ∑ v ∈ range (g - T + 1), c (T + v) ((x : ℤ) - v) * β v (y : ZMod g) := by
      rw [← sum_subset (range_mono (show g - T + 1 ≤ x + 1 by omega)) fun v hv hv' => by
        rw [mem_range] at hv hv'
        rw [cent' v (by omega), big (T + v) _ (by omega) (by omega) (by omega), zero_mul]]
      refine sum_congr rfl fun v hv => ?_
      rw [mem_range] at hv
      rw [cent' v (by omega)]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      have hp : (x : ZMod g) ≠ 0 ∨ u ≠ 0 := Or.inl offx
      rw [arm x (N - x + u) u (by omega) (by omega) (by omega) (by omega) hp, zc]
    rw [S1, S2, ← sum_add_distrib] at H0
    exact H0
  have h1 := eq y iy rfl
  have h2 := eq y' iy' e.symm
  have h3 := sub_eq_zero.2 (h1.trans h2.symm)
  rw [← sum_sub_distrib, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) fun v hv h0 => ?_]
    at h3
  swap
  · rw [mem_range] at hv
    have hv0 : 0 < v := Nat.pos_of_ne_zero h0
    have e1 : c (T + v) y = c (T + v) y' := by
      refine ih (T + v) (by omega) (by omega) y y' ?_ ?_ e (Or.inl hx)
      · unfold Valid; omega
      · unfold Valid; omega
    have e2 : c (T + v) (y - v) = c (T + v) (y' - v) := by
      refine ih (T + v) (by omega) (by omega) _ _ ?_ ?_ (by push_cast; rw [e]) (Or.inr ?_)
      · unfold Valid; omega
      · unfold Valid; omega
      rw [Int.cast_sub, Int.cast_natCast, map_sub, map_natCast, Nat.cast_add]
      intro q
      exact hxT (by linear_combination q)
    rw [e1, e2, sub_self]
  have w0 : w 0 = 1 := by
    simp only [hw]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, wS, map_mul, uS, uS,
      PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one,
      one_mul]
    rw [hS, PowerSeries.constantCoeff_mk, hK, show hPos 0 = 1 from SkewGluing.hh_zero ▸ by
      simp [SkewGluing.hh], map_one]
  have a0 : α 0 (y : ZMod g) = B₀ (ZMod.castHom hdg (ZMod d) (y : ZMod g) + T) := by
    simp only [hα]
    rw [zero_add, sum_range_one, Nat.sub_self, w0, one_mul, Nat.cast_zero, add_zero, hF0,
      map_add, map_natCast]
  have b0 : β 0 (y : ZMod g) = B₀ (ZMod.castHom hdg (ZMod d) (y : ZMod g)) := by
    simp only [hβ]
    rw [zero_add, sum_range_one, Nat.sub_self, w0, one_mul, hF0]
  rw [a0, b0, Nat.add_zero, Nat.cast_zero, sub_zero, sub_zero] at h3
  linear_combination h3

/-- **The idempotence relation of two words** (`subsec:full-read`, `H = 0`): with the reaches
larger than `T` read, `(B_x + B_{x+T}) (c(x) - c(x')) = 0` for two placements with private
endpoints. -/
theorem idem_of_words [NeZero d] {h : Coequal A B N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (W : WordLists h hreach F) (hdg : d ∣ g) (B₀ : ZMod d → HField)
    (hF0 : ∀ z, F 0 z = B₀ (ZMod.castHom hdg (ZMod d) z)) (hN : (N : ZMod g) = 0) {T : ℕ}
    (hT1 : 1 ≤ T) (hTg : T ≤ g) (ih : ∀ T', T < T' → T' ≤ g → Same hdg N (entry h hreach) T')
    (y y' : ℤ) (iy : Inner g N T y) (iy' : Inner g N T y') (e : (y : ZMod g) = (y' : ZMod g))
    (hx : ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0)
    (hxT : ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0) :
    (B₀ (ZMod.castHom hdg (ZMod d) (y : ZMod g))
      + B₀ (ZMod.castHom hdg (ZMod d) (y : ZMod g) + T))
        * (entry h hreach T y - entry h hreach T y') = 0 :=
  idem_of_words_near W hdg B₀ hF0 hN hT1 hTg ih y y' (by unfold Inner at iy; omega)
    (by unfold Inner at iy'; omega) e hx hxT

end SkewExistenceAyb.FullDiagonal

namespace SkewExistenceAyb.FullDiagonal

open SkewExistenceAyb SkewExistenceAyb.Top SkewGluing

variable {d g H N n : ℕ} [NeZero g] {F₁ G₁ : Diagram}

/-- **`P(g)` from the words of the stable step.**  For the comparison `hp.turn` of the pair, with
the lists of the stable step and no item of `F₁` wider than `g`, the profiles exist such that: if
`eq:transfer-contact` holds for both headings, the placement lemma brings intervals into the two
windows, and the growth steps from `d` to `g` are those of the profiles, then two placements of an
interval of reach at most `g` with an endpoint off `g` have the same individual entry. -/
theorem reading_of_stable (hp : Coequal F₁ G₁ N) {φ : PowerSeries HField}
    (hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent hp.turn.xM i j = 0) (hH : N = n + H)
    (hY : ∀ a b, a ≤ N → b ≤ N → a + b < n + g →
      substXY φ (SkewExistenceAyb.ent hp.turn.xM) a b = SkewExistenceAyb.ent hp.turn.xM a b)
    (hper : ∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
      i + g ≤ N + (H : ℕ) - v → yList hp φ H v (i + g) = yList hp φ H v i)
    {p q : ℤ} {G₀ : ℤ → HField} {x : ℕ → ℤ → HField}
    (T : TopLists N p d H q G₀ x (yList hp φ H)) (hdg : d ∣ g) (hgp : (g : ℤ) ∣ p)
    (hN : 3 * g ≤ N) (short : ShortItems F₁ g) :
    ∃ F : ℕ → ZMod g → HField,
      (∀ (contact : ∀ (T : ℕ) (y y' s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
          Inner g N T y → Inner g N T y' → (y : ZMod g) = (y' : ZMod g) → (y : ZMod g) ≠ 0 →
          (y : ZMod g) + s ≠ 0 → (y : ZMod g) + T = 0 →
          (∀ T', T < T' → T' ≤ g → Same hdg N (entry hp.turn hr) T') →
          wsum1 F (entry hp.turn hr) T y y' s = 0)
        (contact' : ∀ (T : ℕ) (y y' s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
          Inner g N T y → Inner g N T y' → (y : ZMod g) = (y' : ZMod g) → (y : ZMod g) ≠ 0 →
          (y : ZMod g) + s ≠ 0 → (y : ZMod g) + T = 0 →
          (∀ T', T < T' → T' ≤ g →
            Same hdg N (entry hp.turn.rot (Placements.reach_rot hr)) T') →
          wsum1 (fun u z => -F u z) (entry hp.turn.rot (Placements.reach_rot hr)) T y y' s = 0)
        (hmove : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Inner g N T z ∧
          (z : ZMod g) = (y : ZMod g) ∧ entry hp.turn hr T z = entry hp.turn hr T y)
        (hmirror : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Mirror g N T z ∧
          (z : ZMod g) = (y : ZMod g) ∧ entry hp.turn hr T z = entry hp.turn hr T y)
        (m : ℕ) (δ : ℕ → ℕ) (δ0 : δ 0 = d) (δm : δ m = g) (hδ : ∀ i ≤ m, δ i ∣ g)
        (step : ∀ i < m, δ i ∣ δ (i + 1))
        (per : ∀ i (hi : i < m), ∀ s < δ i, ∀ z w : ZMod g,
          ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
          (s ≠ H ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → F s (z + w) = F s z)
        (grow : ∀ i (hi : i < m), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
          (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
            (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ H) → F s (z + w) = F s z) →
          ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0),
        ∀ T, 1 ≤ T → T ≤ g → Same (dvd_refl g) N (entry hp.turn hr) T) := by
  have hd0 : 0 < d := by exact_mod_cast T.d_pos
  have : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨B₀, F, W, hF0, hodd, hblank, hperB, hHd, hNg⟩ :=
    wordLists_of_stable hp hr hH hY hper T hdg hgp hN short
  have hg0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hHg : H < g := lt_of_lt_of_le hHd (Nat.le_of_dvd hg0 hdg)
  refine ⟨F, fun contact contact' hmove hmirror m δ δ0 δm hδ step per grow => ?_⟩
  refine reading_of_words W hdg B₀ hHd hF0 hodd hblank hperB hNg
    (window_of_words hdg W hHg hNg contact) (window_of_words hdg W.rot hHg hNg contact') hmove
    hmirror (fun h0 T' h1 h2 ih y y' iy iy' e hx hxT => ?_) m δ δ0 δm hδ step per grow
  subst h0
  exact idem_of_words W hdg B₀ hF0 hNg h1 h2 ih y y' iy iy' e hx hxT

end SkewExistenceAyb.FullDiagonal
