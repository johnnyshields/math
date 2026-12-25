/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Window
import SkewExistenceAyb.Placements.Words

/-!
# The transfer equations from two words

`shields-2026-skew-existence-ayb.tex`, `subsec:full-ordered`: `eq:transfer-difference` for a
coequal pair at every reach, with both placements in the root, joined to `Window`; and the
compensated idempotence identity of `subsec:full-read` for the kernel matrices.

* `difference_of_words`: `eq:transfer-difference` at two placements.
* `window_of_words`: `Window` for the individual entries of the pair.
* `WordLists.rot`, `reading_of_words`: the turned pair, and `P(g)` for two words.
* `_root_.SkewExistenceAyb.Coequal.compensated_idempotence`.
-/

namespace SkewExistenceAyb.FullDiagonal

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing

variable {d g H N : ℕ} [NeZero g] {A B : Diagram}

/-- The individual entry `c(y, y+T)` of the pair. -/
noncomputable def entry (h : Coequal A B N)
    (hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.xM i j = 0) (T : ℕ) (y : ℤ) :
    HField :=
  (h.board H hreach).ent y (y + T)

/-- What the words have to supply about their lists and individual entries. -/
structure WordLists (h : Coequal A B N)
    (hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.xM i j = 0)
    (F : ℕ → ZMod g → HField) : Prop where
  /-- The individual entries of reach larger than `g` vanish. -/
  large : ∀ (T : ℕ) (y : ℤ), g < T → Valid N T y → entry h hreach T y = 0
  /-- The lists of the pair are the profiles on their fitted range, off the exceptional class. -/
  arms : ∀ u < g, ∀ i : ℕ, u ≤ i + H → i ≤ N → ((i : ZMod g) ≠ 0 ∨ u ≠ H) →
    (h.board H hreach).arm u i = F u i
  /-- The blanks of the profiles. -/
  pad : ∀ u < H, ∀ z : ℤ, (u : ℤ) - H ≤ z → z ≤ 0 → F u z = 0
  /-- `eq:stable-reflection`. -/
  refl : ∀ u < g, ∀ z : ZMod g, F u ((u : ZMod g) - H - z) = -F u z

variable {h : Coequal A B N}
  {hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.xM i j = 0}
  {F : ℕ → ZMod g → HField}

omit [NeZero g] in
theorem ent_zero (W : WordLists h hreach F) {x j : ℤ} (hj : x + g < j) :
    (h.board H hreach).ent x j = 0 := by
  by_cases hx : 0 ≤ x ∧ j ≤ N
  swap
  · change cint _ x ((N : ℤ) - j) = 0
    exact ite_eq_right (by omega)
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = j - x := ⟨(j - x).toNat, by omega⟩
  have := W.large T x (by omega) ⟨hx.1, by omega⟩
  rwa [entry, show x + (T : ℤ) = j by omega] at this

omit [NeZero g] in
/-- A sum which lives on an interval of indices is read from its first index. -/
theorem sum_shift {p0 n m : ℕ} {f : ℕ → HField}
    (hf : ∀ p ≤ n, f p ≠ 0 → p0 ≤ p ∧ p < p0 + m) :
    ∑ p ∈ range (n + 1), f p = ∑ u ∈ range m, if p0 + u ≤ n then f (p0 + u) else 0 := by
  have h1 : ∑ p ∈ range (n + 1), f p = ∑ p ∈ (range (n + 1)).filter (p0 ≤ ·), f p :=
    (sum_filter_of_ne fun p hp h => (hf p (by rw [mem_range] at hp; omega) h).1).symm
  rw [h1, ← sum_filter]
  refine (sum_bij_ne_zero (fun u _ _ => p0 + u) (fun u hu _ => ?_) (fun u _ _ v _ _ e => ?_)
    (fun p hp h => ?_) fun _ _ _ => rfl).symm
  · rw [mem_filter] at hu
    exact mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
  · omega
  · rw [mem_filter, mem_range] at hp
    have := hf p (by omega) h
    refine ⟨p - p0, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, ?_, by omega⟩
    rwa [show p0 + (p - p0) = p by omega]

omit [NeZero g] in
/-- **The quadratic terms depend on the start only modulo `g`** (`subsec:full-ordered`): at
`T ≤ H` their grades add to `H - T`, so each factor is a profile at a translated position or does
not depend on the start. -/
theorem quad_arms
    (hF : ∀ u < g, ∀ i : ℕ, u ≤ i + H → i ≤ N → ((i : ZMod g) ≠ 0 ∨ u ≠ H) →
      (h.board H hreach).arm u i = F u i) (hHg : H < g) {T : ℕ} (hT1 : 1 ≤ T) (hTH : T ≤ H)
    {s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g) {y : ℤ} (iy : (g : ℤ) ≤ y ∧ y + T + g ≤ N) {t I J : ℕ}
    (ht : (t : ℤ) = s + H) (hI : (I : ℤ) = y + s) (hJ : (J : ℤ) = y + T) :
    quadPart (h.board H hreach).X I (N - J) (N - t)
      = ∑ u ∈ range (H - T + 1), F u ((y : ZMod g) + s) * F (H - T - u) ((y : ZMod g) - u)
        + ∑ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
            F u ((y : ZMod g) + s)
              * (h.board H hreach).X (H + s - T - u).toNat (N - t) else 0)
        - ∑ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
            (h.board H hreach).X (s + H - T - u).toNat (N - t)
              * F u ((y : ZMod g) + T - H + u) else 0) := by
  set Bd := h.board H hreach with hBd
  have zero : ∀ i j : ℕ, i + j + H < N → Bd.X i j = 0 := fun i j hij => Bd.reach i j hij
  -- an entry of the pair is an arm
  have arm : ∀ i j u : ℕ, i + j + H = N + u → u < g → u ≤ i + H → i ≤ N →
      ∀ z : ZMod g, (i : ZMod g) = z → (z ≠ 0 ∨ u ≠ H) → Bd.X i j = F u z := by
    intro i j u e hu h1 h2 z hz hp
    subst hz
    rw [← hF u hu i h1 h2 hp]
    change _ = armF Bd.X N H u i
    rw [armF, ite_eq_left (by omega), show N + u - H - i = j by omega]
  have nz : ∀ (a b c e : ℕ), Bd.X a b * Bd.X c e ≠ 0 → N ≤ a + b + H ∧ N ≤ c + e + H := by
    intro a b c e hne
    constructor
    · by_contra q
      exact hne (by rw [zero a b (by omega), zero_mul])
    · by_contra q
      exact hne (by rw [zero c e (by omega), mul_zero])
  have cI : ∀ (i : ℕ) (w : ℤ), (i : ℤ) = w → (i : ZMod g) = (w : ZMod g) := fun i w e => by
    rw [← e, Int.cast_natCast]
  unfold quadPart
  obtain ⟨p0, hp0⟩ : ∃ p : ℕ, (p : ℤ) = N - H - I := ⟨(N - H - I : ℤ).toNat, by omega⟩
  obtain ⟨p1, hp1⟩ : ∃ p : ℕ, (p : ℤ) = J - H := ⟨(J - H : ℤ).toNat, by omega⟩
  congr 1
  congr 1
  · rw [sum_shift (p0 := p0) (m := H - T + 1) (f := fun p => Bd.X I p * Bd.X (N - t - p) (N - J))
      fun p hp hne => by
        have := nz _ _ _ _ hne
        omega]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    rw [ite_eq_left (show p0 + u ≤ N - t by omega),
      arm I (p0 + u) u (by omega) (by omega) (by omega) (by omega) ((y : ZMod g) + s)
        (by rw [cI I _ hI, Int.cast_add]) (Or.inr (by omega)),
      arm (N - t - (p0 + u)) (N - J) (H - T - u) (by omega) (by omega) (by omega) (by omega)
        ((y : ZMod g) - u) (by rw [cI _ (y - u) (by omega), Int.cast_sub, Int.cast_natCast])
        (Or.inr (by omega))]
  · rw [sum_shift (p0 := p0) (m := H - T + 1) (f := fun p => Bd.X I p * Bd.X (N - J - p) (N - t))
      fun p hp hne => by
        have := nz _ _ _ _ hne
        omega]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    by_cases c : (u : ℤ) ≤ H + s - T
    · rw [ite_eq_left (show p0 + u ≤ N - J by omega), ite_eq_left c,
        arm I (p0 + u) u (by omega) (by omega) (by omega) (by omega) ((y : ZMod g) + s)
          (by rw [cI I _ hI, Int.cast_add]) (Or.inr (by omega)),
        show N - J - (p0 + u) = (H + s - T - u).toNat by omega]
    · rw [ite_eq_right (show ¬p0 + u ≤ N - J by omega), ite_eq_right c]
  · rw [sum_shift (p0 := p1) (m := H - T + 1) (f := fun p => Bd.X (I - p) (N - t) * Bd.X p (N - J))
      fun p hp hne => by
        have := nz _ _ _ _ hne
        omega]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    by_cases c : (u : ℤ) ≤ H + s - T
    · rw [ite_eq_left (show p1 + u ≤ I by omega), ite_eq_left c,
        show I - (p1 + u) = (s + H - T - u).toNat by omega,
        arm (p1 + u) (N - J) u (by omega) (by omega) (by omega) (by omega)
          ((y : ZMod g) + T - H + u) (by
            rw [cI _ (y + T - H + u) (by omega)]
            push_cast
            ring) (Or.inr (by omega))]
    · rw [ite_eq_right (show ¬p1 + u ≤ I by omega), ite_eq_right c]

/-- `quad_arms` for two words. -/
theorem quad_eq (W : WordLists h hreach F) (hHg : H < g) {T : ℕ} (hT1 : 1 ≤ T) (hTH : T ≤ H)
    {s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g) {y : ℤ} (iy : (g : ℤ) ≤ y ∧ y + T + g ≤ N) {t I J : ℕ}
    (ht : (t : ℤ) = s + H) (hI : (I : ℤ) = y + s) (hJ : (J : ℤ) = y + T) :
    quadPart (h.board H hreach).X I (N - J) (N - t)
      = ∑ u ∈ range (H - T + 1), F u ((y : ZMod g) + s) * F (H - T - u) ((y : ZMod g) - u)
        + ∑ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
            F u ((y : ZMod g) + s)
              * (h.board H hreach).X (H + s - T - u).toNat (N - t) else 0)
        - ∑ u ∈ range (H - T + 1), (if (u : ℤ) ≤ H + s - T then
            (h.board H hreach).X (s + H - T - u).toNat (N - t)
              * F u ((y : ZMod g) + T - H + u) else 0) := quad_arms W.arms hHg hT1 hTH s1 s2 iy ht hI hJ

/-- **`eq:transfer-difference` for two words**, at every reach `1 ≤ T ≤ g` and two placements
away from the ends. -/
theorem difference_of_words (W : WordLists h hreach F) (hHg : H < g) {T : ℕ} (hT1 : 1 ≤ T)
    (hTg : T ≤ g) {y y' s : ℤ} (s1 : 1 ≤ s + H) (s2 : s + H < g)
    (iy : (g : ℤ) ≤ y ∧ y + T + g ≤ N) (iy' : (g : ℤ) ≤ y' ∧ y' + T + g ≤ N)
    (e : (y : ZMod g) = (y' : ZMod g)) (hN : (N : ZMod g) = 0) (start : (y : ZMod g) + s ≠ 0)
    (stop : (y : ZMod g) + T ≠ 0 ∨
      (entry h hreach (T + H) (s - T) = entry h hreach (T + H) (y' + s) ∧
        entry h hreach (T + H) (y + s) = entry h hreach (T + H) (y' + s))) :
    wsum1 F (entry h hreach) T y y' s + wsum2 H F (entry h hreach) T y y' s = 0 := by
  set Bd := h.board H hreach with hBd
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = s + H := ⟨(s + H).toNat, by omega⟩
  obtain ⟨I, hI⟩ : ∃ I : ℕ, (I : ℤ) = y + s := ⟨(y + s).toNat, by omega⟩
  obtain ⟨I', hI'⟩ : ∃ I : ℕ, (I : ℤ) = y' + s := ⟨(y' + s).toNat, by omega⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) = y + T := ⟨(y + T).toNat, by omega⟩
  obtain ⟨J', hJ'⟩ : ∃ J : ℕ, (J : ℤ) = y' + T := ⟨(y' + T).toNat, by omega⟩
  have cI : (I : ZMod g) = (y : ZMod g) + s := by
    rw [← Int.cast_natCast (R := ZMod g) I, hI, Int.cast_add]
  have cI' : (I' : ZMod g) = (y : ZMod g) + s := by
    rw [← Int.cast_natCast (R := ZMod g) I', hI', Int.cast_add, ← e]
  -- the two lists at the starts
  have armI : ∀ u < g, Bd.arm u I = F u ((y : ZMod g) + s) ∧
      Bd.arm u I' = F u ((y : ZMod g) + s) := fun u hu => by
    constructor
    · rw [hBd, W.arms u hu I (by omega) (by omega) (Or.inl (by rwa [cI])), cI]
    · rw [hBd, W.arms u hu I' (by omega) (by omega) (Or.inl (by rwa [cI'])), cI']
  -- the list at the column of the derivative
  have col : ∀ u < g - T + 1, Bd.arm u (N - t) = -F u (s + u) := by
    intro u hu
    rcases lt_or_ge (s + u) 0 with c | c
    · have z : Bd.arm u (N - t) = 0 := by
        change armF _ N H u (N - t) = 0
        exact ite_eq_right (by omega)
      have z' : F u ((s : ZMod g) + u) = 0 := by
        have := W.pad u (by omega) (s + u) (by omega) c.le
        rwa [Int.cast_add, Int.cast_natCast] at this
      rw [z, z', neg_zero]
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = s + u := ⟨(s + u).toNat, by omega⟩
    have cj : (j : ZMod g) = (s : ZMod g) + u := by
      rw [← Int.cast_natCast (R := ZMod g) j, hj, Int.cast_add, Int.cast_natCast]
    have priv : (j : ZMod g) ≠ 0 ∨ u ≠ H := by
      by_cases hu' : u = H
      swap
      · exact Or.inr hu'
      refine Or.inl fun c' => ?_
      rw [← Int.cast_natCast (R := ZMod g) j, hj, hu'] at c'
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 c'
      have := Int.le_of_dvd (by omega) h1
      omega
    rw [Bd.arm_skew (j := j) (by change N - t + j + H = N + u; omega), hBd,
      W.arms u (by omega) j (by omega) (by omega) priv, cj]
  -- the list at the closing positions
  have close : ∀ (z : ℤ) (Z : ℕ), (g : ℤ) ≤ z → z + T + g ≤ N → (Z : ℤ) = z + T →
      (z : ZMod g) = (y : ZMod g) → ∀ u < g - T + 1, (u ≠ H ∨ (y : ZMod g) + T ≠ 0) →
        Bd.arm u (N - Z) = -F u ((y : ZMod g) + T - H + u) := by
    intro z Z z1 z2 hZ cz u hu off
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = z + T - H + u := ⟨(z + T - H + u).toNat, by omega⟩
    have cj : (j : ZMod g) = (y : ZMod g) + T - H + u := by
      rw [← Int.cast_natCast (R := ZMod g) j, hj]
      push_cast
      rw [cz]
    have priv : (j : ZMod g) ≠ 0 ∨ u ≠ H := by
      by_cases hu' : u = H
      swap
      · exact Or.inr hu'
      refine Or.inl fun c' => off.elim (fun q => q hu') fun q => q ?_
      rwa [cj, hu', sub_add_cancel] at c'
    rw [Bd.arm_skew (j := j) (by change N - Z + j + H = N + u; omega), hBd,
      W.arms u (by omega) j (by omega) (by omega) priv, cj]
  have big : ∀ (x j : ℤ), x + g < j → Bd.ent x j = 0 := fun x j hj => ent_zero W hj
  -- at a closing position on `g` the entries read by the exceptional list agree
  have exc : ∀ u : ℕ, u = H → (y : ZMod g) + T = 0 →
      Bd.ent ((t : ℤ) - T - u) t = Bd.ent I' ((J' : ℤ) + t - H + u) ∧
        entry h hreach (T + u) (y + s) = entry h hreach (T + u) (y' + s) := by
    rintro u rfl hc
    obtain ⟨e1, e2⟩ := stop.resolve_left (not_not.2 hc)
    refine ⟨?_, e2⟩
    have a : entry h hreach (T + u) (s - T) = Bd.ent ((t : ℤ) - T - u) t := by
      rw [entry, ← hBd]
      congr 1
      · omega
      · push_cast; omega
    have b : entry h hreach (T + u) (y' + s) = Bd.ent I' ((J' : ℤ) + t - u + u) := by
      rw [entry, ← hBd]
      congr 1
      · omega
      · push_cast; omega
    rw [← a, ← b, e1]
  have H0 := Bd.difference (x₁ := y) (x₂ := y') (T := T) (t := t) (I₁ := I) (I₂ := I')
    (J₁ := J) (J₂ := J') (U := N + H + 1) (by change (I : ℤ) = y + t - H; omega)
    (by change (I' : ℤ) = y' + t - H; omega) hJ hJ' (by change I ≤ N; omega)
    (by change I' ≤ N; omega) (by change J ≤ N; omega) (by change J' ≤ N; omega) (by omega)
    (by change t ≤ N; omega) (by change H + N < N + H + 1; omega)
    (h.board_deriv_congr hreach (h.xM_translate hreach (t := t) (T := T) (x₁ := y) (x₂ := y')
      (by omega) (by omega) hJ hJ' (by omega) (by omega) fun htT => by
        change Bd.arm (t - T) I = Bd.arm (t - T) I'
        rw [(armI (t - T) (by omega)).1, (armI (t - T) (by omega)).2]))
    (by
      rcases le_or_gt T H with c | c
      · change quadPart (h.board H hreach).X I (N - J) (N - t)
          = quadPart (h.board H hreach).X I' (N - J') (N - t)
        rw [quad_eq W hHg hT1 c s1 s2 iy ht hI hJ, quad_eq W hHg hT1 c s1 s2 iy' ht hI' hJ', ← e]
      have quad : ∀ (I J : ℕ) (z : ℤ), (I : ℤ) = z + s → (J : ℤ) = z + T → I ≤ N → J ≤ N →
          quadPart Bd.X I (N - J) (N - t) = 0 := by
        intro I J z hI hJ h1 h2
        refine Bd.quadPart_eq_zero ?_
        change I + (N - J) + (N - t) + 2 * H < 2 * N
        omega
      exact (quad I J y hI hJ (by omega) (by omega)).trans
        (quad I' J' y' hI' hJ' (by omega) (by omega)).symm)
    (fun u hu => by
      change (Bd.arm u I - Bd.arm u I') * (_ - Bd.ent ((N : ℤ) - t) ((N : ℤ) - t + T + u)) = 0
      by_cases c : u < g - T + 1
      · rw [(armI u (by omega)).1, (armI u (by omega)).2, sub_self, zero_mul]
      rw [big (y' - u) J' (by omega), big ((N : ℤ) - t) _ (by omega), sub_self, mul_zero])
    (fun u hu => by
      change (Bd.arm u (N - J) - Bd.arm u (N - J'))
        * (Bd.ent ((t : ℤ) - T - u) t - Bd.ent I' ((J' : ℤ) + t - H + u)) = 0
      by_cases c : u < g - T + 1
      · by_cases ex : u = H ∧ (y : ZMod g) + T = 0
        · rw [(exc u ex.1 ex.2).1, sub_self, mul_zero]
        have off : u ≠ H ∨ (y : ZMod g) + T ≠ 0 := not_and_or.1 ex
        rw [close y J (by omega) (by omega) hJ rfl u c off,
          close y' J' (by omega) (by omega) hJ' e.symm u c off, sub_self, zero_mul]
      rw [big ((t : ℤ) - T - u) t (by omega), big (I' : ℤ) _ (by omega), sub_self, mul_zero])
  have term : ∀ u : ℕ, u < g - T + 1 →
      (Bd.arm u I + Bd.arm u (Bd.l - t)) * (Bd.ent (y - u) J - Bd.ent (y' - u) J')
        - (Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - t))
          * (Bd.ent I ((J : ℤ) + t - Bd.e + u) - Bd.ent I' ((J' : ℤ) + t - Bd.e + u))
      = (F u ((y : ZMod g) + s) - F u (s + u))
          * (entry h hreach (T + u) (y - u) - entry h hreach (T + u) (y' - u))
        + (F u ((y : ZMod g) + T - H + u) + F u (s + u))
          * (entry h hreach (T + u) (y + s) - entry h hreach (T + u) (y' + s)) := by
    intro u hu
    change (Bd.arm u I + Bd.arm u (N - t)) * (Bd.ent (y - u) J - Bd.ent (y' - u) J')
        - (Bd.arm u (N - J) + Bd.arm u (N - t))
          * (Bd.ent I ((J : ℤ) + t - H + u) - Bd.ent I' ((J' : ℤ) + t - H + u)) = _
    rw [(armI u (by omega)).1, col u hu]
    have e1 : ∀ z : ℤ, entry h hreach (T + u) (z - u) = Bd.ent (z - u) (z + T) := fun z => by
      rw [entry, ← hBd]
      congr 1
      push_cast
      ring
    have e2 : ∀ z : ℤ, entry h hreach (T + u) (z + s) = Bd.ent (z + s) (z + T + s + u) := fun z => by
      rw [entry, ← hBd]
      congr 1
      push_cast
      ring
    have m1 : Bd.ent (y - u) J - Bd.ent (y' - u) J'
        = entry h hreach (T + u) (y - u) - entry h hreach (T + u) (y' - u) := by
      rw [e1, e1, ← hJ, ← hJ']
    have m2 : Bd.ent I ((J : ℤ) + t - H + u) - Bd.ent I' ((J' : ℤ) + t - H + u)
        = entry h hreach (T + u) (y + s) - entry h hreach (T + u) (y' + s) := by
      rw [e2, e2, ← hJ, ← hJ', hI, hI', show (J : ℤ) + t - H + u = J + s + u by omega,
        show (J' : ℤ) + t - H + u = J' + s + u by omega]
    rw [m1, m2]
    by_cases ex : u = H ∧ (y : ZMod g) + T = 0
    · rw [(exc u ex.1 ex.2).2, sub_self]
      ring
    rw [close y J (by omega) (by omega) hJ rfl u hu (not_and_or.1 ex)]
    ring
  have cut : ∑ u ∈ range (N + H + 1),
        ((Bd.arm u I + Bd.arm u (Bd.l - t)) * (Bd.ent (y - u) J - Bd.ent (y' - u) J')
          - (Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - t))
            * (Bd.ent I ((J : ℤ) + t - Bd.e + u) - Bd.ent I' ((J' : ℤ) + t - Bd.e + u)))
      = ∑ u ∈ range (g - T + 1),
        ((Bd.arm u I + Bd.arm u (Bd.l - t)) * (Bd.ent (y - u) J - Bd.ent (y' - u) J')
          - (Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - t))
            * (Bd.ent I ((J : ℤ) + t - Bd.e + u) - Bd.ent I' ((J' : ℤ) + t - Bd.e + u))) := by
    refine (sum_subset (range_mono (by omega)) fun u _ hu => ?_).symm
    rw [mem_range] at hu
    change _ * (Bd.ent (y - u) J - Bd.ent (y' - u) J')
      - _ * (Bd.ent I ((J : ℤ) + t - H + u) - Bd.ent I' ((J' : ℤ) + t - H + u)) = 0
    rw [big (y - u) J (by omega), big (y' - u) J' (by omega), big (I : ℤ) _ (by omega),
      big (I' : ℤ) _ (by omega), sub_self, mul_zero, mul_zero, sub_zero]
  rw [cut, sum_congr rfl fun u hu => term u (mem_range.1 hu), sum_add_distrib] at H0
  exact H0

variable (hdg : d ∣ g)

/-- **`Window` from two words.**  `eq:transfer-difference` is proved; `eq:transfer-contact` is
assumed. -/
theorem window_of_words (W : WordLists h hreach F) (hHg : H < g) (hN : (N : ZMod g) = 0)
    (contact : ∀ (T : ℕ) (y y' s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
      Inner g N T y → Inner g N T y' → (y : ZMod g) = (y' : ZMod g) → (y : ZMod g) ≠ 0 →
      (y : ZMod g) + s ≠ 0 → (y : ZMod g) + T = 0 →
      (∀ T', T < T' → T' ≤ g → Same hdg N (entry h hreach) T') →
      wsum1 F (entry h hreach) T y y' s = 0) :
    Window hdg H N F (entry h hreach) :=
  ⟨fun _ _ _ _ h1 h2 h3 h4 iy iy' e _ xs xT =>
    difference_of_words W hHg h1 h2 h3 h4 (by unfold Inner at iy; omega)
      (by unfold Inner at iy'; omega) e hN xs (Or.inl xT), contact⟩

omit [NeZero g] in
/-- The entries of the turned pair are the turned entries. -/
theorem entry_rot (T : ℕ) (y : ℤ) :
    entry h.rot (reach_rot hreach) T y = turn N (entry h hreach) T y := by
  change (h.rot.board H (reach_rot hreach)).ent y (y + T)
    = (h.board H hreach).ent (N - y - T) (N - y - T + T)
  rw [ent_board_rot, show (N : ℤ) - y - T + T = N - y by ring,
    show (N : ℤ) - (y + T) = N - y - T by ring]

omit [NeZero g] in
/-- The turned pair has the negated profiles. -/
theorem WordLists.rot (W : WordLists h hreach F) :
    WordLists h.rot (reach_rot hreach) (fun u z => -F u z) where
  large T y hT hy := by
    rw [entry_rot]
    exact W.large T _ hT (valid_turn hy)
  arms u hu i h1 h2 h3 := by
    have : (h.rot.board H (reach_rot hreach)).arm u i = -(h.board H hreach).arm u i := by
      change armF (SkewExistenceAyb.ent h.rot.xM) N H u i
        = -armF (SkewExistenceAyb.ent h.xM) N H u i
      unfold armF
      split_ifs
      · exact h.ent_rot _ _
      · exact neg_zero.symm
    rw [this, W.arms u hu i h1 h2 h3]
  pad u hu z h1 h2 := by rw [W.pad u hu z h1 h2, neg_zero]
  refl u hu z := by rw [W.refl u hu z]

omit [NeZero g] in
/-- The transfer equations are linear in the profiles, so the sign is immaterial. -/
theorem window_neg (hdg : d ∣ g) {c : ℕ → ℤ → HField} (E : Window hdg H N (fun u z => -F u z) c) :
    Window hdg H N F c := by
  have e1 : ∀ T y y' s, wsum1 (fun u z => -F u z) c T y y' s = -wsum1 F c T y y' s := by
    intro T y y' s
    unfold wsum1
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  have e2 : ∀ T y y' s, wsum2 H (fun u z => -F u z) c T y y' s = -wsum2 H F c T y y' s := by
    intro T y y' s
    unfold wsum2
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  constructor
  · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
    have := E.difference T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT
    rwa [e1, e2, ← neg_add, neg_eq_zero] at this
  · intro T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT hi
    have := E.contact T y y' s h1 h2 h3 h4 iy iy' e x0 xs xT hi
    rwa [e1, neg_eq_zero] at this

/-- **`P(g)` for two words.**  From the lists of the pair, the reaches `T ≤ H` and the contact
identity for both headings, the placement lemma, the idempotence relation at `H = 0` and the chain
of growth steps from `d` to `g`, two placements of an interval of reach at most `g` with an
endpoint off `g` have the same individual entry. -/
theorem reading_of_words [NeZero d] (W : WordLists h hreach F) (hdg : d ∣ g)
    (B₀ : ZMod d → HField) (hHd : H < d)
    (hF0 : ∀ z, F 0 z = B₀ (ZMod.castHom hdg (ZMod d) z))
    (hodd : ∀ i, B₀ (-H - i) = -B₀ i) (hblank : ∀ k ≤ H, B₀ (-(k : ZMod d)) = 0)
    (hper : ∀ s, (∀ j, B₀ (j + s) = B₀ j) → s = 0) (hN : (N : ZMod g) = 0)
    (E : Window hdg H N F (entry h hreach))
    (E' : Window hdg H N (fun u z => -F u z) (entry h.rot (reach_rot hreach)))
    (hmove : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Inner g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ entry h hreach T z = entry h hreach T y)
    (hmirror : ∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Mirror g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ entry h hreach T z = entry h hreach T y)
    (idem : H = 0 → ∀ T, 1 ≤ T → T ≤ g →
      (∀ T', T < T' → T' ≤ g → Same hdg N (entry h hreach) T') →
      ∀ y y' : ℤ, Inner g N T y → Inner g N T y' → (y : ZMod g) = (y' : ZMod g) →
        ZMod.castHom hdg (ZMod d) (y : ZMod g) ≠ 0 →
        ZMod.castHom hdg (ZMod d) (y : ZMod g) + T ≠ 0 →
        (B₀ (ZMod.castHom hdg (ZMod d) (y : ZMod g))
          + B₀ (ZMod.castHom hdg (ZMod d) (y : ZMod g) + T))
            * (entry h hreach T y - entry h hreach T y') = 0)
    (n : ℕ) (δ : ℕ → ℕ) (δ0 : δ 0 = d) (δn : δ n = g) (hδ : ∀ i ≤ n, δ i ∣ g)
    (step : ∀ i < n, δ i ∣ δ (i + 1))
    (per : ∀ i (hi : i < n), ∀ s < δ i, ∀ z w : ZMod g,
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
      (s ≠ H ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → F s (z + w) = F s z)
    (grow : ∀ i (hi : i < n), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
      (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
        (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ H) → F s (z + w) = F s z) →
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0) :
    ∀ T, 1 ≤ T → T ≤ g → Same (dvd_refl g) N (entry h hreach) T := by
  have turned : entry h.rot (reach_rot hreach) = turn N (entry h hreach) := by
    funext T y
    exact entry_rot T y
  exact wzero_off_g hdg B₀ hHd hF0 hodd hblank hper W.refl hN E (window_neg hdg (turned ▸ E'))
    hmove hmirror idem n δ δ0 δn hδ step per grow

end SkewExistenceAyb.FullDiagonal

namespace SkewExistenceAyb.Coequal

open SkewGluing Matrix

variable {A B : Diagram} {N : ℕ}

/-- **Compensated idempotence** (`subsec:full-read`): with `C = C_A`, `X = C_B - C_A` and
`M = H_W M_{H}`, the two projections give `C M X + X M C + X M X = -X`. -/
theorem compensated_idempotence (h : Coequal A B N) :
    let C := cM h.left h.span_left
    let M := hankelW N (wS h.left) * toep N hS
    C * M * h.xM + h.xM * M * C + h.xM * M * h.xM = -h.xM := by
  intro C M
  set Hw := hankelW N (wS h.left) with hHw
  set Hi := hankelInv N (wS h.left) with hHi
  have inv : Hw * Hi = 1 := mul_eq_one_comm.1 (hankelInv_mul (constantCoeff_wS h.left))
  have qL : qM h.left h.span_left = C * Hw := by
    change _ = qM h.left h.span_left * Hi * Hw
    rw [Matrix.mul_assoc, hHi, hHw, hankelInv_mul (constantCoeff_wS h.left), Matrix.mul_one]
  have qR : qM h.right h.span_right = C * Hw + h.xM * Hw := by
    rw [h.xM_mul_hankelW, dQ, qL]
    abel
  have eL := qM_toep_qM h.left h.span_left
  have eR := qM_toep_qM h.right h.span_right
  rw [qR] at eR
  rw [qL] at eL
  have key : (C * M * h.xM + h.xM * M * C + h.xM * M * h.xM) * Hw = -h.xM * Hw := by
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc] at eR eL ⊢
    rw [eL, neg_add] at eR
    linear_combination (norm := abel) eR
  have := congrArg (· * Hi) key
  simpa only [Matrix.mul_assoc, inv, Matrix.mul_one] using this

end SkewExistenceAyb.Coequal
