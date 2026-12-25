/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Family
import SkewExistenceAyb.Slab.Window.Row

/-!
# Rows with separate placements on the two headings, on windows

`lem:short-slab` places a slab separately on each heading.  Here the straight rows of a member of
the family are read in one pair of domains and the turned rows in another, each with its own
position.  Both only need the following slab of their heading.

* `orient_rows`: the rows of one heading at one corner, the coefficients being differences of the
  two domains at entries after the window starts.
* `subtracted_of_placements`: `FamilyRows` from the two headings.
* `short_slab_of_placed_family`: the descent.
-/

namespace SkewExistenceAyb.Slab.Window

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix

variable {α : Type*} {n b c d e D D' : ℕ}

/-- The difference of two domains at the positions `p + 1 + i`, `p + 1 + j` and `p' + 1 + i`,
`p' + 1 + j`. -/
noncomputable def diffB (B B' : Board HField) (p p' : ℕ) (i j : ℤ) : HField :=
  B.ent ((p : ℤ) + 1 + i) ((p : ℤ) + 1 + j) - B'.ent ((p' : ℤ) + 1 + i) ((p' : ℤ) + 1 + j)

/-- **The rows of one heading** at the corner `x` of the window: the second coefficients are
differences of the two domains at entries after the window starts, within one slab after it. -/
theorem orient_rows [NeZero b] {F G F' G' : Diagram} {l l' p p' M₀ M₀' : ℕ}
    {h : Coequal F G l} {h' : Coequal F' G' l'}
    {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
    {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}
    {Q : ℕ → ZMod b → HField} (hQ : SlabLists b d c e Q)
    (S : SlabDomains h h' hreach hreach' b c D n p p' M₀ M₀' Q)
    (c0 : 0 < c) (hcb : c < b) (heD : e < D) (hcD : c < D) (hDb : D ∣ b) (hD2 : D < b)
    (hn : n + c + 1 = b)
    (blankI : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    (phase : ((p + 1 : ℕ) : ZMod b) = (c + 1 : ℕ)) (phase' : ((p' + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    {x k : ℕ} (hx : x + c < n) (dx : D ∣ c + 1 + x) (hk : k < D) :
    ∃ M : ℕ → ZMod b → HField,
      (∀ u ≤ k, ∀ s : ZMod b, M u s ≠ 0 → ∃ i : ℕ, i < n + b ∧
        (i : ZMod b) = s + k + x ∧
        (((p : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0 ∧
        c < i + (c - k + u) + D ∧ (k ≤ c + u ∨ k - c - u ≤ i) ∧
        M u s = diffB (h.board e hreach) (h'.board e hreach') p p' i ((i : ℤ) + c - k + u)) ∧
      ∀ s : ZMod b, s + ((c + 1 + x : ℕ) : ZMod b) + k ≠ 0 →
        (∀ j, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b)) →
        0 = ∑ u ∈ range (k + 1),
          (diffB (h.board e hreach) (h'.board e hreach') p p' ((x : ℤ) + k - u) ((x : ℤ) + c)
              * (Q u (s + (((c + 1 + x : ℕ) : ZMod b) + k - u)) - Q u s)
            + M u s * (Q u (((c + 1 + x : ℕ) : ZMod b) + c - e) + Q u s)) := by
  classical
  have hb : 0 < b := by omega
  have hDle : D ≤ x + c + 1 := by
    have := Nat.le_of_dvd (by omega) dx
    omega
  have h2 : 2 * D ≤ b := by
    obtain ⟨z, hz⟩ := hDb
    have : 2 ≤ z := by
      by_contra c'
      have : z = 0 ∨ z = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have := Nat.mul_le_mul_left D this
    omega
  set X : ZMod b := ((c + 1 + x : ℕ) : ZMod b) with hXdef
  have Xb : c + 1 + x + k < b := by
    have := Nat.le_of_dvd (show 0 < b - (c + 1 + x) by omega) (Nat.dvd_sub hDb dx)
    omega
  have hX : ((p + 1 + x : ℕ) : ZMod b) = X := by
    rw [hXdef, Nat.cast_add, phase, Nat.cast_add (c + 1)]
  have hX' : ((p' + 1 + x : ℕ) : ZMod b) = X := by
    rw [hXdef, Nat.cast_add, phase', Nat.cast_add (c + 1)]
  set arc : ZMod b → Prop := fun s => s + X + k ≠ 0 ∧
    ∀ j, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b) with harc
  have row : ∀ s, arc s → _ := fun s hs =>
    row_at (x := x) (k := k) (X := X) (s := s) hQ S c0 hcb heD (by omega) blankI hx hk
      hX hX' (X₀ := c + 1 + x) rfl (by omega) Xb (by omega) le_rfl hs.1 hs.2
  set τ : (s : ZMod b) → arc s → ℕ := fun s hs => (row s hs).choose with hτ
  set Δ : ℤ → ℤ → HField := diffB (h.board e hreach) (h'.board e hreach') p p' with hΔ
  set M : ℕ → ZMod b → HField := fun u s => if hs : arc s then
      Δ ((x : ℤ) + k + τ s hs - e) ((x : ℤ) + k + τ s hs - e + c - k + u) else 0 with hM
  refine ⟨M, fun u hu s ne => ?_, fun s hs0 hs1 => ?_⟩
  · by_cases hs : arc s
    swap
    · exact absurd (dite_eq_right hs) ne
    have em : M u s = Δ ((x : ℤ) + k + τ s hs - e) ((x : ℤ) + k + τ s hs - e + c - k + u) :=
      dite_eq_left hs
    have tres : (τ s hs : ZMod b) = s + e := (row s hs).choose_spec.1
    have tb : τ s hs + k < b + c := (row s hs).choose_spec.2.1
    have te : min c e ≤ τ s hs := (row s hs).choose_spec.2.2.1
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i + e = x + k + τ s hs := ⟨x + k + τ s hs - e, by omega⟩
    have ei : ((x : ℤ) + k + τ s hs - e) = i := by omega
    have ires : (i : ZMod b) = s + k + x := by
      have := congrArg (Nat.cast : ℕ → ZMod b) hi
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, tres] at this
      linear_combination this
    refine ⟨i, by omega, ires, ?_, by omega, by omega, by rw [em, ei]⟩
    have e1 : (((p : ℤ) + 1 + i : ℤ) : ZMod b) = s + X + k := by
      have h0 := hX
      push_cast at h0 ⊢
      rw [ires]
      linear_combination h0
    rw [e1]
    exact hs.1
  · have hs : arc s := ⟨hs0, hs1⟩
    have H := (row s hs).choose_spec.2.2.2
    refine H.trans (sum_congr rfl fun u hu => ?_)
    have em : M u s = Δ ((x : ℤ) + k + τ s hs - e) ((x : ℤ) + k + τ s hs - e + c - k + u) :=
      dite_eq_left hs
    rw [em]
    rfl

section

variable {A A' B B' : α → Diagram} {l l' m m' p p' q q' N N' K K' : α → ℕ}
  {h : ∀ a, Coequal (A a) (A' a) (l a)} {h' : ∀ a, Coequal (B a) (B' a) (l' a)}
  {hreach : ∀ a i j, i + j + e < l a → SkewExistenceAyb.ent (h a).xM i j = 0}
  {hreach' : ∀ a i j, i + j + e < l' a → SkewExistenceAyb.ent (h' a).xM i j = 0}
  {C C' E E' : α → Diagram} {g : ∀ a, Coequal (C a) (C' a) (m a)}
  {g' : ∀ a, Coequal (E a) (E' a) (m' a)}
  {greach : ∀ a i j, i + j + e < m a → SkewExistenceAyb.ent (g a).xM i j = 0}
  {greach' : ∀ a i j, i + j + e < m' a → SkewExistenceAyb.ent (g' a).xM i j = 0}

/-- **`FamilyRows` from the two placements** of the member `a₀`. -/
theorem subtracted_of_placements [NeZero b] {Q : ℕ → ZMod b → HField}
    (hQ : SlabLists b d c e Q) (w : ∀ a, Window (h a).left (h a).span_left (p a) n)
    (w' : ∀ a, Window (h' a).left (h' a).span_left (p' a) n) (a₀ : α)
    (S : SlabDomains (h a₀) (h' a₀) (hreach a₀) (hreach' a₀) b c D n (p a₀) (p' a₀) (N a₀) (N'
        a₀) Q)
    (T : SlabDomains (g a₀) (g' a₀) (greach a₀) (greach' a₀) b c D n (q a₀) (q' a₀) (K a₀)
      (K' a₀) fun u s => -Q u s)
    (c0 : 0 < c) (hcb : c < b) (heD : e < D) (hcD : c < D) (hDb : D ∣ b) (hD2 : D < b)
    (hn : n + c + 1 = b)
    (blankI : ∀ u < b, ∀ v : ℕ, u < v → v + c ≤ e → Q u (-(v : ZMod b)) = 0)
    (phase : ((p a₀ + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (phase' : ((p' a₀ + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (tphase : ((q a₀ + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (tphase' : ((q' a₀ + 1 : ℕ) : ZMod b) = (c + 1 : ℕ))
    (turn : ∀ (v : Window (g a₀).left (g a₀).span_left (q a₀) n) (x y : Fin n),
      wK v x y = wK (w a₀) ⟨n - 1 - y.val, by omega⟩ ⟨n - 1 - x.val, by omega⟩)
    (turn' : ∀ (v : Window (g' a₀).left (g' a₀).span_left (q' a₀) n) (x y : Fin n),
      wK v x y = wK (w' a₀) ⟨n - 1 - y.val, by omega⟩ ⟨n - 1 - x.val, by omega⟩)
    (tw : Window (g a₀).left (g a₀).span_left (q a₀) n)
    (tw' : Window (g' a₀).left (g' a₀).span_left (q' a₀) n)
    (outside : ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → i < n + b → (c : ℤ) - D < j - i → j - i ≤ c →
      ¬(i < n ∧ j < n) → (((p a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0 →
      diffB ((h a₀).board e (hreach a₀)) ((h' a₀).board e (hreach' a₀)) (p a₀) (p' a₀) i j ≠ 0 →
      ∃ (a : α) (I J : Fin n) (s : ℤ), (I : ℤ) = i - s * b ∧ (J : ℤ) = j - s * b ∧
        diffB ((h a₀).board e (hreach a₀)) ((h' a₀).board e (hreach' a₀)) (p a₀) (p' a₀) i j
          = (wK (w a) - wK (w' a)) I J)
    (toutside : ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → i < n + b → (c : ℤ) - D < j - i → j - i ≤ c →
      ¬(i < n ∧ j < n) → (((q a₀ : ℤ) + 1 + i : ℤ) : ZMod b) ≠ 0 →
      diffB ((g a₀).board e (greach a₀)) ((g' a₀).board e (greach' a₀)) (q a₀) (q' a₀) i j ≠ 0 →
      ∃ (a : α) (I J : Fin n) (s : ℤ), (I : ℤ) = n - 1 - (j - s * b) ∧
        (J : ℤ) = n - 1 - (i - s * b) ∧
        diffB ((g a₀).board e (greach a₀)) ((g' a₀).board e (greach' a₀)) (q a₀) (q' a₀) i j
          = (wK (w a) - wK (w' a)) I J) :
    FamilyRows e D' Q w w' d c (c + 1) D a₀ := by
  classical
  have hb : 0 < b := by omega
  have hcD' : c % D = c := Nat.mod_eq_of_lt hcD
  set Δ := diffB ((h a₀).board e (hreach a₀)) ((h' a₀).board e (hreach' a₀)) (p a₀) (p' a₀) with hΔ
  set Θ := diffB ((g a₀).board e (greach a₀)) ((g' a₀).board e (greach' a₀)) (q a₀) (q' a₀) with hΘ
  -- inside the windows both are window differences
  have inwin : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
      Δ i j = (wK (w a₀) - wK (w' a₀)) ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro i j hi hj
    rw [Matrix.sub_apply,
      ← board_ent_window (e := e) (hreach := hreach a₀) (w a₀) ⟨i, hi⟩ ⟨j, hj⟩,
      ← board_ent_window (e := e) (hreach := hreach' a₀) (w' a₀) ⟨i, hi⟩ ⟨j, hj⟩]
    rfl
  have tinwin : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
      Θ i j = (wK (w a₀) - wK (w' a₀)) ⟨n - 1 - j, by omega⟩ ⟨n - 1 - i, by omega⟩ := by
    intro i j hi hj
    rw [Matrix.sub_apply, ← turn tw ⟨i, hi⟩ ⟨j, hj⟩, ← turn' tw' ⟨i, hi⟩ ⟨j, hj⟩,
      ← board_ent_window (e := e) (hreach := greach a₀) tw ⟨i, hi⟩ ⟨j, hj⟩,
      ← board_ent_window (e := e) (hreach := greach' a₀) tw' ⟨i, hi⟩ ⟨j, hj⟩]
    rfl
  set π : ZMod b →+* ZMod D := ZMod.castHom hDb (ZMod D) with hπ
  have hπv : ∀ v : ZMod b, ((v.val : ℕ) : ZMod D) = π v := fun v => by
    rw [hπ, ZMod.castHom_apply, ZMod.natCast_val]
  intro i hi k hk0 hkD
  have corner : ∀ x : Corner n c d (c + 1), (i = Sum.inl x ∨ i = Sum.inr x) →
      D ∣ c + 1 + x.1.val := by
    rintro x (e' | e') <;> rw [e'] at hi
    · exact hi
    · have h1 : D ∣ b - (c + 1 + x.1.val) := hi
      have := x.2.2
      have h2 := Nat.dvd_sub hDb h1
      rwa [show b - (b - (c + 1 + x.1.val)) = c + 1 + x.1.val by omega] at h2
  set z : ℕ → HField := fun u => if u ≤ k then famResp (w a₀) (w' a₀) i (k - u) else 0 with hz
  have main : ∃ M : ℕ → ZMod b → HField,
      (∀ u ≤ k, ∀ s : ZMod b, M u s ≠ 0 → ∃ (a : α) (I J : Fin n),
        M u s = (wK (w a) - wK (w' a)) I J ∧ J.val + (k - u) = I.val + c ∧
        Placed (c + 1) c D (((s + (k : ZMod b)).val : ℕ) : ZMod D) i I J) ∧
      ∀ s : ZMod b, s + (famCol b i : ZMod b) + k ≠ 0 →
        (∀ j, j + max 1 (c - e) ≤ k → s ≠ (((c : ℤ) - e - k + j : ℤ) : ZMod b)) →
        0 = ∑ u ∈ range (k + 1), (z u * (Q u (s + ((famCol b i : ZMod b) + k - u)) - Q u s)
          + M u s * (Q u ((famCol b i : ZMod b) + c - e) + Q u s)) := by
    rcases i with x | x
    · have dx := corner x (Or.inl rfl)
      have xc := x.2.2
      obtain ⟨M, hM, hrow⟩ := orient_rows (x := x.1.val) (k := k) hQ S c0 hcb heD hcD hDb hD2 hn
        blankI phase phase' xc dx hkD
      refine ⟨M, fun u hu s ne => ?_, fun s hs0 hs1 => ?_⟩
      · obtain ⟨i, ib, ires, row0, lo, lo', em⟩ := hM u hu s ne
        change M u s = Δ i ((i : ℤ) + c - k + u) at em
        rw [em] at ne ⊢
        have locate : ∃ (a : α) (I J : Fin n) (t : ℤ), (I : ℤ) = i - t * b ∧
            (J : ℤ) = ((i : ℤ) + c - k + u) - t * b ∧
            Δ i ((i : ℤ) + c - k + u) = (wK (w a) - wK (w' a)) I J := by
          obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (i : ℤ) + c - k + u :=
            ⟨((i : ℤ) + c - k + u).toNat, by omega⟩
          by_cases inw : i < n ∧ j < n
          · refine ⟨a₀, ⟨i, inw.1⟩, ⟨j, inw.2⟩, 0, by simp, by simp [← hj], ?_⟩
            rw [← hj]
            exact inwin i j inw.1 inw.2
          exact outside _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun c' => inw ⟨by omega, by omega⟩) row0 ne
        obtain ⟨a, I, J, t, hI, hJ, hZ⟩ := locate
        refine ⟨a, I, J, hZ, by omega, ?_⟩
        change ((I.val + (c + 1) : ℕ) : ZMod D) = _
        rw [hπv]
        have e1 : ((I.val + (c + 1) : ℕ) : ZMod b)
            = s + k + ((c + 1 + x.1.val : ℕ) : ZMod b) := by
          have e0 : ((I.val + (c + 1) : ℕ) : ℤ) = (i : ℤ) - t * b + (c + 1) := by
            push_cast
            omega
          have := congrArg (Int.cast : ℤ → ZMod b) e0
          push_cast at this ⊢
          rw [this, ires, ZMod.natCast_self]
          ring
        have := congrArg π e1
        rw [map_natCast, map_add, map_natCast] at this
        rw [this, (ZMod.natCast_eq_zero_iff _ _).2 dx, add_zero]
      · refine (hrow s hs0 hs1).trans (sum_congr rfl fun u hu => ?_)
        have uk : u ≤ k := by have := mem_range.1 hu; omega
        have xj : x.1.val + (k - u) < n := by
          have := Nat.le_of_dvd (show 0 < b - (c + 1 + x.1.val) by omega) (Nat.dvd_sub hDb dx)
          omega
        have ez : z u = Δ ((x.1.val : ℤ) + k - u) ((x.1.val : ℤ) + c) := by
          have e1 : (x.1.val : ℤ) + k - u = ((x.1.val + (k - u) : ℕ) : ℤ) := by omega
          have e2 : (x.1.val : ℤ) + c = ((x.1.val + c : ℕ) : ℤ) := by omega
          rw [e1, e2, inwin _ _ xj xc]
          have : z u = diffAt (w a₀) (w' a₀) (x.1.val + (k - u)) (x.1.val + c) := ite_eq_left uk
          rw [this]
          exact diffAt_val (w a₀) (w' a₀) ⟨_, xj⟩ ⟨_, xc⟩
        rw [ez]
        rfl
    · have dx := corner x (Or.inr rfl)
      have xc := x.2.2
      have Xd : D ≤ c + 1 + x.1.val := Nat.le_of_dvd (by omega) dx
      have Xb : D ≤ b - (c + 1 + x.1.val) :=
        Nat.le_of_dvd (by omega) (Nat.dvd_sub hDb dx)
      set x' := n - 1 - x.1.val - c with hx'
      have x'c : x' + c < n := by omega
      have eX : c + 1 + x' = b - (c + 1 + x.1.val) := by omega
      have dx' : D ∣ c + 1 + x' := eX ▸ Nat.dvd_sub hDb dx
      obtain ⟨M, hM, hrow⟩ := orient_rows (x := x') (k := k) hQ.neg T c0 hcb heD hcD hDb hD2 hn
        (fun u hu v h1 h2 => by rw [blankI u hu v h1 h2, neg_zero]) tphase tphase'
        x'c dx' hkD
      refine ⟨M, fun u hu s ne => ?_, fun s hs0 hs1 => ?_⟩
      · obtain ⟨i, ib, ires, row0, lo, lo', em⟩ := hM u hu s ne
        change M u s = Θ i ((i : ℤ) + c - k + u) at em
        rw [em] at ne ⊢
        have locate : ∃ (a : α) (I J : Fin n) (t : ℤ),
            (I : ℤ) = n - 1 - (((i : ℤ) + c - k + u) - t * b) ∧
            (J : ℤ) = n - 1 - (i - t * b) ∧
            Θ i ((i : ℤ) + c - k + u) = (wK (w a) - wK (w' a)) I J := by
          obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (i : ℤ) + c - k + u :=
            ⟨((i : ℤ) + c - k + u).toNat, by omega⟩
          by_cases inw : i < n ∧ j < n
          · refine ⟨a₀, ⟨n - 1 - j, by omega⟩, ⟨n - 1 - i, by omega⟩, 0, ?_, ?_, ?_⟩
            · change (((n - 1 - j : ℕ)) : ℤ) = _
              omega
            · change (((n - 1 - i : ℕ)) : ℤ) = _
              omega
            rw [← hj]
            exact tinwin i j inw.1 inw.2
          exact toutside _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun c' => inw ⟨by omega, by omega⟩) row0 ne
        obtain ⟨a, I, J, t, hI, hJ, hZ⟩ := locate
        refine ⟨a, I, J, hZ, by omega, ?_⟩
        change ((J.val + (c + 1) : ℕ) : ZMod D) + _ = (c : ZMod D)
        rw [hπv]
        have e1 : ((J.val + (c + 1) : ℕ) : ZMod b) + (s + k)
            = c + ((c + 1 + x.1.val : ℕ) : ZMod b) := by
          have e0 : ((J.val + (c + 1) : ℕ) : ℤ) = (b : ℤ) - 1 - i + t * b := by
            push_cast
            omega
          have e3 : ((x' : ℕ) : ℤ) = (b : ℤ) - 2 - x.1.val - 2 * c := by omega
          have r' : (i : ZMod b) = s + k + ((x' : ℕ) : ℤ) := by
            rw [Int.cast_natCast]
            exact ires
          rw [e3] at r'
          have := congrArg (Int.cast : ℤ → ZMod b) e0
          push_cast at this r' ⊢
          rw [this, r', ZMod.natCast_self]
          ring
        have := congrArg π e1
        rw [map_add, map_add π (c : ZMod b), map_natCast, map_natCast, map_natCast] at this
        rw [this, (ZMod.natCast_eq_zero_iff _ _).2 dx, add_zero]
      · have eXz : ((c + 1 + x' : ℕ) : ZMod b) = ((b - (c + 1 + x.1.val) : ℕ) : ZMod b) := by
          rw [eX]
        change s + ((b - (c + 1 + x.1.val) : ℕ) : ZMod b) + k ≠ 0 at hs0
        rw [← eXz] at hs0
        refine (neg_eq_zero.2 (hrow s hs0 hs1).symm).symm.trans
          ((sum_neg_distrib _).symm.trans (sum_congr rfl fun u hu => ?_))
        have uk : u ≤ k := by have := mem_range.1 hu; omega
        have jc : k - u ≤ x.1.val + c := by omega
        have ez : z u = Θ ((x' : ℤ) + k - u) ((x' : ℤ) + c) := by
          have e1 : (x' : ℤ) + k - u = ((x' + (k - u) : ℕ) : ℤ) := by omega
          have e2 : (x' : ℤ) + c = ((x' + c : ℕ) : ℤ) := by omega
          have lt : x' + (k - u) < n := by omega
          rw [e1, e2, tinwin _ _ lt x'c]
          have zz : z u = famResp (w a₀) (w' a₀) (Sum.inr x) (k - u) := ite_eq_left uk
          have i1 : n - 1 - (x' + c) = x.1.val := by omega
          have i2 : n - 1 - (x' + (k - u)) = x.1.val + c - (k - u) := by omega
          rw [zz]
          change (if k - u ≤ x.1.val + c then
            diffAt (w a₀) (w' a₀) x.1.val (x.1.val + c - (k - u)) else 0) = _
          rw [ite_eq_left jc, ← i2, ← i1]
          exact diffAt_val (w a₀) (w' a₀) ⟨n - 1 - (x' + c), by omega⟩
            ⟨n - 1 - (x' + (k - u)), by omega⟩
        rw [ez]
        change _ = Θ ((x' : ℤ) + k - u) ((x' : ℤ) + c)
            * (Q u (s + (((b - (c + 1 + x.1.val) : ℕ) : ZMod b) + k - u)) - Q u s)
          + M u s * (Q u (((b - (c + 1 + x.1.val) : ℕ) : ZMod b) + c - e) + Q u s)
        rw [← eXz]
        change -(Θ ((x' : ℤ) + k - u) ((x' : ℤ) + c)
            * (-Q u (s + (((c + 1 + x' : ℕ) : ZMod b) + k - u)) - -Q u s)
          + M u s * (-Q u (((c + 1 + x' : ℕ) : ZMod b) + c - e) + -Q u s)) = _
        ring
  obtain ⟨M, hM, hrow⟩ := main
  refine ⟨max 1 (c - e), z, M, by rw [hcD']; omega, fun u hu => ite_eq_left hu,
    fun u _ hu ne => absurd (ite_eq_right (not_le.2 hu)) ne, hM, fun s hsH hs => ?_⟩
  rw [hcD'] at hs ⊢
  have hs0 : s + (famCol b i : ZMod b) + k ≠ 0 := fun zz => by
    refine hsH ?_
    have dX : D ∣ famCol b i := hi
    have XH : (famCol b i : ZMod b) ∈ H b D := by
      have := (mem_H (b := b) hDb (famCol b i : ℤ)).2 (by exact_mod_cast dX)
      rwa [Int.cast_natCast] at this
    have e : s + (k : ZMod b) = -(famCol b i : ZMod b) := by linear_combination zz
    rw [e]
    exact neg_mem XH
  rw [hrow s hs0 hs, sum_add_distrib]
  congr 1
  unfold firstSum
  have Db : D ≤ b := by omega
  refine sum_subset (range_mono (show k + 1 ≤ b by omega)) fun u _ hu => ?_
  rw [mem_range] at hu
  have z0 : z u = 0 := ite_eq_right (by omega)
  rw [z0, zero_mul]

end

end SkewExistenceAyb.Slab.Window
