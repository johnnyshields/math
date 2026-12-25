/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Window.Cuts
import SkewExistenceAyb.Slab.Rest

/-!
# The agreement away from a slab and its partner, from the initial slabs on

`straight_rest` for pairs of slabs before the last one, at rows and columns after the window
starts.  A row passing through a head ends at a column beyond that head, so the passage only uses
heads after the first.
-/

namespace SkewExistenceAyb.Slab.Window

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' m m' n e b c d D : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- The windows of one heading of the passage: from the last varying piece before the head to
the first one after it. -/
private lemma passage_windows {E : Diagram} (hE : IsConnectedSkew E) {L M gl t v₁ v₂ : ℕ}
    (hL : span E = L) (H : WCuts E L b c M) (hcb : c < b)
    (lo : ∀ j, j < M → IsCut E (j * b + v₂ + c) ∧ IsCut E (j * b + v₁ - 1))
    (hgl : gl + v₂ + c + 1 = b) (ht : t + c + 1 = v₁) (g s : ℕ) (g1 : 1 ≤ g)
    (gM : g < M) (es : s = (g - 1) * b + v₂ + c) (sgl : s + gl + 1 = g * b) :
    Window hE hL s (gl + (c + 1 + t)) ∧ Window hE hL s gl ∧ Window hE hL (s + 1 + gl + c) t := by
  have gM' := Nat.mul_le_mul_right b (show g + 1 ≤ M by omega)
  rw [Nat.add_mul, one_mul] at gM'
  have inside := H.room
  have c0 : IsCut E s := es ▸ (lo (g - 1) (by omega)).1
  have c1 : IsCut E (s + gl) := by
    have e : s + gl = g * b - 1 := by omega
    rw [e]
    exact H.before g g1 (by omega)
  have c2 : IsCut E (s + 1 + gl + c) := by
    have e : s + 1 + gl + c = g * b + c := by omega
    rw [e]
    exact H.after g (by omega) (by omega)
  have c3 : IsCut E (s + 1 + gl + c + t) := by
    have e : s + 1 + gl + c + t = g * b + v₁ - 1 := by omega
    rw [e]
    exact (lo g gM).2
  have c4 : IsCut E (s + (gl + (c + 1 + t))) := by
    have e : s + (gl + (c + 1 + t)) = s + 1 + gl + c + t := by omega
    rw [e]
    exact c3
  have l3 : s + 1 + gl + c + t < L := hL ▸ c3.1
  exact ⟨⟨by omega, sep_of_isCut _ _ c0, sep_of_isCut _ _ c4⟩,
    ⟨by omega, sep_of_isCut _ _ c0, sep_of_isCut _ _ c1⟩,
    ⟨by omega, sep_of_isCut _ _ c2, sep_of_isCut _ _ c3⟩⟩

/-- The entries of a window inside another window are entries of the latter. -/
private lemma wK_sub {L q p r o n : ℕ} {E E₀ : Diagram} {H : Coequal E E₀ L}
    {gr : ∀ i j, i + j + e < L → SkewExistenceAyb.ent H.xM i j = 0}
    (v : Window H.left H.span_left q r) (u : Window H.left H.span_left p n) (eq : q = p + o)
    (ho : o + r ≤ n) (x y : Fin r) :
    wK v x y = wK u ⟨o + x.val, by omega⟩ ⟨o + y.val, by omega⟩ := by
  rw [← board_ent_window (e := e) (hreach := gr) v x y,
    ← board_ent_window (e := e) (hreach := gr) u]
  subst eq
  congr 1 <;> (push_cast; ring)

/-! ## The agreement away from a slab and its partner -/

set_option maxHeartbeats 1600000 in
-- one case analysis over the positions, with many arithmetic side goals
/-- **The two words agree through the heads and across the cuts.**  `v₁ ≤ v₂` are residues
bounding the varying pieces; `vary` says that two complete slabs differ only at corners whose
residue lies between them. -/
theorem straight_rest {v₁ v₂ : ℕ} (hcb : c < b)
    (m2 : 2 ≤ m) (m2' : 2 ≤ m') (cuts : WCuts F l b c m) (cuts' : WCuts F' l' b c m')
    (units : CommonUnits h.left h'.left b) (cD : c < D)
    (D1 : D ≤ v₁) (v12 : v₁ ≤ v₂) (v2D : v₂ + D ≤ b)
    (low : ∀ j, j < m → IsCut F (j * b + v₂ + c) ∧ IsCut F (j * b + v₁ - 1))
    (low' : ∀ j, j < m' → IsCut F' (j * b + v₂ + c) ∧ IsCut F' (j * b + v₁ - 1))
    {j j' : ℕ} (hj3 : j + 2 ≤ m) (hj3' : j' + 2 ≤ m')
    (vary : ∀ k k', k < m → k' < m' → k = 0 ∨ k = j ∨ k = j + 1 → k' = 0 ∨ k' = j' ∨ k' = j' + 1 →
      ∀ (w : Window h.left h.span_left (k * b + c) (b - c - 1))
        (w' : Window h'.left h'.span_left (k' * b + c) (b - c - 1)) (x y : Fin (b - c - 1)),
        x ≤ y → wK w x y ≠ wK w' x y →
          y.val = x.val + c ∧ v₁ ≤ c + 1 + x.val ∧ c + 1 + x.val ≤ v₂)
    (bounds : HeadBounds F F (m * b + c) b c) (bounds' : HeadBounds F F' (m' * b + c) b c)
    {i k : ℤ} (i0 : 0 ≤ i) (k0 : 0 ≤ k) (i1 : i < (b - c - 1 : ℕ) + b) (ik : (c : ℤ) - D <
        k - i)
    (kc : k - i ≤ c) (row : (((i + c + 1 : ℤ)) : ZMod b) ≠ 0)
    (apart : ¬∃ q : ℤ, 0 ≤ i - q * b ∧ i - q * b < (b - c - 1 : ℕ) ∧ 0 ≤ k - q * b ∧
      k - q * b < (b - c - 1 : ℕ)) :
    (h.board e hreach).ent (((j * b + c : ℕ) : ℤ) + 1 + i) (((j * b + c : ℕ) : ℤ) + 1 + k)
      = (h'.board e hreach').ent (((j' * b + c : ℕ) : ℤ) + 1 + i)
        (((j' * b + c : ℕ) : ℤ) + 1 + k) := by
  have hb : 0 < b := by omega
  have inside := cuts.room
  have inside' := cuts'.room
  -- the two positions
  obtain ⟨P, hP⟩ : ∃ P : ℕ, (P : ℤ) = ((j * b + c : ℕ) : ℤ) + 1 + i :=
    ⟨(((j * b + c : ℕ) : ℤ) + 1 + i).toNat, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℤ) = ((j * b + c : ℕ) : ℤ) + 1 + k :=
    ⟨(((j * b + c : ℕ) : ℤ) + 1 + k).toNat, by push_cast; omega⟩
  obtain ⟨g, hg⟩ : ∃ g, g = P / b := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = P % b := ⟨_, rfl⟩
  have Pg : g * b + ρ = P := by
    rw [hg, hρ]
    exact Nat.div_add_mod' P b
  have ρb : ρ < b := hρ ▸ Nat.mod_lt _ hb
  have ρ0 : 0 < ρ := by
    refine Nat.pos_of_ne_zero fun z => row ?_
    have e1 : ((P : ℕ) : ZMod b) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero (hρ ▸ z)
    have e2 := congrArg (Int.cast : ℤ → ZMod b) hP
    push_cast at e2 ⊢
    rw [e1, ZMod.natCast_self] at e2
    linear_combination -e2
  have gj : j ≤ g := by
    rw [hg, Nat.le_div_iff_mul_le hb]
    have e1 : ((j * b : ℕ) : ℤ) ≤ P := by
      push_cast at hP ⊢
      omega
    exact_mod_cast e1
  have gj2 : g ≤ j + 1 := by
    have : g < j + 2 := by
      rw [hg, Nat.div_lt_iff_lt_mul hb, Nat.add_mul]
      omega
    omega
  have gm : g < m := by omega
  -- the partner
  obtain ⟨g', hg'⟩ : ∃ g', g' = g + j' - j := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = g' * b + ρ := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = P' + Q - P := ⟨_, rfl⟩
  have shift : (g' : ℤ) = g + (j' : ℤ) - j := by omega
  have eP' : (P' : ℤ) = ((j' * b + c : ℕ) : ℤ) + 1 + i := by
    have h1 : (P' : ℤ) = (P : ℤ) + ((j' : ℤ) - j) * b := by
      rw [hP', ← Pg]
      push_cast [shift]
      ring
    rw [h1, hP]
    push_cast
    ring
  have eQ' : (Q' : ℤ) = ((j' * b + c : ℕ) : ℤ) + 1 + k := by
    have h1 : P ≤ P' + Q := by omega
    rw [hQ', Nat.cast_sub h1, Nat.cast_add, eP', hQ, hP]
    ring
  have gm' : g' < m' := by omega
  rw [← hP, ← hQ, ← eP', ← eQ']
  -- the reach
  have r1 : (P : ℤ) + c - D < Q := by omega
  have r2 : Q ≤ P + c := by omega
  have QP' : (Q' : ℤ) - P' = Q - P := by omega
  have gbm := Nat.mul_le_mul_right b (show g + 1 ≤ m by omega)
  have gbm' := Nat.mul_le_mul_right b (show g' + 1 ≤ m' by omega)
  rw [Nat.add_mul, one_mul] at gbm gbm'
  have Ql : Q ≤ l := by omega
  have Ql' : Q' ≤ l' := by omega
  by_cases passing : Q ≤ g * b + c
  swap
  · -- across a cut
    rw [not_le] at passing
    have pass' : g' * b + c < Q' := by omega
    by_cases ρc : ρ ≤ c
    · rw [board_ent_cut (cuts.after g (by omega) (by omega)) (by omega) passing Ql,
        board_ent_cut (cuts'.after g' (by omega) (by omega)) (by omega) pass' Ql']
    rw [not_le] at ρc
    by_cases inslab : Q < g * b + b
    · refine absurd ?_ apart
      refine ⟨(g : ℤ) - j, ?_⟩
      have e1 : i - ((g : ℤ) - j) * b = (ρ : ℤ) - c - 1 := by
        have : (P : ℤ) = g * b + ρ := by exact_mod_cast Pg.symm
        push_cast at hP
        linear_combination -hP + this
      have e2 : k - ((g : ℤ) - j) * b = (Q : ℤ) - g * b - c - 1 := by
        push_cast at hQ
        linear_combination -hQ
      rw [e1, e2]
      have p1 : ((g * b + c : ℕ) : ℤ) < Q := by exact_mod_cast passing
      have p2 : (Q : ℤ) < ((g * b + b : ℕ) : ℤ) := by exact_mod_cast inslab
      push_cast at p1 p2
      omega
    · have c1 : (g + 1) * b + c ≤ l := by
        rw [Nat.add_mul, one_mul]
        refine le_of_eq_of_le (by ring) (show g * b + b + c ≤ l by omega)
      have c2 : (g' + 1) * b + c ≤ l' := by
        rw [Nat.add_mul, one_mul]
        omega
      have s1 : (g + 1) * b = g * b + b := by rw [Nat.add_mul, one_mul]
      have s2 : (g' + 1) * b = g' * b + b := by rw [Nat.add_mul, one_mul]
      rw [board_ent_cut (cuts.before (g + 1) (by omega) (by omega)) (by omega) (by omega) Ql,
        board_ent_cut (cuts'.before (g' + 1) (by omega) (by omega)) (by omega) (by omega) Ql']
  -- the passage through the head
  have ρD : ρ < D := by omega
  have g1 : 1 ≤ g := by
    by_contra c'
    have g0 : g = 0 := by omega
    rw [g0, Nat.zero_mul] at passing
    push_cast at hQ
    omega
  have g1' : 1 ≤ g' := by
    by_contra c'
    have g0 : g' = 0 := by omega
    have gz : (g : ℤ) - j + j' = 0 := by omega
    have jj : j' = 0 := by omega
    have gj0 : g = j := by omega
    rw [gj0] at passing
    have e1 : ((Q : ℕ) : ℤ) ≤ ((j * b + c : ℕ) : ℤ) := by exact_mod_cast passing
    omega
  have gj3 : j + 1 ≤ g := by
    by_contra c'
    have := Nat.mul_le_mul_right b (show g ≤ j by omega)
    have e1 : ((Q : ℕ) : ℤ) ≤ ((g * b + c : ℕ) : ℤ) := by exact_mod_cast passing
    have e2 : ((g * b : ℕ) : ℤ) ≤ ((j * b : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at e1 e2 hQ
    omega
  have gj4 : g = j + 1 := by omega
  have gj5 : g' = j' + 1 := by omega
  obtain ⟨gl, hgl⟩ : ∃ gl : ℕ, gl + v₂ + c + 1 = b := ⟨b - v₂ - c - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t + c + 1 = v₁ := ⟨v₁ - c - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (g - 1) * b + v₂ + c := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = (g' - 1) * b + v₂ + c := ⟨_, rfl⟩
  have pred : (g - 1) * b + b = g * b := by
    rw [Nat.sub_mul, one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left b g1)
  have pred' : (g' - 1) * b + b = g' * b := by
    rw [Nat.sub_mul, one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left b g1')
  have sgl : s + gl + 1 = g * b := by omega
  have sgl' : s' + gl + 1 = g' * b := by omega
  obtain ⟨w, pre, tail⟩ := passage_windows h.left h.span_left cuts hcb low hgl ht g s g1
    gm hs sgl
  obtain ⟨w', pre', tail'⟩ := passage_windows h'.left h'.span_left cuts' hcb low' hgl ht g'
    s' g1' gm' hs' sgl'
  have root : Window h.left h.span_left c t := by
    have c3 := (low 0 (by omega)).2
    rw [Nat.zero_mul, Nat.zero_add] at c3
    have c0 := cuts.after 0 (by omega) (by omega)
    rw [Nat.zero_mul, Nat.zero_add] at c0
    refine ⟨by have := c3.1; have := h.span_left; omega, sep_of_isCut _ _ c0,
      sep_of_isCut _ _ ?_⟩
    rwa [show c + t = v₁ - 1 by omega]
  -- two complete slabs agree where no varying piece is
  have slab : ∀ j, j < m → Window h.left h.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow_w cuts h.left h.span_left hcb j hj
  have slab' : ∀ j, j < m' → Window h'.left h'.span_left (j * b + c) (b - c - 1) := fun j hj =>
    slabWindow_w cuts' h'.left h'.span_left hcb j hj
  have same : ∀ k k' (hk : k < m) (hk' : k' < m'), k = 0 ∨ k = j ∨ k = j + 1 →
      k' = 0 ∨ k' = j' ∨ k' = j' + 1 → ∀ (x y : Fin (b - c - 1)), x ≤ y →
      (y.val = x.val + c → ¬(v₁ ≤ c + 1 + x.val ∧ c + 1 + x.val ≤ v₂)) →
      wK (slab k hk) x y = wK (slab' k' hk') x y := by
    intro k k' hk hk' al al' x y xy off
    by_contra c'
    obtain ⟨h1, h2⟩ := vary k k' hk hk' al al' _ _ x y xy c'
    exact off h1 h2
  have before : ∀ x y : Fin gl, x ≤ y → wK pre x y = wK pre' x y := by
    intro x y xy
    have le : v₂ + gl ≤ b - c - 1 := by omega
    have q : s = (g - 1) * b + c + v₂ := by omega
    have q' : s' = (g' - 1) * b + c + v₂ := by omega
    rw [wK_sub (e := e) (gr := hreach) pre (slab (g - 1) (by omega)) q le x y,
      wK_sub (e := e) (gr := hreach') pre' (slab' (g' - 1) (by omega)) q' le x y]
    refine same (g - 1) (g' - 1) (by omega) (by omega) (by omega) (by omega) ⟨v₂ + x.val, by omega⟩
      ⟨v₂ + y.val, by omega⟩ (by rw [Fin.le_def] at xy ⊢; change v₂ + x.val ≤ v₂ + y.val; omega)
      fun _ z => ?_
    have := z.2
    change c + 1 + (v₂ + x.val) ≤ v₂ at this
    omega
  have after : ∀ {L q : ℕ} {E E₀ : Diagram} {H : Coequal E E₀ L}
      {gr : ∀ i j, i + j + e < L → SkewExistenceAyb.ent H.xM i j = 0}
      (v : Window H.left H.span_left q t) (u : Window H.left H.span_left q (b - c - 1))
      (x y : Fin t), wK v x y = wK u ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
    intro L q E E₀ H gr v u x y
    rw [← board_ent_window (e := e) (hreach := gr) v x y,
      ← board_ent_window (e := e) (hreach := gr) u]
  have off : ∀ x y : Fin t, x ≤ y → ∀ k k' (hk : k < m) (hk' : k' < m'),
      k = 0 ∨ k = j ∨ k = j + 1 → k' = 0 ∨ k' = j' ∨ k' = j' + 1 →
      wK (slab k hk) ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
        = wK (slab' k' hk') ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
    intro x y xy k k' hk hk' al al'
    refine same k k' hk hk' al al' ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
      (by rw [Fin.le_def] at xy ⊢; exact xy) fun h1 z => ?_
    have := z.1
    change y.val = x.val + c at h1
    change v₁ ≤ c + 1 + x.val at this
    have := y.isLt
    omega
  have rootslab : ∀ x y : Fin t, wK root x y
      = wK (slab 0 (by omega)) ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
    have z : Window h.left h.span_left (0 * b + c) t := by rwa [Nat.zero_mul, Nat.zero_add]
    intro x y
    have e1 : wK root x y = wK z x y := by
      rw [← board_ent_window (e := e) (hreach := hreach) root x y,
        ← board_ent_window (e := e) (hreach := hreach) z x y, Nat.zero_mul, Nat.zero_add]
    rw [e1]
    exact after (gr := hreach) z (slab 0 (by omega)) x y
  have tailroot : ∀ x y : Fin t, x ≤ y → wK tail x y = wK root x y := by
    intro x y xy
    have z : Window h.left h.span_left (g * b + c) t := by
      rwa [show g * b + c = s + 1 + gl + c by omega]
    have e1 : wK tail x y = wK z x y := by
      rw [← board_ent_window (e := e) (hreach := hreach) tail x y,
        ← board_ent_window (e := e) (hreach := hreach) z x y,
        show s + 1 + gl + c = g * b + c by omega]
    rw [e1, after (gr := hreach) z (slab g gm) x y, rootslab,
      off x y xy g 0 gm (by omega) (by omega) (by omega),
      off x y xy 0 0 (by omega) (by omega) (by omega) (by omega)]
  have tailroot' : ∀ x y : Fin t, x ≤ y → wK tail' x y = wK root x y := by
    intro x y xy
    have z : Window h'.left h'.span_left (g' * b + c) t := by
      rwa [show g' * b + c = s' + 1 + gl + c by omega]
    have e1 : wK tail' x y = wK z x y := by
      rw [← board_ent_window (e := e) (hreach := hreach') tail' x y,
        ← board_ent_window (e := e) (hreach := hreach') z x y,
        show s' + 1 + gl + c = g' * b + c by omega]
    rw [e1, after (gr := hreach') z (slab' g' gm') x y, rootslab,
      off x y xy 0 g' (by omega) gm' (by omega) (by omega)]
  -- the passage
  have u1 : CommonUnits h.left h.left (gl + (c + 1 + t)) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have u2 : CommonUnits h.left h'.left (gl + (c + 1 + t)) :=
    ⟨fun k hk => units.left k (by omega), fun k hk => units.right k (by omega)⟩
  have gbl : g * b + c ≤ m * b + c := by omega
  have gbl' : g' * b + c ≤ m' * b + c := by omega
  have head : ∀ u ≤ c, (s + 1 + gl + u ∈ boundaryY F → u ∈ boundaryY F) ∧
      (u ∈ boundaryX F → u ≠ span F →
        s + 1 + gl + u ∈ boundaryX F ∧ s + 1 + gl + u ≠ span F) := fun u hu => by
    rw [show s + 1 + gl + u = g * b + u by omega]
    have B := bounds g g1 gbl u hu
    exact ⟨B.1, fun a b => ⟨B.2 a b, by have := h.span_left; omega⟩⟩
  have head' : ∀ u ≤ c, (s' + 1 + gl + u ∈ boundaryY F' → u ∈ boundaryY F) ∧
      (u ∈ boundaryX F → u ≠ span F →
        s' + 1 + gl + u ∈ boundaryX F' ∧ s' + 1 + gl + u ≠ span F') := fun u hu => by
    rw [show s' + 1 + gl + u = g' * b + u by omega]
    have B := bounds' g' g1' gbl' u hu
    exact ⟨B.1, fun a b => ⟨B.2 a b, by have := h'.span_left; omega⟩⟩
  -- the offset from the compared windows
  obtain ⟨o, ho⟩ : ∃ o : ℤ, o = (s : ℤ) - (j * b + c : ℕ) := ⟨_, rfl⟩
  have os : (s : ℤ) = ((j * b + c : ℕ) : ℤ) + o := by omega
  have es' : (s' : ℤ) - (j' * b + c : ℕ) = o := by
    have a1 : (s : ℤ) + gl + 1 = g * b := by exact_mod_cast sgl
    have a2 : (s' : ℤ) + gl + 1 = g' * b := by exact_mod_cast sgl'
    rw [ho]
    push_cast
    rw [shift] at a2
    linear_combination a2 - a1
  have os' : (s' : ℤ) = ((j' * b + c : ℕ) : ℤ) + o := by omega
  have Ps : s + 1 + gl < P := by omega
  have Qs : s < Q := by
    have : ((s : ℕ) : ℤ) < Q := by
      have h1 : s + D ≤ g * b + c := by omega
      have h2 : (g * b + c : ℤ) < (Q : ℤ) + D := by
        have : (g * b : ℤ) < (P : ℤ) := by
          exact_mod_cast (show g * b < P by omega)
        omega
      have h3 : (s : ℤ) + D ≤ g * b + c := by exact_mod_cast h1
      omega
    exact_mod_cast this
  obtain ⟨a, ha⟩ : ∃ a, a = P - s - 1 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = Q - s - 1 := ⟨_, rfl⟩
  have alt : a < gl + (c + 1 + t) := by omega
  have alt' : a' < gl + (c + 1 + t) := by omega
  have H := ent_eq_of_passage (e := e) (hreach := hreach) (hreach' := hreach') os os' w w' pre pre'
    tail tail' root u1 u2 before tailroot tailroot' head head' (a := ⟨a, alt⟩) (a' := ⟨a', alt'⟩)
    (show gl < a by omega)
  change (h.board e hreach).ent (((j * b + c : ℕ) : ℤ) + 1 + (o + a))
      (((j * b + c : ℕ) : ℤ) + 1 + (o + a'))
    = (h'.board e hreach').ent (((j' * b + c : ℕ) : ℤ) + 1 + (o + a))
      (((j' * b + c : ℕ) : ℤ) + 1 + (o + a')) at H
  have p1 : ((j * b + c : ℕ) : ℤ) + 1 + (o + a) = P := by omega
  have p2 : ((j * b + c : ℕ) : ℤ) + 1 + (o + a') = Q := by omega
  have p3 : ((j' * b + c : ℕ) : ℤ) + 1 + (o + a) = P' := by
    have : (P' : ℤ) - P = ((j' * b + c : ℕ) : ℤ) - (j * b + c : ℕ) := by
      rw [eP', hP]
      ring
    omega
  have p4 : ((j' * b + c : ℕ) : ℤ) + 1 + (o + a') = Q' := by omega
  rwa [p1, p2, p3, p4] at H

end SkewExistenceAyb.Slab.Window
