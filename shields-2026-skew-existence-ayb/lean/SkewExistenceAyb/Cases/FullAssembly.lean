/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.WordData
import SkewExistenceAyb.Placements.Stationarity

/-!
# Assembling `FullReadingStatement`

`subsec:full-read` for a full first total.  When no proper item of the first word is wider than
the stable step `g`, `P(g)` (`FullDiagonal.reading_of_words`) gives the entries of the cells off
the diagonal, and `Placements.stationary_of_cells` the stationary private labels.
`fullReading_of_cells` reduces `FullReadingStatement` to `FullCellsStatement`, which lists what
this route still needs; it is not proved.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewExistenceAyb.Top
  SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements SkewExistenceAyb.Slab Finset
open PowerSeries (coeff)

/-- The reading inputs of `FullDiagonal.reading_of_words` at the step `g`, for the profiles `Φ` of
the two words: the contact equation in both headings (`eq:transfer-contact`), the placement lemma
into the inner and mirror windows, and the growth chain from `d` to `g`. -/
def ReadingInputs {d g H N : ℕ} [NeZero g] {A B : Diagram} (h : Coequal A B N)
    (hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0) (hdg : d ∣ g)
    (Φ : ℕ → ZMod g → HField) : Prop :=
  (∀ (T : ℕ) (y y' s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
      Inner g N T y → Inner g N T y' → (y : ZMod g) = (y' : ZMod g) → (y : ZMod g) ≠ 0 →
      (y : ZMod g) + s ≠ 0 → (y : ZMod g) + T = 0 →
      (∀ T', T < T' → T' ≤ g → Same hdg N (entry h.turn hr) T') →
      wsum1 Φ (entry h.turn hr) T y y' s = 0) ∧
  (∀ (T : ℕ) (y y' s : ℤ), 1 ≤ T → T ≤ g → 1 ≤ s + H → s + H < g →
      Inner g N T y → Inner g N T y' → (y : ZMod g) = (y' : ZMod g) → (y : ZMod g) ≠ 0 →
      (y : ZMod g) + s ≠ 0 → (y : ZMod g) + T = 0 →
      (∀ T', T < T' → T' ≤ g → Same hdg N (entry h.turn.rot (Placements.reach_rot hr)) T') →
      wsum1 (fun u z => -Φ u z) (entry h.turn.rot (Placements.reach_rot hr)) T y y' s = 0) ∧
  (∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Inner g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ entry h.turn hr T z = entry h.turn hr T y) ∧
  (∀ T y, 1 ≤ T → T ≤ g → Valid N T y → ∃ z, Mirror g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ entry h.turn hr T z = entry h.turn hr T y) ∧
  ∃ (m : ℕ) (δ : ℕ → ℕ) (_ : δ 0 = d) (_ : δ m = g) (hδ : ∀ i ≤ m, δ i ∣ g),
    (∀ i < m, δ i ∣ δ (i + 1)) ∧
    (∀ i (hi : i < m), ∀ s < δ i, ∀ z w : ZMod g,
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0 →
      (s ≠ H ∨ ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0) → Φ s (z + w) = Φ s z) ∧
    (∀ i (hi : i < m), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
      (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
        (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ H) → Φ s (z + w) = Φ s z) →
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0)

/-- **`P(g)` from the reading inputs** (`FullDiagonal.reading_of_words`). -/
theorem reading_of_inputs {d g H N : ℕ} [NeZero d] [NeZero g] {A B : Diagram} {h : Coequal A B N}
    {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0} {hdg : d ∣ g}
    {Φ : ℕ → ZMod g → HField} (W : WordLists h.turn hr Φ) (B₀ : ZMod d → HField) (Hd : H < d)
    (hΦ0 : ∀ z, Φ 0 z = B₀ (ZMod.castHom hdg (ZMod d) z))
    (odd : ∀ i, B₀ (-H - i) = -B₀ i) (blank : ∀ k ≤ H, B₀ (-(k : ZMod d)) = 0)
    (per : ∀ s, (∀ j, B₀ (j + s) = B₀ j) → s = 0) (hN : (N : ZMod g) = 0)
    (inputs : ReadingInputs h hr hdg Φ) :
    ∀ T, 1 ≤ T → T ≤ g → Same (dvd_refl g) N (entry h.turn hr) T := by
  obtain ⟨contact, contact', move, mirror, m, δ, δ0, δm, hδ, step, per', grow⟩ := inputs
  have Hg : H < g := lt_of_lt_of_le Hd
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne g)) hdg)
  refine reading_of_words W hdg B₀ Hd hΦ0 odd blank per hN
    (window_of_words hdg W Hg hN contact) (window_of_words hdg W.rot Hg hN contact') move
    mirror (fun h0 T' t1 t2 ih y y' iy iy' e hx hxT => ?_) m δ δ0 δm hδ step per' grow
  subst h0
  exact idem_of_words W hdg B₀ hΦ0 hN t1 t2 ih y y' iy iy' e hx hxT

/-- What remains of `FullReadingStatement` on the route through the cells, at a step `g'` of the
caller's choice dividing the stable step `g`, at which the lists have period `g'`.  When no proper
item of `F` is wider than `g'`: the reading inputs, and after `P(g')` the weak cell windows and the
diagonal entries (`subsec:empty-colors`, `subsec:reverse-masks`).  When some proper item is wider:
the stationary labels themselves, since the entries of a longer item are read in its own domain
(`subsec:full-domains`), which this route does not do.  Not proved here. -/
def FullCellsStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (n q t D q₀ : ℕ),
      TwoReadingsLose F B → Entry h N n q t D q₀ →
      (∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) →
      ∀ (φ : PowerSeries HField) (p d g : ℕ) (G₀ : ℤ → HField),
        PowerSeries.constantCoeff φ = 0 → coeff 1 φ = 1 → 0 < g → d ∣ g → g ∣ p → p ∣ q →
        (∀ a b, a ≤ N → b ≤ N → a + b < n + g →
          substXY φ (ent h.turn.xM) a b = ent h.turn.xM a b) →
        TopLists N p d ((N - n : ℕ) : ℤ) q G₀ (xList h φ) (yList h φ (N - n)) →
        ∀ hr : ∀ i j, i + j + (N - n) < N → ent h.turn.xM i j = 0,
          ∃ (g' M : ℕ) (_ : NeZero g') (hdg : d ∣ g'), 2 ≤ g' ∧ 2 ≤ M ∧ N = M * g' ∧ g' ∣ g ∧
            (∀ v : ℕ, 0 < v → v < g' → ∀ i : ℤ, (v = N - n → ¬(g' : ℤ) ∣ i) → 0 ≤ i →
              i + g' ≤ N → i + g' ≤ N + (N - n : ℕ) - v →
              yList h φ (N - n) v (i + g') = yList h φ (N - n) v i) ∧
            (¬ShortItems F g' → ∃ A, (A = F ∨ A = B) ∧ StationaryPrivate A g') ∧
            (ShortItems F g' →
              (∀ (Φ : ℕ → ZMod g' → HField) (B₀ : ZMod d → HField), WordLists h.turn hr Φ →
                (∀ z, Φ 0 z = B₀ (ZMod.castHom hdg (ZMod d) z)) → ReadingInputs h hr hdg Φ) ∧
              ((∀ T, 1 ≤ T → T ≤ g' → Same (dvd_refl g') N (entry h.turn hr) T) →
                (∀ k < M, Window h.left h.span_left (k * g') (g' - 1)) ∧
                ∀ k < M, ∀ a, 0 < a → a < g' →
                  ent (cM h.left h.span_left) (k * g' + a) (N - (k * g' + a))
                    = ent (cM h.left h.span_left) a (N - a)))

/-- **`FullReadingStatement`** from `FullCellsStatement`. -/
theorem fullReading_of_cells (hC : FullCellsStatement) : FullReadingStatement := by
  intro N FM EB F B pair h n q t D q₀ lose data hint φ p d g h0 h1 hg hdg hgp hpq _ _ _ _ hY _
    G₀ T
  have nN := data.nN
  have hr : ∀ i j, i + j + (N - n) < N → ent h.turn.xM i j = 0 := fun i j c =>
    data.vY i j (by omega) (by omega) (by omega)
  rcases hC N FM EB F B pair h n q t D q₀ lose data hint φ p d g G₀ h0 h1 hg hdg hgp hpq hY T hr
    with ⟨g', M, _, hdg', g2, M2, NM, g'g, per, wide, narrow⟩
  by_cases short : ShortItems F g'
  swap
  · obtain ⟨A, hA, stat⟩ := wide short
    exact ⟨A, hA, g', M, g2, M2, NM, stat⟩
  obtain ⟨inputs, after⟩ := narrow short
  have g'p : (g' : ℤ) ∣ p := by exact_mod_cast g'g.trans hgp
  have three : 3 * g' ≤ N := by
    have le : g' ≤ p := Nat.le_of_dvd (by exact_mod_cast T.p_pos) (g'g.trans hgp)
    have pq : (p : ℤ) ≤ q := T.p_le_q
    have room := T.room
    omega
  have d0 : 0 < d := by exact_mod_cast T.d_pos
  have : NeZero d := ⟨d0.ne'⟩
  obtain ⟨B₀, Φ, W, hΦ0, odd, blank, perB, Hd, hN⟩ :=
    wordLists_of_stable h hr (by omega : N = n + (N - n))
      (fun a b ha hb c => hY a b ha hb (by have := Nat.le_of_dvd hg g'g; omega)) per T hdg'
      g'p three short
  have P := reading_of_inputs W B₀ Hd hΦ0 odd blank perB hN (inputs Φ B₀ W hΦ0)
  obtain ⟨win, diag⟩ := after P
  -- the entries of the cells
  have cells : ∀ k < M, ∀ a b : ℕ, 0 < a → a ≤ b → b < g' →
      ent (cM h.left h.span_left) (k * g' + a) (N - (k * g' + b))
        = ent (cM h.left h.span_left) a (N - b) := by
    intro k k_lt a b a0 ab bg
    rcases eq_or_lt_of_le ab with rfl | lt
    · exact diag k k_lt a a0 bg
    have room : k * g' + g' ≤ N := by
      rw [NM, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ k_lt
    have v1 : Valid N (b - a) (a : ℤ) := by unfold Valid; omega
    have v2 : Valid N (b - a) ((k * g' + a : ℕ) : ℤ) := by unfold Valid; omega
    have cast : (((k * g' + a : ℕ) : ℤ) : ZMod g') = ((a : ℤ) : ZMod g') := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    have ne : ((a : ℤ) : ZMod g') ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun c => by
        have := Nat.le_of_dvd a0 c
        omega
    have same := P (b - a) (by omega) (by omega) _ _ v2 v1 cast
      (Or.inl (by rw [cast]; simpa using ne))
    rw [entry_eq v2, entry_eq v1, Int.toNat_natCast, Int.toNat_natCast,
      show N - (k * g' + a) - (b - a) = N - (k * g' + b) by omega,
      show N - a - (b - a) = N - b by omega] at same
    exact same
  exact ⟨F, Or.inl rfl, g', M, g2, M2, NM,
    stationary_of_cells h.left h.span_left NM win cells⟩

/-- The two cases `m = N` of `sec:consequences` from `FullCellsStatement`. -/
theorem full_of_cells (hC : FullCellsStatement) : FullBothStatement ∧ FullShortStatement :=
  ⟨fullBoth_of (fullReading_of_cells hC), fullShort_of (fullReading_of_cells hC)⟩

end SkewExistenceAyb.Induction
