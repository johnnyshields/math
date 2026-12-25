/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellWindows
import SkewExistenceAyb.Cases.FullAssembly

/-!
# `FullReadingStatement` from the diagonal entries

`FullDiagonalStatement` is `FullCellsStatement` with its last clause reduced to the diagonal
entries of the cells: the cell windows are not needed (`AtStable.stationary_of_diag`).
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewExistenceAyb.Top
  SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements Finset
open PowerSeries (coeff)

/-- What remains of `FullReadingStatement`: the reading inputs at a step `g'` and, after `P(g')`,
the diagonal entries of the cells (`subsec:empty-colors`, `subsec:reverse-masks`).  Not proved
here. -/
def FullDiagonalStatement : Prop :=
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
          (∃ A, (A = F ∨ A = B) ∧ ∃ g' M : ℕ,
            2 ≤ g' ∧ 2 ≤ M ∧ N = M * g' ∧ StationaryPrivate A g') ∨
          ∃ (g' M : ℕ) (_ : NeZero g') (hdg : d ∣ g'), 2 ≤ g' ∧ 2 ≤ M ∧ N = M * g' ∧ g' ∣ g ∧
            (∀ v : ℕ, 0 < v → v < g' → ∀ i : ℤ, (v = N - n → ¬(g' : ℤ) ∣ i) → 0 ≤ i →
              i + g' ≤ N → i + g' ≤ N + (N - n : ℕ) - v →
              yList h φ (N - n) v (i + g') = yList h φ (N - n) v i) ∧
            ShortItems F g' ∧
            (∀ (Φ : ℕ → ZMod g' → HField) (B₀ : ZMod d → HField), WordLists h.turn hr Φ →
              (∀ z, Φ 0 z = B₀ (ZMod.castHom hdg (ZMod d) z)) → ReadingInputs h hr hdg Φ) ∧
            ((∀ T, 1 ≤ T → T ≤ g' → Same (dvd_refl g') N (entry h.turn hr) T) →
              ∀ k < M, ∀ a, 0 < a → a < g' →
                ent (cM h.left h.span_left) (k * g' + a) (N - (k * g' + a))
                  = ent (cM h.left h.span_left) a (N - a))

/-- `FullDiagonalStatement` with the ratio of the two end caps of `FullReadingStatement` kept
(`q = p`, `g < p`; `Placements.stationary_of_caps` uses it).  Not proved here. -/
def FullCapsStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (n q t D q₀ : ℕ),
      TwoReadingsLose F B → Entry h N n q t D q₀ →
      (∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) →
      ∀ (φ : PowerSeries HField) (p d g : ℕ) (G₀ : ℤ → HField),
        PowerSeries.constantCoeff φ = 0 → coeff 1 φ = 1 → 0 < g → d ∣ g → g ∣ p → p ∣ q →
        (∀ a b, a ≤ N → b ≤ N → a + b < n + g →
          substXY φ (ent h.turn.xM) a b = ent h.turn.xM a b) →
        TopLists N p d ((N - n : ℕ) : ℤ) q G₀ (xList h φ) (yList h φ (N - n)) →
        (q = p → g < p → ∀ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
          span P = q → span Z = q → (∀ i < q, uA hP i = uA h.left i) →
          (∀ i < q, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i) →
          (PowerSeries.X : PowerSeries HField) ^ g ∣ uS hZ * (uS hP)⁻¹ - 1) →
        ∀ hr : ∀ i j, i + j + (N - n) < N → ent h.turn.xM i j = 0,
          (∃ A, (A = F ∨ A = B) ∧ ∃ g' M : ℕ,
            2 ≤ g' ∧ 2 ≤ M ∧ N = M * g' ∧ StationaryPrivate A g') ∨
          ∃ (g' M : ℕ) (_ : NeZero g') (hdg : d ∣ g'), 2 ≤ g' ∧ 2 ≤ M ∧ N = M * g' ∧ g' ∣ g ∧
            (∀ v : ℕ, 0 < v → v < g' → ∀ i : ℤ, (v = N - n → ¬(g' : ℤ) ∣ i) → 0 ≤ i →
              i + g' ≤ N → i + g' ≤ N + (N - n : ℕ) - v →
              yList h φ (N - n) v (i + g') = yList h φ (N - n) v i) ∧
            ShortItems F g' ∧
            (∀ (Φ : ℕ → ZMod g' → HField) (B₀ : ZMod d → HField), WordLists h.turn hr Φ →
              (∀ z, Φ 0 z = B₀ (ZMod.castHom hdg (ZMod d) z)) → ReadingInputs h hr hdg Φ) ∧
            ((∀ T, 1 ≤ T → T ≤ g' → Same (dvd_refl g') N (entry h.turn hr) T) →
              ∀ k < M, ∀ a, 0 < a → a < g' →
                ent (cM h.left h.span_left) (k * g' + a) (N - (k * g' + a))
                  = ent (cM h.left h.span_left) a (N - a))

/-- **`FullReadingStatement`** from the diagonal entries, keeping the caps ratio. -/
theorem fullReading_of_caps (hC : FullCapsStatement) : FullReadingStatement := by
  intro N FM EB F B pair h n q t D q₀ lose data hint φ p d g h0 h1 hg hdg hgp hpq _ _ _ _ hY hcaps
    G₀ T
  have nN := data.nN
  have hr : ∀ i j, i + j + (N - n) < N → ent h.turn.xM i j = 0 := fun i j c =>
    data.vY i j (by omega) (by omega) (by omega)
  rcases hC N FM EB F B pair h n q t D q₀ lose data hint φ p d g G₀ h0 h1 hg hdg hgp hpq hY T
    hcaps hr
    with done | ⟨g', M, _, hdg', g2, M2, NM, g'g, per, short, inputs, after⟩
  · exact done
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
  have q0 : 0 < q := by
    have pq : (p : ℤ) ≤ q := T.p_le_q
    have pp : (0 : ℤ) < p := T.p_pos
    omega
  have S : AtStable g' (N - n) q M h hr :=
    ⟨g2, activeFirst_of_entry data q0, g'g.trans (hgp.trans (by exact_mod_cast hpq)), NM, short,
      same_of_reading (h := h) (hr := hr) P⟩
  exact ⟨F, Or.inl rfl, g', M, g2, M2, NM, S.stationary_of_diag (after P)⟩

/-- **`FullReadingStatement`** from the diagonal entries. -/
theorem fullReading_of_diagonal (hC : FullDiagonalStatement) : FullReadingStatement :=
  fullReading_of_caps fun N FM EB F B pair h n q t D q₀ lose data hint φ p d g G₀ h0 h1 hg hdg
    hgp hpq hY T _ hr =>
    hC N FM EB F B pair h n q t D q₀ lose data hint φ p d g G₀ h0 h1 hg hdg hgp hpq hY T hr

end SkewExistenceAyb.Induction
