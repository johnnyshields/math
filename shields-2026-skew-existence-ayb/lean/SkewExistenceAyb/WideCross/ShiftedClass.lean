/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.ShiftedDelay
import SkewExistenceAyb.Placements.CellAssembly

/-!
# The class step between two pairs of a domain

`shields-2026-skew-existence-ayb.tex`, `subsec:reverse-masks`, items of any width: from the rows
of two pairs of adjacent cells, the period and the sum of `eq:delayed-row`.
-/

namespace SkewExistenceAyb.WideCross

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Wide

variable {g H m m₀ : ℕ} {Fp : ℕ → ZMod g → HField} {B : Board HField}
  {c c' r₀ r' : ℕ → ℕ → HField}

/-- **The class step** for two pairs of a board. -/
theorem shifted_classStep [NeZero g] {n d : ℕ} (P : ShiftedPairFacts g H Fp B m c c')
    (P₀ : ShiftedPairFacts g H Fp B m₀ r₀ r') (n0 : 0 < n) (ng : n < g)
    (grow : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (Fp v) x) → n < x.val)
    (dg : d ∣ g) (Hd : H < d)
    (low : ∀ x : ZMod g, Function.Periodic (Fp 0) x → d ∣ x.val)
    (lead : Function.Periodic (Fp 0) (d : ZMod g)) (blank : ∀ j ≤ H, Fp 0 j = 0)
    (FH0 : Fp H 0 = 0) {ι : Type*} (D : ι → ℕ → ℕ → HField) (ch : ∀ k, Changes Fp n (D k))
    (k k₂ k₃ : ι)
    (here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ) - B.ent ((m₀ * g + x : ℕ) : ℤ) (m₀ * g + j : ℕ)
        = D k x j)
    (next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent (((m + 1) * g + x : ℕ) : ℤ) ((m + 1) * g + j : ℕ)
        - B.ent (((m₀ + 1) * g + x : ℕ) : ℤ) ((m₀ + 1) * g + j : ℕ) = D k₂ x j - D k₃ x j)
    (cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      B.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
        = B.ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ))
    (strict : ∀ x y, 0 < x → x < y → y < g → c x y = r₀ x y ∧ c' x y = r' x y)
    {a : ℕ} (a0 : 0 < a) (ag : a < g) (change : D k a a ≠ 0) (FHa : Fp H a = 0)
    (hs : ∀ x y, 0 < x → x < a → a < y → y < g → c' x y = 0 ∧ r' x y = 0)
    (changed : n = H → ∀ t, t < g →
      B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t : ℕ)
          - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t : ℕ) ≠ 0 →
        Fp H ((t : ZMod g) + a) = 0)
    (per : ∀ v < n, Function.Periodic (Fp v) (a : ZMod g)) :
    Function.Periodic (Fp n) (a : ZMod g) ∧
      ∀ t, ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  set Pg : AddSubgroup (ZMod g) :=
    { carrier := {x | ∀ v < n, Function.Periodic (Fp v) x}
      zero_mem' := fun v _ t => by rw [add_zero]
      add_mem' := fun h h' v hv => (h v hv).add_period (h' v hv)
      neg_mem' := fun h v hv => (h v hv).neg } with hPdef
  have gr : ∀ x ∈ Pg, x ≠ 0 → n < x.val := fun x hx x0 => grow x x0 hx
  have lowP : ∀ x ∈ Pg, d ∣ x.val := fun x hx => low x (hx 0 n0)
  have aP : (a : ZMod g) ∈ Pg := per
  have aval : (a : ZMod g).val = a := ZMod.val_natCast_of_lt ag
  have da : d ∣ a := by
    have := lowP _ aP
    rwa [aval] at this
  have Ha : H < a := lt_of_lt_of_le Hd (Nat.le_of_dvd a0 da)
  have a_ne : (a : ZMod g) ≠ 0 := fun e => by
    rw [e, ZMod.val_zero] at aval
    omega
  have na : n < a := aval ▸ gr _ aP a_ne
  have an : a + n < g := by
    have h2 := gr _ (Pg.neg_mem aP) (neg_ne_zero.2 a_ne)
    have : NeZero (a : ZMod g) := ⟨a_ne⟩
    rw [ZMod.val_neg_of_ne_zero, aval] at h2
    omega
  have nHg : n + H < g := by omega
  have e : ∀ v < n, a + n - v = a + (n - v) := fun v hv => by omega
  have cd : ∀ v, 0 < v → v < n → D k (a + (n - v)) a ≠ 0 → d ∣ n - v := by
    intro v v0 vn ne
    have min := (ch k).minimal (a + (n - v)) a a0 (by omega) (by omega) ne
    have w : 1 ≤ delayAt Fp ((a + (n - v) : ℕ) : ZMod g) := by omega
    have p := (le_delayAt (by omega : 1 ≤ g)).1 w 0 Nat.one_pos
    have p' := p.sub_period (per 0 n0)
    rw [show ((a + (n - v) : ℕ) : ZMod g) - a = ((n - v : ℕ) : ZMod g) by
      rw [Nat.cast_add, add_sub_cancel_left]] at p'
    have := low _ p'
    rwa [ZMod.val_natCast_of_lt (by omega : n - v < g)] at this
  set E : ℕ → HField := fun t => if t < g then
      B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t : ℕ)
        - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t : ℕ) else 0 with hE
  have out := periodic_of_shifted_row Fp (δ := H)
    (fun v vg t => P.skew v vg t) n0 ng Pg (fun _ => Iff.rfl) gr dg Hd lowP
    lead blank a0 ag aP (fun u => D k (a + u) a) change cd
    (fun t t0 tg toff => by
      have off : ¬g ∣ a + n + t - H := fun c => toff (by
        have z := (ZMod.natCast_eq_zero_iff _ _).2 c
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add] at z
        have m1 : (t : ZMod g) + n - H = -(a : ZMod g) := by linear_combination z
        rw [m1]
        exact Pg.neg_mem aP)
      have row := shifted_delayed_row P P₀ D ng grow ch k k₂ k₃ here next cross Ha nHg an t0 tg
        strict hs per toff
      rw [show (∑ v ∈ range n, D k (a + (n - v)) a * (Fp v (t + (n - v : ℕ)) - Fp v t))
          = ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) from
        sum_congr rfl fun v hv => by rw [e v (mem_range.1 hv)]]
      exact row)
    E
    (fun nH t t0 tg tP ta => by
      have tne : (t : ZMod g) ≠ 0 := fun c => by
        have := ZMod.val_natCast_of_lt tg
        rw [c, ZMod.val_zero] at this
        omega
      have tn : t + n < g := by
        have h2 := gr _ (Pg.neg_mem tP) (neg_ne_zero.2 tne)
        have : NeZero (t : ZMod g) := ⟨tne⟩
        rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt tg] at h2
        omega
      have off : ¬g ∣ a + n + t - H := fun c => ta (by
        rw [show a + n + t - H = t + a by omega] at c
        rw [← Nat.cast_add]
        exact (ZMod.natCast_eq_zero_iff _ _).2 c)
      subst nH
      have row := shifted_delayed_row_diag (d := d) P P₀ D n0 (by omega) low
        (by simpa using blank 0 (Nat.zero_le _)) ch k k₂ k₃ here next cross a0 an t0 tn
        strict hs per tP ta FHa
      rw [show (∑ v ∈ range n, D k (a + (n - v)) a * (Fp v (t + (n - v : ℕ)) - Fp v t))
          = ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) from
        sum_congr rfl fun v hv => by rw [e v (mem_range.1 hv)]]
      simp only [hE, ite_eq_left tg]
      exact row)
    (fun nH t ne => by
      simp only [hE] at ne
      split_ifs at ne with tg
      · rw [nH]
        exact changed nH t tg ne
      · exact absurd rfl ne)
    (fun nH => by
      rw [nH]
      exact ⟨FH0, FHa⟩)
  refine ⟨out.1, fun t => ?_⟩
  rw [← out.2 t]
  exact sum_congr rfl fun v hv => by rw [e v (mem_range.1 hv)]

end SkewExistenceAyb.WideCross
