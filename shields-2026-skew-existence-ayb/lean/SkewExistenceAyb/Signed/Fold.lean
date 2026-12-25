/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signed.Stops
import SkewExistenceAyb.LagMarker.Witness

/-!
# Folding a second set of representatives

The end of **Folding a second set of representatives** in `subsec:signed-lower` of
`shields-2026-skew-existence-ayb.tex`.  The divisor `E = gcd(G, i + u : x_i^u ≠ 0, 0 < u < G,
0 ≤ i < p)` gives both inputs `eq:signed-inputs` once the lists have the `p`-step: on the starts
`p ≤ i ≤ 2 p` with shift off `G`, and from the first representative of `A - D` to `A - D`.
These two steps are hypotheses; the folding identity `eq:fold-signed` which gives them in the
paper is not formalized.
-/

namespace SkewExistenceAyb.Signed

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
  SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

section Divisor

variable {K : Type*} [Zero K] [DecidableEq K]

/-- `E = gcd(G, i + u : x_i^u ≠ 0, 0 < u < G, 0 ≤ i < p)`. -/
def foldGcd (x : ℕ → ℕ → K) (G p : ℕ) : ℕ :=
  Nat.gcd G ((((Ioo 0 G) ×ˢ (range p)).filter fun v => x v.2 v.1 ≠ 0).gcd fun v => v.2 + v.1)

theorem foldGcd_dvd (x : ℕ → ℕ → K) (G p : ℕ) : foldGcd x G p ∣ G := Nat.gcd_dvd_left _ _

theorem foldGcd_dvd_add {x : ℕ → ℕ → K} {G p i u : ℕ} (u0 : 0 < u) (uG : u < G) (ip : i < p)
    (ne : x i u ≠ 0) : foldGcd x G p ∣ i + u := by
  refine (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := fun v : ℕ × ℕ => v.2 + v.1)
    (b := (u, i)) ?_)
  rw [mem_filter, mem_product, mem_Ioo, mem_range]
  exact ⟨⟨⟨u0, uG⟩, ip⟩, ne⟩

/-- A divisor of `G` and of every counted shift divides `E`. -/
theorem dvd_foldGcd {x : ℕ → ℕ → K} {G p b : ℕ} (bG : b ∣ G)
    (h : ∀ i u, 0 < u → u < G → i < p → x i u ≠ 0 → b ∣ i + u) : b ∣ foldGcd x G p := by
  refine Nat.dvd_gcd bG (Finset.dvd_gcd fun v hv => ?_)
  rw [mem_filter, mem_product, mem_Ioo, mem_range] at hv
  exact h v.2 v.1 hv.1.1.1 hv.1.1.2 hv.1.2 hv.2

/-- **The first implication of `eq:signed-inputs`**, through `2 p`, from the `p`-step on the
starts `p ≤ i ≤ 2 p` with shift off `G`. -/
theorem first_input {x : ℕ → ℕ → K} {G p : ℕ} (p0 : 0 < p) (Gp : G ∣ p)
    (step : ∀ i u, 0 < u → u < G → p ≤ i → i ≤ 2 * p → ¬G ∣ i + u → x i u = x (i - p) u) :
    ∀ i u, 0 < u → u < G → i ≤ 2 * p → x i u ≠ 0 → foldGcd x G p ∣ i + u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u u0 uG ip ne
    rcases Nat.lt_or_ge i p with c | c
    · exact foldGcd_dvd_add u0 uG c ne
    by_cases off : G ∣ i + u
    · exact (foldGcd_dvd x G p).trans off
    rw [step i u u0 uG c ip off] at ne
    have r := ih (i - p) (by omega) u u0 uG (by omega) ne
    rw [show i + u = (i - p + u) + p by omega]
    exact dvd_add r ((foldGcd_dvd x G p).trans Gp)

/-- **The second implication of `eq:signed-inputs`**: at a start `a` on `E`, the entry is the one
of the first representative `a % p`, whose shift is off `E`. -/
theorem second_input {x : ℕ → ℕ → K} {G p a u : ℕ} (p0 : 0 < p) (Gp : G ∣ p)
    (Ea : foldGcd x G p ∣ a) (u0 : 0 < u) (uE : u < foldGcd x G p) (uG : u < G)
    (step : x a u = x (a % p) u) : x a u = 0 := by
  rw [step]
  by_contra ne
  have d := foldGcd_dvd_add u0 uG (Nat.mod_lt a p0) ne
  have m : foldGcd x G p ∣ a % p :=
    (Nat.dvd_mod_iff ((foldGcd_dvd x G p).trans Gp)).2 Ea
  exact absurd (Nat.le_of_dvd u0 ((Nat.dvd_add_right m).1 d)) (by omega)

end Divisor

variable {F G : Diagram} {N D w : ℕ}

open Classical in
/-- **`eq:signed-end-data` from the `p`-steps.**  `eq:signed-end-data` with `E` the folded divisor
of the actual lists: the inputs `eq:signed-inputs` of `signed_end_data` are replaced by the
`p`-step of the lists on `p ≤ i ≤ 2 p` off `G` (`step`) and from the first representative of
`A - D` (`probe`). -/
theorem signed_end_data_of_steps (h : Coequal F G N) {b G' d p : ℕ} (hD : 0 < D) (hG : G' ∣ D)
    (hGA : G' ∣ N - w) (Gp : G' ∣ p) (Dd : D + G' ≤ d) (dp : d ≤ 2 * p) (wb : w < b)
    (bG : b ∣ G')
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (bx : ∀ i u, 0 < u → u < G' → i < p → xList h φ w i u ≠ 0 → b ∣ i + u)
    (visible : ∀ i c, D < i → i ≤ D + max w (b - 1) → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : xList h φ w (N - w - D) 0 ≠ 0)
    (last : ∀ a < N - (D + w), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + w < y → y ≤ D + (b - 1) → y + (D + w) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + w))) = 0)
    (step : ∀ i u, 0 < u → u < G' → p ≤ i → i ≤ 2 * p → ¬G' ∣ i + u →
      xList h φ w i u = xList h φ w (i - p) u)
    (probe : ∀ u, 0 < u → u < foldGcd (xList h φ w) G' p →
      xList h φ w (N - w - D) u = xList h φ w ((N - w - D) % p) u) :
    b ∣ D ∧ D + b ≤ d ∧ (∀ t, 2 ≤ t → t ≤ b → coeff t φ = 0) ∧
      (∀ j, 0 < j → j < b →
        ent h.xM D (N - (D + w) + j) = 0 ∧ ∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
      EndData F G N D w ∧
      ∃ (P Zs : Diagram) (C : CapData F G P Zs N D w),
        Coequal P (rotate Zs) (D + w) ∧
        (∀ j < b, uA (isConnectedSkew_rotate C.right) j = uA C.left j) ∧
        labels P D w = labels F (N - w) w ∧ labels (rotate Zs) 0 w = labels F 0 w ∧
        labels F D w ∩ labels G D w = labels F (N - w) w ∧
        labels F (N - (D + w)) w ∪ labels G (N - (D + w)) w = labels F 0 w := by
  have G0 : 0 < G' := Nat.pos_of_dvd_of_pos hG hD
  have GD : G' ≤ D := Nat.le_of_dvd hD hG
  have p0 : 0 < p := by omega
  have EG := foldGcd_dvd (xList h φ w) G' p
  refine signed_end_data h (E := foldGcd (xList h φ w) G' p) hD hG (dvd_foldGcd bG bx) EG Dd dp
    wb low ne h0 h1 visible input last far (first_input p0 Gp step) fun u u0 uE => ?_
  have E0 : 0 < foldGcd (xList h φ w) G' p := Nat.pos_of_dvd_of_pos EG G0
  have uG : u < G' := uE.trans_le (Nat.le_of_dvd G0 EG)
  exact second_input p0 Gp (Nat.dvd_sub (EG.trans hGA) (EG.trans hG)) u0 uE uG (probe u u0 uE)

open Classical in
/-- The hypotheses of `signed_end_data_of_steps` hold on a word of span `7` with
`D = b = G = 2`, `w = 1`, `d = 4`, `p = 2` and the identity substitution. -/
theorem signed_end_data_witness : ∃ (F : Diagram) (_ : Coequal F (rotate F) 7),
    EndData F (rotate F) 7 2 1 ∧
      ∃ (P Zs : Diagram) (C : CapData F (rotate F) P Zs 7 2 1),
        Coequal P (rotate Zs) (2 + 1) ∧
          ∀ j < 2, uA (isConnectedSkew_rotate C.right) j = uA C.left j := by
  obtain ⟨F, h, low, ne, -, visible, input, last, vertical, transverse⟩ :=
    LagMarker.Witness.data
  have x0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries HField) = 0 :=
    PowerSeries.constantCoeff_X
  have x1 : coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := PowerSeries.coeff_one_X
  have t := lag_marker_tests h (D := 2) (J₀ := 1) (s := 1) two_pos one_lt_two one_lt_two low ne
    (fun y a b => by omega) visible input last x0 x1 vertical transverse
  have row3 : ∀ a ≤ 7, ent h.xM (2 + 1) a = 0 := (t.2 1 one_pos le_rfl).2.1
  have zero : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 → xList h PowerSeries.X 1 i 1 = 0 := by
    intro i hi
    have t4 := transverse 1 one_pos le_rfl
    rw [substXY_X] at t4
    unfold xList
    rw [substXY_X]
    rcases hi with rfl | rfl | rfl | rfl
    · rw [h.ent_skew, rows_below_lag h two_pos low (show 1 < 2 by omega) (by omega) _
        (by omega), neg_zero]
    · rw [h.ent_skew, show ent h.xM (1 + 1) (7 - 1 - 1) = 0 from t4, neg_zero]
    · rw [h.ent_skew, show ent h.xM (2 + 1) (7 - 1 - 2) = 0 from row3 _ (by omega), neg_zero]
    · exact t4
  have r := signed_end_data_of_steps h (D := 2) (w := 1) (b := 2) (G' := 2) (d := 4) (p := 2)
    two_pos dvd_rfl (by decide) dvd_rfl le_rfl le_rfl one_lt_two dvd_rfl low ne
    (φ := PowerSeries.X) x0 x1
    (fun i u u0 uG ip c => by
      obtain rfl : u = 1 := by omega
      exact absurd (zero i (by omega)) c)
    (fun i c a a' e f => by
      rw [substXY_X]; exact visible i c a (by omega) e f)
    (by
      unfold xList
      rw [substXY_X]; exact input)
    (fun a ha => by rw [substXY_X]; exact last a ha)
    (fun y a b c => by omega)
    (fun i u u0 uG pi ip odd => by
      obtain rfl : u = 1 := by omega
      have : i = 2 ∨ i = 4 := by omega
      rcases this with rfl | rfl
      · rw [zero 2 (by omega), zero (2 - 2) (by omega)]
      · rw [zero 4 (by omega), zero (4 - 2) (by omega)])
    (fun u u0 uE => by
      have : foldGcd (xList h PowerSeries.X 1) 2 2 ≤ 2 := Nat.le_of_dvd two_pos (foldGcd_dvd _ _ _)
      obtain rfl : u = 1 := by omega
      rw [zero (7 - 1 - 2) (by omega), zero ((7 - 1 - 2) % 2) (by omega)])
  obtain ⟨-, -, -, -, Ed, P, Zs, C, co, ratio, -⟩ := r
  exact ⟨F, h, Ed, P, Zs, C, co, ratio⟩

end SkewExistenceAyb.Signed
