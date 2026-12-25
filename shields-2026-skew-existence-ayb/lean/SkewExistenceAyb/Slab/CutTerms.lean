/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.EndStrips
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# The fixed terms across a cut

`lem:short-slab`: at adjusted length `t ≥ b` the two fixed arms start before `b` on their headings
and cross the cut before the head, so the two fixed entries vanish in each domain.  No common end
strip is needed.

* `ent_opening_of_cut`: the entry `[t - T - u, t]` vanishes when a cut lies in `[t - T, t)`.
* `ent_closing_of_cut`: the reflected entry vanishes when a cut lies at distance `q` from the
  closing end with `t - T < q ≤ t`.
* `two_domain_identity_of_cuts`, `rowPlacementTwo_of_cuts`.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' n e : ℕ}
  {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- The fixed entry at the opening vanishes across a cut. -/
theorem ent_opening_of_cut {p T t u : ℕ} (cut : IsCut F p) (hp : t ≤ T + p) (hpt : p < t)
    (htl : t ≤ l) : (h.board e hreach).ent ((t : ℤ) - T - u) t = 0 := by
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - t) = 0
  unfold cint
  split_ifs with c
  swap
  · rfl
  rw [show ((l : ℤ) - t).toNat = l - t by omega]
  exact cM_eq_zero_of_cut h.left h.span_left cut (by omega) hpt htl

/-- The fixed entry at the closing vanishes across a cut. -/
theorem ent_closing_of_cut {q T t u : ℕ} (cut : IsCut F (l - q)) (hq : t < T + q)
    (hqt : q ≤ t) (htl : t ≤ l) :
    (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - t + T + u) = 0 := by
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _
    ((l : ℤ) - ((l : ℤ) - t + T + u)) = 0
  unfold cint
  split_ifs with c
  swap
  · rfl
  rw [show ((l : ℤ) - t).toNat = l - t by omega,
    show ((l : ℤ) - ((l : ℤ) - t + T + u)).toNat = l - (l - t + T + u) by omega]
  exact cM_eq_zero_of_cut h.left h.span_left cut (by omega) (by omega) (by omega)

/-- **The ordered difference of two words in two domains, fixed arms crossing cuts** (`T > e`).
The derivative, the quadratic terms, the weights and the fixed terms are discharged. -/
theorem two_domain_identity_of_cuts (units : CommonUnits h.left h'.left n) {x₁ x₂ : ℤ}
    {T t I₁ I₂ J₁ J₂ U L p q : ℕ} (heT : e < T)
    (cut : IsCut F p) (cut' : IsCut F' p) (hp : t ≤ T + p) (hpt : p < t)
    (cutq : IsCut F (l - q)) (cutq' : IsCut F' (l' - q)) (hq : t < T + q) (hqt : q ≤ t)
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (htl : t ≤ l) (htl' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hLn : L ≤ t + n) (hU : e + l < U) (hU' : e + l' < U)
    (harmI : ∀ u < U, (h.board e hreach).arm u I₁ = (h'.board e hreach').arm u I₂)
    (harmT : ∀ u < U, (h.board e hreach).arm u (l - t) = (h'.board e hreach').arm u (l' - t))
    (harmJ : ∀ u < U,
      (h.board e hreach).arm u (l - J₁) = (h'.board e hreach').arm u (l' - J₂))
    (hV : ∀ m : ℕ, L ≤ m → dh m.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0) :
    let B := h.board e hreach
    let B' := h'.board e hreach'
    ∑ u ∈ range U,
      ((B.arm u I₁ + B.arm u (l - t)) * (B.ent (x₁ - u) J₁ - B'.ent (x₂ - u) J₂)
        - (B.arm u (l - J₁) + B.arm u (l - t))
          * (B.ent I₁ ((J₁ : ℤ) + t - e + u) - B'.ent I₂ ((J₂ : ℤ) + t - e + u))) = 0 :=
  two_domain_identity heT hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ (by omega) htl htl' hL hL' hU
    hU' harmI harmT harmJ hV (fun m hm => weights_of_units (h := h) (h' := h') units (by omega))
    (fun u _ _ => (ent_closing_of_cut cutq hq hqt htl).trans
      (ent_closing_of_cut cutq' hq hqt htl').symm)
    (fun u _ _ => (ent_opening_of_cut cut hp hpt htl).trans
      (ent_opening_of_cut cut' hp hpt htl').symm)

/-- **The `RowPlacementTwo` of two words, fixed arms crossing cuts.**  What remains: the lists of
the two pairs agree and are the profiles `Q`, the letter bound of the differentiated entry, and
the two tails. -/
theorem rowPlacementTwo_of_cuts {b : ℕ} [NeZero b] (units : CommonUnits h.left h'.left n)
    {Q : ℕ → ZMod b → HField} {ρ k : ℕ} {X r : ZMod b} {x₁ x₂ : ℤ}
    {T t I₁ I₂ J₁ J₂ U L p q : ℕ} (heT : e < T)
    (cut : IsCut F p) (cut' : IsCut F' p) (hp : t ≤ T + p) (hpt : p < t)
    (cutq : IsCut F (l - q)) (cutq' : IsCut F' (l' - q)) (hq : t < T + q) (hqt : q ≤ t)
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (htl : t ≤ l) (htl' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hLn : L ≤ t + n) (hbU : b ≤ U) (hkU : k < U) (hU : e + l < U) (hU' : e + l' < U)
    (harmI : ∀ u < U, (h.board e hreach).arm u I₁ = (h'.board e hreach').arm u I₂)
    (harmT : ∀ u < U, (h.board e hreach).arm u (l - t) = (h'.board e hreach').arm u (l' - t))
    (harmJ : ∀ u < U,
      (h.board e hreach).arm u (l - J₁) = (h'.board e hreach').arm u (l' - J₂))
    (hV : ∀ m : ℕ, L ≤ m → dh m.toPNat' (SkewExistenceAyb.ent h.xM I₁ (l - J₁)) = 0)
    (start : ∀ u < U, (h.board e hreach).arm u I₁ = Q u (r + (X + k - u)))
    (col : ∀ u < U, (h.board e hreach).arm u (l - t) = -Q u r)
    (fin : ∀ u < U, (h.board e hreach).arm u (l - J₁) = -Q u (X + ρ - e))
    (ztail : ∀ u < U, b ≤ u →
      ((h.board e hreach).ent (x₁ - u) J₁ - (h'.board e hreach').ent (x₂ - u) J₂)
        * (Q u (r + (X + k - u)) - Q u r) = 0)
    (mtail : ∀ u < U, k < u →
      ((h.board e hreach).ent I₁ ((J₁ : ℤ) + t - e + u)
        - (h'.board e hreach').ent I₂ ((J₂ : ℤ) + t - e + u))
        * (Q u (X + ρ - e) + Q u r) = 0) :
    RowPlacementTwo e Q ρ k X r
      (fun u => (h.board e hreach).ent (x₁ - u) J₁ - (h'.board e hreach').ent (x₂ - u) J₂)
      (fun u => (h.board e hreach).ent I₁ ((J₁ : ℤ) + t - e + u)
        - (h'.board e hreach').ent I₂ ((J₂ : ℤ) + t - e + u)) :=
  rowPlacementTwo_of_words heT hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ (by omega) htl htl' hL hL'
    hbU hkU hU hU' harmI harmT harmJ hV
    (fun m hm => weights_of_units (h := h) (h' := h') units (by omega))
    (fun u _ _ => (ent_closing_of_cut cutq hq hqt htl).trans
      (ent_closing_of_cut cutq' hq hqt htl').symm)
    (fun u _ _ => (ent_opening_of_cut cut hp hpt htl).trans
      (ent_opening_of_cut cut' hp hpt htl').symm) start col fin ztail mtail

/-- The cut hypotheses of `two_domain_identity_of_cuts` hold on the row of five cells, compared
with itself: `t = 2`, `T = 1`, opening cut at `1`, closing cut at distance `2`. -/
theorem cuts_nonvacuous :
    ∃ (F : Diagram) (h : Coequal F F 5), CommonUnits h.left h.left 5 ∧ IsCut F 1 ∧
      IsCut F (5 - 2) := by
  have hA : IsConnectedSkew (rowCells 0 5) := isConnectedSkew_rowCells (by norm_num)
  have hs : span (rowCells 0 5) = 5 := by unfold rowCells; decide
  have c : ∀ k, k = 1 ∨ k = 3 → IsCut (rowCells 0 5) k := by
    intro k hk
    refine ⟨by rw [hs]; omega, ?_⟩
    rcases hk with rfl | rfl <;>
    · unfold rowCells heightB wordHeight
      decide
  exact ⟨_, ⟨hA, hA, rfl, hs⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, c 1 (Or.inl rfl),
    c 3 (Or.inr rfl)⟩

end SkewExistenceAyb.Slab
