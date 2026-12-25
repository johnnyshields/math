/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.TwoDomains
import SkewExistenceAyb.Offsets.Strips

/-!
# The weights and fixed terms of two domains, from their end strips

`lem:short-slab`: two domains whose words agree on the two end strips of length `n` (equal masks
between cuts, equal units below `n`) have equal weights `1/W` below `n` and equal fixed entries.
This discharges those hypotheses of `two_domain_identity` and `rowPlacementTwo_of_words`.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Offsets SkewGluing
  SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {l l' n e : ℕ}

/-- The two end strips of length `n` of two domains carry the same masks, between cuts, and the
units of the two words agree below `n`. -/
structure EndStrips (h : Coequal F G l) (h' : Coequal F' G' l') (n : ℕ) : Prop where
  le : n ≤ l
  le' : n ≤ l'
  first : Window h.left h.span_left 0 n
  first' : Window h'.left h'.span_left 0 n
  last : Window h.left h.span_left (l - n) n
  last' : Window h'.left h'.span_left (l' - n) n
  firstS : Slab.wS first = Slab.wS first'
  firstP : wP first = wP first'
  lastS : Slab.wS last = Slab.wS last'
  lastP : wP last = wP last'
  units : CommonUnits h.left h'.left n

variable {h : Coequal F G l} {h' : Coequal F' G' l'}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}

/-- The weights `1/W` of two domains agree below `n` when the units of their words do. -/
theorem weights_of_units (units : CommonUnits h.left h'.left n) {m : ℕ} (hm : m < n) :
    coeff m (SkewExistenceAyb.wS h.left)⁻¹ = coeff m (SkewExistenceAyb.wS h'.left)⁻¹ := by
  have dv : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      (∀ k < n, uA hA k = uA hB k) →
        (PowerSeries.X : PowerSeries HField) ^ n ∣ uS hB - uS hA := by
    intro A B hA hB same
    exact PowerSeries.X_pow_dvd_iff.2 fun k hk => by
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, same k hk, sub_self]
  have d : (PowerSeries.X : PowerSeries HField) ^ n
      ∣ SkewExistenceAyb.wS h'.left - SkewExistenceAyb.wS h.left := by
    have e1 := dv h.left h'.left units.left
    have e2 := dv _ _ units.right
    have e : SkewExistenceAyb.wS h'.left - SkewExistenceAyb.wS h.left
        = (uS h'.left - uS h.left) * uS (isConnectedSkew_rotate h'.left)
          + uS h.left * (uS (isConnectedSkew_rotate h'.left)
            - uS (isConnectedSkew_rotate h.left)) := by
      unfold SkewExistenceAyb.wS
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left e1 _) (dvd_mul_of_dvd_right e2 _)
  have d' : (PowerSeries.X : PowerSeries HField) ^ n
      ∣ (SkewExistenceAyb.wS h.left)⁻¹ - (SkewExistenceAyb.wS h'.left)⁻¹ := by
    have e : (SkewExistenceAyb.wS h.left)⁻¹ - (SkewExistenceAyb.wS h'.left)⁻¹
        = (SkewExistenceAyb.wS h.left)⁻¹ * (SkewExistenceAyb.wS h'.left)⁻¹
          * (SkewExistenceAyb.wS h'.left - SkewExistenceAyb.wS h.left) := by
      have h1 := PowerSeries.inv_mul_cancel _ (constantCoeff_wS h.left)
      have h2 := PowerSeries.inv_mul_cancel _ (constantCoeff_wS h'.left)
      linear_combination (-(SkewExistenceAyb.wS h.left)⁻¹) * h2
        + (SkewExistenceAyb.wS h'.left)⁻¹ * h1
    rw [e]
    exact dvd_mul_of_dvd_right d _
  have := PowerSeries.X_pow_dvd_iff.1 d' m hm
  rwa [map_sub, sub_eq_zero] at this

/-- The weights of the two domains agree below the length of the strips. -/
theorem EndStrips.weights (E : EndStrips h h' n) {m : ℕ} (hm : m < n) :
    coeff m (SkewExistenceAyb.wS h.left)⁻¹ = coeff m (SkewExistenceAyb.wS h'.left)⁻¹ :=
  weights_of_units (h := h) (h' := h') E.units hm

/-- The opening row of an individual kernel vanishes. -/
theorem ent_cM_zero_row {A : Diagram} {N : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)
    (j : ℕ) : SkewExistenceAyb.ent (cM hA hN) 0 j = 0 := by
  by_cases hj : j < N + 1
  swap
  · exact dite_eq_right fun c => hj c.2
  rw [ent_of_lt _ (by omega) hj, cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq,
    neg_eq_zero, Matrix.mul_apply]
  refine sum_eq_zero fun p _ => ?_
  rw [Matrix.mul_apply, sum_eq_zero, zero_mul]
  intro q _
  by_cases hq : q.val = 0
  · rw [(isProperInv_lM hA hN).row_eq_zero (fun c => c.2 hq), mul_zero]
  · rw [show toep N (uS hA)⁻¹ ⟨0, by omega⟩ q = 0 by
      simp only [toep, of_apply]
      exact ite_eq_right (by rw [Fin.le_def]; change ¬ q.val ≤ 0; omega), zero_mul]

/-- The fixed entry at the opening agrees between the two domains. -/
theorem EndStrips.opening (E : EndStrips h h' n) {T t u : ℕ} (hT : 0 < T) (ht : t ≤ n)
    (hu : T + u ≤ t) :
    (h.board e hreach).ent ((t : ℤ) - T - u) t
      = (h'.board e hreach').ent ((t : ℤ) - T - u) t := by
  have := E.le
  have := E.le'
  obtain ⟨x, hx⟩ : ∃ x : ℕ, t = T + u + x := ⟨t - (T + u), by omega⟩
  have c1 : (t : ℤ) - T - u = x := by omega
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - t)
    = cint (SkewExistenceAyb.ent (cM h'.left h'.span_left)) _ ((l' : ℤ) - t)
  unfold cint
  rw [c1, ite_eq_left (by omega), ite_eq_left (by omega), Int.toNat_natCast,
    show ((l : ℤ) - t).toNat = l - t by omega, show ((l' : ℤ) - t).toNat = l' - t by omega]
  rcases Nat.eq_zero_or_pos x with rfl | x0
  · rw [ent_cM_zero_row, ent_cM_zero_row]
  have H := ent_eq_of_windows E.first E.first' E.firstS E.firstP E.units (i := x - 1)
    (j := t - 1) (by omega) (by omega)
  rwa [show 0 + 1 + (x - 1) = x by omega, show 0 + 1 + (t - 1) = t by omega] at H

/-- The fixed entry at the closing agrees between the two domains. -/
theorem EndStrips.closing (E : EndStrips h h' n) {T t u : ℕ} (hT : 0 < T) (ht : t < n)
    (hu : T + u ≤ t) :
    (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - t + T + u)
      = (h'.board e hreach').ent ((l' : ℤ) - t) ((l' : ℤ) - t + T + u) := by
  have := E.le
  have := E.le'
  obtain ⟨x, hx⟩ : ∃ x : ℕ, t = T + u + x := ⟨t - (T + u), by omega⟩
  change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _
      ((l : ℤ) - ((l : ℤ) - t + T + u))
    = cint (SkewExistenceAyb.ent (cM h'.left h'.span_left)) _
      ((l' : ℤ) - ((l' : ℤ) - t + T + u))
  unfold cint
  rw [show (l : ℤ) - ((l : ℤ) - t + T + u) = x by omega,
    show (l' : ℤ) - ((l' : ℤ) - t + T + u) = x by omega, ite_eq_left (by omega),
    ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - t).toNat = l - t by omega,
    show ((l' : ℤ) - t).toNat = l' - t by omega]
  have H := ent_eq_of_windows E.last E.last' E.lastS E.lastP E.units (i := n - t - 1)
    (j := n - 1 - x) (by omega) (by omega)
  rwa [show l - n + 1 + (n - t - 1) = l - t by omega,
    show l' - n + 1 + (n - t - 1) = l' - t by omega,
    show l - (l - n + 1 + (n - 1 - x)) = x by omega,
    show l' - (l' - n + 1 + (n - 1 - x)) = x by omega] at H

/-- A word and itself: the two strips are the whole domain. -/
theorem EndStrips.self (h : Coequal F G l) : EndStrips h h l := by
  have w : Window h.left h.span_left 0 l :=
    ⟨by omega, sep_zero _ _, by rw [Nat.zero_add]; exact sep_end _ _⟩
  have w' : Window h.left h.span_left (l - l) l := by rwa [Nat.sub_self]
  exact ⟨le_rfl, le_rfl, w, w, w', w', rfl, rfl, rfl, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- **The ordered difference of two words in two domains with common end strips** (`t < n`,
`T > e`): the derivative, the quadratic terms, the weights and the fixed terms are discharged. -/
theorem two_domain_identity_of_strips (E : EndStrips h h' n) {x₁ x₂ : ℤ}
    {T t I₁ I₂ J₁ J₂ U L : ℕ} (heT : e < T) (htn : t < n)
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (ht : 0 < t) (hL : L ≤ l) (hL' : L ≤ l') (hLn : L ≤ t + n)
    (hU : e + l < U) (hU' : e + l' < U)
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
          * (B.ent I₁ ((J₁ : ℤ) + t - e + u) - B'.ent I₂ ((J₂ : ℤ) + t - e + u))) = 0 := by
  have := E.le
  have := E.le'
  exact two_domain_identity heT hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ ht (by omega) (by omega)
    hL hL' hU hU' harmI harmT harmJ hV (fun m hm => E.weights (by omega))
    (fun u _ hu => E.closing (by omega) htn hu)
    (fun u _ hu => E.opening (by omega) (by omega) hu)

/-- **The `RowPlacementTwo` of two words with common end strips** (`t < n`).  What remains: the
lists of the two pairs agree and are the profiles `Q`, the letter bound of the differentiated
entry, and the two tails. -/
theorem rowPlacementTwo_of_strips {b : ℕ} [NeZero b] (E : EndStrips h h' n)
    {Q : ℕ → ZMod b → HField} {ρ k : ℕ} {X r : ZMod b} {x₁ x₂ : ℤ} {T t I₁ I₂ J₁ J₂ U L : ℕ}
    (heT : e < T) (htn : t < n)
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l') (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l') (ht : 0 < t) (hL : L ≤ l) (hL' : L ≤ l') (hLn : L ≤ t + n)
    (hbU : b ≤ U) (hkU : k < U) (hU : e + l < U) (hU' : e + l' < U)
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
        - (h'.board e hreach').ent I₂ ((J₂ : ℤ) + t - e + u)) := by
  have := E.le
  have := E.le'
  exact rowPlacementTwo_of_words heT hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ ht (by omega)
    (by omega) hL hL' hbU hkU hU hU' harmI harmT harmJ hV (fun m hm => E.weights (by omega))
    (fun u _ hu => E.closing (by omega) htn hu)
    (fun u _ hu => E.opening (by omega) (by omega) hu) start col fin ztail mtail

end SkewExistenceAyb.Slab
