/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Words

/-!
# Two placements read in two domains

`eq:shifted-upper` when the two placements of a test are read in different domains
(`subsec:shifted-short`, `subsec:full-domains`): the root pair and a matched item.  The derivative
and the quadratic terms are discharged; the individual entries of an item domain are those of the
root.

The letter bound of the differentiated entry, the profiles of the two domains, the two fixed
terms and the gauges of the item are hypotheses.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock.Words
open PowerSeries (coeff)

variable {A D : Diagram} {a l g : ℕ}

/-- **The paired unit of an item** agrees with that of the word below `g`, together with its
inverse, when the two gauges of the item are one below `g`. -/
theorem coeff_wS_inv_item (hit : ItemOf A a l D) (hA : IsConnectedSkew A)
    (hν : ∀ n, 0 < n → n < g → coeff n (hit.nu hA) = 0)
    (hμ : ∀ n, 0 < n → n < g → coeff n (hit.mu hA) = 0) :
    ∀ m < g, coeff m (wS hit.connected)⁻¹ = coeff m (wS hA)⁻¹ := by
  have unit : ∀ {B : Diagram} (hB : IsConnectedSkew B), PowerSeries.constantCoeff (uS hB) = 1 :=
    fun hB => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have unitW : ∀ {B : Diagram} (hB : IsConnectedSkew B),
      PowerSeries.constantCoeff (wS hB) ≠ 0 := fun hB => by
    rw [wS, map_mul, unit, unit, mul_one]
    exact one_ne_zero
  have gauge : ∀ φ : PowerSeries HField, PowerSeries.constantCoeff φ = 1 →
      (∀ n, 0 < n → n < g → coeff n φ = 0) → (PowerSeries.X : PowerSeries HField) ^ g ∣ φ - 1 := by
    intro φ h0 h
    refine PowerSeries.X_pow_dvd_iff.2 fun n hn => ?_
    rw [map_sub, PowerSeries.coeff_one]
    split_ifs with hn0
    · rw [hn0, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, sub_self]
    · rw [h n (Nat.pos_of_ne_zero hn0) hn, sub_zero]
  have d1 := gauge _ (constantCoeff_nu hit hA).1 hν
  have d2 := gauge _ (constantCoeff_nu hit hA).2 hμ
  have split : wS hit.connected = hit.nu hA * hit.mu hA * wS hA := by
    have cancel : ∀ {B C : Diagram} (hB : IsConnectedSkew B) (hC : IsConnectedSkew C),
        uS hB * (uS hC)⁻¹ * uS hC = uS hB := fun hB hC => by
      rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [unit]; exact one_ne_zero), mul_one]
    unfold wS ItemOf.nu ItemOf.mu
    conv_lhs => rw [← cancel hit.connected hA,
      ← cancel (isConnectedSkew_rotate hit.connected) (isConnectedSkew_rotate hA)]
    ring
  have dW : (PowerSeries.X : PowerSeries HField) ^ g ∣ wS hA - wS hit.connected := by
    have e : wS hA - wS hit.connected
        = -((hit.nu hA - 1) * (hit.mu hA * wS hA) + (hit.mu hA - 1) * wS hA) := by
      rw [split]; ring
    rw [e]
    exact dvd_neg.2 (dvd_add (dvd_mul_of_dvd_left d1 _) (dvd_mul_of_dvd_left d2 _))
  have dI : (PowerSeries.X : PowerSeries HField) ^ g ∣ (wS hit.connected)⁻¹ - (wS hA)⁻¹ := by
    have e : (wS hit.connected)⁻¹ - (wS hA)⁻¹
        = (wS hit.connected)⁻¹ * (wS hA)⁻¹ * (wS hA - wS hit.connected) := by
      have h1 := PowerSeries.inv_mul_cancel _ (unitW hit.connected)
      have h2 := PowerSeries.inv_mul_cancel _ (unitW hA)
      linear_combination (-(wS hit.connected)⁻¹) * h2 + (wS hA)⁻¹ * h1
    rw [e]
    exact dvd_mul_of_dvd_right dW _
  intro m hm
  have := PowerSeries.X_pow_dvd_iff.1 dI m hm
  rwa [map_sub, sub_eq_zero] at this

variable {F G F' G' : Diagram} {N e : ℕ}

/-- **The individual entries of an item domain are those of the root** (`subsec:full-domains`):
for a strict interval of the item with an end within `g` of an end of the item, the two gauges
one below `g` and no item entry of reach larger than `g`. -/
theorem board_ent_item (h : Coequal F G N) (h' : Coequal F' G' l)
    (hreach : ∀ i j, i + j + e < N → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h'.xM i j = 0)
    (hit : ItemOf F a l F') {x j : ℕ} (hx : 0 < x) (hxj : x < j) (hjl : j < l)
    (hend : x < g ∨ l - j < g)
    (hν : ∀ n, 0 < n → n < g → coeff n (hit.nu h.left) = 0)
    (hμ : ∀ n, 0 < n → n < g → coeff n (hit.mu h.left) = 0)
    (hshort : ∀ p q, p ≤ x → j ≤ q → q ≤ l → g < q - p →
      SkewExistenceAyb.ent (cM hit.connected hit.span_eq) p (l - q) = 0) :
    (h'.board e hreach').ent x j = (h.board e hreach).ent (a + x : ℕ) (a + j : ℕ) := by
  have haN : a + l < N := h.span_left ▸ hit.lt_span
  have key := ent_cM_item hit h.left h.span_left hx hxj hjl hend hν hμ hshort
  have root : ∀ (p q : ℕ), q ≤ N →
      (h.board e hreach).ent p q = SkewExistenceAyb.ent (cM h.left h.span_left) p (N - q) := by
    intro p q hq
    change cint _ (p : ℤ) ((N : ℤ) - q) = _
    rw [cint, ite_eq_left (by omega), Int.toNat_natCast,
      show ((N : ℤ) - q).toNat = N - q by omega]
    rfl
  have item : (h'.board e hreach').ent x j
      = SkewExistenceAyb.ent (cM hit.connected hit.span_eq) x (l - j) := by
    change cint (SkewExistenceAyb.ent (cM h'.left h'.span_left)) (x : ℤ) ((l : ℤ) - j) = _
    rw [cint, ite_eq_left (by omega), Int.toNat_natCast,
      show ((l : ℤ) - j).toNat = l - j by omega]
  rw [item, root _ _ (by omega), key]

/-- **The `Placement` of two domains.**  The two placements are read in the domains of two coequal
pairs of spans `l₁`, `l₂` and common reach `e < T`.  The derivatives agree once the
differentiated entry uses letters below `L` and the two weights agree below `L - t`; the
quadratic terms vanish in both domains. -/
noncomputable def placementTwo {F₁ G₁ F₂ G₂ : Diagram} {l₁ l₂ : ℕ} (h₁ : Coequal F₁ G₁ l₁)
    (h₂ : Coequal F₂ G₂ l₂)
    (hr₁ : ∀ i j, i + j + e < l₁ → SkewExistenceAyb.ent h₁.xM i j = 0)
    (hr₂ : ∀ i j, i + j + e < l₂ → SkewExistenceAyb.ent h₂.xM i j = 0)
    {b M U T t I₁ I₂ J₁ J₂ L : ℕ} {hbM : b ∣ M} {Q : ℕ → ZMod b → HField}
    {Δ : ℕ → ZMod M → HField} {x : ZMod M} {r : ZMod b} {x₁ x₂ : ℤ}
    (heT : e < T) (ht : (t : ℤ) = e + shift e r) (ht0 : 0 < t)
    (hI₁ : (I₁ : ℤ) = x₁ + shift e r) (hI₂ : (I₂ : ℤ) = x₂ + shift e r)
    (hJ₁ : (J₁ : ℤ) = x₁ + T) (hJ₂ : (J₂ : ℤ) = x₂ + T)
    (hIl₁ : I₁ ≤ l₁) (hIl₂ : I₂ ≤ l₂) (hJl₁ : J₁ ≤ l₁) (hJl₂ : J₂ ≤ l₂)
    (htl₁ : t ≤ l₁) (htl₂ : t ≤ l₂) (hU₁ : e + l₁ < U) (hU₂ : e + l₂ < U)
    (start₁ : ∀ u < U,
      (h₁.board e hr₁).arm u I₁ = Q u (ZMod.castHom hbM (ZMod b) x + r))
    (start₂ : ∀ u < U,
      (h₂.board e hr₂).arm u I₂ = Q u (ZMod.castHom hbM (ZMod b) x + r))
    (col₁ : ∀ u < U, (h₁.board e hr₁).arm u (l₁ - t) = -Q u (r + u))
    (col₂ : ∀ u < U, (h₂.board e hr₂).arm u (l₂ - t) = -Q u (r + u))
    (end₁ : ∀ u < U, (h₁.board e hr₁).arm u (l₁ - J₁)
      = -Q u (ZMod.castHom hbM (ZMod b) x + T - e + u))
    (end₂ : ∀ u < U, (h₂.board e hr₂).arm u (l₂ - J₂)
      = -Q u (ZMod.castHom hbM (ZMod b) x + T - e + u))
    (hL₁ : L ≤ l₁) (hL₂ : L ≤ l₂)
    (letters : ∀ n : ℕ, L ≤ n →
      dh n.toPNat' (SkewExistenceAyb.ent h₁.xM I₁ (l₁ - J₁)) = 0)
    (weights : ∀ m, m < L - t → coeff m (wS h₁.left)⁻¹ = coeff m (wS h₂.left)⁻¹)
    (fixedOpen : ∀ u < U, Q u (ZMod.castHom hbM (ZMod b) x + T - e + u)
      * ((h₁.board e hr₁).ent ((t : ℤ) - T - u) t
        - (h₂.board e hr₂).ent ((t : ℤ) - T - u) t) = 0)
    (fixedClose : ∀ u < U, Q u (ZMod.castHom hbM (ZMod b) x + r)
      * ((h₁.board e hr₁).ent ((l₁ : ℤ) - t) ((l₁ : ℤ) - t + T + u)
        - (h₂.board e hr₂).ent ((l₂ : ℤ) - t) ((l₂ : ℤ) - t + T + u)) = 0)
    (first : ∀ u < U, (Q u (ZMod.castHom hbM (ZMod b) x + r) - Q u (r + u))
      * ((h₁.board e hr₁).ent (x₁ - u) J₁ - (h₂.board e hr₂).ent (x₂ - u) J₂
        - Δ (T + u) (x - u)) = 0)
    (second : ∀ u < U,
      (Q u (ZMod.castHom hbM (ZMod b) x + T - e + u) + Q u (r + u))
        * ((h₁.board e hr₁).ent I₁ ((J₁ : ℤ) + shift e r + u)
          - (h₂.board e hr₂).ent I₂ ((J₂ : ℤ) + shift e r + u)
          - Δ (T + u) (x + (shift e r : ZMod M))) = 0) :
    Placement hbM Q e U Δ T x r where
  B₁ := h₁.board e hr₁
  B₂ := h₂.board e hr₂
  x₁ := x₁
  x₂ := x₂
  t := t
  I₁ := I₁
  I₂ := I₂
  J₁ := J₁
  J₂ := J₂
  reach₁ := rfl
  reach₂ := rfl
  bound₁ := hU₁
  bound₂ := hU₂
  t_eq := ht
  t_pos := ht0
  t_le₁ := htl₁
  t_le₂ := htl₂
  I_eq₁ := hI₁
  I_eq₂ := hI₂
  J_eq₁ := hJ₁
  J_eq₂ := hJ₂
  I_le₁ := hIl₁
  I_le₂ := hIl₂
  J_le₁ := hJl₁
  J_le₂ := hJl₂
  deriv_eq := by
    refine deriv_eq_deriv h₁ h₂ hr₁ hr₂ htl₁ htl₂ hL₁ hL₂ ?_ letters weights
    change SkewExistenceAyb.ent h₁.xM I₁ (l₁ - J₁) = SkewExistenceAyb.ent h₂.xM I₂ (l₂ - J₂)
    by_cases htT : t < T
    · rw [hr₁ I₁ (l₁ - J₁) (by omega), hr₂ I₂ (l₂ - J₂) (by omega)]
    have val : ∀ {F G : Diagram} {l : ℕ} (h : Coequal F G l)
        (hr : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0) (I J : ℕ) (y : ℤ),
        (I : ℤ) = y + shift e r → (J : ℤ) = y + T → J ≤ l →
        (h.board e hr).arm (t - T) I = SkewExistenceAyb.ent h.xM I (l - J) := by
      intro F G l h hr I J y hI hJ hJl
      change armF (SkewExistenceAyb.ent h.xM) l e (t - T) I = _
      rw [armF, ite_eq_left (by omega), show l + (t - T) - e - I = l - J by omega]
    have hu : t - T < U := by omega
    rw [← val h₁ hr₁ I₁ J₁ x₁ hI₁ hJ₁ hJl₁, ← val h₂ hr₂ I₂ J₂ x₂ hI₂ hJ₂ hJl₂,
      start₁ _ hu, start₂ _ hu]
  quad_eq := by
    have q₁ : quadPart (h₁.board e hr₁).X I₁ (l₁ - J₁) (l₁ - t) = 0 := by
      refine (h₁.board e hr₁).quadPart_eq_zero ?_
      change I₁ + (l₁ - J₁) + (l₁ - t) + 2 * e < 2 * l₁
      omega
    have q₂ : quadPart (h₂.board e hr₂).X I₂ (l₂ - J₂) (l₂ - t) = 0 := by
      refine (h₂.board e hr₂).quadPart_eq_zero ?_
      change I₂ + (l₂ - J₂) + (l₂ - t) + 2 * e < 2 * l₂
      omega
    exact q₁.trans q₂.symm
  arm_start₁ := start₁
  arm_start₂ := start₂
  arm_col₁ := col₁
  arm_col₂ := col₂
  arm_end₁ := end₁
  arm_end₂ := end₂
  fixed_open := fixedOpen
  fixed_close := fixedClose
  first := first
  second := second

/-- The hypotheses `weights` of `placementTwo` for the root and an item with gauges one below
`g`, at any letter bound `L ≤ g + t`. -/
theorem weights_item (h : Coequal F G N) (h' : Coequal F' G' l) (hit : ItemOf F a l F')
    (hν : ∀ n, 0 < n → n < g → coeff n (hit.nu h.left) = 0)
    (hμ : ∀ n, 0 < n → n < g → coeff n (hit.mu h.left) = 0) {L t : ℕ} (hL : L ≤ g + t) :
    ∀ m, m < L - t → coeff m (wS h.left)⁻¹ = coeff m (wS h'.left)⁻¹ := fun m hm =>
  (coeff_wS_inv_item hit h.left hν hμ m (by omega)).symm

end SkewExistenceAyb.Offsets
