/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.TwoDomains
import SkewExistenceAyb.Placements.Quadratic

/-!
# Placements from the arm profiles

`eq:padded-arms` writes the quadratic part through pairs of arms of grades adding to `e - T`.  So
two placements whose arms are the same profiles have equal quadratic parts at every reach `T`,
and the only inputs of `eq:shifted-upper` left from the two domains are the profiles, the
differentiated derivative, the two fixed terms and the two moving families.  For two coequal
pairs the derivative follows from a letter bound on the profiles and agreement of the weights
below `g`.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock.Words
open PowerSeries (coeff)

/-- **The `Placement` of two domains from their arms**, at every reach: the quadratic parts agree
because both are read from the profiles `Q`. -/
def placementArms {K : Type*} [Field K] {e b M U T t I₁ I₂ J₁ J₂ : ℕ} {hbM : b ∣ M}
    {Q : ℕ → ZMod b → K} {Δ : ℕ → ZMod M → K} {x : ZMod M} {r : ZMod b} {x₁ x₂ : ℤ}
    (B₁ B₂ : Board K) (reach₁ : B₁.e = e) (reach₂ : B₂.e = e)
    (bound₁ : e + B₁.l < U) (bound₂ : e + B₂.l < U)
    (ht : (t : ℤ) = e + shift e r) (ht0 : 0 < t)
    (hI₁ : (I₁ : ℤ) = x₁ + shift e r) (hI₂ : (I₂ : ℤ) = x₂ + shift e r)
    (hJ₁ : (J₁ : ℤ) = x₁ + T) (hJ₂ : (J₂ : ℤ) = x₂ + T)
    (hIl₁ : I₁ ≤ B₁.l) (hIl₂ : I₂ ≤ B₂.l) (hJl₁ : J₁ ≤ B₁.l) (hJl₂ : J₂ ≤ B₂.l)
    (htl₁ : t ≤ B₁.l) (htl₂ : t ≤ B₂.l)
    (derivEq : B₁.deriv I₁ (B₁.l - J₁) (B₁.l - t) = B₂.deriv I₂ (B₂.l - J₂) (B₂.l - t))
    (start₁ : ∀ u < U, B₁.arm u I₁ = Q u (ZMod.castHom hbM (ZMod b) x + r))
    (start₂ : ∀ u < U, B₂.arm u I₂ = Q u (ZMod.castHom hbM (ZMod b) x + r))
    (col₁ : ∀ u < U, B₁.arm u (B₁.l - t) = -Q u (r + u))
    (col₂ : ∀ u < U, B₂.arm u (B₂.l - t) = -Q u (r + u))
    (end₁ : ∀ u < U, B₁.arm u (B₁.l - J₁) = -Q u (ZMod.castHom hbM (ZMod b) x + T - e + u))
    (end₂ : ∀ u < U, B₂.arm u (B₂.l - J₂) = -Q u (ZMod.castHom hbM (ZMod b) x + T - e + u))
    (fixedOpen : ∀ u < U, Q u (ZMod.castHom hbM (ZMod b) x + T - e + u)
      * (B₁.ent ((t : ℤ) - T - u) t - B₂.ent ((t : ℤ) - T - u) t) = 0)
    (fixedClose : ∀ u < U, Q u (ZMod.castHom hbM (ZMod b) x + r)
      * (B₁.ent ((B₁.l : ℤ) - t) ((B₁.l : ℤ) - t + T + u)
        - B₂.ent ((B₂.l : ℤ) - t) ((B₂.l : ℤ) - t + T + u)) = 0)
    (first : ∀ u < U, (Q u (ZMod.castHom hbM (ZMod b) x + r) - Q u (r + u))
      * (B₁.ent (x₁ - u) J₁ - B₂.ent (x₂ - u) J₂ - Δ (T + u) (x - u)) = 0)
    (second : ∀ u < U,
      (Q u (ZMod.castHom hbM (ZMod b) x + T - e + u) + Q u (r + u))
        * (B₁.ent I₁ ((J₁ : ℤ) + shift e r + u) - B₂.ent I₂ ((J₂ : ℤ) + shift e r + u)
          - Δ (T + u) (x + (shift e r : ZMod M))) = 0) :
    Placement hbM Q e U Δ T x r where
  B₁ := B₁
  B₂ := B₂
  x₁ := x₁
  x₂ := x₂
  t := t
  I₁ := I₁
  I₂ := I₂
  J₁ := J₁
  J₂ := J₂
  reach₁ := reach₁
  reach₂ := reach₂
  bound₁ := bound₁
  bound₂ := bound₂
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
  deriv_eq := derivEq
  quad_eq := by
    have deg : ∀ (B : Board K), B.e = e → ∀ (y : ℤ) (I J : ℕ), (I : ℤ) = y + shift e r →
        (J : ℤ) = y + T → I ≤ B.l → J ≤ B.l → t ≤ B.l → e < T →
        quadPart B.X I (B.l - J) (B.l - t) = 0 := by
      intro B he y I J hI hJ h1 h2 h3 hT
      refine B.quadPart_eq_zero ?_
      omega
    by_cases hT : e < T
    · rw [deg B₁ reach₁ x₁ I₁ J₁ hI₁ hJ₁ hIl₁ hJl₁ htl₁ hT,
        deg B₂ reach₂ x₂ I₂ J₂ hI₂ hJ₂ hIl₂ hJl₂ htl₂ hT]
    have sum : ∀ (B : Board K), B.e = e → ∀ (y : ℤ) (I J : ℕ), (I : ℤ) = y + shift e r →
        (J : ℤ) = y + T → I ≤ B.l → J ≤ B.l → t ≤ B.l →
        I + (B.l - J) + (B.l - t) + 2 * B.e = 2 * B.l + (e - T) := by
      intro B he y I J hI hJ h1 h2 h3
      omega
    rw [B₁.quadPart_eq_arms (sum B₁ reach₁ x₁ I₁ J₁ hI₁ hJ₁ hIl₁ hJl₁ htl₁),
      B₂.quadPart_eq_arms (sum B₂ reach₂ x₂ I₂ J₂ hI₂ hJ₂ hIl₂ hJl₂ htl₂)]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun u hu => ?_)
    have hu' := Finset.mem_range.1 hu
    have h1 : u < U := by omega
    have h2 : e - T - u < U := by omega
    rw [start₁ u h1, start₂ u h1, end₁ u h1, end₂ u h1, end₁ _ h2, end₂ _ h2, col₁ _ h2,
      col₂ _ h2]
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

/-- **The `Placement` of two coequal pairs**, at every reach.  The derivative follows from the
letter bound of the profiles (`eq:reach-bound`) and weights agreeing below `g`
(`coeff_wS_inv_item` for an item of the root). -/
noncomputable def placementLists {F₁ G₁ F₂ G₂ : Diagram} {l₁ l₂ e g : ℕ}
    (h₁ : Coequal F₁ G₁ l₁) (h₂ : Coequal F₂ G₂ l₂)
    (hr₁ : ∀ i j, i + j + e < l₁ → SkewExistenceAyb.ent h₁.xM i j = 0)
    (hr₂ : ∀ i j, i + j + e < l₂ → SkewExistenceAyb.ent h₂.xM i j = 0)
    {b M U T t I₁ I₂ J₁ J₂ : ℕ} {hbM : b ∣ M} {Q : ℕ → ZMod b → HField}
    {Δ : ℕ → ZMod M → HField} {x : ZMod M} {r : ZMod b} {x₁ x₂ : ℤ}
    (ht : (t : ℤ) = e + shift e r) (ht0 : 0 < t)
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
    (letters : ∀ v ≤ t, ∀ z : ZMod b, ∀ n : ℕ, g + v ≤ n → dh n.toPNat' (Q v z) = 0)
    (fits₁ : g + t ≤ l₁ + T) (fits₂ : g + t ≤ l₂ + T) (_hU : t < U)
    (weights : ∀ m < g, coeff m (wS h₁.left)⁻¹ = coeff m (wS h₂.left)⁻¹)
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
    Placement hbM Q e U Δ T x r := by
  refine placementArms (h₁.board e hr₁) (h₂.board e hr₂) rfl rfl hU₁ hU₂ ht ht0 hI₁ hI₂ hJ₁ hJ₂
    hIl₁ hIl₂ hJl₁ hJl₂ htl₁ htl₂ ?_ start₁ start₂ col₁ col₂ end₁ end₂ fixedOpen fixedClose
    first second
  change (h₁.board e hr₁).deriv I₁ (l₁ - J₁) (l₁ - t)
    = (h₂.board e hr₂).deriv I₂ (l₂ - J₂) (l₂ - t)
  by_cases htT : t < T
  · have z₁ : SkewExistenceAyb.ent h₁.xM I₁ (l₁ - J₁) = 0 := hr₁ _ _ (by omega)
    have z₂ : SkewExistenceAyb.ent h₂.xM I₂ (l₂ - J₂) = 0 := hr₂ _ _ (by omega)
    rw [h₁.board_deriv_zero hr₁ z₁, h₂.board_deriv_zero hr₂ z₂]
  have val : ∀ {F G : Diagram} {l : ℕ} (h : Coequal F G l)
      (hr : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0) (I J : ℕ) (y : ℤ),
      (I : ℤ) = y + shift e r → (J : ℤ) = y + T → J ≤ l →
      (h.board e hr).arm (t - T) I = SkewExistenceAyb.ent h.xM I (l - J) := by
    intro F G l h hr I J y hI hJ hJl
    change armF (SkewExistenceAyb.ent h.xM) l e (t - T) I = _
    rw [armF, ite_eq_left (by omega), show l + (t - T) - e - I = l - J by omega]
  have hu : t - T < U := by omega
  have v₁ := (val h₁ hr₁ I₁ J₁ x₁ hI₁ hJ₁ hJl₁).symm.trans (start₁ _ hu)
  have v₂ := (val h₂ hr₂ I₂ J₂ x₂ hI₂ hJ₂ hJl₂).symm.trans (start₂ _ hu)
  refine deriv_eq_deriv h₁ h₂ hr₁ hr₂ htl₁ htl₂ (L := g + t - T) (by omega) (by omega)
    (v₁.trans v₂.symm) (fun n hn => ?_) (fun m hm => weights m (by omega))
  rw [v₁]
  exact letters _ (Nat.sub_le _ _) _ _ (by omega)

end SkewExistenceAyb.Offsets
