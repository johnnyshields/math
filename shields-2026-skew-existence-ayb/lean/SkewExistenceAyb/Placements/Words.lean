/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Domains
import SkewExistenceAyb.Placements.Shifted

/-!
# Two placements in one domain of two words

Both placements of a test read in the domain of one coequal pair (`subsec:shifted-short`,
`subsec:full-ordered`).  The fixed terms, the derivative and the quadratic part then follow from
the lists of the pair: `Coequal.translated_identity` is `eq:shifted-upper` (and
`eq:transfer-difference`) for two words, `Coequal.placement` the corresponding `Placement`, and
`Coequal.contact_low`, `Coequal.contact_high` are `eq:transfer-contact`.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns SkewGluing

namespace Board

variable {K : Type*} [CommRing K] (B : Board K)

/-- **The difference of `eq:ordered` at two placements of one domain.**  The multipliers are those
of the first placement; the two hypotheses say that a change of multiplier meets equal entries. -/
theorem difference {x₁ x₂ : ℤ} {T t I₁ I₂ J₁ J₂ U : ℕ} (hI₁ : (I₁ : ℤ) = x₁ + t - B.e)
    (hI₂ : (I₂ : ℤ) = x₂ + t - B.e) (hJ₁ : (J₁ : ℤ) = x₁ + T) (hJ₂ : (J₂ : ℤ) = x₂ + T)
    (hIl₁ : I₁ ≤ B.l) (hIl₂ : I₂ ≤ B.l) (hJl₁ : J₁ ≤ B.l) (hJl₂ : J₂ ≤ B.l) (ht : 0 < t)
    (htl : t ≤ B.l) (hU : B.e + B.l < U)
    (hderiv : B.deriv I₁ (B.l - J₁) (B.l - t) = B.deriv I₂ (B.l - J₂) (B.l - t))
    (hquad : quadPart B.X I₁ (B.l - J₁) (B.l - t) = quadPart B.X I₂ (B.l - J₂) (B.l - t))
    (hstart : ∀ u < U, (B.arm u I₁ - B.arm u I₂)
      * (B.ent (x₂ - u) J₂ - B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u)) = 0)
    (hend : ∀ u < U, (B.arm u (B.l - J₁) - B.arm u (B.l - J₂))
      * (B.ent ((t : ℤ) - T - u) t - B.ent I₂ ((J₂ : ℤ) + t - B.e + u)) = 0) :
    ∑ u ∈ Finset.range U,
      ((B.arm u I₁ + B.arm u (B.l - t)) * (B.ent (x₁ - u) J₁ - B.ent (x₂ - u) J₂)
        - (B.arm u (B.l - J₁) + B.arm u (B.l - t))
          * (B.ent I₁ ((J₁ : ℤ) + t - B.e + u) - B.ent I₂ ((J₂ : ℤ) + t - B.e + u))) = 0 := by
  have h1 := B.ordered_arms (x := x₁) (T := T) (t := t) (I := I₁) (J := J₁) (U := U) hI₁ hJ₁
    hIl₁ hJl₁ ht htl hU
  have h2 := B.ordered_arms (x := x₂) (T := T) (t := t) (I := I₂) (J := J₂) (U := U) hI₂ hJ₂
    hIl₂ hJl₂ ht htl hU
  rw [hderiv, hquad, h2] at h1
  have key := sub_eq_zero.2 (add_right_cancel h1).symm
  rw [← Finset.sum_sub_distrib] at key
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) key
  have hu' := Finset.mem_range.1 hu
  simp only [arms]
  linear_combination -(hstart u hu') - hend u hu'

end Board

end SkewExistenceAyb.Placements

namespace SkewExistenceAyb.Coequal

open SkewExistenceAyb.Placements SkewExistenceAyb.Columns SkewGluing

variable {F G : Diagram} {l e : ℕ} (h : Coequal F G l)
  (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)

/-- The ordered derivative depends on the differentiated entry only. -/
theorem board_deriv_congr {a b a' b' k : ℕ}
    (hX : SkewExistenceAyb.ent h.xM a b = SkewExistenceAyb.ent h.xM a' b') :
    (h.board e hreach).deriv a b k = (h.board e hreach).deriv a' b' k := by
  change ∑ n ∈ Finset.Ico 1 l, _ * dh n.toPNat' (SkewExistenceAyb.ent h.xM a b)
    = ∑ n ∈ Finset.Ico 1 l, _ * dh n.toPNat' (SkewExistenceAyb.ent h.xM a' b')
  rw [hX]

theorem board_deriv_zero {a b k : ℕ} (hX : SkewExistenceAyb.ent h.xM a b = 0) :
    (h.board e hreach).deriv a b k = 0 := by
  change ∑ n ∈ Finset.Ico 1 l, _ * dh n.toPNat' (SkewExistenceAyb.ent h.xM a b) = 0
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [hX]
  have : dh n.toPNat' (0 : HField) = 0 := map_zero (dhHom _)
  rw [this, mul_zero]

/-- The differentiated entry is the same at two placements whose lists agree. -/
theorem xM_translate {x₁ x₂ : ℤ} {T t I₁ I₂ J₁ J₂ : ℕ} (hI₁ : (I₁ : ℤ) = x₁ + t - e)
    (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T) (hJ₂ : (J₂ : ℤ) = x₂ + T)
    (hJl₁ : J₁ ≤ l) (hJl₂ : J₂ ≤ l)
    (hper : T ≤ t → (h.board e hreach).arm (t - T) I₁ = (h.board e hreach).arm (t - T) I₂) :
    SkewExistenceAyb.ent h.xM I₁ (l - J₁) = SkewExistenceAyb.ent h.xM I₂ (l - J₂) := by
  by_cases htT : t < T
  · rw [hreach _ _ (by omega), hreach _ _ (by omega)]
  have key : ∀ (I J : ℕ) (x : ℤ), (I : ℤ) = x + t - e → (J : ℤ) = x + T → J ≤ l →
      (h.board e hreach).arm (t - T) I = SkewExistenceAyb.ent h.xM I (l - J) := by
    intro I J x hI hJ hJl
    change armF (SkewExistenceAyb.ent h.xM) l e (t - T) I = _
    rw [armF, ite_eq_left (by omega), show l + (t - T) - e - I = l - J by omega]
  rw [← key I₁ J₁ x₁ hI₁ hJ₁ hJl₁, ← key I₂ J₂ x₂ hI₂ hJ₂ hJl₂, hper (by omega)]

/-- **`eq:shifted-upper` and `eq:transfer-difference` for two words.**  For two placements of a
test of reach `T > e` in the domain of a coequal pair, at which the lists agree, the individual
differences satisfy the ordered identity: no hypothesis on the derivative, the quadratic terms or
the fixed terms. -/
theorem translated_identity {x₁ x₂ : ℤ} {T t I₁ I₂ J₁ J₂ U : ℕ} (heT : e < T)
    (hI₁ : (I₁ : ℤ) = x₁ + t - e) (hI₂ : (I₂ : ℤ) = x₂ + t - e) (hJ₁ : (J₁ : ℤ) = x₁ + T)
    (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l) (hJl₁ : J₁ ≤ l)
    (hJl₂ : J₂ ≤ l) (ht : 0 < t) (htl : t ≤ l) (hU : e + l < U)
    (hstart : ∀ u < U, (h.board e hreach).arm u I₁ = (h.board e hreach).arm u I₂)
    (hend : ∀ u < U, (h.board e hreach).arm u (l - J₁) = (h.board e hreach).arm u (l - J₂)) :
    let B := h.board e hreach
    ∑ u ∈ Finset.range U,
      ((B.arm u I₁ + B.arm u (l - t)) * (B.ent (x₁ - u) J₁ - B.ent (x₂ - u) J₂)
        - (B.arm u (l - J₁) + B.arm u (l - t))
          * (B.ent I₁ ((J₁ : ℤ) + t - e + u) - B.ent I₂ ((J₂ : ℤ) + t - e + u))) = 0 := by
  intro B
  have quad : ∀ (I J : ℕ) (x : ℤ), (I : ℤ) = x + t - e → (J : ℤ) = x + T → I ≤ l → J ≤ l →
      quadPart B.X I (B.l - J) (B.l - t) = 0 := by
    intro I J x hI hJ h1 h2
    refine B.quadPart_eq_zero ?_
    change I + (l - J) + (l - t) + 2 * e < 2 * l
    omega
  refine B.difference (T := T) hI₁ hI₂ hJ₁ hJ₂ hIl₁ hIl₂ hJl₁ hJl₂ ht htl hU ?_ ?_
    (fun u hu => by rw [hstart u hu, sub_self, zero_mul]) (fun u hu => ?_)
  · refine h.board_deriv_congr hreach (h.xM_translate hreach hI₁ hI₂ hJ₁ hJ₂ hJl₁ hJl₂
      fun htT => hstart _ (by omega))
  · rw [quad I₁ J₁ x₁ hI₁ hJ₁ hIl₁ hJl₁, quad I₂ J₂ x₂ hI₂ hJ₂ hIl₂ hJl₂]
  · change (B.arm u (l - J₁) - B.arm u (l - J₂)) * _ = 0
    rw [show B.arm u (l - J₁) = B.arm u (l - J₂) from hend u hu, sub_self, zero_mul]

/-- **The `Placement` of two words.**  With both placements in the domain of the pair, the
derivative, the quadratic terms and the fixed terms are discharged; what remains is that the lists
of the pair are the profiles `Q` at the three positions, and that `D` is the individual
difference. -/
noncomputable def placement {b M U T t I₁ I₂ J₁ J₂ : ℕ} {hbM : b ∣ M}
    {Q : ℕ → ZMod b → HField} {D : ℕ → ZMod M → HField} {x : ZMod M} {r : ZMod b} {x₁ x₂ : ℤ}
    (heT : e < T) (ht : (t : ℤ) = e + shift e r) (ht0 : 0 < t)
    (hI₁ : (I₁ : ℤ) = x₁ + shift e r) (hI₂ : (I₂ : ℤ) = x₂ + shift e r)
    (hJ₁ : (J₁ : ℤ) = x₁ + T) (hJ₂ : (J₂ : ℤ) = x₂ + T) (hIl₁ : I₁ ≤ l) (hIl₂ : I₂ ≤ l)
    (hJl₁ : J₁ ≤ l) (hJl₂ : J₂ ≤ l) (htl : t ≤ l) (hU : e + l < U)
    (start₁ : ∀ u < U, (h.board e hreach).arm u I₁ = Q u (ZMod.castHom hbM (ZMod b) x + r))
    (start₂ : ∀ u < U, (h.board e hreach).arm u I₂ = Q u (ZMod.castHom hbM (ZMod b) x + r))
    (col : ∀ u < U, (h.board e hreach).arm u (l - t) = -Q u (r + u))
    (end₁ : ∀ u < U, (h.board e hreach).arm u (l - J₁)
      = -Q u (ZMod.castHom hbM (ZMod b) x + T - e + u))
    (end₂ : ∀ u < U, (h.board e hreach).arm u (l - J₂)
      = -Q u (ZMod.castHom hbM (ZMod b) x + T - e + u))
    (first : ∀ u < U, (h.board e hreach).ent (x₁ - u) J₁ - (h.board e hreach).ent (x₂ - u) J₂
      = D (T + u) (x - u))
    (second : ∀ u < U, (h.board e hreach).ent I₁ ((J₁ : ℤ) + shift e r + u)
      - (h.board e hreach).ent I₂ ((J₂ : ℤ) + shift e r + u)
      = D (T + u) (x + (shift e r : ZMod M))) :
    Placement hbM Q e U D T x r where
  B₁ := h.board e hreach
  B₂ := h.board e hreach
  x₁ := x₁
  x₂ := x₂
  t := t
  I₁ := I₁
  I₂ := I₂
  J₁ := J₁
  J₂ := J₂
  reach₁ := rfl
  reach₂ := rfl
  bound₁ := hU
  bound₂ := hU
  t_eq := ht
  t_pos := ht0
  t_le₁ := htl
  t_le₂ := htl
  I_eq₁ := hI₁
  I_eq₂ := hI₂
  J_eq₁ := hJ₁
  J_eq₂ := hJ₂
  I_le₁ := hIl₁
  I_le₂ := hIl₂
  J_le₁ := hJl₁
  J_le₂ := hJl₂
  deriv_eq := h.board_deriv_congr hreach (h.xM_translate hreach (t := t) (T := T)
    (x₁ := x₁) (x₂ := x₂) (by omega) (by omega) hJ₁ hJ₂ hJl₁ hJl₂
    fun _ => (start₁ _ (by omega)).trans (start₂ _ (by omega)).symm)
  quad_eq := by
    have quad : ∀ (I J : ℕ) (y : ℤ), (I : ℤ) = y + shift e r → (J : ℤ) = y + T → I ≤ l →
        J ≤ l → quadPart (h.board e hreach).X I (l - J) (l - t) = 0 := by
      intro I J y hI hJ h1 h2
      refine (h.board e hreach).quadPart_eq_zero ?_
      change I + (l - J) + (l - t) + 2 * e < 2 * l
      omega
    exact (quad I₁ J₁ x₁ hI₁ hJ₁ hIl₁ hJl₁).trans (quad I₂ J₂ x₂ hI₂ hJ₂ hIl₂ hJl₂).symm
  arm_start₁ := start₁
  arm_start₂ := start₂
  arm_col₁ := col
  arm_col₂ := col
  arm_end₁ := end₁
  arm_end₂ := end₂
  fixed_open _ _ := by rw [sub_self, mul_zero]
  fixed_close _ _ := by rw [sub_self, mul_zero]
  first u hu := by rw [first u hu, sub_self, mul_zero]
  second u hu := by rw [second u hu, sub_self, mul_zero]

/-- **`eq:transfer-contact`, `t < T`.**  The derivative and both fixed terms vanish; the second
moving family is assumed to cancel. -/
theorem contact_low {x : ℤ} {T t I J U : ℕ} (heT : e < T) (htT : t < T)
    (hI : (I : ℤ) = x + t - e) (hJ : (J : ℤ) = x + T) (hIl : I ≤ l) (hJl : J ≤ l) (ht : 0 < t)
    (htl : t ≤ l) (hU : e + l < U)
    (hsecond : ∀ u < U, ((h.board e hreach).arm u (l - J) + (h.board e hreach).arm u (l - t))
      * (h.board e hreach).ent I ((J : ℤ) + t - e + u) = 0) :
    let B := h.board e hreach
    ∑ u ∈ Finset.range U, (B.arm u I + B.arm u (l - t)) * B.ent (x - u) J = 0 := by
  intro B
  have H := B.ordered_arms (x := x) (T := T) (t := t) (I := I) (J := J) (U := U) hI hJ hIl hJl
    ht htl hU
  have d0 : B.deriv I (B.l - J) (B.l - t) = 0 := by
    refine h.board_deriv_zero hreach (hreach _ _ ?_)
    change I + (l - J) + e < l
    omega
  have q0 : quadPart B.X I (B.l - J) (B.l - t) = 0 := by
    refine B.quadPart_eq_zero ?_
    change I + (l - J) + (l - t) + 2 * e < 2 * l
    omega
  rw [d0, q0, add_zero] at H
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) H.symm
  have hu' := Finset.mem_range.1 hu
  have z1 : B.ent ((t : ℤ) - T - u) t = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have z2 : B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + T + u) = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have s0 : (B.arm u (B.l - J) + B.arm u (B.l - t)) * B.ent I ((J : ℤ) + t - B.e + u) = 0 :=
    hsecond u hu'
  simp only [Board.arms, z1, z2, s0, mul_zero, sub_zero, add_zero]
  rfl

/-- **`eq:transfer-contact`, against column zero.**  The reference placement is `J₂ = 0`, where
the first moving family vanishes; the transfer of the differentiated entry, the equality of the
quadratic parts, the agreement of the changed multipliers and the cancellation of the second
family are assumed. -/
theorem contact_high {x : ℤ} {T t I J I₀ U : ℕ} (hT : 0 < T) (hI : (I : ℤ) = x + t - e)
    (hI₀ : (I₀ : ℤ) = t - e - T) (hJ : (J : ℤ) = x + T) (hIl : I ≤ l) (hIl₀ : I₀ ≤ l)
    (hJl : J ≤ l) (ht : 0 < t) (htl : t ≤ l) (hU : e + l < U)
    (transfer : SkewExistenceAyb.ent h.xM I (l - J) = SkewExistenceAyb.ent h.xM I₀ l)
    (hquad : quadPart (h.board e hreach).X I (l - J) (l - t)
      = quadPart (h.board e hreach).X I₀ l (l - t))
    (hstart : ∀ u < U, ((h.board e hreach).arm u I - (h.board e hreach).arm u I₀)
      * (h.board e hreach).ent ((l : ℤ) - t) ((l : ℤ) - t + T + u) = 0)
    (hend : ∀ u < U, ((h.board e hreach).arm u (l - J) - (h.board e hreach).arm u l)
      * ((h.board e hreach).ent ((t : ℤ) - T - u) t
        - (h.board e hreach).ent I₀ ((t : ℤ) - e + u)) = 0)
    (hsecond : ∀ u < U, ((h.board e hreach).arm u (l - J) + (h.board e hreach).arm u (l - t))
      * ((h.board e hreach).ent I ((J : ℤ) + t - e + u)
        - (h.board e hreach).ent I₀ ((t : ℤ) - e + u)) = 0) :
    let B := h.board e hreach
    ∑ u ∈ Finset.range U, (B.arm u I + B.arm u (l - t)) * B.ent (x - u) J = 0 := by
  intro B
  have z : ∀ u : ℕ, B.ent (-(T : ℤ) - u) (0 : ℕ) = 0 := fun u => by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have H := B.difference (x₁ := x) (x₂ := -(T : ℤ)) (T := T) (t := t) (I₁ := I) (I₂ := I₀)
    (J₁ := J) (J₂ := 0) (U := U) hI (by change (I₀ : ℤ) = -(T : ℤ) + t - e; omega) hJ
    (by push_cast; ring) hIl hIl₀ hJl (Nat.zero_le _) ht htl hU
    (h.board_deriv_congr hreach transfer) hquad
    (fun u hu => by
      rw [z, zero_sub, mul_neg, neg_eq_zero]
      exact hstart u hu)
    (fun u hu => by
      rw [show ((0 : ℕ) : ℤ) + t - B.e + u = (t : ℤ) - e + u by
        change ((0 : ℕ) : ℤ) + t - e + u = t - e + u; push_cast; ring]
      exact hend u hu)
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) H
  have hu' := Finset.mem_range.1 hu
  have e0 : ((0 : ℕ) : ℤ) + t - B.e + u = (t : ℤ) - e + u := by
    change ((0 : ℕ) : ℤ) + t - e + u = t - e + u
    push_cast
    ring
  have s0 : (B.arm u (B.l - J) + B.arm u (B.l - t))
      * (B.ent I ((J : ℤ) + t - B.e + u) - B.ent I₀ ((t : ℤ) - e + u)) = 0 := hsecond u hu'
  rw [z, sub_zero, e0, s0, sub_zero]
  rfl

/-! ## Identical words

For `F = G` the difference vanishes, so the hypotheses of `translated_identity` hold at any two
placements.  This shows that they are consistent on actual words; all the lists are zero. -/

theorem self_instance {F : Diagram} {l : ℕ} (hF : IsConnectedSkew F) (hl : span F = l) (e : ℕ) :
    ∃ (h : Coequal F F l)
      (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0),
      ∀ u i, (h.board e hreach).arm u i = 0 := by
  let h : Coequal F F l := ⟨hF, hF, rfl, hl⟩
  have hX : h.xM = 0 := sub_self (cM h.left h.span_left)
  have z : ∀ i j, SkewExistenceAyb.ent h.xM i j = 0 := fun i j => by
    unfold SkewExistenceAyb.ent
    rw [hX]
    split_ifs <;> rfl
  refine ⟨h, fun i j _ => z i j, fun u i => ?_⟩
  change armF (SkewExistenceAyb.ent h.xM) l e u i = 0
  unfold armF
  split_ifs
  exacts [z _ _, rfl]

end SkewExistenceAyb.Coequal
