/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TwoWords.Consumer

/-!
# Truncated placements read in two domains

The two placements of a test read in the domains of two measured pairs, such as the root pair and a
matched item (`subsec:shifted-short`).  The multipliers, the quadratic terms and the value of the
differentiated entry follow from `eq:shorter-lists` on both pairs.  The letter bound of that value,
the weights, the fixed terms, the individual differences and the tail are hypotheses.
-/

namespace SkewExistenceAyb.TwoWords

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing
open PowerSeries (coeff)

variable {b M H c : ℕ} {Fu : ℕ → ZMod b → HField}

/-- One placement `(i, I)` in a measured domain, at distance at least `b` from the ends. -/
structure Site (N b h T t i I : ℕ) : Prop where
  I_eq : I + h = i + t
  left : b ≤ I
  right : i + T + b ≤ N
  big : 2 * b ≤ N
  exI : ¬b ∣ I
  exJ : ¬b ∣ (N - (i + T))
  exK : ¬b ∣ (N - t)

variable {F G : Diagram} {N T t i I : ℕ} {w : Coequal F G N}

/-- The multipliers of one placement, from the measurements of its domain. -/
theorem site_arms (m : Measured w H b c Fu) (S : Site N b (H + c) T t i I)
    (htb : t ≤ b) (hT : H + c < T) {u : ℕ} (hu : u < b) :
    (root m).arm u I = Fu u ((i : ZMod b) + ((t : ZMod b) - (H + c : ℕ)))
      ∧ (root m).arm u (N - (i + T)) = -Fu u ((i : ZMod b) + T - (H + c : ℕ) + u) := by
  have hs := m.step
  have hI := S.I_eq
  have hbI := S.left
  have hr := S.right
  have e1 : (I : ZMod b) = (i : ZMod b) + ((t : ZMod b) - (H + c : ℕ)) := by
    have e : ((I + (H + c) : ℕ) : ZMod b) = ((i + t : ℕ) : ZMod b) := by rw [hI]
    push_cast at e ⊢
    linear_combination e
  have castN : (N : ZMod b) = c := by
    obtain ⟨k, hk⟩ := m.span.2
    rw [show N = c + b * k by have := m.span.1; omega]
    simp
  constructor
  · rw [← e1]
    exact arm_eq m hu hbI (by omega) (by omega) fun _ => S.exI
  · rw [arm_eq m hu (by omega) (by omega) (by omega) fun _ => S.exJ]
    have := m.reflect u hu ((N - (i + T) : ℕ) : ZMod b)
    rw [show (u : ZMod b) - H - ((N - (i + T) : ℕ) : ZMod b)
        = (i : ZMod b) + T - (H + c : ℕ) + u by
      rw [Nat.cast_sub (by omega), castN]; push_cast; ring] at this
    rw [this, neg_neg]

/-- The column `N - t` of one placement. -/
theorem site_col (m : Measured w H b c Fu) (S : Site N b (H + c) T t i I)
    (ht : 0 < t) (htb : t ≤ b) {u : ℕ} (hu : u < b) :
    ((root m).arm u (N - t) + Fu u ((t : ZMod b) - (H + c : ℕ) + u))
      * ((root m).ent ((i : ℤ) - u) (i + T : ℕ)
        - (root m).ent I (((i + T : ℕ) : ℤ) + ((t : ℤ) - (H + c : ℕ)) + u)) = 0 := by
  have hs := m.step
  have hN := S.big
  have := col_term m (u := u) (t := t) (i := i) (I := I) (J := i + T) hu ht htb hN S.I_eq
    fun _ => S.exK
  have castN : (N : ZMod b) = c := by
    obtain ⟨k, hk⟩ := m.span.2
    rw [show N = c + b * k by have := m.span.1; omega]
    simp
  have r : Fu u ((N - t : ℕ) : ZMod b) = -Fu u ((t : ZMod b) - (H + c : ℕ) + u) := by
    have h := m.reflect u hu ((N - t : ℕ) : ZMod b)
    rw [show (u : ZMod b) - H - ((N - t : ℕ) : ZMod b) = (t : ZMod b) - (H + c : ℕ) + u by
      rw [Nat.cast_sub (by omega), castN]; push_cast; ring] at h
    rw [h, neg_neg]
  rw [r, sub_neg_eq_add] at this
  rwa [show ((i + T : ℕ) : ℤ) + ((t : ℤ) - (H + c : ℕ)) + u
    = ((i + T : ℕ) : ℤ) + t - (H + c : ℕ) + u by ring]

variable {F' G' : Diagram} {N' i' I' : ℕ} {w' : Coequal F' G' N'}

/-- **The truncated placement of a test in two domains**, `U = b`.  Both pairs carry the same
profiles (`eq:shorter-lists` on the root, inherited by the item). -/
noncomputable def ofTwo (m : Measured w H b c Fu) (m' : Measured w' H b c Fu) (hbM : b ∣ M)
    {D : ℕ → ZMod M → HField} {x : ZMod M} {L : ℕ} (S : Site N b (H + c) T t i I)
    (S' : Site N' b (H + c) T t i' I') (ht : 0 < t) (htb : t ≤ b) (hh : 0 < H + c)
    (hT : H + c < T) (hx : ZMod.castHom hbM (ZMod b) x = i) (hx' : (i' : ZMod b) = i)
    (hL : L ≤ N) (hL' : L ≤ N')
    (letters : ∀ n : ℕ, L ≤ n →
      dh n.toPNat' (SkewExistenceAyb.ent w.turn.xM I (N - (i + T))) = 0)
    (weights : ∀ k, k < L - t → coeff k (wS w.turn.left)⁻¹ = coeff k (wS w'.turn.left)⁻¹)
    (fixedOpen : ∀ u < b, Fu u ((i : ZMod b) + T - (H + c : ℕ) + u)
      * ((root m).ent ((t : ℤ) - T - u) t - (root m').ent ((t : ℤ) - T - u) t) = 0)
    (fixedClose : ∀ u < b, Fu u ((i : ZMod b) + ((t : ZMod b) - (H + c : ℕ)))
      * ((root m).ent ((N : ℤ) - t) ((N : ℤ) - t + T + u)
        - (root m').ent ((N' : ℤ) - t) ((N' : ℤ) - t + T + u)) = 0)
    (first : ∀ u < b, (root m).ent ((i : ℤ) - u) (i + T : ℕ)
      - (root m').ent ((i' : ℤ) - u) (i' + T : ℕ) = D (T + u) (x - u))
    (second : ∀ u < b,
      (root m).ent I (((i + T : ℕ) : ℤ) + ((t : ℤ) - (H + c : ℕ)) + u)
        - (root m').ent I' (((i' + T : ℕ) : ℤ) + ((t : ℤ) - (H + c : ℕ)) + u)
        = D (T + u) (x + (((t : ℤ) - (H + c : ℕ) : ℤ) : ZMod M)))
    {V : ℕ} (bV : b ≤ V) (hV : H + c + N < V) (hV' : H + c + N' < V)
    (tail : ∑ u ∈ Finset.Ico b V,
      ((root m).arms i T t I (i + T) u - (root m').arms i' T t I' (i' + T) u) = 0) :
    TPlacement hbM Fu (H + c) b D T x ((t : ZMod b) - (H + c : ℕ)) := by
  have hs := m.step
  have : NeZero b := ⟨by omega⟩
  have hI := S.I_eq
  have hI' := S'.I_eq
  have hr := S.right
  have hr' := S'.right
  have hN := S.big
  have hN' := S'.big
  have sh : shift (b := b) (H + c) ((t : ZMod b) - (H + c : ℕ)) = (t : ℤ) - (H + c : ℕ) := by
    unfold shift
    have e : (t : ZMod b) - (H + c : ℕ) + ((H + c - 1 : ℕ) : ZMod b) = ((t - 1 : ℕ) : ZMod b) := by
      rw [Nat.cast_sub (show 1 ≤ H + c by omega), Nat.cast_sub (show 1 ≤ t by omega)]
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  have quad : ∀ {F G : Diagram} {N : ℕ} {w : Coequal F G N} (m : Measured w H b c Fu)
      (i I : ℕ), I + (H + c) = i + t → i + T + b ≤ N → 2 * b ≤ N →
      quadPart (root m).X I (N - (i + T)) (N - t) = 0 := fun {_ _ N _} m i I h1 h2 h3 =>
    (root m).quadPart_eq_zero (by
      have := m.step
      change I + (N - (i + T)) + (N - t) + 2 * (H + c) < 2 * N
      omega)
  -- the differentiated entry, from the profiles of the two domains
  have val : SkewExistenceAyb.ent w.turn.xM I (N - (i + T))
      = SkewExistenceAyb.ent w'.turn.xM I' (N' - (i' + T)) := by
    by_cases htT : t < T
    · rw [m.reach I _ (by omega), m'.reach I' _ (by omega)]
    have key : ∀ {F G : Diagram} {N : ℕ} {w : Coequal F G N} (m : Measured w H b c Fu)
        (i I : ℕ), Site N b (H + c) T t i I →
        SkewExistenceAyb.ent w.turn.xM I (N - (i + T)) = (root m).arm (t - T) I := by
      intro F G N w m i I S
      have := S.I_eq
      have := S.right
      change _ = SkewExistenceAyb.armF (SkewExistenceAyb.ent w.turn.xM) N (H + c) (t - T) I
      rw [SkewExistenceAyb.armF, ite_eq_left (by omega),
        show N + (t - T) - (H + c) - I = N - (i + T) by omega]
    have hu : t - T < b := by omega
    rw [key m i I S, key m' i' I' S', (site_arms m S htb hT hu).1,
      (site_arms m' S' htb hT hu).1, hx']
  exact
    { B₁ := root m
      B₂ := root m'
      x₁ := i
      x₂ := i'
      t := t
      I₁ := I
      I₂ := I'
      J₁ := i + T
      J₂ := i' + T
      V := V
      le_V := bV
      reach₁ := rfl
      reach₂ := rfl
      bound₁ := hV
      bound₂ := hV'
      t_eq := by rw [sh]; ring
      t_pos := ht
      t_le₁ := by change t ≤ N; omega
      t_le₂ := by change t ≤ N'; omega
      I_eq₁ := by rw [sh]; omega
      I_eq₂ := by rw [sh]; omega
      J_eq₁ := by push_cast; ring
      J_eq₂ := by push_cast; ring
      I_le₁ := by change I ≤ N; omega
      I_le₂ := by change I' ≤ N'; omega
      J_le₁ := by change i + T ≤ N; omega
      J_le₂ := by change i' + T ≤ N'; omega
      deriv_eq := deriv_eq_deriv w.turn w'.turn m.reach m'.reach (by omega) (by omega) hL hL'
        val letters weights
      quad_eq := (quad m i I hI hr hN).trans (quad m' i' I' hI' hr' hN').symm
      arm_start₁ := fun u hu => by rw [(site_arms m S htb hT hu).1, hx]
      arm_start₂ := fun u hu => by rw [(site_arms m' S' htb hT hu).1, hx, hx']
      arm_col₁ := fun u hu => by rw [sh]; exact site_col m S ht htb hu
      arm_col₂ := fun u hu => by rw [sh]; exact site_col m' S' ht htb hu
      arm_end₁ := fun u hu => by
        change (root m).arm u (N - (i + T)) = _
        rw [(site_arms m S htb hT hu).2, hx]
      arm_end₂ := fun u hu => by
        change (root m').arm u (N' - (i' + T)) = _
        rw [(site_arms m' S' htb hT hu).2, hx, hx']
      fixed_open := fun u hu => by rw [hx]; exact fixedOpen u hu
      fixed_close := fun u hu => by rw [hx]; exact fixedClose u hu
      first := fun u hu => by rw [first u hu, sub_self, mul_zero]
      second := fun u hu => by rw [sh, second u hu, sub_self, mul_zero]
      tail := tail }

end SkewExistenceAyb.TwoWords
