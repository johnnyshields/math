/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderPrice
import SkewExistenceAyb.Layers.CapInput
import SkewExistenceAyb.Closeout.HolderUndo
import SkewExistenceAyb.Boundary.LowerMatch
import SkewExistenceAyb.Boundary.Width

/-!
# The holder at its exact width

`lem:holder-price` at `K = 0`, under the premise that the initial inputs through `b - 1` miss
`h_H`.  The column of `X` at the closing of the item is read from the two words: the owner gives
`-ν[s] / χ` through `eq:local-block`, a competitor entering at depth `s` gives the reciprocal of
its monic.  With the price strips this is `eq:sole-brackets` or `eq:two-brackets`, and the depth
induction makes the change and the gauges trivial below `b`.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)

/-- One reading of the holder: a coequal pair, the position `x` and width `H` of the item, and the
price strips `eq:price-strips` there, with the undo of the substitution `T`. -/
structure Reading (N b H x : ℕ) (T : PowerSeries HField) (F G : Diagram) where
  pair : Coequal F G N
  X' : ℕ → ℕ → HField
  below : ∀ p q, p + q < N - H → X' p q = 0
  room : x + H < N
  diag : ∀ i, 0 < i → i < b → X' (x + i) (N - H - (x + i)) = 0
  strip : ∀ i j, j < i → i < b → X' (x + i) (N - H - x - j) = 0
  subs : ∀ i < b, ent pair.xM (x + i) (N - (x + H))
    = SkewExistenceAyb.Slab.subst T X' (x + i) (N - H - x)

/-- A competitor of the word `A` entering at depth `s` of the item `[x, x + H]`: none, or the
item `[x + s, x + H]`. -/
def Competitor {N : ℕ} (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = N) (x H s : ℕ) :
    Prop :=
  ent (cM hA hN) (x + s) (N - (x + H)) = 0 ∨ ∃ E, ItemOf A (x + s) (H - s) E

/-- The first difference of two inputs is the first term of their ratio. -/
theorem coeff_ratio_first {A D : Diagram} (hA : IsConnectedSkew A) (hD : IsConnectedSkew D)
    {s : ℕ} (s0 : 0 < s) (low : ∀ t < s, uA hD t = uA hA t) :
    coeff s (uS hD * (uS hA)⁻¹) = uA hD s - uA hA s := by
  have inv : uS hA * (uS hA)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (uS_ne_zero hA)
  have e : uS hD * (uS hA)⁻¹ = 1 + (uS hD - uS hA) * (uS hA)⁻¹ := by
    rw [sub_mul, inv]; ring
  have z : ∀ k < s, coeff k (uS hD - uS hA) = 0 := fun k hk => by
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, low k hk, sub_self]
  have one : ∀ k < 1, coeff k ((uS hA)⁻¹ - 1) = 0 := fun k hk => by
    rw [show k = 0 by omega, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      uS, PowerSeries.coeff_mk, uA_zero, inv_one, PowerSeries.coeff_zero_one, sub_self]
  have tail : coeff s ((uS hD - uS hA) * ((uS hA)⁻¹ - 1)) = 0 :=
    coeff_mul_eq_zero_below z one s (by omega)
  rw [mul_sub, mul_one, map_sub, sub_eq_zero] at tail
  rw [e, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, tail, map_sub, uS, uS,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- **The owner's column.**  `[C_A]_{x+s, x+H} = -ν[s] / χ_D`. -/
theorem owner_column {N x H : ℕ} {A D : Diagram} (h : ItemOf A x H D) (hA : IsConnectedSkew A)
    (hN : span A = N) {s : ℕ} (hs : s ≤ H) :
    ent (cM hA hN) (x + s) (N - (x + H))
      = -(coeff s (h.nu hA) * (chi h.connected)⁻¹) := by
  have lb := h.local_block hA hN (x := s) (y := 0) hs (Nat.zero_le _)
  rw [Nat.sub_zero] at lb
  have mu0 : coeff 0 (h.mu hA) = 1 := by
    rw [ItemOf.mu, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
      PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]
  rw [lb, sum_eq_single 0]
  · simp only [Nat.zero_add, sum_range_one, Nat.sub_zero, mu0, mul_one, and_self, if_true,
      ent_cM_col_zero, zero_sub, mul_neg]
  · intro p _ hp
    simp only [Nat.zero_add, sum_range_one, ent_cM_col_zero]
    rw [if_neg (fun c => hp c.1), sub_self, mul_zero]
  · intro c
    exact absurd (mem_range.2 (Nat.succ_pos s)) c

theorem ent_xM {F G : Diagram} {N : ℕ} (h : Coequal F G N) {u v : ℕ} (hu : u ≤ N)
    (hv : v ≤ N) : ent h.xM u v
      = ent (cM h.right h.span_right) u v - ent (cM h.left h.span_left) u v := by
  rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
    ent_of_lt _ (by omega) (by omega), Coequal.xM, Matrix.sub_apply]

/-- A monic of span `w` has slope one in `h_w`. -/
theorem dh_chi_self {D : Diagram} (hD : IsConnectedSkew D) (ℓ : ℕ+) (h : span D = ℓ) :
    dh ℓ (chi hD) = 1 := by
  rw [dh_chi hD (a := ℓ) h.le, if_pos h.symm]

theorem dh_chi_above {D : Diagram} (hD : IsConnectedSkew D) (ℓ : ℕ+) (h : span D < ℓ) :
    dh ℓ (chi hD) = 0 := by
  rw [dh_chi hD (a := ℓ) h.le, if_neg (by omega)]

theorem dh_inv_eq_zero (ℓ : ℕ+) {x : HField} (hx : x ≠ 0) (h : dh ℓ x = 0) : dh ℓ x⁻¹ = 0 := by
  have e := congrArg (dh ℓ) (mul_inv_cancel₀ hx)
  rw [dh_mul, h, zero_mul, zero_add, dh_one] at e
  exact (mul_eq_zero.1 e).resolve_left hx

/-- The price strips give `[X]_{x+s, x+H} = [X]_{x, x+H} · x T[s]` while `T` is trivial below
`s`. -/
theorem Reading.undo {N b H x : ℕ} {T : PowerSeries HField} {F G : Diagram}
    (R : Reading N b H x T F G) (T0 : constantCoeff T = 1) {s : ℕ} (s0 : 0 < s) (sb : s < b)
    (low : ∀ j, 0 < j → j < s → coeff j T = 0) :
    ent R.pair.xM (x + s) (N - (x + H))
      = ent R.pair.xM x (N - (x + H)) * (x * coeff s T) := by
  have hx : x ≤ N - H := by have := R.room; omega
  have col : ∀ j < b, ent R.pair.xM (x + j) (N - (x + H))
      = R.X' x (N - H - x) * coeff j (T ^ x) := by
    intro j hj
    rw [R.subs j hj]
    exact Closeout.undo_column T0 R.below hx R.diag R.strip hj
  have c0 : coeff 0 (T ^ x) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, T0, one_pow]
  have base := col 0 (by omega)
  rw [Nat.add_zero, c0, mul_one] at base
  have pw : coeff s (T ^ x) = x * coeff s T := by
    have h := (coeff_pow_first (T := T) (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
      s0 low 1 (PowerSeries.coeff_zero_one) x).2
    rwa [mul_one, PowerSeries.coeff_one, if_neg (by omega), sub_zero] at h
  rw [col s sb, base, pw]

/-- **`lem:holder-price`, item 2, at a sole owner.**  Let `F₁` own the item at `a` and `F₂` its
turn at `z₀`, the other words not having it, competitors entering at depth `s < b` being items
closing with it, and the two initial inputs missing `h_H`.  Then below `b` the change is trivial,
both gauges are trivial and no competitor enters. -/
theorem holder_exact_sole {N b H a z₀ : ℕ} {T : PowerSeries HField}
    {F₁ G₁ F₂ G₂ D D' : Diagram} (R₁ : Reading N b H a T F₁ G₁) (R₂ : Reading N b H z₀ T F₂ G₂)
    (T0 : constantCoeff T = 1) (a0 : 0 < a) (az : a < z₀) (bH : b ≤ H)
    (I₁ : ItemOf F₁ a H D) (I₂ : ItemOf F₂ z₀ H D') (turn : chi I₂.connected = chi I₁.connected)
    (no₁ : ent (cM R₁.pair.right R₁.pair.span_right) a (N - (a + H)) = 0)
    (no₂ : ent (cM R₂.pair.right R₂.pair.span_right) z₀ (N - (z₀ + H)) = 0)
    (comp₁ : ∀ s, 0 < s → s < b → Competitor G₁ R₁.pair.right R₁.pair.span_right a H s)
    (comp₂ : ∀ s, 0 < s → s < b → Competitor G₂ R₂.pair.right R₂.pair.span_right z₀ H s)
    (lH : ℕ+) (hlH : (lH : ℕ) = H)
    (miss₁ : ∀ s < b, dh lH (uA R₁.pair.left s) = 0)
    (miss₂ : ∀ s < b, dh lH (uA R₂.pair.left s) = 0) :
    ∀ s, 0 < s → s < b → coeff s T = 0 ∧ uA I₁.connected s = uA R₁.pair.left s ∧
      uA I₂.connected s = uA R₂.pair.left s ∧
      ent (cM R₁.pair.right R₁.pair.span_right) (a + s) (N - (a + H)) = 0 ∧
      ent (cM R₂.pair.right R₂.pair.span_right) (z₀ + s) (N - (z₀ + H)) = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro s0 sb
    have r1 := R₁.room
    have r2 := R₂.room
    have zero : ∀ {A : Diagram} (hA : IsConnectedSkew A) {B : Diagram} (hB : IsConnectedSkew B),
        uA hB 0 = uA hA 0 := fun hA _ hB => by rw [uA_zero, uA_zero]
    have lowT : ∀ j, 0 < j → j < s → coeff j T = 0 := fun j j0 js => (ih j js j0 (by omega)).1
    have low₁ : ∀ t < s, uA R₁.pair.left t = uA I₁.connected t := fun t ts => by
      rcases Nat.eq_zero_or_pos t with rfl | t0
      · exact zero _ _
      · exact (ih t ts t0 (by omega)).2.1.symm
    have low₂ : ∀ t < s, uA R₂.pair.left t = uA I₂.connected t := fun t ts => by
      rcases Nat.eq_zero_or_pos t with rfl | t0
      · exact zero _ _
      · exact (ih t ts t0 (by omega)).2.2.1.symm
    have sH : s < H := by omega
    set lw : ℕ+ := ⟨H - s, by omega⟩ with hlw
    set χ := chi I₁.connected with hχ
    have χ0 : χ ≠ 0 := chi_ne_zero _
    -- the bracket of one reading
    have bracket : ∀ {F G E : Diagram} {x : ℕ} (R : Reading N b H x T F G)
        (I : ItemOf F x H E), chi I.connected = χ →
        ent (cM R.pair.right R.pair.span_right) x (N - (x + H)) = 0 →
        Competitor G R.pair.right R.pair.span_right x H s →
        (∀ t < s, uA R.pair.left t = uA I.connected t) →
        ∃ (S χ₁ : HField), dh lH S = 0 ∧ (S = 0 ∨ χ₁ * S = 1) ∧ dh lw χ₁ = 1 ∧
          ent (cM R.pair.right R.pair.span_right) (x + s) (N - (x + H)) = -S ∧
          uA I.connected s - uA R.pair.left s - χ * S = x * coeff s T := by
      intro F G E x R I hχI no comp low
      have room := R.room
      have val : ∃ (S χ₁ : HField), dh lH S = 0 ∧ (S = 0 ∨ χ₁ * S = 1) ∧
          dh lw χ₁ = 1 ∧ ent (cM R.pair.right R.pair.span_right) (x + s) (N - (x + H)) = -S := by
        rcases comp with c | ⟨E', J⟩
        · refine ⟨0, hK (H - s), dh_zero _, Or.inl rfl, ?_, by rw [c, neg_zero]⟩
          have h := dh_hK lw (H - s)
          rw [h]
          exact if_pos rfl
        · have sJ : span E' = H - s := J.span_eq
          have ex := J.extreme R.pair.right R.pair.span_right
          rw [show x + s + (H - s) = x + H by omega] at ex
          refine ⟨(chi J.connected)⁻¹, chi J.connected, ?_,
            Or.inr (mul_inv_cancel₀ (chi_ne_zero _)),
            dh_chi_self J.connected _ sJ, ex⟩
          exact dh_inv_eq_zero lH (chi_ne_zero _)
            (dh_chi_above J.connected lH (by rw [sJ, hlH]; omega))
      obtain ⟨S, χ₁, dS, cS, m1, ev⟩ := val
      refine ⟨S, χ₁, dS, cS, m1, ev, ?_⟩
      -- the two entries of the column
      have own : ∀ t ≤ H, ent (cM R.pair.left R.pair.span_left) (x + t) (N - (x + H))
          = -(coeff t (I.nu R.pair.left) * χ⁻¹) := fun t ht => by
        rw [owner_column I R.pair.left R.pair.span_left ht, hχI]
      have nu0 : coeff 0 (I.nu R.pair.left) = 1 := by
        rw [ItemOf.nu, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
          PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]
      have nus : coeff s (I.nu R.pair.left) = uA I.connected s - uA R.pair.left s :=
        coeff_ratio_first R.pair.left I.connected s0 fun t ts => (low t ts).symm
      have X0 : ent R.pair.xM x (N - (x + H)) = χ⁻¹ := by
        have o := own 0 (Nat.zero_le _)
        rw [Nat.add_zero, nu0, one_mul] at o
        rw [ent_xM R.pair (by omega) (by omega), no, o]
        ring
      have Xs : ent R.pair.xM (x + s) (N - (x + H))
          = -S + (uA I.connected s - uA R.pair.left s) * χ⁻¹ := by
        rw [ent_xM R.pair (by omega) (by omega), ev, own s (by omega), nus]
        ring
      have u := R.undo T0 s0 sb lowT
      rw [X0, Xs] at u
      have := congrArg (χ * ·) u
      simp only [mul_add, mul_inv_cancel_left₀ χ0] at this
      rw [show χ * ((uA I.connected s - uA R.pair.left s) * χ⁻¹)
        = uA I.connected s - uA R.pair.left s by field_simp] at this
      linear_combination this
    obtain ⟨S₁, χ₁, dS1, c1, m1, ev1, b1⟩ := bracket R₁ I₁ rfl no₁ (comp₁ s s0 sb) low₁
    obtain ⟨S₂, χ₂, dS2, c2, m2, ev2, b2⟩ := bracket R₂ I₂ turn no₂ (comp₂ s s0 sb) low₂
    have missD : ∀ {E : Diagram} (hE : IsConnectedSkew E), span E = H → dh lH (uA hE s) = 0 :=
      fun hE h => dh_uA hE (by rw [h, hlH]) s
    have sub : ∀ x y : HField, dh lH (x - y) = dh lH x - dh lH y := fun x y =>
      (dhHom lH).map_sub x y
    have top := dh_chi_self I₁.connected lH (by rw [I₁.span_eq, hlH])
    have sp : s < span F₁ ∧ s < span F₂ := by
      rw [R₁.pair.span_left, R₂.pair.span_left]; omega
    have spD : s < span D ∧ s < span D' := by rw [I₁.span_eq, I₂.span_eq]; omega
    have recip : S₁ = 0 ∧ S₂ = 0 := by
      have e : ((z₀ : HField)) * ((uA I₁.connected s - uA R₁.pair.left s) - χ * S₁)
          = (a : HField) * ((uA I₂.connected s - uA R₂.pair.left s) - χ * S₂) := by
        rw [b1, b2]; ring
      have nat : ∀ n : ℕ, dh lH (n : HField) = 0 := fun n => by
        have := dh_algebraMap lH (n : Lambda)
        rw [map_natCast] at this
        rw [this]; simp
      have slope : (z₀ : HField) * S₁ = a * S₂ := by
        have h := congrArg (dh lH) e
        rw [dh_mul, dh_mul, nat, nat, zero_mul, zero_mul, zero_add, zero_add, sub, sub, sub, sub,
          dh_mul, dh_mul, top, missD I₁.connected I₁.span_eq, miss₁ s sb,
          missD I₂.connected I₂.span_eq, miss₂ s sb, dS1, dS2] at h
        linear_combination -h
      have aK : (a : HField) ≠ 0 := Nat.cast_ne_zero.2 a0.ne'
      have zK : (z₀ : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      by_cases r : S₁ = 0
      · rw [r, mul_zero] at slope
        exact ⟨r, (mul_eq_zero.1 slope.symm).resolve_left aK⟩
      have r' : S₂ ≠ 0 := fun c => by
        rw [c, mul_zero] at slope
        exact r ((mul_eq_zero.1 slope).resolve_left zK)
      have r1 := c1.resolve_left r
      have r2' := c2.resolve_left r'
      have eq : (z₀ : HField) * χ₂ = a * χ₁ := by
        linear_combination (χ₁ * χ₂) * slope - (z₀ : HField) * χ₂ * r1 + (a : HField) * χ₁ * r2'
      have h := congrArg (dh lw) eq
      have nat' : ∀ n : ℕ, dh lw (n : HField) = 0 := fun n => by
        have := dh_algebraMap lw (n : Lambda)
        rw [map_natCast] at this
        rw [this]; simp
      rw [dh_mul, dh_mul, nat', nat', zero_mul, zero_mul, zero_add, zero_add, m1, m2,
        mul_one, mul_one] at h
      exact absurd (Nat.cast_injective (R := HField) h) (by omega)
    obtain ⟨r1z, r2z⟩ := recip
    rw [r1z, mul_zero, sub_zero] at b1
    rw [r2z, mul_zero, sub_zero] at b2
    obtain ⟨d1, d2⟩ := weighted_differences R₁.pair.left I₁.connected R₂.pair.left I₂.connected
      sp.1 spD.1 sp.2 spD.2 low₁ low₂ a0 az (by rw [b1, b2]; ring)
    have τ : coeff s T = 0 := by
      rw [d1] at b1
      exact (mul_eq_zero.1 b1.symm).resolve_left (Nat.cast_ne_zero.2 a0.ne')
    exact ⟨τ, sub_eq_zero.1 d1, sub_eq_zero.1 d2, by rw [ev1, r1z, neg_zero],
      by rw [ev2, r2z, neg_zero]⟩

/-- **`lem:holder-price`, item 2, at two owners** (`eq:two-brackets`).  Both words own the item
at both ends and the two extremes are nonzero; with the initial inputs missing `h_H`, the change
is trivial below `b` and so are the gauges of both owners. -/
theorem holder_exact_two {N b H a z₀ : ℕ} {T : PowerSeries HField}
    {F₁ G₁ F₂ G₂ D E D' E' : Diagram} (R₁ : Reading N b H a T F₁ G₁)
    (R₂ : Reading N b H z₀ T F₂ G₂) (T0 : constantCoeff T = 1) (a0 : 0 < a) (az : a < z₀)
    (bH : b ≤ H) (I₁ : ItemOf F₁ a H D) (J₁ : ItemOf G₁ a H E) (I₂ : ItemOf F₂ z₀ H D')
    (J₂ : ItemOf G₂ z₀ H E') (turnI : chi I₂.connected = chi I₁.connected)
    (turnJ : chi J₂.connected = chi J₁.connected)
    (active₁ : ent R₁.pair.xM a (N - (a + H)) ≠ 0)
    (active₂ : ent R₂.pair.xM z₀ (N - (z₀ + H)) ≠ 0)
    (lH : ℕ+) (hlH : (lH : ℕ) = H)
    (miss : ∀ s < b, dh lH (uA R₁.pair.left s) = 0 ∧ dh lH (uA R₁.pair.right s) = 0 ∧
      dh lH (uA R₂.pair.left s) = 0 ∧ dh lH (uA R₂.pair.right s) = 0) :
    ∀ s, 0 < s → s < b → coeff s T = 0 ∧ uA I₁.connected s = uA R₁.pair.left s ∧
      uA J₁.connected s = uA R₁.pair.right s ∧ uA I₂.connected s = uA R₂.pair.left s ∧
      uA J₂.connected s = uA R₂.pair.right s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro s0 sb
    have r1 := R₁.room
    have r2 := R₂.room
    have zero : ∀ {A : Diagram} (hA : IsConnectedSkew A) {B : Diagram} (hB : IsConnectedSkew B),
        uA hA 0 = uA hB 0 := fun hA _ hB => by rw [uA_zero, uA_zero]
    have lowT : ∀ j, 0 < j → j < s → coeff j T = 0 := fun j j0 js => (ih j js j0 (by omega)).1
    have l1 : ∀ t < s, uA R₁.pair.left t = uA I₁.connected t := fun t ts => by
      rcases Nat.eq_zero_or_pos t with rfl | t0
      · exact zero _ _
      · exact (ih t ts t0 (by omega)).2.1.symm
    have m1 : ∀ t < s, uA R₁.pair.right t = uA J₁.connected t := fun t ts => by
      rcases Nat.eq_zero_or_pos t with rfl | t0
      · exact zero _ _
      · exact (ih t ts t0 (by omega)).2.2.1.symm
    have l2 : ∀ t < s, uA R₂.pair.left t = uA I₂.connected t := fun t ts => by
      rcases Nat.eq_zero_or_pos t with rfl | t0
      · exact zero _ _
      · exact (ih t ts t0 (by omega)).2.2.2.1.symm
    have m2 : ∀ t < s, uA R₂.pair.right t = uA J₂.connected t := fun t ts => by
      rcases Nat.eq_zero_or_pos t with rfl | t0
      · exact zero _ _
      · exact (ih t ts t0 (by omega)).2.2.2.2.symm
    set χ := chi I₁.connected with hχ
    set χ' := chi J₁.connected with hχ'
    have χ0 : χ ≠ 0 := chi_ne_zero _
    have χ0' : χ' ≠ 0 := chi_ne_zero _
    have bracket : ∀ {F G D E : Diagram} {x : ℕ} (R : Reading N b H x T F G)
        (I : ItemOf F x H D) (J : ItemOf G x H E), chi I.connected = χ →
        chi J.connected = χ' → ent R.pair.xM x (N - (x + H)) ≠ 0 →
        (∀ t < s, uA R.pair.left t = uA I.connected t) →
        (∀ t < s, uA R.pair.right t = uA J.connected t) →
        χ ≠ χ' ∧ χ' * (uA I.connected s - uA R.pair.left s - (x : HField) * coeff s T)
          = χ * (uA J.connected s - uA R.pair.right s - (x : HField) * coeff s T) := by
      intro F G D E x R I J hI hJ active low low'
      have room := R.room
      have nu0 : ∀ {A D : Diagram} (I : ItemOf A x H D) (hA : IsConnectedSkew A),
          coeff 0 (I.nu hA) = 1 := fun I hA => by
        rw [ItemOf.nu, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
          PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]
      have col : ∀ t ≤ H, ent R.pair.xM (x + t) (N - (x + H))
          = coeff t (I.nu R.pair.left) * χ⁻¹ - coeff t (J.nu R.pair.right) * χ'⁻¹ := by
        intro t ht
        rw [ent_xM R.pair (by omega) (by omega),
          owner_column I R.pair.left R.pair.span_left ht,
          owner_column J R.pair.right R.pair.span_right ht, hI, hJ]
        ring
      have X0 : ent R.pair.xM x (N - (x + H)) = χ⁻¹ - χ'⁻¹ := by
        have h := col 0 (Nat.zero_le _)
        rwa [Nat.add_zero, nu0, nu0, one_mul, one_mul] at h
      have dist : χ ≠ χ' := fun c => active (by rw [X0, c, sub_self])
      refine ⟨dist, ?_⟩
      have nus : coeff s (I.nu R.pair.left) = uA I.connected s - uA R.pair.left s :=
        coeff_ratio_first R.pair.left I.connected s0 fun t ts => (low t ts).symm
      have nus' : coeff s (J.nu R.pair.right) = uA J.connected s - uA R.pair.right s :=
        coeff_ratio_first R.pair.right J.connected s0 fun t ts => (low' t ts).symm
      have u := R.undo T0 s0 sb lowT
      rw [X0, col s (by omega), nus, nus'] at u
      have h := congrArg (χ * χ' * ·) u
      have e1 : χ * χ' * ((uA I.connected s - uA R.pair.left s) * χ⁻¹
          - (uA J.connected s - uA R.pair.right s) * χ'⁻¹)
          = χ' * (uA I.connected s - uA R.pair.left s)
            - χ * (uA J.connected s - uA R.pair.right s) := by
        field_simp
      have e2 : χ * χ' * ((χ⁻¹ - χ'⁻¹) * ((x : HField) * coeff s T))
          = (χ' - χ) * ((x : HField) * coeff s T) := by
        field_simp
      try simp only at h
      rw [e1, e2] at h
      linear_combination h
    obtain ⟨dist, b1⟩ := bracket R₁ I₁ J₁ rfl rfl active₁ l1 m1
    obtain ⟨-, b2⟩ := bracket R₂ I₂ J₂ turnI turnJ active₂ l2 m2
    have missD : ∀ {A : Diagram} (hA : IsConnectedSkew A), span A = H → dh lH (uA hA s) = 0 :=
      fun hA h => dh_uA hA (by rw [h, hlH]) s
    have sub : ∀ x y : HField, dh lH (x - y) = dh lH x - dh lH y := fun x y =>
      (dhHom lH).map_sub x y
    have nat : ∀ n : ℕ, dh lH (n : HField) = 0 := fun n => by
      have := dh_algebraMap lH (n : Lambda)
      rw [map_natCast] at this
      rw [this]; simp
    have top := dh_chi_self I₁.connected lH (by rw [I₁.span_eq, hlH])
    have top' := dh_chi_self J₁.connected lH (by rw [J₁.span_eq, hlH])
    obtain ⟨h1, h2, h3, h4⟩ := miss s sb
    have dI : dh lH (uA I₁.connected s - uA R₁.pair.left s) = 0 := by
      rw [sub, missD _ I₁.span_eq, h1, sub_self]
    have dJ : dh lH (uA J₁.connected s - uA R₁.pair.right s) = 0 := by
      rw [sub, missD _ J₁.span_eq, h2, sub_self]
    have dI' : dh lH (uA I₂.connected s - uA R₂.pair.left s) = 0 := by
      rw [sub, missD _ I₂.span_eq, h3, sub_self]
    have dJ' : dh lH (uA J₂.connected s - uA R₂.pair.right s) = 0 := by
      rw [sub, missD _ J₂.span_eq, h4, sub_self]
    have dP : ∀ u v : HField, dh lH u = 0 → dh lH v = 0 →
        dh lH ((z₀ : HField) * u - a * v) = 0 := fun u v hu hv => by
      rw [sub, dh_mul, dh_mul, nat, nat, hu, hv]; ring
    have two : χ' * ((z₀ : HField) * (uA I₁.connected s - uA R₁.pair.left s)
          - a * (uA I₂.connected s - uA R₂.pair.left s))
        = χ * ((z₀ : HField) * (uA J₁.connected s - uA R₁.pair.right s)
          - a * (uA J₂.connected s - uA R₂.pair.right s)) := by
      linear_combination (z₀ : HField) * b1 - (a : HField) * b2
    have sp : s < span F₁ ∧ s < span F₂ ∧ s < span G₁ ∧ s < span G₂ := by
      rw [R₁.pair.span_left, R₂.pair.span_left, R₁.pair.span_right, R₂.pair.span_right]; omega
    have spD : s < span D ∧ s < span D' ∧ s < span E ∧ s < span E' := by
      rw [I₁.span_eq, I₂.span_eq, J₁.span_eq, J₂.span_eq]; omega
    obtain ⟨d1, d2⟩ := two_step R₁.pair.left I₁.connected R₂.pair.left I₂.connected sp.1 spD.1
      sp.2.1 spD.2.1 l1 l2 a0 az lH top top' dist dI dI' (dP _ _ dJ dJ') two
    obtain ⟨d3, d4⟩ := two_step R₁.pair.right J₁.connected R₂.pair.right J₂.connected sp.2.2.1
      spD.2.2.1 sp.2.2.2 spD.2.2.2 m1 m2 a0 az lH top' top dist.symm dJ dJ' (dP _ _ dI dI')
      two.symm
    have τ : coeff s T = 0 := by
      rw [d1, d3, zero_sub] at b1
      have : (χ' - χ) * ((a : HField) * coeff s T) = 0 := by linear_combination -b1
      have h := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 dist.symm)
      exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 a0.ne')
    exact ⟨τ, sub_eq_zero.1 d1, sub_eq_zero.1 d3, sub_eq_zero.1 d2, sub_eq_zero.1 d4⟩

/-! ### The cut premise of `lem:holder-price`, item 3 -/

/-- **Inputs before a cut miss the later letters.** -/
theorem inputs_miss_of_cut {A : Diagram} (hA : IsConnectedSkew A) {c : ℕ} (hc : c < span A)
    (cut : heightB A c = 1) (ℓ : ℕ+) (hℓ : c < (ℓ : ℕ)) : ∀ k ≤ c, dh ℓ (uA hA k) = 0 := by
  rcases Nat.eq_zero_or_pos c with rfl | c0
  · intro k hk
    rw [Nat.le_zero.1 hk, uA_zero, dh_one]
  refine (weak_system hA hc cut 0).2 (fun k => dh ℓ (uA hA k)) (by rw [uA_zero, dh_one])
    (fun j _ h => by rw [(isInput_uA hA).support j h, dh_zero]) (fun j hj => ?_)
  have h := mem_upTo.1 hj
  have d := dh_heat ℓ (uA hA) j
  rw [(isInput_uA hA).test j h.2.2 (by omega), dh_zero, if_neg (by omega), add_zero] at d
  exact d.symm

/-- At a lag `D ≤ H` the genuine cut before `D` gives the premise of `lem:holder-price`, item 2:
the initial inputs through `b - 1`, `b ≤ D`, miss `h_H`. -/
theorem miss_of_low_lag {A : Diagram} (hA : IsConnectedSkew A) {D H b : ℕ} (bD : b ≤ D)
    (DH : D ≤ H) (D0 : 0 < D) (span_lt : D - 1 < span A) (cut : heightB A (D - 1) = 1)
    (lH : ℕ+) (hlH : (lH : ℕ) = H) : ∀ s < b, dh lH (uA hA s) = 0 :=
  fun s hs => inputs_miss_of_cut hA span_lt cut lH (by omega) s (by omega)

end SkewExistenceAyb.Layers
