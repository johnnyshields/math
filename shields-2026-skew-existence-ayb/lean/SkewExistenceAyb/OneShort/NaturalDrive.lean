/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NaturalStop
import SkewExistenceAyb.Layers.NoDropRows
import SkewExistenceAyb.Boundary.ReachMatch

/-!
# The natural drives at `p = Q`

`shields-2026-skew-existence-ayb.tex`, `subsec:no-drop` with `subsec:natural-heads`: the physical
rows `Q + l`, `0 < l ≤ c`, under the vanishing principal square through `c < Q`.

* `ratio_of_second_head`: the second head at an interior active position with a covering item of
  width exactly `H = N - m`.
* `ratio_of_far_head`: the second head at `m - Q`, when the caps `(Q, m - Q + u)`, `H < u ≤ c`,
  vanish.
* `naturalDrive_of_capOpening`: `Layers.NaturalDriveStatement` from the remaining case
  (`CapOpeningStatement`).
* `wider_item`: in that case each interior active position sits in a wider matched item.

The principal square does not cover the caps, which is why the drive at `m - Q` needs them.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewExistenceAyb.Classification SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff X)

variable {F B : Diagram} {N m P Q H t : ℕ} {h : Coequal F B N} {φ θ : PowerSeries HField}

private theorem layer_of' (S : StopData h φ m P Q H t) : LeadingLayer h φ m P :=
  ⟨S.lead, S.period⟩

/-- A trivial `p`th power through `H` makes `φ` the identity through `H + 1`. -/
private theorem low_of_tangent {φ θ : PowerSeries HField} {P H : ℕ} (P0 : 0 < P)
    (hφ : PowerSeries.constantCoeff φ = 0) (hθ : PowerSeries.constantCoeff θ = 1)
    (inv : φ.subst (X * θ) = X) (triv : ∀ i, 0 < i → i ≤ H → coeff i (θ ^ P) = 0) :
    ∀ n ≤ H + 1, coeff n φ = coeff n (X : PowerSeries HField) := by
  have : CharZero HField := charZero_of_injective_algebraMap (algebraMap ℚ HField).injective
  have T0 : coeff 0 θ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ]
  -- `θ` is one through `H`
  have pw1 : ∀ f : PowerSeries HField, ∀ M : ℕ, (∀ j ≤ M, coeff j f = if j = 0 then 1 else 0) →
      ∀ q j, j ≤ M → coeff j (f ^ q) = if j = 0 then 1 else 0 := by
    intro f M hf q
    have d : (X : PowerSeries HField) ^ (M + 1) ∣ f - 1 := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro j jM
      rw [map_sub, hf j (by omega), PowerSeries.coeff_one, sub_self]
    have d' : (X : PowerSeries HField) ^ (M + 1) ∣ f ^ q - 1 := by
      have := d.trans (sub_dvd_pow_sub_pow f 1 q)
      rwa [one_pow] at this
    intro j jM
    have := PowerSeries.X_pow_dvd_iff.1 d' j (by omega)
    rwa [map_sub, PowerSeries.coeff_one, sub_eq_zero] at this
  have one : ∀ j ≤ H, coeff j θ = if j = 0 then 1 else 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ i ih =>
      intro iH
      split_ifs with i0
      · rw [i0, T0]
      have below : (X : PowerSeries HField) ^ i ∣ θ - 1 := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro j ji
        rw [map_sub, ih j ji (by omega), PowerSeries.coeff_one, sub_self]
      have lin : ∀ q : ℕ, (X : PowerSeries HField) ^ (i + 1) ∣ θ ^ q - 1 - q * (θ - 1) := by
        intro q
        induction q with
        | zero => simp
        | succ q iq =>
          have two : (X : PowerSeries HField) ^ (i + 1) ∣ (θ ^ q - 1) * (θ - 1) := by
            have d1 : (X : PowerSeries HField) ^ i ∣ θ ^ q - 1 := by
              have := below.trans (sub_dvd_pow_sub_pow θ 1 q)
              rwa [one_pow] at this
            refine (pow_dvd_pow _ (show i + 1 ≤ i + i by omega)).trans ?_
            rw [pow_add]
            exact mul_dvd_mul d1 below
          have e : θ ^ (q + 1) - 1 - ((q + 1 : ℕ) : PowerSeries HField) * (θ - 1)
              = (θ ^ q - 1 - q * (θ - 1)) + (θ ^ q - 1) * (θ - 1) := by
            push_cast
            ring
          rw [e]
          exact dvd_add iq two
      have := PowerSeries.X_pow_dvd_iff.1 (lin P) i (Nat.lt_succ_self i)
      rw [map_sub, map_sub, triv i (Nat.pos_of_ne_zero i0) iH, PowerSeries.coeff_one,
        ite_eq_right i0, sub_zero, zero_sub, neg_eq_zero, ← map_natCast (PowerSeries.C),
        PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one, ite_eq_right i0,
        sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast P0.ne')
  have pw : ∀ q j, j ≤ H → coeff j (θ ^ q) = if j = 0 then 1 else 0 := pw1 θ H one
  intro n hn
  have ψ0 : PowerSeries.constantCoeff (X * θ) = 0 := by simp
  have := congrArg (coeff n) inv
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ψ0),
    finsum_eq_single _ n] at this
  · rw [← this, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      pw n 0 (by omega), ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro q ne
    rw [mul_pow, PowerSeries.coeff_X_pow_mul']
    split_ifs with c
    · rcases Nat.eq_zero_or_pos q with rfl | q0
      · have z : coeff 0 φ = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ]
        rw [z, zero_smul]
      · rw [pw q (n - q) (by omega), ite_eq_right (by omega), smul_zero]
    · rw [smul_zero]

/-- **Two natural heads give the tangent through `t`** (`subsec:natural-heads`): with the stop at
the head at `Q`, a second natural head at `a ≠ Q` with a common cut after it and a stop, and the
rows of both powers reading only the leading point. -/
private theorem tangent_of_second {a e₂ Q' : ℕ} {ℓ₁ ℓ₂ : ℕ+} (S : StopData h φ m P Q H t)
    (mN : m ≤ N)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X)
    (cov₁ : h.Covers Q H Q (Q + H)) (cBQ : IsCut B (Q + H)) (Qm : Q < m)
    (Pa : P ∣ a) (a0 : 0 < a) (am : a < m) (ne : Q ≠ a) (at' : a + t ≤ N)
    (tail₁ : ∀ i j, i ≤ Q + t → j ≤ m - Q → m < i + j → substXY φ (ent h.xM) i j = 0)
    (tail₂ : ∀ i j, i ≤ a + t → j ≤ m - a → m < i + j → substXY φ (ent h.xM) i j = 0)
    (active₂ : ent h.xM a (m - a) ≠ 0) (hℓ₁ : (ℓ₁ : ℕ) = Q + H) (hℓ₂ : (ℓ₂ : ℕ) = a + H)
    (A₂ : Activation h Q a H t e₂ ℓ₂) (tQ : t < Q) (Q' : Q' = Q) (hH : H = N - m) :
    (∀ i, 0 < i → i ≤ t → coeff i (θ ^ P) = 0) ∧
      (uA h.right Q ≠ uA h.left Q →
        ∀ i, 0 < i → i ≤ t → coeff (Q + i) (uS h.right * (uS h.left)⁻¹) = 0 ∧
          ∀ k : ℕ+, coeff (Q + i) (qS h.right k - qS h.left k) = 0) := by
  have sp := S.span
  have cF : IsCut F (Q + H) := by
    have := (natural_head (layer_of' S) S.zero S.one S.span S.HP S.PQ S.Q0 Qm S.active cov₁).2.1
    exact this
  have tP := S.tP
  have room := S.room
  obtain ⟨e, He, te, eQ, stop⟩ := stop_exists S S.PQ cF cBQ (by omega)
  obtain ⟨e₁, -, A₁⟩ := activation_of_stop (layer_of' S) S.zero S.one S.span S.HP S.PQ S.Q0 Qm
    S.active cov₁ (t := t) (D := Q) S.tP S.lag He te eQ stop ℓ₁ hℓ₁
  subst hH
  obtain ⟨triv, rows⟩ := natural_tangent h S.zero hθ inv S.below S.period mN S.tP tQ S.lag
    S.PQ Pa S.Q0 a0 ne Qm.le am.le (by omega) at' tail₁ tail₂ S.active active₂ hℓ₁ hℓ₂ A₁ A₂
  exact ⟨triv, fun lne i i0 it => rows rfl lne i i0 it⟩

/-- **The covering at `m - Q`**, from `exact_width` on the turned pair. -/
theorem covering_far (mN : N = m + H) (H0 : 0 < H) (HQ : H < Q) (Q0 : 0 < Q)
    (double : 2 * Q + 1 ≤ m) (vX : VanishesBelow (ent h.xM) N m)
    (active : ent h.xM Q (m - Q) ≠ 0) (least : ∀ i < Q, ent h.xM i (m - i) = 0)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i)
    (agree : ∀ i < Q, uA h.left i = uA h.right i) (ne : uA h.left Q ≠ uA h.right Q) :
    h.Covers (m - Q) H (m - Q) (m - Q + H) := by
  have QN : Q ≤ N := by omega
  have neg : ∀ i j, ent h.rot.xM i j = -ent h.xM i j := by
    intro i j
    rw [h.xM_rot]
    unfold SkewExistenceAyb.ent
    split_ifs <;> simp
  have agree' : ∀ i < Q, uA h.rot.left i = uA h.rot.right i := fun i hi =>
    Coefficient.uA_rotate_agree h QN agree i hi
  have ne' : uA h.rot.left Q ≠ uA h.rot.right Q := by
    intro c
    have all : ∀ i < Q + 1, uA h.rot.left i = uA h.rot.right i := fun i hi => by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with d | rfl
      · exact agree' i d
      · exact c
    have back := Coefficient.uA_rotate_agree h.rot (show Q + 1 ≤ N by omega) all Q (by omega)
    have inv : ∀ {A : Diagram} (hA : IsConnectedSkew A) (i : ℕ),
        uA (isConnectedSkew_rotate (isConnectedSkew_rotate hA)) i = uA hA i := fun hA i => by
      have := congrArg (coeff i) (rotate_rotate_uS hA)
      rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
    rw [inv h.left, inv h.right] at back
    exact ne back
  obtain ⟨cover, -⟩ := exact_width h.rot (H := H) (p := Q) mN H0 HQ
    (fun i j iN jN c => by rw [neg, vX i j iN jN c, neg_zero]) Q0 (by omega : Q < m)
    (by rw [neg]; exact neg_ne_zero.2 active)
    (fun i hi => by rw [neg, least i hi, neg_zero])
    (fun i im c => period i im (by rwa [neg, neg_ne_zero] at c)) agree' ne'
  obtain ⟨item, eN, -, -⟩ := cover
  have e1 : N - (Q + H) = m - Q := by omega
  have e2 : N - Q = m - Q + H := by omega
  refine ⟨?_, by omega, le_rfl, le_rfl⟩
  rcases item with i | i
  · have := Layers.item_of_rotate h.left h.span_left eN i
    rw [e1, e2] at this
    exact Or.inl this
  · have := Layers.item_of_rotate h.right h.span_right eN i
    rw [e1, e2] at this
    exact Or.inr this

/-- The stopping data of the head at `Q` under the vanishing principal square through `c`, with
the two end coverings and the cut of the mate after the first head. -/
theorem stopData_box {Ψ : PowerSeries HField} {c : ℕ}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (mN : N = m + H) (H0 : 0 < H) (HQ : H < Q) (Qm : Q ∣ m) (double : 2 * Q + 1 ≤ m)
    (vX : VanishesBelow (ent h.xM) N m)
    (lead : ∀ i j, i + j ≤ N → substXY Ψ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0)
    (active : ent h.xM Q (m - Q) ≠ 0) (least : ∀ i < Q, ent h.xM i (m - i) = 0)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i)
    (agree : ∀ i < Q, uA h.left i = uA h.right i) (ne : uA h.left Q ≠ uA h.right Q)
    (cQ : c < Q)
    (vanish : ∀ i j, i + Q ≤ m → j + Q ≤ m → m < i + j → i + j ≤ m + c →
      substXY Ψ (ent h.xM) i j = 0) :
    StopData h Ψ m Q Q H c ∧ h.Covers Q H Q (Q + H) ∧
      h.Covers (m - Q) H (m - Q) (m - Q + H) ∧ IsCut B (Q + H) := by
  have Q0 : 0 < Q := by omega
  have room : Q + Q ≤ m := by omega
  have layer : LeadingLayer h Ψ m Q := ⟨lead, period⟩
  have mirror : ent h.xM (m - Q) (m - (m - Q)) ≠ 0 := by
    rw [show m - (m - Q) = Q by omega, h.ent_skew]
    exact neg_ne_zero.2 active
  have pQ' : Q ∣ m - Q := Nat.dvd_sub Qm dvd_rfl
  have cov₁ := (exact_width h mN H0 HQ vX Q0 (by omega : Q < m) active least period agree ne).1
  have cov₂ := covering_far mN H0 HQ Q0 double vX active least period agree ne
  obtain ⟨c₀, c₁, c₂, c₃, -⟩ := natural_head layer zero one mN HQ dvd_rfl Q0 (by omega) active
    cov₁
  obtain ⟨d₀, d₁, -, -, -⟩ := natural_head layer zero one mN HQ pQ' (by omega) (by omega)
    mirror cov₂
  -- the short heads give `θ^Q = 1` through `H`
  obtain ⟨θ, hθ, inv⟩ := exists_subst_inverse zero one
  have tail : ∀ b : ℕ, b ≤ m → ∀ i j, i ≤ b + H → j ≤ m - b → m < i + j →
      substXY Ψ (ent h.xM) i j = 0 := fun b bm i j hi hj d => by
    rw [layer.lead i j (by omega), ite_eq_right (by omega)]
  set ℓ₁ : ℕ+ := ⟨Q + H, by omega⟩ with hℓ₁
  set ℓ₂ : ℕ+ := ⟨m - Q + H, by omega⟩ with hℓ₂
  have A₁ := activation_short layer zero one mN HQ dvd_rfl Q0 (by omega) active cov₁ (t := H)
    le_rfl Q0 agree ℓ₁ rfl
  have A₂ := activation_short layer zero one mN HQ pQ' (by omega) (by omega) mirror cov₂ (t := H)
    le_rfl Q0 agree ℓ₂ rfl
  have eH : N - m = H := by omega
  have B₁ : Activation h Q Q (N - m) H H ℓ₁ := by rw [eH] at *; exact A₁
  have B₂ : Activation h Q (m - Q) (N - m) H H ℓ₂ := by rw [eH] at *; exact A₂
  have triv := (natural_tangent h zero hθ inv vX period (by omega) HQ HQ agree dvd_rfl pQ' Q0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (tail Q (by omega))
    (tail (m - Q) (by omega)) active mirror (show (ℓ₁ : ℕ) = Q + (N - m) by rw [eH]; rfl)
    (show (ℓ₂ : ℕ) = m - Q + (N - m) by rw [eH]; rfl) B₁ B₂).1
  refine ⟨?_, cov₁, cov₂, c₃⟩
  exact
    { zero := zero
      one := one
      span := mN
      HP := HQ
      PQ := dvd_rfl
      Pm := Qm
      Q0 := Q0
      room := room
      tP := cQ
      below := vX
      period := period
      lead := lead
      vanish := vanish
      low := low_of_tangent Q0 zero hθ inv triv
      lag := agree
      headLo := c₀
      farLo := d₀
      farHi := d₁
      active := active }
/-- **The natural drives from a second natural head** (`subsec:no-drop`,
`subsec:natural-heads`): under the entry of the case at `D = Q`, with `Q` the support divisor,
`H = N - m < Q`, the leading layer through total `N` after the change `Ψ`, the vanishing of the
costs through `c < Q` with both exponents at most `m - Q`, and a covering item `[a, a + H]` at an
interior active `a`, the ratio of the two inputs has no term in degrees `Q + i`, `0 < i ≤ c`. -/
theorem ratio_of_second_head {Ψ : PowerSeries HField} {a c : ℕ}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (mN : N = m + H) (H0 : 0 < H) (HQ : H < Q) (Qm : Q ∣ m) (double : 2 * Q + 1 ≤ m)
    (vX : VanishesBelow (ent h.xM) N m)
    (lead : ∀ i j, i + j ≤ N → substXY Ψ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0)
    (active : ent h.xM Q (m - Q) ≠ 0) (least : ∀ i < Q, ent h.xM i (m - i) = 0)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i)
    (agree : ∀ i < Q, uA h.left i = uA h.right i) (ne : uA h.left Q ≠ uA h.right Q)
    (cQ : c < Q)
    (vanish : ∀ i j, i + Q ≤ m → j + Q ≤ m → m < i + j → i + j ≤ m + c →
      substXY Ψ (ent h.xM) i j = 0)
    (Qa : Q < a) (am : a < m - Q) (activeA : ent h.xM a (m - a) ≠ 0)
    (cover : h.Covers a H a (a + H)) :
    ∀ i, 0 < i → i ≤ c → coeff (Q + i) (uS h.right * (uS h.left)⁻¹) = 0 := by
  have Q0 : 0 < Q := by omega
  have room : Q + Q ≤ m := by omega
  obtain ⟨S, cov₁, -, c₃⟩ := stopData_box zero one mN H0 HQ Qm double vX lead active least
    period agree ne cQ vanish
  have layer : LeadingLayer h Ψ m Q := ⟨lead, period⟩
  have pQ' : Q ∣ m - Q := Nat.dvd_sub Qm dvd_rfl
  obtain ⟨θ, hθ, inv⟩ := exists_subst_inverse zero one
  set ℓ₁ : ℕ+ := ⟨Q + H, by omega⟩ with hℓ₁
  -- the drive at the interior head
  have Qa' : Q ∣ a := period a (by omega) activeA
  have aQ : Q + Q ≤ a := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub Qa' dvd_rfl)
    omega
  have am' : a + 2 * Q ≤ m := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub pQ' Qa')
    omega
  set ℓ₃ : ℕ+ := ⟨a + H, by omega⟩ with hℓ₃
  obtain ⟨-, cF, -, cB, -⟩ := natural_head layer zero one mN HQ Qa' (by omega) (by omega)
    activeA cover
  obtain ⟨e, He, te, eQ, stop⟩ := stop_exists S Qa' cF cB (by omega)
  obtain ⟨e₂, -, A₃⟩ := activation_of_stop layer zero one mN HQ Qa' (by omega) (by omega)
    activeA cover (t := c) (D := Q) cQ agree He te eQ stop ℓ₃ rfl
  have only : ∀ b, Q ≤ b → b + Q + c ≤ m → ∀ i j, i ≤ b + c → j ≤ m - b → m < i + j →
      substXY Ψ (ent h.xM) i j = 0 :=
    fun b bQ bm i j hi hj d => vanish i j (by omega) (by omega) d (by omega)
  have out := tangent_of_second (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₃) (Q' := Q) S (by omega) hθ inv cov₁ c₃
    (by omega) Qa' (by omega) (by omega) (by omega) (by omega) (only Q le_rfl (by omega))
    (only a (by omega) (by omega)) activeA rfl rfl A₃ (by omega) rfl (by omega)
  exact fun i i0 it => (out.2 ne.symm i i0 it).1

/-- Rows below the lag vanish (`lem:principal-prefix`, the log rows). -/
theorem rows_below_lag (h : Coequal F B N) {D : ℕ} (DN : D ≤ N)
    (agree : ∀ i < D, uA h.left i = uA h.right i) {i : ℕ} (iD : i < D) (j : ℕ) :
    ent h.xM i j = 0 := by
  by_cases jN : j ≤ N
  swap
  · unfold SkewExistenceAyb.ent
    rw [dite_eq_right (by omega)]
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · rw [ent_of_lt _ (by omega) (by omega)]
    exact h.xM_zero_row _
  refine (h.row_eq_zero_iff (by omega) i0).2 ?_ j jN
  have dvd : (PowerSeries.X : PowerSeries HField) ^ D ∣ uS h.right * (uS h.left)⁻¹ - 1 := by
    have e : uS h.right * (uS h.left)⁻¹ - 1 = (uS h.right - uS h.left) * (uS h.left)⁻¹ := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS h.left)]
    rw [e]
    refine Dvd.dvd.mul_right (PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_) _
    simp only [uS, map_sub, PowerSeries.coeff_mk, agree k hk, sub_self]
  have z := Coefficient.zlog_sub h (show 0 < D by omega) agree i (by omega)
  have zero := PowerSeries.X_pow_dvd_iff.1 dvd i iD
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at zero
  rw [zero, mul_zero, sub_eq_zero] at z
  exact z

/-- **The second head at `m - Q`** (`subsec:natural-heads`, `subsec:no-drop`): when the caps
`(Q, m - Q + u)`, `H < u ≤ c`, of the changed carrier vanish, the head at `m - Q` supplies the
second power and no interior position is needed. -/
theorem ratio_of_far_head {Ψ : PowerSeries HField} {c : ℕ}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (mN : N = m + H) (H0 : 0 < H) (HQ : H < Q) (Qm : Q ∣ m) (double : 2 * Q + 1 ≤ m)
    (vX : VanishesBelow (ent h.xM) N m)
    (lead : ∀ i j, i + j ≤ N → substXY Ψ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0)
    (active : ent h.xM Q (m - Q) ≠ 0) (least : ∀ i < Q, ent h.xM i (m - i) = 0)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i)
    (agree : ∀ i < Q, uA h.left i = uA h.right i) (ne : uA h.left Q ≠ uA h.right Q)
    (cQ : c < Q)
    (vanish : ∀ i j, i + Q ≤ m → j + Q ≤ m → m < i + j → i + j ≤ m + c →
      substXY Ψ (ent h.xM) i j = 0)
    (caps : ∀ i, m - Q + H < i → i ≤ m - Q + c → substXY Ψ (ent h.xM) i Q = 0) :
    ∀ i, 0 < i → i ≤ c → coeff (Q + i) (uS h.right * (uS h.left)⁻¹) = 0 := by
  have Q0 : 0 < Q := by omega
  obtain ⟨S, cov₁, cov₂, c₃⟩ := stopData_box zero one mN H0 HQ Qm double vX lead active least
    period agree ne cQ vanish
  have layer : LeadingLayer h Ψ m Q := ⟨lead, period⟩
  have three : Q + Q + Q ≤ m := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_sub Qm dvd_rfl) (dvd_refl Q))
    omega
  have mirror : ent h.xM (m - Q) (m - (m - Q)) ≠ 0 := by
    rw [show m - (m - Q) = Q by omega, h.ent_skew]
    exact neg_ne_zero.2 active
  have pQ' : Q ∣ m - Q := Nat.dvd_sub Qm dvd_rfl
  obtain ⟨θ, hθ, inv⟩ := exists_subst_inverse zero one
  have low : ∀ i j, j < Q → substXY Ψ (ent h.xM) i j = 0 := by
    intro i j jQ
    refine sum_eq_zero fun p _ => sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    rw [h.ent_skew, rows_below_lag h (show Q ≤ N by omega) agree (by omega), neg_zero, mul_zero]
  set ℓ₁ : ℕ+ := ⟨Q + H, by omega⟩ with hℓ₁
  set ℓ₂ : ℕ+ := ⟨m - Q + H, by omega⟩ with hℓ₂
  -- the stop of the last head is the last cut
  have far : IsCut F (m - Q + (Q + H - 1)) := by
    rw [show m - Q + (Q + H - 1) = N - 1 by omega]
    exact ⟨by rw [h.span_left]; omega, height_last h.left h.span_left⟩
  obtain ⟨e₂, -, A₂⟩ := activation_of_stop layer zero one mN HQ pQ' (by omega) (by omega) mirror
    cov₂ (t := c) (D := Q) cQ agree (e₀ := Q + H - 1) (by omega) (by omega) (by omega) far ℓ₂ rfl
  have tail₁ : ∀ i j, i ≤ Q + c → j ≤ m - Q → m < i + j → substXY Ψ (ent h.xM) i j = 0 :=
    fun i j hi hj d => vanish i j (by omega) (by omega) d (by omega)
  have tail₂ : ∀ i j, i ≤ m - Q + c → j ≤ m - (m - Q) → m < i + j →
      substXY Ψ (ent h.xM) i j = 0 := by
    intro i j hi hj d
    rcases Nat.lt_or_ge j Q with jQ | jQ
    · exact low i j jQ
    obtain rfl : j = Q := by omega
    rcases Nat.lt_or_ge (m - j + H) i with big | small
    · exact caps i big hi
    · rw [lead i j (by omega), ite_eq_right (by omega)]
  have out := tangent_of_second (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (Q' := Q) S (by omega) hθ inv cov₁ c₃
    (by omega) pQ' (by omega) (by omega) (by omega) (by omega) tail₁ tail₂ mirror rfl rfl A₂
    (by omega) rfl (by omega)
  exact fun i i0 it => (out.2 ne.symm i i0 it).1

/-- `lem:lag-marker`'s first step: with no term of `U_G / U_F` in the degrees `D + i`,
`0 < i ≤ c < D`, the physical rows `D + i` vanish. -/
theorem rows_of_ratio (h : Coequal F B N) {D c : ℕ} (D0 : 0 < D) (cD : c < D)
    (agree : ∀ i < D, uA h.left i = uA h.right i)
    (ratio : ∀ i, 0 < i → i ≤ c → coeff (D + i) (uS h.right * (uS h.left)⁻¹) = 0)
    {l : ℕ} (l0 : 0 < l) (lc : l ≤ c) (lN : D + l ≤ N) :
    ∀ j ≤ N, ent h.xM (D + l) j = 0 := by
  refine (h.row_eq_zero_iff lN (by omega)).2 ?_
  have z := Coefficient.zlog_sub h D0 agree (D + l) (by omega)
  rw [ratio l l0 lc, mul_zero, sub_eq_zero] at z
  exact z

/-- The case of `subsec:no-drop` not covered by a second natural head: if no interior active
position carries a covering item of width exactly `N - m`, the rows still vanish.  The paper takes
the second power from a genuine larger opening here (`subsec:natural-heads`, the width
alternatives).  Not proved here. -/
def LargerOpeningStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t Q q₀ →
      (∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0) →
      (∀ a, Q < a → a < m - Q → diagList (ent h.xM) m a ≠ 0 →
        ¬h.Covers a (N - m) a (a + (N - m))) →
      ∀ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField),
        Changed (ent h.xM) (ent h.turn.xM) X' Y' →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0) →
        PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ = 1 →
        AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
          AddSubgroup.zmultiples (Q : ℤ) →
        (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) →
        ∀ c < Q,
          (∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → (Q : ℤ) ≤ i → i + u ≤ (m : ℤ) - Q →
            boxX X' m φ u i = 0) →
          ∀ l, 1 ≤ l → l ≤ c → ∀ j ≤ N, ent h.xM (Q + l) j = 0

/-- What the hypotheses of the natural drives give in the variables of `ratio_of_second_head`:
`H = N - m < Q`, `Q ∣ m`, the support of the first diagonal, and one change `Ψ` of the physical
carrier, which is `φ` on `X'`, with its leading layer through total `N` and the vanishing
principal square. -/
theorem drive_data {n t q₀ c : ℕ} {X' Y' : ℕ → ℕ → HField} (mN' : m < N) (nm : n ≤ m)
    (data : Entry h m n Q t Q q₀)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) (cQ : c < Q)
    (square : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → (Q : ℤ) ≤ i → i + u ≤ (m : ℤ) - Q →
      boxX X' m φ u i = 0) :
    N - m < Q ∧ Q ∣ m ∧ (∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i) ∧
      ∃ Ψ : PowerSeries HField, PowerSeries.constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
        (∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j) ∧
        (∀ i j, i + j ≤ N → substXY Ψ (ent h.xM) i j
          = if i + j = m then ent h.xM i j else 0) ∧
        ∀ i j, i + Q ≤ m → j + Q ≤ m → m < i + j → i + j ≤ m + c →
          substXY Ψ (ent h.xM) i j = 0 := by
  have double := data.double
  obtain ⟨H, hH⟩ : ∃ H, H = N - m := ⟨_, rfl⟩
  rw [← hH]
  have H0 : 0 < H := by omega
  have NH : N = m + H := by omega
  have Q0 : 0 < Q := by omega
  -- the divisor of the case is `Q`
  obtain ⟨p, w, W, L, -⟩ := exists_leadingData data
  have pQ : p = Q := by
    have e := L.gen.symm.trans gcd
    have h₁ : (p : ℤ) ∈ AddSubgroup.zmultiples (Q : ℤ) := e ▸ AddSubgroup.mem_zmultiples _
    have h₂ : (Q : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := e.symm ▸ AddSubgroup.mem_zmultiples _
    rw [Int.mem_zmultiples_iff] at h₁ h₂
    exact Nat.dvd_antisymm (by exact_mod_cast h₂) (by exact_mod_cast h₁)
  have Qm : Q ∣ m := pQ ▸ L.p_dvd
  -- `H` is below the least period of the leading profile
  have HQ : H < Q := by
    have wQ : w ≤ Q := pQ ▸ Nat.le_of_dvd L.p_pos L.l_dvd
    obtain ⟨x, hx⟩ := Function.ne_iff.mp L.ne
    have w0 := L.l_pos
    set y : ℤ := (m : ℤ) + 1 + (x - ((m : ℤ) + 1)) % (w : ℤ) with hy
    have r0 := Int.emod_nonneg (x - ((m : ℤ) + 1)) (show (w : ℤ) ≠ 0 by omega)
    have r1 := Int.emod_lt_of_pos (x - ((m : ℤ) + 1)) (show (0 : ℤ) < w by omega)
    have Wy : W y ≠ 0 := by
      have e : y = x - (x - ((m : ℤ) + 1)) / (w : ℤ) * (w : ℤ) := by
        have := Int.emod_add_mul_ediv (x - ((m : ℤ) + 1)) (w : ℤ)
        rw [mul_comm] at this
        omega
      have back : W (x - (x - ((m : ℤ) + 1)) / (w : ℤ) * (w : ℤ)) = W x := by
        simpa using (L.least_periodic.int_mul ((x - ((m : ℤ) + 1)) / (w : ℤ))).sub_eq x
      rw [e, back]
      exact hx
    have mx : max (m : ℤ) n = m := max_eq_left (by exact_mod_cast nm)
    have := L.extra (y - m) (by omega) (by rwa [mx, add_sub_cancel])
    rw [mx] at this
    omega
  have period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i := by
    intro i im ne
    have s : (i : ℤ) ∈ Function.support (intList (diagList (ent h.xM) m)) := by
      rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast,
        diagList, ite_eq_left im]
      exact ne
    have := AddSubgroup.subset_closure s
    rw [gcd, SetLike.mem_coe, Int.mem_zmultiples_iff] at this
    exact_mod_cast this
  -- the changes of variable and `φ` are one substitution of the physical matrix
  obtain ⟨Ψ₀, a0, a1, eX⟩ := changed_subst ch
  set Ψ := PowerSeries.subst φ Ψ₀ with hΨ
  have eX' : X' = substXY Ψ₀ (ent h.xM) := funext fun i => funext fun j => eX i j
  have comp : ∀ i j, substXY φ X' i j = substXY Ψ (ent h.xM) i j := fun i j => by
    rw [eX', substXY_comp h0 a0]
  have val : ∀ i b, powC Ψ i b = ∑ p ∈ range (i + 1), powC φ i p * powC Ψ₀ p b := powC_subst h0
  have Ψ0 : PowerSeries.constantCoeff Ψ = 0 := by
    have e := val 0 1
    rw [sum_range_one, show powC Ψ₀ 0 1 = 0 from powC_of_lt a0 (by omega), mul_zero] at e
    rwa [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
  have Ψ1 : coeff 1 Ψ = 1 := by
    have e := val 1 1
    rw [sum_range_succ, sum_range_one, show powC Ψ₀ 0 1 = 0 from powC_of_lt a0 (by omega),
      mul_zero, zero_add, powC_self h0 h1, one_mul] at e
    simp only [powC, pow_one] at e
    rw [e, a1]
  -- lowest total of `X'`
  have vX' : ∀ i j, i ≤ N → j ≤ N → i + j ≤ m → X' i j = ent h.xM i j := by
    intro i j iN jN d
    rw [eX i j]
    unfold substXY
    rw [sum_eq_single i, sum_eq_single j]
    · rw [powC_self a0 a1, powC_self a0 a1, one_mul, one_mul]
    · intro q hq e
      rw [mem_range] at hq
      rw [data.vX i q iN (by omega) (by omega), mul_zero]
    · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
    · intro q hq e
      rw [mem_range] at hq
      refine sum_eq_zero fun r hr => ?_
      rw [mem_range] at hr
      rw [data.vX q r (by omega) (by omega) (by omega), mul_zero]
    · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
  have belowX' : ∀ i j, i + j < m → X' i j = 0 := fun i j d => by
    rw [vX' i j (by omega) (by omega) (by omega), data.vX i j (by omega) (by omega) d]
  have act : X' (m - Q) Q ≠ 0 := by
    rw [vX' _ _ (by omega) (by omega) (by omega), h.ent_skew]
    exact neg_ne_zero.2 data.activeX
  have triv : ∀ k, 1 ≤ k → k ≤ H + 1 → coeff k φ = if k = 1 then 1 else 0 := by
    refine trivial_of_normalized (M := X') h0 h1 (m := m) (Q := Q) (c := H) HQ (by omega) belowX'
      act (fun u u0 uH => ?_) (fun u u0 uH => low _ (by omega) _ (by omega) (by omega) (by omega))
      (fun u u0 uH => norm u u0 (by omega))
    rw [vX' _ _ (by omega) (by omega) (by omega)]
    by_contra z
    have := period (m - Q - u) (by omega) (by rwa [show m - (m - Q - u) = Q + u by omega])
    have h₁ := Nat.dvd_sub (Nat.dvd_sub Qm dvd_rfl) this
    rw [show m - Q - (m - Q - u) = u by omega] at h₁
    have := Nat.le_of_dvd u0 h₁
    omega
  have same : ∀ i j, i + j ≤ N → substXY φ X' i j = X' i j := by
    intro i j tot
    unfold substXY
    have zero : ∀ p q, p ≤ i → q ≤ j → p + H < i ∨ q + H < j → X' p q = 0 :=
      fun p q _ _ d => belowX' p q (by omega)
    have diag : ∀ i p, i ≤ p + H → powC φ i p = if i = p then 1 else 0 :=
      fun i p d => powC_near h0 triv d
    rw [sum_eq_single i, sum_eq_single j]
    · rw [diag i i (by omega), diag j j (by omega), ite_eq_left rfl, ite_eq_left rfl, one_mul,
        one_mul]
    · intro q hq e
      rw [mem_range] at hq
      rcases lt_or_ge (q + H) j with d | d
      · rw [zero i q le_rfl (by omega) (Or.inr d), mul_zero]
      · rw [diag j q d, ite_eq_right (Ne.symm e), mul_zero, zero_mul]
    · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
    · intro p hp e
      rw [mem_range] at hp
      refine sum_eq_zero fun q hq => ?_
      rw [mem_range] at hq
      rcases lt_or_ge (p + H) i with d | d
      · rw [zero p q (by omega) (by omega) (Or.inl d), mul_zero]
      · rw [diag i p d, ite_eq_right (Ne.symm e), zero_mul, zero_mul]
    · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
  have lead : ∀ i j, i + j ≤ N →
      substXY Ψ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0 := by
    intro i j tot
    rw [← comp, same i j tot]
    split_ifs with e
    · exact vX' i j (by omega) (by omega) (by omega)
    · rcases lt_or_gt_of_ne e with d | d
      · exact belowX' i j d
      · exact low i (by omega) j (by omega) d tot
  have vanish : ∀ i j, i + Q ≤ m → j + Q ≤ m → m < i + j → i + j ≤ m + c →
      substXY Ψ (ent h.xM) i j = 0 := by
    intro i j iQ jQ d e
    have key := square (i + j - m) ((m - i : ℕ) : ℤ) (by omega) (by omega) (by omega) (by omega)
    unfold boxX at key
    rw [ite_eq_left (by omega), show ((m : ℤ) - ((m - i : ℕ) : ℤ)).toNat = i by omega,
      show (((m - i : ℕ) : ℤ) + ((i + j - m : ℕ) : ℤ)).toNat = j by omega] at key
    rw [← comp]
    exact key
  exact ⟨HQ, Qm, period, Ψ, Ψ0, Ψ1, comp, lead, vanish⟩

/-- **`Layers.NaturalDriveStatement`** away from the larger openings. -/
theorem naturalDrive_of_largerOpening (large : LargerOpeningStatement) :
    NaturalDriveStatement := by
  intro N FM OB F B pair h m n Q t q₀ mN nm lose data interior X' Y' φ ch low h0 h1 gcd norm
    c cQ square l l1 lc j jN
  by_cases second : ∀ a, Q < a → a < m - Q → diagList (ent h.xM) m a ≠ 0 →
      ¬h.Covers a (N - m) a (a + (N - m))
  · exact large N FM OB F B pair h m n Q t q₀ mN nm lose data interior second X' Y' φ ch low h0
      h1 gcd norm c cQ square l l1 lc j jN
  push Not at second
  obtain ⟨a, Qa, am, activeD, cover⟩ := second
  have double := data.double
  have activeA : ent h.xM a (m - a) ≠ 0 := by
    rwa [diagList, ite_eq_left (by omega : a ≤ m)] at activeD
  have Q0 : 0 < Q := by omega
  obtain ⟨HQ, Qm, period, Ψ, Ψ0, Ψ1, -, lead, vanish⟩ := drive_data mN nm data ch low h0 h1
    gcd norm cQ square
  have ratio := ratio_of_second_head (h := h) (H := N - m) Ψ0 Ψ1 (by omega) (by omega) HQ Qm
    double data.vX lead data.activeX data.minX period data.lag_eq data.lag_ne cQ vanish Qa am
    activeA cover
  exact rows_of_ratio h Q0 cQ data.lag_eq ratio (by omega) lc (by omega) j jN

/-- The one case of `LargerOpeningStatement` left: some cap `(m - Q + u, Q)`, `H < u ≤ c`, of
the changed carrier is nonzero (`eq:one-cap`), so the head at `m - Q` cannot be driven through
`c`, and no interior active position carries a covering item of width exactly `H = N - m`.  Not
proved here. -/
def CapOpeningStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t q₀ : ℕ),
      m < N → n ≤ m → TwoReadingsLose F B → Entry h m n Q t Q q₀ →
      (∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0) →
      (∀ a, Q < a → a < m - Q → diagList (ent h.xM) m a ≠ 0 →
        ¬h.Covers a (N - m) a (a + (N - m))) →
      ∀ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField),
        Changed (ent h.xM) (ent h.turn.xM) X' Y' →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0) →
        PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ = 1 →
        AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
          AddSubgroup.zmultiples (Q : ℤ) →
        (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) →
        ∀ c < Q,
          (∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → (Q : ℤ) ≤ i → i + u ≤ (m : ℤ) - Q →
            boxX X' m φ u i = 0) →
          (∃ u, N - m < u ∧ u ≤ c ∧ substXY φ X' (m - Q + u) Q ≠ 0) →
          ∀ l, 1 ≤ l → l ≤ c → ∀ j ≤ N, ent h.xM (Q + l) j = 0

/-- **`LargerOpeningStatement`** from the case of a nonzero cap. -/
theorem largerOpening_of_capOpening (cap : CapOpeningStatement) : LargerOpeningStatement := by
  intro N FM OB F B pair h m n Q t q₀ mN nm lose data interior none X' Y' φ ch low h0 h1 gcd
    norm c cQ square l l1 lc j jN
  by_cases z : ∃ u, N - m < u ∧ u ≤ c ∧ substXY φ X' (m - Q + u) Q ≠ 0
  · exact cap N FM OB F B pair h m n Q t q₀ mN nm lose data interior none X' Y' φ ch low h0 h1
      gcd norm c cQ square z l l1 lc j jN
  have double := data.double
  have Q0 : 0 < Q := by omega
  obtain ⟨HQ, Qm, period, Ψ, Ψ0, Ψ1, comp, lead, vanish⟩ := drive_data mN nm data ch low h0 h1
    gcd norm cQ square
  have caps : ∀ i, m - Q + (N - m) < i → i ≤ m - Q + c → substXY Ψ (ent h.xM) i Q = 0 := by
    intro i lo hi
    rw [← comp]
    by_contra w
    exact z ⟨i - (m - Q), by omega, by omega, by rwa [show m - Q + (i - (m - Q)) = i by omega]⟩
  have ratio := ratio_of_far_head (h := h) (H := N - m) Ψ0 Ψ1 (by omega) (by omega) HQ Qm
    double data.vX lead data.activeX data.minX period data.lag_eq data.lag_ne cQ vanish caps
  exact rows_of_ratio h Q0 cQ data.lag_eq ratio (by omega) lc (by omega) j jN

/-- **An interior active position without a head of width `H` sits in a wider matched item**
(`subsec:natural-heads`, the width alternatives): an item `[x, x + l]`, `l > H = N - m`, of both
words covers `[a, a + H]`, its two interior words are coequal with reach at most `H`, and their
row borders agree below `l - H`. -/
theorem wider_item (h : Coequal F B N) {a : ℕ} (mN : m < N) (a0 : 0 < a) (am : a < m)
    (vX : VanishesBelow (ent h.xM) N m) (active : ent h.xM a (m - a) ≠ 0)
    (none : ¬h.Covers a (N - m) a (a + (N - m))) :
    ∃ (x l : ℕ) (D D' : Diagram) (M : Matched (D := D) (D' := D') h x l),
      x ≤ a ∧ a + (N - m) ≤ x + l ∧ N - m < l ∧
      IsPositiveItem (wordX F) (wordY F) x (x + l) ∧
      IsPositiveItem (wordX B) (wordY B) x (x + l) ∧
      M.coequal.ReachLE (N - m) ∧
      ∀ k, k + (N - m) < l → coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right) := by
  have r : h.ReachLE (N - m) := fun i j iN jN c => vX i j iN jN (by omega)
  have r' : h.swap.ReachLE (N - m) := h.vanish_swap r
  obtain ⟨A, AFB, x, y, xa, ay, item, yA⟩ := h.exists_item_of_diag mN a0 am active
  have xy := item.lt
  have yN : y < N := by
    rcases AFB with rfl | rfl
    · exact h.span_left ▸ yA
    · exact h.span_right ▸ yA
  obtain ⟨l, rfl⟩ : ∃ l, y = x + l := ⟨y - x, by omega⟩
  have wide : N - m < l := by
    by_contra c
    have xa' : x = a := by omega
    have le : l = N - m := by omega
    subst xa' le
    refine none ⟨?_, yN, le_rfl, le_rfl⟩
    rcases AFB with rfl | rfl
    · exact Or.inl item
    · exact Or.inr item
  rcases AFB with rfl | rfl
  · obtain ⟨D, hD⟩ := exists_itemOf h.left item yA
    rw [show x + l - x = l by omega] at hD
    obtain ⟨D', M, itemB⟩ := h.reach_match_item r hD item wide
    exact ⟨x, l, D, D', M, xa, ay, wide, item, itemB, M.reach_interior r, M.reach_nu r⟩
  · obtain ⟨D, hD⟩ := exists_itemOf h.right item yA
    rw [show x + l - x = l by omega] at hD
    obtain ⟨D', M, itemF⟩ := h.swap.reach_match_item r' hD item wide
    have N' : Matched (D := D') (D' := D) h x l := ⟨M.right, M.left, M.chi_eq.symm⟩
    exact ⟨x, l, D', D, N', xa, ay, wide, itemF, item, N'.reach_interior r, N'.reach_nu r⟩

/-- **`Layers.NaturalDriveStatement`** away from a nonzero cap at a wider opening. -/
theorem naturalDrive_of_capOpening (cap : CapOpeningStatement) : NaturalDriveStatement :=
  naturalDrive_of_largerOpening (largerOpening_of_capOpening cap)

end SkewExistenceAyb.OneShort
