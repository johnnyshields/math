/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.PrimaryLeadingSite
import SkewExistenceAyb.Boxes.Assembly
import SkewExistenceAyb.Layers.NoDropRows

/-!
# The first column of the positive primary

The divisor sizes of `eq:first-divisors` and the first column of `lem:original-stop`, from the
entry of the pair, the data of `lem:lowest` and the normalizing substitution `Prepared`:
`m = n - H`, the column starts at `Q`, it is carried by and generates `p ℤ`, and the row `m - Q`
has `p`-sparse higher entries through the span.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset Function SkewGluing SkewExistenceAyb SkewExistenceAyb.Induction PowerSeries

/-- The successive changes of variable are one substitution, the same for both tables. -/
theorem changed_subst_both {X Y X' Y' : ℕ → ℕ → HField} (ch : Layers.Changed X Y X' Y') :
    ∃ Ψ : PowerSeries HField, constantCoeff Ψ = 0 ∧ coeff 1 Ψ = 1 ∧
      (∀ i j, X' i j = substXY Ψ X i j) ∧ (∀ i j, Y' i j = substXY Ψ Y i j) := by
  induction ch with
  | refl =>
    exact ⟨PowerSeries.X, constantCoeff_X, coeff_one_X,
      fun i j => (Layers.substXY_X _ i j).symm, fun i j => (Layers.substXY_X _ i j).symm⟩
  | @step M M' θ r hr _ ih =>
    obtain ⟨Ψ, h0, h1, e, e'⟩ := ih
    have s0 := Layers.constantCoeff_shift θ r
    have s1 := Layers.coeff_one_shift θ hr
    have eM : M = substXY Ψ X := funext fun i => funext fun j => e i j
    have eM' : M' = substXY Ψ Y := funext fun i => funext fun j => e' i j
    have val : ∀ i a, powC (PowerSeries.subst (Layers.shift θ r) Ψ) i a
        = ∑ p ∈ range (i + 1), powC (Layers.shift θ r) i p * powC Ψ p a := Layers.powC_subst s0
    refine ⟨PowerSeries.subst (Layers.shift θ r) Ψ, ?_, ?_, fun i j => ?_, fun i j => ?_⟩
    · have : powC (PowerSeries.subst (Layers.shift θ r) Ψ) 0 1 = 0 := by
        rw [val, sum_range_one, powC_self s0 s1, one_mul]
        simp only [powC, pow_one, coeff_zero_eq_constantCoeff_apply, h0]
      simpa only [powC, pow_one, coeff_zero_eq_constantCoeff_apply] using this
    · have : powC (PowerSeries.subst (Layers.shift θ r) Ψ) 1 1 = 1 := by
        have z : powC Ψ 0 1 = 0 := by
          simp only [powC, pow_one, coeff_zero_eq_constantCoeff_apply, h0]
        have o : powC Ψ 1 1 = 1 := by simp only [powC, pow_one, h1]
        rw [val, sum_range_succ, sum_range_one, z, o, powC_self s0 s1, mul_zero, zero_add, one_mul]
      simpa only [powC, pow_one] using this
    · rw [eM, Layers.substXY_comp s0 h0]
    · rw [eM', Layers.substXY_comp s0 h0]

/-- **The first column of `lem:original-stop`** from the entry, `lem:lowest` and the normalizing
substitution, with `m = n - H`. -/
theorem primary_column {F G : Diagram} {n e H m Q t D q₀ p l : ℕ} {W : ℤ → HField}
    {co : Coequal F G (n + e)} (data : Entry co m n Q t D q₀) (LD : LeadingData co m n p l W)
    (Hm : m + H = n) {a : ℕ} (a_le : a ≤ e) {X Y : ℕ → ℕ → HField}
    (pre : Boxes.Prepared co m Q p X Y) :
    ∃ φ : PowerSeries HField, constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ i j, X i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, Y i j = substXY φ (ent co.turn.xM) i j) ∧
      (∀ i j, i + j < n - H → ent co.xM i j = 0) ∧
      (∀ i j, i + j < n → ent co.turn.xM i j = 0) ∧
      p ∣ n - H ∧ p ∣ Q ∧ 0 < Q ∧ 2 * Q + p ≤ n - H ∧
      (∀ u < Q, X (n - H - u) u = 0) ∧ X (n - H - Q) Q ≠ 0 ∧
      (∀ u, X (n - H - u) u ≠ 0 → p ∣ u) ∧
      (∀ y, 0 < y → y < H + a → X (n - H - Q) (Q + y) ≠ 0 → p ∣ y) ∧
      AddSubgroup.closure
        {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧ X (n - H - i * p) (i * p) ≠ 0 ∧
          (i : ZMod ((n - H) / p)) = z} = ⊤ := by
  obtain ⟨φ, φ0, φ1, eX, eY⟩ := changed_subst_both pre.1
  have nm : n - H = m := by omega
  have eX' : X = substXY φ (ent co.xM) := funext fun i => funext fun j => eX i j
  -- the two tables vanish below their first totals
  have low : ∀ {M : Matrix (Fin (n + e + 1)) (Fin (n + e + 1)) HField} {s : ℕ},
      VanishesBelow (ent M) (n + e) s → s ≤ n + e → ∀ i j, i + j < s → ent M i j = 0 :=
    fun v se i j ij => v i j (by omega) (by omega) ij
  have rawX := low data.vX data.mN
  have rawY := low data.vY data.nN
  have Q0 : 0 < Q := lt_of_lt_of_le data.lag_pos data.lag_le
  have Qm : Q ≤ m := by have := data.double; omega
  have mem : ∀ i ≤ m, ent co.xM i (m - i) ≠ 0 → p ∣ i := by
    intro i hi ne
    have : (i : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) :=
      LD.gen ▸ AddSubgroup.subset_closure (by
        rw [mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast, diagList,
          ite_eq_left hi]
        exact ne)
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  have pQ : p ∣ Q := mem Q Qm data.activeX
  have pm : p ∣ m := LD.p_dvd
  have p0 : 0 < p := LD.p_pos
  have pQle : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have mQ : 2 * Q + p ≤ m := by
    have a1 : Q ≤ m - Q := by
      by_contra c
      have z := data.minX (m - Q) (by omega)
      rw [Nat.sub_sub_self Qm] at z
      exact data.activeX (by rw [co.ent_skew, z, neg_zero])
    have : p ∣ m - Q - Q := Nat.dvd_sub (Nat.dvd_sub pm pQ) pQ
    have ne : m - Q - Q ≠ 0 := fun z => by
      have h := co.ent_skew Q Q
      have two : (2 : HField) * ent co.xM Q Q = 0 := by linear_combination h
      refine data.activeX ?_
      rw [show m - Q = Q by omega]
      exact (mul_eq_zero.1 two).resolve_left two_ne_zero
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) this
    omega
  -- the column is on the first diagonal, which the substitution keeps
  have diag : ∀ u ≤ m, substXY φ (ent co.xM) (m - u) u = -ent co.xM u (m - u) := by
    intro u um
    rw [substXY_diag φ0 φ1 rawX (by omega), co.ent_skew]
  have past : ∀ u, m < u → substXY φ (ent co.xM) (m - u) u = 0 := by
    intro u um
    rw [Nat.sub_eq_zero_of_le um.le, substXY_skew φ co.ent_skew,
      substXY_axis φ fun i => (ent_axis co i).1, neg_zero]
  have supp : ∀ u, substXY φ (ent co.xM) (m - u) u ≠ 0 → u ≤ m ∧ ent co.xM u (m - u) ≠ 0 := by
    intro u ne
    have um : u ≤ m := le_of_not_gt fun c => ne (past u c)
    exact ⟨um, fun z => ne (by rw [diag u um, z, neg_zero])⟩
  refine ⟨φ, φ0, φ1, eX, eY, nm.symm ▸ rawX, rawY, ?_⟩
  rw [nm, eX']
  refine ⟨pm, pQ, Q0, mQ, fun u uQ => ?_, ?_, fun u ne => ?_, fun y y0 y1 ne => ?_, ?_⟩
  · rw [diag u (by omega), data.minX u uQ, neg_zero]
  · rw [diag Q Qm]
    exact neg_ne_zero.2 data.activeX
  · obtain ⟨um, z⟩ := supp u ne
    exact mem u um z
  · by_contra py
    refine ne ?_
    rw [← eX']
    exact pre.2 y (by omega) py (by omega)
  · set M := m / p with hM
    have mM : M * p = m := Nat.div_mul_cancel pm
    set S : Set (ZMod M) := {z | ∃ i, i < M ∧ substXY φ (ent co.xM) (m - i * p) (i * p) ≠ 0 ∧
      (i : ZMod M) = z}
    set T : AddSubgroup ℤ := (AddSubgroup.closure S).comap (Int.castAddHom (ZMod M))
    have le : AddSubgroup.closure (support (intList (diagList (ent co.xM) m))) ≤
        T.map (AddMonoidHom.mulRight (p : ℤ)) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      rw [mem_support, intList] at hx
      split_ifs at hx with x0
      swap
      · exact absurd rfl hx
      obtain ⟨u, rfl⟩ : ∃ u : ℕ, x = u := ⟨x.toNat, by omega⟩
      rw [Int.toNat_natCast, diagList] at hx
      split_ifs at hx with um
      swap
      · exact absurd rfl hx
      obtain ⟨i, hi⟩ := mem u um hx
      have ult : u < m := lt_of_le_of_ne um fun c => hx (by
        rw [c, Nat.sub_self]
        exact (ent_axis co m).1)
      have iM : i < M := by
        by_contra c
        have := Nat.mul_le_mul_left p (show M ≤ i by omega)
        rw [Nat.mul_comm p M] at this
        omega
      have ip : i * p = u := by rw [hi, Nat.mul_comm]
      refine ⟨(i : ℤ), ?_, ?_⟩
      · refine AddSubgroup.subset_closure ⟨i, iM, ?_, by simp⟩
        rw [ip, diag u um]
        exact neg_ne_zero.2 hx
      · change (i : ℤ) * (p : ℤ) = (u : ℤ)
        exact_mod_cast ip
    have pmem : (p : ℤ) ∈ T.map (AddMonoidHom.mulRight (p : ℤ)) :=
      le (LD.gen.symm ▸ AddSubgroup.mem_zmultiples (p : ℤ))
    obtain ⟨s, hs, e1⟩ := pmem
    have s1 : s = 1 := by
      have pZ : (p : ℤ) ≠ 0 := by exact_mod_cast p0.ne'
      change s * (p : ℤ) = p at e1
      exact mul_right_cancel₀ pZ (by rw [e1, one_mul])
    have one : (1 : ZMod M) ∈ AddSubgroup.closure S := by
      have : ((s : ℤ) : ZMod M) ∈ AddSubgroup.closure S := hs
      rwa [s1, Int.cast_one] at this
    rw [eq_top_iff]
    intro z _
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    have := (AddSubgroup.closure S).zsmul_mem one k
    rwa [zsmul_one] at this

/-- **`eq:original-stop` from the initial normalization.** `H = n - m`, `p = L k` with
`L = d ℓ`; the remaining hypotheses are read on the normalized tables. -/
theorem original_stop_of_prepared {F G : Diagram} {n e a H m Q t D q₀ p l d ℓ k h : ℕ}
    {W : ℤ → HField} {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero k] [NeZero d]
    (pair : IsNonrotationPair F G) {co : Coequal F G (n + e)} (data : Entry co m n Q t D q₀)
    (LD : LeadingData co m n p l W) (Hm : m + H = n) (p_eq : p = d * (ℓ * k))
    {X Y : ℕ → ℕ → HField} (pre : Boxes.Prepared co m Q p X Y)
    (H_pos : 0 < H) (H_eq : H = d * h)
    (a_le : a ≤ e) (e_lt : e < a + d) (e_lt_L : e < d * ℓ) (a_lt : a < d * ℓ)
    (old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → d * ℓ ∣ u ∧ d * ℓ ∣ v)
    (leading : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (d : ℤ) ∣ s →
      (¬((d * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
      tabC Y n 0 s = c ((s / d : ℤ) : ZMod ℓ))
    (odd : ∀ x, c ((h : ZMod ℓ) - x) = -c x)
    (least : ∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0)
    -- the proper `U^a`-profile, excepting only the simultaneous `L`-pairs at `L ∣ H + a`
    (P : ZMod d → HField) (Podd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (Pleast : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n →
      ¬(((d * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - s ∧ ((d * ℓ : ℕ) : ℤ) ∣ s + a) →
      tabZ X n a 0 s = P s)
    (visible : ∀ u v, Y u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    (d_le : d ≤ e) :
    ∃ φ : PowerSeries HField, ∃ B K U₀ j₀ J E ℓ' h' : ℕ, ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧ (∀ i j, X i j = substXY φ (ent co.xM) i j) ∧
      (∀ i j, Y i j = substXY φ (ent co.turn.xM) i j) ∧
      countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K ∧ U₀ ≤ e ∧ K ∣ U₀ ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e B J ∧
      d ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = d * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' k h'
        j₀ c' ∧
      (∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → E ∣ u ∧ E ∣ v) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) = tabZ (substXY ψ (ent co.xM)) n a v y) := by
  obtain ⟨φ, φ0, φ1, eX, eY, rawX, rawY, p_m, p_Q, Q_pos, m_big, col_low, col_lead, col_supp,
    col_period, col_gen⟩ := primary_column data LD Hm a_le pre
  have eX' : X = substXY φ (ent co.xM) := funext fun i => funext fun j => eX i j
  have eY' : Y = substXY φ (ent co.turn.xM) := funext fun i => funext fun j => eY i j
  subst eX' eY' p_eq
  obtain ⟨B, K, U₀, j₀, rest⟩ :=
    original_stop_of_primary (N := k) pair co φ0 φ1 rawX rawY H_pos (by omega) H_eq p_m p_Q Q_pos
      m_big a_le e_lt e_lt_L a_lt col_low col_lead col_supp col_period col_gen old_on_L leading
      odd least P Podd Pleast profile visible d_le
  obtain ⟨J, E, ℓ', h', c', ψ, tail⟩ := rest
  exact ⟨φ, B, K, U₀, j₀, J, E, ℓ', h', c', ψ, φ0, φ1, fun _ _ => rfl, fun _ _ => rfl, tail⟩

end SkewExistenceAyb.OriginalStop
