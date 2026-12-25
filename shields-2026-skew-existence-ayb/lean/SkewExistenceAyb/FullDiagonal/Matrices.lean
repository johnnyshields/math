/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Caps
import SkewExistenceAyb.FullDiagonal.PostInputs
import SkewExistenceAyb.FullDiagonal.Signal

/-!
# The physical entries below the stable step

The matrix half of `shields-2026-skew-existence-ayb.tex`, `subsec:physical-growth`, for a coequal
pair.

* `_root_.SkewExistenceAyb.Coequal.physical_stable_step`: the substitution is `1 mod z^g`, the
  normalized and physical entries agree below `g`, and `U_Z / U_P = 1 mod z^g` when `q = p` and
  `g < p`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Function Finset SkewExistenceAyb.Top
open SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ}

/-- `physical_stable_step` together with the data of the two lists and the vanishing of the signal
below the step, for the pair and for the turned pair. -/
theorem Coequal.stable_data_ratio (h : Coequal F G N) {n q : ℕ}
    (hn : n ≤ N) (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d g : ℕ),
      (∀ s, 0 < s → s < g → coeff (q + s) h.ratio = 0 ∧ coeff (q + s) h.rot.ratio = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      0 < g ∧ d ∣ g ∧ g ∣ p ∧ p ∣ q ∧ (2 * g ≤ q ∨ g = p ∧ q = p) ∧
      (∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = N - n → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
        i + g ≤ N + (N - n : ℕ) - v →
        yList h φ (N - n) v (i + g) = yList h φ (N - n) v i) ∧
      (∀ k ≤ g, coeff k φ = coeff k X) ∧
      (∀ a b, a ≤ N → b ≤ N → a + b < N + g → substXY φ (ent h.xM) a b = ent h.xM a b) ∧
      (∀ a b, a ≤ N → b ≤ N → a + b < n + g →
        substXY φ (ent h.turn.xM) a b = ent h.turn.xM a b) ∧
      (q = p → g < p → ∀ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = q → span Z = q → (∀ i < q, uA hP i = uA h.left i) →
        (∀ i < q, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i) →
        (X : PowerSeries HField) ^ g ∣ uS hZ * (uS hP)⁻¹ - 1) ∧
      ∃ G₀ : ℤ → HField,
        TopLists N p d ((N - n : ℕ) : ℤ) q G₀ (xList h φ) (yList h φ (N - n)) := by
  have hqN : q ≤ N := by
    by_contra c
    exact hq (ite_eq_right c)
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun c => hq ?_
    rw [c]
    exact h.diagList_zero le_rfl
  have H : ActiveFirst h q := h.activeFirst_of_top vX hq0 hqN hq hmin
  obtain ⟨φ, p, d, G₀, h0, h1, hA, T⟩ := h.exists_topLists_all hn vX vY hq hmin ht hint
  have hp0 := T.p_pos
  have hd0 := T.d_pos
  obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le hp0.le
  obtain ⟨d', rfl⟩ := Int.eq_ofNat_of_zero_le hd0.le
  have hpq : p' ∣ q := Int.natCast_dvd_natCast.1 T.p_dvd_q
  have hpN : p' ∣ N := Int.natCast_dvd_natCast.1 T.p_dvd_N
  have hroom := T.room
  obtain ⟨g, hg0, hdg, hgp, hgq, h2g, hper, hcaps, honly⟩ := stable_step T
  obtain ⟨g', rfl⟩ := Int.eq_ofNat_of_zero_le hg0.le
  have hg1 : 1 ≤ g' := by omega
  have hgp' : g' ∣ p' := Int.natCast_dvd_natCast.1 hgp
  have hgle : g' ≤ p' := Nat.le_of_dvd (by omega) hgp'
  have hple : p' ≤ q := Nat.le_of_dvd hq0 hpq
  have vX' : ∀ i j, i + j < N → ent h.xM i j = 0 := fun i j hij =>
    vX i j (by omega) (by omega) hij
  have grid : ∀ i ≤ N, diagList (ent h.xM) N i ≠ 0 → p' ∣ i := fun i _ hi => by
    have h2 : (i : ℤ) ∈ AddSubgroup.zmultiples (p' : ℤ) := by
      rw [← hA]
      refine AddSubgroup.subset_closure ?_
      rwa [mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 h2)
  -- the substitution is trivial below `g`
  have rotM : ent h.rot.xM = fun i j => -ent h.xM i j := by
    funext i j
    exact h.ent_rot i j
  have rotS : ∀ a b, substXY φ (ent h.rot.xM) a b = -substXY φ (ent h.xM) a b := fun a b => by
    rw [rotM]
    simp only [substXY, mul_neg, sum_neg_distrib]
  have both : (∀ k ≤ g', coeff k φ = coeff k X) ∧ ∀ s, 0 < s → s < g' →
      coeff (q + s) h.ratio = 0 ∧ coeff (q + s) h.rot.ratio = 0 := by
    by_cases hqp : q = p'
    · -- the principal square is empty below `g`
      obtain ⟨V, hV, hinv⟩ := exists_subst_inverse h0 h1
      have hcq : g' - 1 < q := by omega
      have above : ∀ a b, a ≤ N - q → b ≤ N - q → N < a + b → a + b ≤ N + (g' - 1) →
          substXY φ (fun i j => ent h.xM i j) a b = 0 := by
        intro a b ha hb hN hc
        by_contra hne
        have e : xList h φ (a + b - N) ((N : ℤ) - a) = substXY φ (ent h.xM) a b := by
          rw [xList, ite_eq_left (by omega), show ((N : ℤ) - ((N : ℤ) - a)).toNat = a by omega,
            show ((N : ℤ) - a + ((a + b - N : ℕ) : ℤ)).toNat = b by omega]
        have := (honly (a + b - N) (by omega) (by omega) ((N : ℤ) - a) (e ▸ hne)).2
        omega
      have hsignal := h.signal_of_rows vX hq hmin hint (hqp ▸ hA) h0 h1 hcq
        (fun u i hu0 hu hpi hiu => by
          by_contra hne
          have := (honly u hu0 (by omega) i hne).2
          omega)
      have hQ : PrincipalSquare h q (N / q) (g' - 1) φ V :=
        { toActiveFirst := H
          span_eq := (Nat.div_mul_cancel (hqp ▸ hpN)).symm
          three_le := (Nat.le_div_iff_mul_le hq0).2 (by omega)
          grid := fun i hi hk => by
            rw [hqp]
            exact grid i hi (by rwa [← h.diagK_eq_diagList hi])
          lt_lag := hcq
          zero := h0
          one := h1
          unit := hV
          inverse := hinv
          above := above }
      have := (hQ.conclusion hsignal).1
      have dneg : diagList (ent h.rot.xM) N = fun i => -diagList (ent h.xM) N i := by
        funext i
        unfold diagList
        rw [rotM]
        split_ifs <;> simp
      have hsignal' := h.rot.signal_of_rows (q := q) (c := g' - 1) (φ := φ)
        (fun i j hi hj hij => by rw [rotM]; exact neg_eq_zero.2 (vX i j hi hj hij))
        (by rw [dneg]; exact neg_ne_zero.2 hq)
        (fun i hi => by rw [dneg]; exact neg_eq_zero.2 (hmin i hi))
        (by
          obtain ⟨a, h1, h2, h3⟩ := hint
          exact ⟨a, h1, h2, by rw [dneg]; exact neg_ne_zero.2 h3⟩)
        (by
          have e : intList (diagList (ent h.rot.xM) N) = -intList (diagList (ent h.xM) N) := by
            funext z
            rw [dneg, Pi.neg_apply]
            unfold intList
            split_ifs <;> simp
          rw [e, support_neg]
          exact hqp ▸ hA)
        h0 h1 hcq
        (fun u i hu0 hu hpi hiu => by
          have z : xList h φ u i = 0 := by
            by_contra hne
            have := (honly u hu0 (by omega) i hne).2
            omega
          unfold xList at z ⊢
          split_ifs at z ⊢
          · rw [rotS, z, neg_zero]
          · rfl)
      exact ⟨fun k hk => this k (by omega),
        fun s hs0 hs => ⟨hsignal s hs0 (by omega), hsignal' s hs0 (by omega)⟩⟩
    · have hvan : ∀ a ≤ N, ∀ b ≤ N, N < a + b → a + b ≤ N + (g' - 1) →
          substXY φ (ent h.xM) a b = 0 := by
        intro a ha b hb hN hc
        by_contra hne
        have e : xList h φ (a + b - N) ((N : ℤ) - a) = substXY φ (ent h.xM) a b := by
          rw [xList, ite_eq_left (by omega), show ((N : ℤ) - ((N : ℤ) - a)).toNat = a by omega,
            show ((N : ℤ) - a + ((a + b - N : ℕ) : ℤ)).toNat = b by omega]
        exact hqp (by
          exact_mod_cast (honly (a + b - N) (by omega) (by omega) ((N : ℤ) - a) (e ▸ hne)).1)
      have gridK : ∀ i ≤ N, h.diagK i ≠ 0 → p' ∣ i := fun i hi hk =>
        grid i hi (by rwa [← h.diagK_eq_diagList hi])
      have P1 := post_agree_ratio H hpq gridK (by omega) (show g' - 1 < p' by omega) h0 h1 hvan
      have P2 := post_agree_ratio H.rot hpq
        (fun i hi hk => gridK i hi (by rwa [h.diagK_rot, neg_ne_zero] at hk))
        (by omega) (show g' - 1 < p' by omega) h0 h1
        (fun a ha b hb hN hc => by rw [rotS, hvan a ha b hb hN hc, neg_zero])
      exact ⟨fun k hk => P1.1 k (by omega),
        fun s hs0 hs => ⟨P1.2 s hs0 (by omega), P2.2 s hs0 (by omega)⟩⟩
  have triv := both.1
  have eqX : ∀ a b, a ≤ N → b ≤ N → a + b < N + g' →
      substXY φ (ent h.xM) a b = ent h.xM a b := fun a b _ _ hab =>
    substXY_eq_self hg1 triv (fun i j _ _ hij => vX' i j hij) hab
  have eqY : ∀ a b, a ≤ N → b ≤ N → a + b < n + g' →
      substXY φ (ent h.turn.xM) a b = ent h.turn.xM a b := fun a b ha hb hab =>
    substXY_eq_self hg1 triv (fun i j hi hj hij => vY i j (by omega) (by omega) hij) hab
  refine ⟨φ, p', d', g', both.2, h0, h1, by omega, Int.natCast_dvd_natCast.1 hdg, hgp', hpq, ?_,
    fun v hv0 hv i hi hi0 hiN hiH => ?_, triv, eqX, eqY, fun hqp hgp2 P Z hP hZ hPs hZs hPu hZu => ?_, G₀, T⟩
  · rcases h2g with h | ⟨h1, h2⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · exact hper v hv0 (by exact_mod_cast hv) i (fun e => hi (by exact_mod_cast e)) hi0 hiN hiH
  · refine PowerSeries.X_pow_dvd_iff.2 fun u hu => ?_
    have hP0 := (H.cap_row hP hZ hPs hZs hPu hZu).2
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · have c : ∀ {A : Diagram} (hA : IsConnectedSkew A),
          PowerSeries.constantCoeff (uS hA) = 1 := fun hA => by
        rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_mul,
        PowerSeries.constantCoeff_inv, c, c, map_one, inv_one, mul_one, sub_self]
    have hcap := (hcaps (by exact_mod_cast hqp) (by exact_mod_cast hgp2) u hu0
      (by exact_mod_cast hu)).2
    have e : xList h φ u ((N : ℤ) - p') = ent h.xM q (N - q + u) := by
      rw [xList, ite_eq_left (by omega), show ((N : ℤ) - ((N : ℤ) - p')).toNat = q by omega,
        show ((N : ℤ) - p' + u).toNat = N - q + u by omega]
      exact eqX _ _ hqN (by omega) (by omega)
    rw [e, hP0 u (by omega)] at hcap
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right hu0.ne', sub_zero]
    exact (mul_eq_zero.1 hcap).resolve_left H.active

/-- `physical_stable_step` together with the data of the two lists. -/
theorem Coequal.stable_data (h : Coequal F G N) {n q : ℕ}
    (hn : n ≤ N) (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d g : ℕ),
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      0 < g ∧ d ∣ g ∧ g ∣ p ∧ p ∣ q ∧ (2 * g ≤ q ∨ g = p ∧ q = p) ∧
      (∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = N - n → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
        i + g ≤ N + (N - n : ℕ) - v →
        yList h φ (N - n) v (i + g) = yList h φ (N - n) v i) ∧
      (∀ k ≤ g, coeff k φ = coeff k X) ∧
      (∀ a b, a ≤ N → b ≤ N → a + b < N + g → substXY φ (ent h.xM) a b = ent h.xM a b) ∧
      (∀ a b, a ≤ N → b ≤ N → a + b < n + g →
        substXY φ (ent h.turn.xM) a b = ent h.turn.xM a b) ∧
      (q = p → g < p → ∀ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = q → span Z = q → (∀ i < q, uA hP i = uA h.left i) →
        (∀ i < q, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i) →
        (X : PowerSeries HField) ^ g ∣ uS hZ * (uS hP)⁻¹ - 1) ∧
      ∃ G₀ : ℤ → HField,
        TopLists N p d ((N - n : ℕ) : ℤ) q G₀ (xList h φ) (yList h φ (N - n)) := by
  obtain ⟨φ, p, d, g, -, rest⟩ := h.stable_data_ratio (n := n) (q := q) hn vX vY hq hmin ht hint
  exact ⟨φ, p, d, g, rest⟩

/-- **The physical entries below the stable step**, for a coequal pair on a full diagonal.  There
is a step `g ∣ p` at which the lists of the actual matrices have period `g`, the normalizing
substitution is `z + O(z^{g+1})`, the normalized and physical entries agree below `g`, and, when
`q = p` and `g < p`, `U_Z / U_P = 1 mod z^g` for the two end caps. -/
theorem Coequal.physical_stable_step (h : Coequal F G N) {n q : ℕ}
    (hn : n ≤ N) (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d g : ℕ),
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      0 < g ∧ d ∣ g ∧ g ∣ p ∧ p ∣ q ∧ (2 * g ≤ q ∨ g = p ∧ q = p) ∧
      (∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = N - n → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
        i + g ≤ N + (N - n : ℕ) - v →
        yList h φ (N - n) v (i + g) = yList h φ (N - n) v i) ∧
      (∀ k ≤ g, coeff k φ = coeff k X) ∧
      (∀ a b, a ≤ N → b ≤ N → a + b < N + g → substXY φ (ent h.xM) a b = ent h.xM a b) ∧
      (∀ a b, a ≤ N → b ≤ N → a + b < n + g →
        substXY φ (ent h.turn.xM) a b = ent h.turn.xM a b) ∧
      (q = p → g < p → ∀ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = q → span Z = q → (∀ i < q, uA hP i = uA h.left i) →
        (∀ i < q, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i) →
        (X : PowerSeries HField) ^ g ∣ uS hZ * (uS hP)⁻¹ - 1) := by
  obtain ⟨φ, p, d, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
    h.stable_data hn vX vY hq hmin ht hint
  exact ⟨φ, p, d, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end SkewExistenceAyb
