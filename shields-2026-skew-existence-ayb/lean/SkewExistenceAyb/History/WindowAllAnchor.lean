/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowAllJointQuiet

/-!
# `subsec:lag-row`: the first cutoff and the anchor in the all-argument choice

* The normalization `X_{m-Q,Q+r} = 0`, `0 < r < p`, is kept above the span.
* At a cost `≤ e` there is no private post pair and none with a high protected grid argument, since
  the first high-counted cost exceeds `e`.  A grid argument which is not high protected remains.
* On the anchor row `a - q` every later coefficient and every post vanishes, so `eq:short-older`
  there is the `q`-step of `V_{R-a}` on the short starts.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction SkewExistenceAyb.Layers

open private subst_at from SkewExistenceAyb.Boxes.Assembly

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **The normalization kept above the span**: `X_{m-Q,Q+r} = 0` for every `0 < r < p`. -/
theorem exists_prepared_above (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) :
    ∃ X Y, Prepared h m Q p X Y ∧ Normalized (m + p) m Q p X := by
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have Qm : Q ≤ m := by omega
  have mN := data.mN
  have mem : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → p ∣ i := by
    intro i hi ne
    have : (i : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) :=
      LD.gen ▸ AddSubgroup.subset_closure (by
        rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast, diagList,
          ite_eq_left hi]
        exact ne)
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  have pmQ : p ∣ m - Q := Nat.dvd_sub LD.p_dvd pQ
  have main : ∀ K, ∃ X Y, Changed (ent h.xM) (ent h.turn.xM) X Y ∧
      ∀ r, 1 ≤ r → (r ≤ K ∨ m + r ≤ N) → r ≤ K → r < p ∨ m + r ≤ N → ¬p ∣ r →
        X (m - Q) (Q + r) = 0 := by
    intro K
    induction K with
    | zero => exact ⟨_, _, Changed.refl, fun r r1 _ r0 => by omega⟩
    | succ K ih =>
      obtain ⟨X, Y, c, zero⟩ := ih
      by_cases good : ¬p ∣ K + 1 ∧ (K + 1 < p ∨ m + (K + 1) ≤ N)
      swap
      · refine ⟨X, Y, c, fun r r1 _ rK rp pr => ?_⟩
        have : r ≠ K + 1 := fun e => good ⟨e ▸ pr, e ▸ rp⟩
        exact zero r r1 (Or.inl (by omega)) (by omega) rp pr
      obtain ⟨R, dX, -⟩ := reduced_of_changed h data.vX data.vY c
      have KN : Q + (K + 1) ≤ N := by rcases good.2 with g | g <;> omega
      have aQ : X (m - Q) Q = ent h.xM (m - Q) Q := dX _ _ (by omega) (by omega) (by omega)
      have aQ0 : X (m - Q) Q ≠ 0 := by
        rw [aQ, h.ent_skew]
        exact neg_ne_zero.2 data.activeX
      set θ : HField := -X (m - Q) (Q + (K + 1)) / ((Q : HField) * X (m - Q) Q) with hθ
      have r1 : 1 ≤ K + 1 := by omega
      refine ⟨_, _, Changed.step θ (K + 1) r1 c, fun r r1' _ rK rp pr => ?_⟩
      rcases rK.lt_or_eq with lt | rfl
      · have rN : Q + r ≤ N := by omega
        have same : substXY (shift θ (K + 1)) X (m - Q) (Q + r) = X (m - Q) (Q + r) := by
          rw [substXY, sum_eq_single (m - Q), sum_eq_single (Q + r)]
          · rw [powC_shift θ (K + 1) (by omega), powC_shift θ (K + 1) (by omega),
              ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
          · intro j hj ne
            rw [mem_range] at hj
            rcases lt_or_ge (Q + r) (j + (K + 1)) with c' | c'
            · rw [powC_shift θ (K + 1) c', ite_eq_right (Ne.symm ne), mul_zero, zero_mul]
            · rw [R.belowX (m - Q) j (by omega) (by omega) (by omega), mul_zero]
          · exact fun c' => absurd (mem_range.2 (by omega)) c'
          · intro i hi ne
            rw [mem_range] at hi
            refine sum_eq_zero fun j hj => ?_
            rw [mem_range] at hj
            rcases lt_or_ge (m - Q) (i + (K + 1)) with c' | c'
            · rw [powC_shift θ (K + 1) c', ite_eq_right (Ne.symm ne), zero_mul, zero_mul]
            · rw [R.belowX i j (by omega) (by omega) (by omega), mul_zero]
          · exact fun c' => absurd (mem_range.2 (by omega)) c'
        rw [same]
        exact zero r r1' (Or.inl (by omega)) (by omega) rp pr
      · rw [subst_at θ r1 (a := m - Q) (b := Q) (M := m)
            (fun i j hi hj c' => R.belowX i j (by omega) (by omega) c') (by omega)]
        · have Qne : (Q : HField) ≠ 0 := Nat.cast_ne_zero.2 Q0.ne'
          rw [hθ]
          field_simp
          ring
        · intro le
          by_contra ne
          have e := dX (m - Q - (K + 1)) (Q + (K + 1)) (by omega) (by omega) (by omega)
          rw [e] at ne
          have pi := mem (m - Q - (K + 1)) (by omega)
            (by rwa [show m - (m - Q - (K + 1)) = Q + (K + 1) by omega])
          refine pr ?_
          have := Nat.dvd_sub pmQ pi
          rwa [show m - Q - (m - Q - (K + 1)) = K + 1 by omega] at this
  obtain ⟨X, Y, c, zero⟩ := main (N + p)
  have p0 := LD.p_pos
  refine ⟨X, Y, ⟨c, fun r r1 pr mr => zero r r1 (Or.inr mr) (by omega) (Or.inr mr) pr⟩,
    fun r r1 pr mr => ?_⟩
  have rp : r < p := lt_of_le_of_ne (by omega) fun e => pr (e ▸ dvd_rfl)
  exact zero r r1 (Or.inl (by omega)) (by omega) (Or.inl rp) pr

/-- **No private and no high protected post at a cost `≤ e`** in the all-argument choice. -/
theorem no_high_post_below (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y)
    {R s γ e : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (large : 5 ≤ R)
    (γs : γ < s) (es : e < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (Ds : D ≠ s) (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e s f)
    (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u) :
    ∀ u, γ < u → u ≤ e → ∀ I J, I + J = R * s + u → I ≤ N → J ≤ N →
      (s ∣ I → HighArg (earlierGcd X R s (p / s)) R (I / s)) →
      (s ∣ J → HighArg (earlierGcd X R s (p / s)) R (J / s)) → X I J = 0 := by
  intro u γu ue I J sum IN JN hI hJ
  by_contra ne
  set L := earlierGcd X R s (p / s) with hL
  have ex : ∃ κ, γ < κ ∧ ∃ I J, I + J = R * s + κ ∧ I ≤ N ∧ J ≤ N ∧
      (s ∣ I → HighArg L R (I / s)) ∧ (s ∣ J → HighArg L R (J / s)) ∧ X I J ≠ 0 :=
    ⟨u, γu, I, J, sum, IN, JN, hI, hJ, ne⟩
  classical
  set κ := Nat.find ex with hκ
  have spec := Nat.find_spec ex
  rw [← hκ] at spec
  obtain ⟨γκ, I', J', sum', IN', JN', hI', hJ', ne'⟩ := spec
  have κu : κ ≤ u := Nat.find_min' ex ⟨γu, I, J, sum, IN, JN, hI, hJ, ne⟩
  have κs : κ < s := by omega
  have first : FirstCounted X N R s γ L κ := by
    intro w γw wκ I J sum IN JN hI hJ
    by_contra c
    exact Nat.find_min ex wκ ⟨γw, I, J, sum, IN, JN, hI, hJ, c⟩
  have nonempty : (countedSet X N R s L κ).Nonempty := by
    have J'eq : R * s + κ - I' = J' := by omega
    exact ⟨I', mem_countedSet.2 ⟨IN', by omega, by omega, by rwa [J'eq], hI',
      fun d => by rw [J'eq] at d ⊢; exact hJ' d⟩⟩
  have gridN : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (NR ▸ le)
  have twoD := two_le_lag pair data pre gridN Ds
  obtain ⟨_, _, _, sum_le, _⟩ := counted_gcd_facts (arrayFacts data pre) κs nonempty
  have rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J →
      I + J < R * s + (κ + countedGcd X N R s L κ) → X I J = 0 :=
    fun I J _ Il _ _ => rows_below_lag pair data pre I (by omega) J
  have := first_cost_gt data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid first nonempty
    rows f (fun j jv => read j (by rw [← hL] at jv; omega)) zero least
  omega

/-- **The first cutoff.**  With the residual posts at grid arguments which are not high protected
excluded, there is no post at all through cost `e`; so `R s ≤ n + κ` with `κ = e + 1`. -/
theorem nopost_through_e (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y)
    {R s γ e : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (large : 5 ≤ R)
    (γs : γ < s) (es : e < s) (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (Ds : D ≠ s) (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e s f)
    (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u)
    (residual : ∀ u, γ < u → u ≤ e → ∀ y J, y * s + J = R * s + u → y ≤ R →
      ¬HighArg (earlierGcd X R s (p / s)) R y → X (y * s) J = 0) :
    (∀ I J, R * s + γ < I + J → I + J < R * s + (e + 1) → X I J = 0) ∧
      R * s ≤ n + (e + 1) := by
  refine ⟨fun I J above upto => ?_, by omega⟩
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  have gridN : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (NR ▸ le)
  have twoD := two_le_lag pair data pre gridN Ds
  have lag := rows_below_lag pair data pre
  have col : ∀ I J, J < D → X I J = 0 := fun I J small => by
    rw [H.X_skew, lag J small I, neg_zero]
  -- an index above `N` leaves a partner below the lag
  by_cases IN : I ≤ N
  swap
  · exact col I J (by omega)
  by_cases JN : J ≤ N
  swap
  · exact lag I (by omega) J
  set u := I + J - R * s with hu
  have sum : I + J = R * s + u := by omega
  have γu : γ < u := by omega
  have ue : u ≤ e := by omega
  have noHigh := no_high_post_below pair data LD pQ lowm mN pre sp aR large γs es NR nN grid Ds f
    read zero least u γu ue
  -- a low grid argument is the residual case
  have low : ∀ I J, I + J = R * s + u → J ≤ N → s ∣ I →
      ¬HighArg (earlierGcd X R s (p / s)) R (I / s) → X I J = 0 := by
    intro I J sum _ sI nh
    obtain ⟨y, rfl⟩ := sI
    rw [Nat.mul_div_cancel_left y s0] at nh
    rw [mul_comm s y] at sum ⊢
    by_cases yR : y ≤ R
    · exact residual u γu ue y J sum yR nh
    · have := Nat.mul_le_mul_right s (show R + 1 ≤ y by omega)
      rw [Nat.succ_mul] at this
      omega
  by_cases hI : s ∣ I → HighArg (earlierGcd X R s (p / s)) R (I / s)
  swap
  · rw [Classical.not_imp] at hI
    exact low I J sum JN hI.1 hI.2
  by_cases hJ : s ∣ J → HighArg (earlierGcd X R s (p / s)) R (J / s)
  swap
  · rw [Classical.not_imp] at hJ
    rw [H.X_skew, low J I (by omega) IN hJ.1 hJ.2, neg_zero]
  exact noHigh I J sum IN JN hI hJ

/-- **On the anchor row every later coefficient vanishes**, the terminal one included. -/
theorem anchor_later (pre : Prepared h m Q p X Y) {a q R s : ℕ} (s0 : 0 < s) (am : a * s = m)
    (qs : q * s = Q) (qa : q ≤ a) (RN : R * s ≤ N) (width : (R - a + 1) * s ≤ p) :
    ∀ c, a < c → c ≤ R → X ((a - q) * s) ((c - (a - q)) * s) = 0 := by
  intro c ac cR
  have first : (a - q) * s = m - Q := by rw [Nat.sub_mul, am, qs]
  have second : (c - (a - q)) * s = Q + (c - a) * s := by
    rw [← qs, ← add_mul]
    congr 1
    omega
  have pos : 0 < (c - a) * s := Nat.mul_pos (by omega) s0
  have below : (c - a) * s < p := by
    have := Nat.mul_le_mul_right s (show c - a + 1 ≤ R - a + 1 by omega)
    rw [Nat.succ_mul] at this
    omega
  have total : m + (c - a) * s ≤ N := by
    have e : m + (c - a) * s = c * s := by
      rw [← am, ← add_mul]
      congr 1
      omega
    have := Nat.mul_le_mul_right s cR
    omega
  rw [first, second]
  exact pre.2 _ pos (fun d => absurd (Nat.le_of_dvd pos d) (by omega)) total

/-- **Every post vanishes on the anchor row**, by the normalization above the span. -/
theorem anchor_post (above : Normalized (m + p) m Q p X) {a q R s γ u : ℕ} (am : a * s = m)
    (qs : q * s = Q) (qa : q ≤ a) (aR : a ≤ R) (γu : γ < u) (us : u < s)
    (width : (R - a + 1) * s ≤ p) : postCoeff X R s u ((a - q) * s) = 0 := by
  have first : (a - q) * s = m - Q := by rw [Nat.sub_mul, am, qs]
  have Rm : R * s = m + (R - a) * s := by
    rw [← am, ← add_mul]
    congr 1
    omega
  have Qm : Q ≤ m := by
    rw [← qs, ← am]
    exact Nat.mul_le_mul_right s qa
  have small : (R - a) * s + u < p := by
    rw [Nat.succ_mul] at width
    omega
  unfold postCoeff
  rw [ite_eq_left (by rw [first]; omega),
    show R * s + u - (a - q) * s = Q + ((R - a) * s + u) by omega, first]
  exact above _ (by omega) (fun d => absurd (Nat.le_of_dvd (by omega) d) (by omega)) (by omega)

/-- **The `q`-step at the anchor**: `V_{R-a}(i) = V_{R-a}(i - q)` on the short starts. -/
theorem anchor_step (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) (above : Normalized (m + p) m Q p X) (mn : m < n)
    {R s γ e v τ σ κH i : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R)
    (RP : R - m / s < p / s) (large : 5 ≤ R) (γs : γ < s) (es : e < s) (γκ : γ < κH)
    (κs : κH < s) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s) (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (Ds : D ≠ s)
    (choice : ¬(earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0))
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κH)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κH).Nonempty)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e s f) (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u)
    (residual : ∀ u, γ < u → u ≤ e → ∀ y J, y * s + J = R * s + u → y ≤ R →
      ¬HighArg (earlierGcd X R s (p / s)) R y → X (y * s) J = 0)
    (vg : v < κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH)
    (start : R - (m / s - Q / s) + 1 ≤ i) (finish : i ≤ R - 1) :
    table Y n v s τ (R - m / s) i = table Y n v s τ (R - m / s) ((i : ℤ) - (Q / s : ℕ)) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  set a := m / s with ha
  set q := Q / s with hq
  have am : a * s = m := Nat.div_mul_cancel sm
  have qs : q * s = Q := Nat.div_mul_cancel sQ
  have qa : q < a := by omega
  have width : (R - a + 1) * s ≤ p := by
    have := Nat.mul_le_mul_right s (show R - a + 1 ≤ p / s by omega)
    rwa [Nat.div_mul_cancel sp] at this
  have RN : R * s ≤ N := by omega
  obtain ⟨_, _, _, sum_le, _⟩ := counted_gcd_facts H κs ne
  have vs : v < s := by omega
  have gridN : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (NR ▸ le)
  have twoD := two_le_lag pair data pre gridN Ds
  have rows : ∀ I J, ¬s ∣ I → I < s + κH → R * s + γ < I + J →
      I + J < R * s + (κH + countedGcd X N R s (earlierGcd X R s (p / s)) κH) → X I J = 0 :=
    fun I J _ Il _ _ => rows_below_lag pair data pre I (by omega) J
  have paid := window_high_all data LD pQ lowm mN pre sp aR large γs es γκ κs NR nN grid first ne
    rows f (fun j jv => read j (by omega)) zero v vg
  obtain ⟨nopost, δκ⟩ := nopost_through_e pair data LD pQ lowm mN pre sp aR large γs es NR nN
    grid Ds f read zero least residual
  set y := a - q with hy
  have row := short_older_all data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN τ0 τs σ0 σs
    split grid coarsest nopost δκ choice f (fun j jv => read j (by omega)) zero paid.1 paid.2
    (y := y) (i := i) (by omega) start finish
  rw [← ha] at row
  -- the anchor row keeps only the score `a`
  have later := anchor_later pre s0 am qs qa.le RN width
  have top : X (y * s) ((R - y) * s) = 0 := later R aR le_rfl
  have post : cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0 :=
    sum_eq_zero fun u hu => by
      have um := mem_Ioc.1 hu
      rw [anchor_post above am qs qa.le aR.le um.1 (by omega) width, zero_mul]
  have only : olderTerm X Y n v s τ a R y i = X (y * s) ((a - y) * s) *
      (table Y n v s τ (R - a) i - table Y n v s τ (R - a) ((i : ℤ) + y - a)) := by
    unfold olderTerm
    rw [sum_eq_single a]
    · rw [ite_eq_left (show y < a by omega)]
    · intro c hc ne
      have cm := mem_Ico.1 hc
      split_ifs with yc
      · rw [later c (by omega) cm.2.le, zero_mul]
      · rfl
    · exact fun c => absurd (mem_Ico.2 ⟨le_rfl, aR⟩) c
  have active : X (y * s) ((a - y) * s) ≠ 0 := by
    have e1 : y * s = m - Q := by rw [hy, Nat.sub_mul, am, qs]
    have e2 : (a - y) * s = Q := by rw [show a - y = q by omega, qs]
    have Qm : Q ≤ m := by omega
    rw [e1, e2, H.diag _ _ (by omega), h.ent_skew]
    exact neg_ne_zero.2 data.activeX
  rw [only, top, zero_mul, add_zero, post, add_zero] at row
  have := sub_eq_zero.1 ((mul_eq_zero.1 row).resolve_left active)
  rwa [show (i : ℤ) + (y : ℤ) - (a : ℤ) = (i : ℤ) - q by
    rw [hy, Nat.cast_sub qa.le]; ring] at this

end SkewExistenceAyb.History
