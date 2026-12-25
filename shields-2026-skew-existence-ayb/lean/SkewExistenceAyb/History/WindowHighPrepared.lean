/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowHighChoiceData
import SkewExistenceAyb.History.SettingRows

/-!
# `subsec:lag-row`: the prepared rows of the high choice at `D = s`

`rows_before_counted` on the normalized arrays: the pivot gives its entry `X_{s,(R-1)s}` and its
emptiness before it, and the definition of the first counted cost gives the vanishing marker.  Its
pitch `f ∣ s` either satisfies `f < κ`, with a centered stop, or gives all the rows `s < I < s + κ`.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction
open PowerSeries (coeff constantCoeff)

open private tangent_subst substXY_subst from SkewExistenceAyb.Signal.Substitution

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- The centered stop at the pitch `f`, as `rows_before_counted` delivers it. -/
def CenteredStop (Y : ℕ → ℕ → HField) (n e s f : ℕ) : Prop :=
  ∀ Yc : ℕ → ℤ → HField, (∀ v x, Yc v (x + s) = Yc v x) →
    (∀ v x, Yc v ((n : ℤ) + v - x) = -Yc v x) →
    (∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f → Yc v x = Y x (n + v - x)) →
    Stable Yc n f ∧ ∀ d, 0 < d → d ∣ s → (∀ x, Yc 0 (x + d) = Yc 0 x) →
      (∀ u : ℕ, (∀ x, Yc 0 (x + u) = Yc 0 x) → d ∣ u) →
      d ∣ f ∧ ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ f ∧ Stable Yc n b ∧
        ∀ q, 0 < q → d ∣ q → Closed Yc n q → b ∣ q

/-- The identity substitution. -/
private theorem substXY_id (Z : ℕ → ℕ → HField) (i j : ℕ) :
    substXY (PowerSeries.X : PowerSeries HField) Z i j = Z i j := by
  have pc : ∀ a b, powC (PowerSeries.X : PowerSeries HField) a b = if a = b then 1 else 0 :=
    fun a b => by rw [powC, PowerSeries.coeff_X_pow]
  unfold substXY
  rw [sum_eq_single i, sum_eq_single j, pc, pc, ite_eq_left rfl, ite_eq_left rfl, one_mul,
    one_mul]
  · intro q _ qj
    rw [pc j q, ite_eq_right qj.symm, mul_zero, zero_mul]
  · exact fun h => absurd (mem_range.mpr (Nat.lt_succ_self j)) h
  · intro a _ ai
    refine sum_eq_zero fun q _ => ?_
    rw [pc i a, ite_eq_right ai.symm, zero_mul, zero_mul]
  · exact fun h => absurd (mem_range.mpr (Nat.lt_succ_self i)) h

/-- The common changes of variable are one substitution, on **both** arrays. -/
theorem changed_eq_subst_pair {X₀ Y₀ X' Y' : ℕ → ℕ → HField}
    (c : Layers.Changed X₀ Y₀ X' Y') :
    ∃ φ : PowerSeries HField, constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ i j, X' i j = substXY φ X₀ i j) ∧ ∀ i j, Y' i j = substXY φ Y₀ i j := by
  induction c with
  | refl =>
    exact ⟨PowerSeries.X, PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X,
      fun i j => (substXY_id _ i j).symm, fun i j => (substXY_id _ i j).symm⟩
  | step θ r hr _ ih =>
    obtain ⟨φ, c0, c1, eX, eY⟩ := ih
    have hψ : Signal.Tangent (Layers.shift θ r) :=
      ⟨Layers.constantCoeff_shift θ r, Layers.coeff_one_shift θ hr⟩
    have both := tangent_subst (φ := φ) ⟨c0, c1⟩ hψ
    refine ⟨φ.subst (Layers.shift θ r), both.1, both.2, fun i j => ?_, fun i j => ?_⟩
    · rw [← substXY_subst c0 hψ.1]
      unfold substXY
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [eX]; rfl
    · rw [← substXY_subst c0 hψ.1]
      unfold substXY
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [eY]; rfl

/-- **The rows `s + i` at `D = s`.**  There is a pitch `f ∣ s` which either is below `κ`, with a
centered stop, or gives every row `s < I < s + κ`. -/
theorem rows_at_lag (first_mark : FirstMarkBelow N) (oriented : OrientedBelow N)
    (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e κ : ℕ} [NeZero s] (sp : s ∣ p) (slt : s < p) (ts : t < s) (Ds : D = s)
    (aR : m / s < R) (large : 5 ≤ R) (γs : γ < s) (es : e < s) (κs : κ ≤ s)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (L1 : earlierGcd X R s (p / s) ≠ 1)
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ) :
    ∃ f, 0 < f ∧ f ∣ s ∧
      (f < κ → CenteredStop Y n e s f) ∧
      (κ ≤ f → ∀ I J, s < I → I < s + κ → J ≤ N → X I J = 0) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm data.mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have as : m / s * s = m := Nat.div_mul_cancel sm
  have p2 : 2 * s ≤ p := by
    obtain ⟨k, hk⟩ := sp
    match k, hk with
    | 0, hk => have := LD.p_pos; omega
    | 1, hk => omega
    | k + 2, hk =>
      rw [hk, mul_comm]
      exact Nat.mul_le_mul_left s (by omega)
  set L := earlierGcd X R s (p / s) with hL
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) P0
  have large3 : 3 * L + 1 ≤ R := by
    have h1 : L ≤ p / s := Nat.le_of_dvd P0 (Nat.gcd_dvd_right _ _)
    have h2 : p / s ≤ Q / s := Nat.le_of_dvd q0 Pq
    omega
  have RN : R * s ≤ N := by omega
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have Qm : Q < m := by have := data.double; omega
  have pQle : p ≤ Q := Nat.le_of_dvd Q0 pQ
  -- the physical entries below the leading totals
  have below : ∀ (Z : ℕ → ℕ → HField) (T : ℕ), VanishesBelow Z N T →
      (∀ i b, ¬(i ≤ N ∧ b ≤ N) → Z i b = 0) → ∀ i b, i + b < T → Z i b = 0 := by
    intro Z T van out i b lt
    by_cases ib : i ≤ N ∧ b ≤ N
    · exact van i b ib.1 ib.2 lt
    · exact out i b ib
  have belowX : ∀ i b, i + b < m → ent h.xM i b = 0 :=
    below _ _ data.vX fun i b out => dite_eq_right fun c => out (by omega)
  have belowY : ∀ i b, i + b < n → ent h.turn.xM i b = 0 :=
    below _ _ data.vY fun i b out => dite_eq_right fun c => out (by omega)
  have lead : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → p ∣ i := by
    intro i hi ne
    have : (i : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) :=
      LD.gen ▸ AddSubgroup.subset_closure (by
        rw [Function.mem_support, intList,
          ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast, diagList, ite_eq_left hi]
        exact ne)
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  -- the turned lag is below `s`
  have turnedLag : ∃ τ < s, uA h.turn.right τ ≠ uA h.turn.left τ := by
    have ne : ¬IsTranslate F (rotate B) := (isNonrotationPair_rotate_right pair).not_same
    obtain ⟨v, -, -, -, ne', rows, -⟩ := h.turn.exists_pivot_row cutWindow ne
    have vt : v ≤ t := by
      by_contra c
      have := data.nN
      exact data.activeY (rows t (by omega) (n - t) (by omega))
    exact ⟨v, by omega, ne'.symm⟩
  -- an entry `(s, b)` of total at most `N` before `(R-1)s` would be an earlier incidence
  have last : ∀ b < (R - 1) * s, X s b = 0 := by
    intro b lt
    by_contra ne
    have bN : s + b ≤ N := by
      have : (R - 1) * s + s = R * s := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      omega
    obtain ⟨-, k, rfl⟩ := grid s b (by omega) ne
    have k0 : 0 < k := Nat.pos_of_ne_zero fun c => ne (by
      rw [c, mul_zero, H.X_skew, H.X_row, neg_zero])
    have kR : k < R - 1 := Nat.lt_of_mul_lt_mul_left (a := s) (by rwa [mul_comm s (R - 1)])
    have one := earlierGcd_dvd X (R := R) (s := s) (P := p / s) (k + 1) (by omega) 1 (by omega)
      (by rwa [one_mul, Nat.add_sub_cancel, mul_comm k])
    exact L1 (Nat.dvd_one.1 one)
  have input : X s ((R - 1) * s) ≠ 0 := by
    have piv := reference_pivot pair data pre (R := R) (s := s) (γ := γ) (P := p / s) γs NR Ds
      grid L1
    unfold gridA at piv
    rw [show R - (R - 1) = 1 by omega, one_mul] at piv
    rw [H.X_skew]
    exact neg_ne_zero.2 piv
  -- the marker: `R - 1` is high protected
  have counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0 := by
    intro i γi iκ
    have split : (R - 1) * s + s = R * s := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have two : 2 * s ≤ R * s := Nat.mul_le_mul_right s (by omega)
    have priv : ¬s ∣ s + i := fun d => by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right dvd_rfl).1 d)
      omega
    exact first i γi iκ (s + i) ((R - 1) * s) (by omega) (by omega) (by omega)
      (fun d => absurd d priv)
      (fun _ => by
        rw [Nat.mul_div_cancel _ s0]
        exact ⟨by omega, Or.inr (by omega)⟩)
  obtain ⟨φ, c0, c1, eX, eY⟩ := changed_eq_subst_pair pre.1
  have msN : m + s ≤ N := by
    have := Nat.mul_le_mul_right s (show m / s + 1 ≤ R by omega)
    rw [Nat.succ_mul, as] at this
    omega
  have turnM : m ≤ n := mn.le
  obtain ⟨f, f0, fs, rows, stop⟩ := rows_before_counted h (R := R) (s := s) (γ := γ) (κ := κ)
    (m := m) (n := n) (e := e) (Q := Q) (p := p) (by omega) s0 γs NR κs
    (fun i is => data.lag_eq i (Ds ▸ is)) (Ds ▸ data.lag_ne) turnedLag msN nN.symm es turnM
    (by omega) belowX belowY Q0 Qm data.activeX data.minX sp p2 lead first_mark oriented c0 c1
    eX eY (fun a c le => grid a c (NR ▸ le)) input last counted
  refine ⟨f, f0, fs, fun fκ => stop fκ.le, fun κf I J sI Iκ JN => ?_⟩
  have := rows (I - s) (by omega) (by omega) J JN
  rwa [Nat.add_sub_cancel' sI.le] at this

/-- **The high choice, counted case, with the rows prepared.**  Either `U` is constant at the grade
`v`, or `D = s` and the pitch `f < κ` stops. -/
theorem high_choice_window_prepared (first_mark : FirstMarkBelow N)
    (oriented : OrientedBelow N) (pair : IsNonrotationPair F B)
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W') (pQ : p ∣ Q)
    (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e κ v : ℕ} [NeZero s] (sp : s ∣ p) (slt : s < p) (ts : t < s) (aR : m / s < R)
    (RP : R - m / s < p / s)
    (large : 5 ≤ R) (γs : γ < s) (es : e < s) (γκ : γ < κ) (κs : κ < s) (NR : N = R * s + γ)
    (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (coarsest : ∀ g, (∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → g * s ∣ u ∧ g * s ∣ u') →
      g = 1)
    (L1 : earlierGcd X R s (p / s) ≠ 1)
    (first : FirstCounted X N R s γ (earlierGcd X R s (p / s)) κ)
    (ne : (countedSet X N R s (earlierGcd X R s (p / s)) κ).Nonempty)
    (f : ℕ → ZMod s → HField)
    (read : OffJoint Y N n R e (κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ - 1) f)
    (zero : ZeroCompleted n R f)
    (least : ∀ u : ℕ, 0 < u → Function.Periodic (f 0) (u : ZMod s) → e < u)
    (vg : v < κ + countedGcd X N R s (earlierGcd X R s (p / s)) κ) (regular : ¬s ∣ n + v)
    (choice : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0)) :
    (∀ y, 0 < y → y ≤ R →
        cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ)) ∨
      (D = s ∧ ∃ d, 0 < d ∧ d ∣ s ∧ d < κ ∧ CenteredStop Y n e s d) := by
  have window := fun rows => high_choice_window_of_case (v := v) pair data LD pQ lowm mN pre mn sp
    aR RP large γs es γκ κs NR nN grid coarsest first ne rows f read zero least vg regular choice
  by_cases Ds : D = s
  swap
  · exact Or.inl (window fun c => absurd c Ds)
  obtain ⟨d, d0, ds, stop, rows⟩ := rows_at_lag first_mark oriented pair data LD pQ lowm pre mn
    sp slt ts Ds aR large γs es κs.le NR nN grid L1 first
  rcases lt_or_ge d κ with small | big
  · exact Or.inr ⟨Ds, d, d0, ds, small, stop small⟩
  refine Or.inl (window fun _ I J sI _ Iκ _ upto => rows big I J sI Iκ ?_)
  have sum_le := (counted_gcd_facts (arrayFacts data pre) κs ne).2.2.2.1
  have RN : R * s ≤ N := by omega
  omega

end SkewExistenceAyb.History
