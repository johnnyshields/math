/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.WeakHead
import SkewExistenceAyb.Layers.HolderCompetitor
import SkewExistenceAyb.Coefficient.HeadAssertions
import SkewExistenceAyb.Departures.Installed
import SkewExistenceAyb.Caps.Labels

/-!
# The natural head has width `H`

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads`.  At the lag `D = Q` the covering
of `lem:width` at `Q`, and on the turn at `m - Q`, has width exactly `H = N - m < p`.

* `intrinsic_agree`: the intrinsic inputs of a matched item of width `H + K` at `u` agree below
  `K ≤ u`, from the multiplier agreement in the proof of `lem:width`.
* `intrinsic_nonliteral`: the two intrinsic words are not translates, since the ambient inputs
  differ at `u`.
* `exact_width`, `covering_at`, `covering_turned`: the covering at `Q` and at `m - Q`.
* `natural_heads_of_data`: cuts on both words and one gain at both ends.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F B D D' : Diagram} {N m Q t q₀ D₀ p l u H : ℕ} {h : Coequal F B N} {W : ℤ → HField}
  {φ : PowerSeries HField}

/-- **The intrinsic inputs agree below the excess**: for a matched item of width `l = H + K` at
`u ≥ K`, with no entry below total `m = N - H` and equal ambient inputs below `u`. -/
theorem intrinsic_agree (M : Matched (D := D) (D' := D') h u l) (mN : N = m + H)
    (vX : VanishesBelow (ent h.xM) N m) {K : ℕ} (lK : l = H + K) (K0 : 0 < K) (Ku : K ≤ u)
   
    (agree : ∀ i < u, uA h.left i = uA h.right i) :
    ∀ i < K, uA M.left.connected i = uA M.right.connected i := by
  have ulN : u + l < N := h.span_left ▸ M.left.lt_span
  have cF := constantCoeff_nu M.left h.left
  have cB := constantCoeff_nu M.right h.right
  -- the column multipliers agree through `K - 1`
  have mu : Agree (K - 1) (M.left.mu h.left) (M.right.mu h.right) := by
    intro y hy
    have h0 : ent h.xM u (N - (u + l - y)) = 0 :=
      vX _ _ (by omega) (by omega) (by omega)
    rw [h.ent_xM, M.right.opening_row h.right h.span_right (by omega),
      M.left.opening_row h.left h.span_left (by omega), M.chi_eq, sub_eq_zero, neg_inj] at h0
    exact (mul_right_cancel₀ (inv_ne_zero (chi_ne_zero _)) h0).symm
  have nu : Agree (K - 1) (M.left.nu h.left) (M.right.nu h.right) := by
    have c1 : PowerSeries.constantCoeff (M.left.mu h.left) ≠ 0 := by
      rw [cF.2]; exact one_ne_zero
    have c2 : PowerSeries.constantCoeff (M.right.mu h.right) ≠ 0 := by
      rw [cB.2]; exact one_ne_zero
    have hmul : Agree (K - 1) (M.left.nu h.left * M.left.mu h.left)
        (M.right.nu h.right * M.right.mu h.right) := fun k hk => M.nu_mul_mu k (by omega)
    have := hmul.mul (mu.inv c1 c2)
    rwa [mul_assoc, PowerSeries.mul_inv_cancel _ c1, mul_one, mul_assoc,
      PowerSeries.mul_inv_cancel _ c2, mul_one] at this
  have amb : Agree (K - 1) (uS h.left) (uS h.right) := fun k hk => by
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, agree k (by omega)]
  have split : ∀ {A E : Diagram} (hE : ItemOf A u l E) (hA : IsConnectedSkew A),
      uS hE.connected = uS hA * hE.nu hA := by
    intro A E hE hA
    rw [ItemOf.nu, mul_left_comm, uS_mul_inv, mul_one]
  intro i hi
  have e : Agree (K - 1) (uS M.left.connected) (uS M.right.connected) := by
    rw [split M.left h.left, split M.right h.right]
    exact amb.mul nu
  have := e i (by omega)
  rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this

/-- **The intrinsic pair is nonliteral**: if the ambient inputs agree below `u` and differ at
`u`, the two intrinsic words of a matched item at `u` are not translates. -/
theorem intrinsic_nonliteral (M : Matched (D := D) (D' := D') h u l)
    (agree : ∀ i < u, uA h.left i = uA h.right i) (ne : uA h.left u ≠ uA h.right u) :
    ¬IsTranslate D D' := by
  intro lit
  have ulN : u + l < N := h.span_left ▸ M.left.lt_span
  have u1 := M.left.one_le
  have sF := h.span_left
  have sB := h.span_right
  -- the two words carry the same mask through the closing of the item
  have below := Caps.labels_of_uA_eq h.left h.right (c := u - 1) (by omega) (by omega)
    fun k hk => agree k (by omega)
  rw [Caps.labels_eq_iff] at below
  have item : ∀ k ≤ l, wordX F (u + k) = wordX B (u + k) ∧ wordY F (u + k) = wordY B (u + k) := by
    intro k hk
    have w := words_of_isTranslate M.left.connected lit (k := k) (by rw [M.left.span_eq]; exact hk)
    exact ⟨by rw [← M.left.wordX_eq k hk, ← M.right.wordX_eq k hk, w.1],
      by rw [← M.left.wordY_eq k hk, ← M.right.wordY_eq k hk, w.2]⟩
  have same : Caps.labels F 0 (u + l) = Caps.labels B 0 (u + l) := by
    rw [Caps.labels_eq_iff]
    intro i hi
    simp only [zero_add]
    rcases Nat.lt_or_ge i u with c | c
    · have := below i (by omega)
      simpa only [zero_add] using this
    · obtain ⟨k, rfl⟩ : ∃ k, i = u + k := ⟨i - u, by omega⟩
      have w := item k (by omega)
      simp only [mem_boundaryX_iff, mem_boundaryY_iff, sF, sB, w.1, w.2,
        and_self]
  exact ne (Caps.uA_eq_of_labels h.left h.right (c := u + l) (by omega) (by omega)
    M.left.cut_right.2 same u (by omega))

/-- **The covering at `u` has width exactly `H`**: with `u` the least active position of the
first diagonal, the lag equal to `u`, the active positions on multiples of `p` and `H < p`. -/
theorem exact_width (h : Coequal F B N) (mN : N = m + H) (H0 : 0 < H) (Hp : H < p)
    (vX : VanishesBelow (ent h.xM) N m) (u1 : 1 ≤ u) (um : u < m)
    (active : ent h.xM u (m - u) ≠ 0) (least : ∀ i < u, ent h.xM i (m - i) = 0)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → p ∣ i)
    (agree : ∀ i < u, uA h.left i = uA h.right i) (ne : uA h.left u ≠ uA h.right u) :
    h.Covers u H u (u + H) ∧ ∀ b e, h.Covers u H b e → b = u ∧ e = u + H := by
  have diag : ∀ i ≤ m, diagList (ent h.xM) m i = ent h.xM i (m - i) := fun i im => by
    rw [diagList, ite_eq_left im]
  obtain ⟨l, Hl, Ku, cover, unique, ends⟩ := h.width mN H0 vX u1 um
    (by rw [diag u um.le]; exact active)
    (fun i hi => by rw [diag i (by omega)]; exact least i hi)
  have e : l = H := by
    by_contra c
    have wide : H < l := by omega
    obtain ⟨E, E', M, U⟩ := ends wide
    -- the excess is a positive multiple of `p`
    have endne : diagList (ent h.xM) m (u + (l - H)) ≠ 0 := by
      rw [U.end_eq, diag u um.le]
      exact neg_ne_zero.2 active
    have le : u + (l - H) ≤ m := by
      by_contra c'
      exact endne (by rw [diagList, ite_eq_right c'])
    have pu : p ∣ u := period u um.le active
    have puK : p ∣ u + (l - H) := period _ le (by rwa [← diag _ le])
    have pK : p ∣ l - H := (Nat.dvd_add_right pu).1 puK
    have big := Nat.le_of_dvd (by omega) pK
    refine c (head_width_eq h Hl (Or.inr (by omega))
      (fun _ => let ⟨E, E', M, _⟩ := ends wide; ⟨E, E', M⟩) fun E E' M _ => ?_)
    exact ⟨intrinsic_nonliteral M agree ne,
      intrinsic_agree M mN vX (K := l - H) (by omega) (by omega) Ku agree⟩
  subst e
  exact ⟨cover, unique⟩

/-- The data of the case give what `exact_width` needs at `Q`. -/
private theorem at_least (data : Entry h m N Q t D₀ q₀) (L : LeadingData h m N p l W)
    (lagQ : D₀ = Q) :
    1 ≤ Q ∧ Q < m ∧ (∀ i < Q, uA h.left i = uA h.right i) ∧ uA h.left Q ≠ uA h.right Q ∧
      ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → p ∣ i := by
  have := data.lag_pos
  have := data.double
  refine ⟨by omega, by omega, fun i hi => data.lag_eq i (by omega), lagQ ▸ data.lag_ne,
    fun i im ne => ?_⟩
  have s : (i : ℤ) ∈ Function.support (intList (diagList (ent h.xM) m)) := by
    rw [Function.mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast,
      diagList, ite_eq_left im]
    exact ne
  have := AddSubgroup.subset_closure s
  rw [L.gen, SetLike.mem_coe, Int.mem_zmultiples_iff] at this
  exact_mod_cast this


/-- **The covering at `Q`** has width exactly `H = N - m < p`, at the lag `D = Q`. -/
theorem covering_at (data : Entry h m N Q t D₀ q₀) (L : LeadingData h m N p l W)
    (mlt : m < N) (narrow : N - m < p) (lagQ : D₀ = Q) :
    h.Covers Q (N - m) Q (Q + (N - m)) ∧
      ∀ b e, h.Covers Q (N - m) b e → b = Q ∧ e = Q + (N - m) := by
  obtain ⟨Q1, Qm, agree, ne, period⟩ := at_least data L lagQ
  exact exact_width h (by omega) (by omega) narrow data.vX Q1 Qm data.activeX data.minX period
    agree ne

/-- **The covering at `m - Q`**, from the same statement on the turned pair. -/
theorem covering_turned (data : Entry h m N Q t D₀ q₀) (L : LeadingData h m N p l W)
    (mlt : m < N) (narrow : N - m < p) (lagQ : D₀ = Q) :
    h.Covers (m - Q) (N - m) (m - Q) (m - Q + (N - m)) := by
  obtain ⟨Q1, Qm, agree, ne, period⟩ := at_least data L lagQ
  have mN : m ≤ N := data.mN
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
  obtain ⟨cover, -⟩ := exact_width h.rot (H := N - m) (p := p) (by omega : N = m + (N - m))
    (by omega) narrow
    (fun i j iN jN c => by rw [neg, data.vX i j iN jN c, neg_zero]) Q1 Qm
    (by rw [neg]; exact neg_ne_zero.2 data.activeX)
    (fun i hi => by rw [neg, data.minX i hi, neg_zero])
    (fun i im c => period i im (by rwa [neg, neg_ne_zero] at c)) agree' ne'
  obtain ⟨item, eN, -, -⟩ := cover
  have e1 : N - (Q + (N - m)) = m - Q := by omega
  have e2 : N - Q = m - Q + (N - m) := by omega
  refine ⟨?_, by omega, le_rfl, le_rfl⟩
  rcases item with i | i
  · have := Layers.item_of_rotate h.left h.span_left eN i
    rw [e1, e2] at this
    exact Or.inl this
  · have := Layers.item_of_rotate h.right h.span_right eN i
    rw [e1, e2] at this
    exact Or.inr this

/-- **The two natural heads** (`subsec:natural-heads`): at `H = N - m < l` and `D = Q`, both
`a = Q` and `a = m - Q` carry cuts on both words and one gain between the heads. -/
theorem natural_heads_of_data (data : Entry h m N Q t D₀ q₀) (L : LeadingData h m N p l W)
    (G : Gridded h m N l D₀ q₀ l φ) (mlt : m < N) (narrow : N - m < l) (lagQ : D₀ = Q)
    {a : ℕ} (ha : a = Q ∨ a = m - Q) :
    IsCut F (a - 1) ∧ IsCut F (a + (N - m)) ∧ IsCut B (a - 1) ∧ IsCut B (a + (N - m)) ∧
      ∑ i ∈ range (N - m + 1), gain F B (a + i) = 1 := by
  have lp : l ≤ p := Nat.le_of_dvd L.p_pos L.l_dvd
  have Hp : N - m < p := by omega
  have := data.double
  rcases ha with rfl | rfl
  · exact natural_head_of_data data L G narrow (by omega) data.activeX
      (covering_at data L mlt Hp lagQ).1
  · refine natural_head_of_data data L G narrow (by omega) ?_
      (covering_turned data L mlt Hp lagQ)
    rw [show m - (m - Q) = Q by omega, h.ent_skew]
    exact neg_ne_zero.2 data.activeX

end SkewExistenceAyb.OneShort
