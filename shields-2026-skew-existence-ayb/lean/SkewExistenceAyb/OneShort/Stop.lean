/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.HeadWidth
import SkewExistenceAyb.OneShort.LastVisible
import SkewExistenceAyb.Boundary.LowerMatch
import SkewExistenceAyb.FullDiagonal.DomainEntry

/-!
# The literal tail after a natural head

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads`: the items opened after the head
through offset `t` are shared by the two words, up to the first cut at or after that offset.

* `row_vanishes`: the rows `a + H < x < a + p` of `[X]` vanish from the diagonal on.
* `literal_tail`: hence the two words carry the same letters after the head, through the first
  cut at or after offset `t`.
* `activation_of_stop`, `activation_short`: the hypotheses of `lem:stopped-power`.  For `t ≤ H`
  the head itself is the stop; otherwise a cut before relative `D + H` is assumed.
* `natural_tangent_of_data`: `θ^p = 1` through `H`, and the rows `D + i`, `0 < i ≤ H`, of the
  comparison vanish.

The existence of a cut before relative `D + H` for `t > H`, the stopping condition, is
`stop_exists` in `NaturalStop`.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff X)

variable {F B : Diagram} {N m P a H t D : ℕ} {h : Coequal F B N} {φ θ : PowerSeries HField}

/-- **The rows after the head**: `[X]_{x, j} = 0` for `a + H < x < a + p` and `j ≥ x`. -/
theorem row_vanishes (L : LeadingLayer h φ m P) (hφ : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) (mN : N = m + H) (Pa : P ∣ a) {x j : ℕ} (lo : a + H < x)
    (hi : x < a + P) (xj : x ≤ j) (jN : j ≤ N) : ent h.xM x (N - j) = 0 := by
  obtain ⟨V, V1, inv⟩ := exists_subst_inverse hφ h1
  have ψ0 : PowerSeries.constantCoeff (X * V) = 0 := by simp
  rw [← substXY_inverse hφ ψ0 inv (ent h.xM) x (N - j), substXY]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  have := mem_range.1 hp
  have := mem_range.1 hq
  by_cases z : substXY φ (ent h.xM) p q = 0
  · rw [z, mul_zero]
  have tot : p + q ≤ N := by omega
  have e := L.lead p q tot
  split_ifs at e with c
  swap
  · exact absurd e z
  have Pp : P ∣ p := L.period p (by omega) (by
    rw [show m - p = q by omega, ← e]
    exact z)
  have dvd : P ∣ p - a := Nat.dvd_sub Pp Pa
  have := Nat.le_of_dvd (by omega) dvd
  omega

/-- The entries of `[C]` agree where those of `[X]` vanish. -/
private theorem kap_eq (h : Coequal F B N) {x j : ℕ} (xN : x ≤ N)
    (z : ent h.xM x (N - j) = 0) :
    ent (cM h.right h.span_right) x (N - j) = ent (cM h.left h.span_left) x (N - j) := by
  have i1 : x < N + 1 := by omega
  have i2 : N - j < N + 1 := by omega
  rw [ent_of_lt _ i1 i2, Coequal.xM, Matrix.sub_apply, sub_eq_zero] at z
  rw [ent_of_lt _ i1 i2, ent_of_lt _ i1 i2, z]

/-- The last internal position is a cut. -/
theorem height_last {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    heightB A (N - 1) = 1 := by
  have c := closedWord_wordX_wordY hA
  have pos := c.pos
  have s := c.height_span
  have cap := c.cap_span
  rw [hN] at pos s cap
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [wordHeight_succ, cap.1, cap.2] at s
  change wordHeight (wordX A) (wordY A) (n + 1 - 1) = 1
  rw [Nat.add_sub_cancel]
  omega

/-- **A shared item**: with a common cut before `x`, equal rows at `x`, a first return `y` of `F`
and inputs and turned inputs agreeing through the width, both words carry the same item `[x, y]`,
and the entries `[X]_{x+i, y}` vanish. -/
theorem item_shared (h : Coequal F B N) {x y : ℕ} (x1 : 1 ≤ x) (xy : x < y) (yN : y < N)
    (cF : IsCut F (x - 1)) (cB : IsCut B (x - 1))
    (ret : heightB F y = 1) (above : ∀ k, x ≤ k → k < y → 1 < heightB F k)
    (rows : ∀ j, x ≤ j → j ≤ N → ent h.xM x (N - j) = 0)
    (turned : ∀ i ≤ y - x,
      uA (isConnectedSkew_rotate h.left) i = uA (isConnectedSkew_rotate h.right) i)
    (lag : ∀ i ≤ y - x, uA h.left i = uA h.right i) :
    IsCut F y ∧ IsCut B y ∧
      (∀ k ≤ y - x, wordX F (x + k) = wordX B (x + k) ∧ wordY F (x + k) = wordY B (x + k)) ∧
      ∀ i ≤ y - x, ent h.xM (x + i) (N - y) = 0 := by
  have sF := h.span_left
  have sB := h.span_right
  have hF := h.left
  have hB := h.right
  have iF : IsPositiveItem (wordX F) (wordY F) x y := ⟨x1, xy, cF.2, ret, above⟩
  obtain ⟨E, IF⟩ := exists_itemOf h.left iF (by omega)
  have cFy : IsCut F y := ⟨by omega, ret⟩
  have eF := IF.extreme h.left h.span_left
  have nF := IF.extreme_ne_zero h.left h.span_left
  rw [show x + (y - x) = y by omega] at eF nF
  have same : ∀ j, x ≤ j → j ≤ N →
      ent (cM h.right h.span_right) x (N - j) = ent (cM h.left h.span_left) x (N - j) :=
    fun j xj jN => kap_eq h (by omega) (rows j xj jN)
  -- no cut of `B` before `y`
  have nocut : ∀ k, x ≤ k → k < y → 1 < heightB B k := by
    intro k k1 k2
    have pos : 0 < heightB B k :=
      (closedWord_wordX_wordY h.right).height_pos k (by omega)
    by_contra c
    have cut : IsCut B k := ⟨by omega, by omega⟩
    have z := cM_eq_zero_of_cut h.right h.span_right cut (i := x) (j := y) k1 k2 yN.le
    rw [same y xy.le yN.le] at z
    exact nF z
  have ex : ∃ k, y ≤ k ∧ heightB B k = 1 := ⟨N - 1, by omega, height_last h.right h.span_right⟩
  set y' := Nat.find ex with hy'
  obtain ⟨yy', ret'⟩ : y ≤ y' ∧ heightB B y' = 1 := Nat.find_spec ex
  have y'N : y' < N := by
    have := Nat.find_min' ex (show y ≤ N - 1 ∧ heightB B (N - 1) = 1 from
      ⟨by omega, height_last h.right h.span_right⟩)
    omega
  have iB : IsPositiveItem (wordX B) (wordY B) x y' := by
    refine ⟨x1, by omega, cB.2, ret', fun k k1 k2 => ?_⟩
    rcases Nat.lt_or_ge k y with c | c
    · exact nocut k k1 c
    · have pos : 0 < heightB B k := (closedWord_wordX_wordY h.right).height_pos k (by omega)
      have ne : heightB B k ≠ 1 := fun e => Nat.find_min ex k2 ⟨c, e⟩
      change 1 < heightB B k
      omega
  obtain ⟨E', IB⟩ := exists_itemOf h.right iB (by omega)
  have end' : y' = y := by
    by_contra c
    have nB := IB.extreme_ne_zero h.right h.span_right
    rw [show x + (y' - x) = y' by omega, same y' (by omega) y'N.le] at nB
    exact nB (cM_eq_zero_of_cut h.left h.span_left cFy (i := x) (j := y') xy.le (by omega) y'N.le)
  rw [end'] at IB ret' y'N
  have eB := IB.extreme h.right h.span_right
  rw [show x + (y - x) = y by omega, same y xy.le yN.le, eF, neg_inj, _root_.inv_inj] at eB
  have M : Matched (D := E) (D' := E') h x (y - x) := ⟨IF, IB, eB.symm⟩
  -- the opening row gives the turned multiplier
  have mu : Agree (y - x) (M.left.mu h.left) (M.right.mu h.right) := by
    intro k hk
    have z := rows (x + (y - x) - k) (by omega) (by omega)
    rw [h.ent_xM, M.right.opening_row h.right h.span_right hk,
      M.left.opening_row h.left h.span_left hk, M.chi_eq, sub_eq_zero, neg_inj] at z
    exact (mul_right_cancel₀ (inv_ne_zero (chi_ne_zero _)) z).symm
  have split : ∀ {A K : Diagram} (hK : ItemOf A x (y - x) K) (hA : IsConnectedSkew A),
      uS (isConnectedSkew_rotate hK.connected)
        = uS (isConnectedSkew_rotate hA) * hK.mu hA := by
    intro A K hK hA
    rw [ItemOf.mu, mul_left_comm, uS_mul_inv, mul_one]
  have amb : Agree (y - x) (uS (isConnectedSkew_rotate h.left))
      (uS (isConnectedSkew_rotate h.right)) := fun k hk => by
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, turned k hk]
  have turnedE : Agree (y - x) (uS (isConnectedSkew_rotate M.left.connected))
      (uS (isConnectedSkew_rotate M.right.connected)) := by
    rw [split M.left h.left, split M.right h.right]
    exact amb.mul mu
  have low : ∀ i < y - x, uA M.coequal.rot.left i = uA M.coequal.rot.right i := by
    intro i hi
    have := turnedE i hi.le
    rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  have inv : ∀ {A : Diagram} (hA : IsConnectedSkew A) (i : ℕ),
      uA (isConnectedSkew_rotate (isConnectedSkew_rotate hA)) i = uA hA i := fun hA i => by
    have := congrArg (coeff i) (rotate_rotate_uS hA)
    rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  have inner : uA M.left.connected = uA M.right.connected := by
    funext i
    rcases Nat.lt_or_ge i (y - x) with c | c
    · have := Coefficient.uA_rotate_agree M.coequal.rot le_rfl low i c
      have e1 := inv M.left.connected i
      have e2 := inv M.right.connected i
      exact e1.symm.trans (this.trans e2)
    · rw [uA_of_le _ (M.left.span_eq ▸ c), uA_of_le _ (M.right.span_eq ▸ c)]
  have lit : IsTranslate E E' := eq_translate_of_uA_eq M.left.connected M.right.connected
    (M.left.span_eq.trans M.right.span_eq.symm) inner
  have zero : ∀ i ≤ y - x, ent h.xM (x + i) (N - y) = 0 := by
    intro i hi
    have hν : Agree i (M.left.nu h.left) (M.right.nu h.right) := by
      have e : uS M.left.connected = uS M.right.connected := by rw [uS, uS, inner]
      have amb' : Agree i (uS h.left) (uS h.right) := fun k hk => by
        rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, lag k (by omega)]
      rw [ItemOf.nu, ItemOf.nu, e]
      exact (show Agree i _ _ from fun _ _ => rfl).mul
        (amb'.inv (by simp [uS, uA_zero]) (by simp [uS, uA_zero]))
    have cz : cM M.left.connected M.left.span_eq = cM M.right.connected M.right.span_eq :=
      FullDiagonal.cM_congr _ _ _ _ fun k hk =>
        (words_of_isTranslate M.left.connected lit (k := k)
          (by rw [M.left.span_eq]; exact hk)).imp Eq.symm Eq.symm
    rw [show N - y = N - (x + (y - x) - 0) by omega,
      M.diff (x := i) (y := 0) hi (Nat.zero_le _) hν (fun k hk => mu k (by omega))]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    have : M.coequal.xM = 0 := by
      rw [Coequal.xM, cz, sub_self]
    rw [this]
    simp [SkewExistenceAyb.ent]
  refine ⟨cFy, ⟨by omega, ret'⟩, fun k hk => ?_, zero⟩
  have w := words_of_isTranslate M.left.connected lit (k := k) (by rw [M.left.span_eq]; exact hk)
  exact ⟨by rw [← M.left.wordX_eq k hk, ← M.right.wordX_eq k hk, w.1],
    by rw [← M.left.wordY_eq k hk, ← M.right.wordY_eq k hk, w.2]⟩

/-- **A shared singleton**: with common cuts before and at `x` and equal rows at `x`, the two
words carry the same letters at `x`. -/
private theorem singleton_shared (h : Coequal F B N) {x : ℕ} (x1 : 1 ≤ x) (xN : x < N)
    (cF : IsCut F (x - 1)) (cB : IsCut B (x - 1)) (dF : IsCut F x) (dB : IsCut B x)
    (row : ent h.xM x (N - x) = 0) :
    wordX F x = wordX B x ∧ wordY F x = wordY B x := by
  have entries : ∀ i j, i ≤ x → x ≤ j → j ≤ N →
      Boxes.kap h.left h.span_left i j = Boxes.kap h.right h.span_right i j := by
    intro i j ix xj jN
    unfold Boxes.kap
    rcases lt_or_eq_of_le ix with c | rfl
    · rw [cM_eq_zero_of_cut h.left h.span_left cF (by omega) (by omega) jN,
        cM_eq_zero_of_cut h.right h.span_right cB (by omega) (by omega) jN]
    · rcases lt_or_eq_of_le xj with d | rfl
      · rw [cM_eq_zero_of_cut h.left h.span_left dF le_rfl d jN,
          cM_eq_zero_of_cut h.right h.span_right dB le_rfl d jN]
      · exact (kap_eq h xN.le row).symm
  have ranks : ∀ i ≤ x, Boxes.rk (Boxes.kap h.left h.span_left) 0 i x N
      = Boxes.rk (Boxes.kap h.right h.span_right) 0 i x N := by
    intro i ix
    unfold Boxes.rk Boxes.rowSpan
    rw [Set.image_congr (f := Boxes.rowv (Boxes.kap h.left h.span_left) x N)
      (g := Boxes.rowv (Boxes.kap h.right h.span_right) x N)]
    intro r hr
    funext j
    unfold Boxes.rowv
    split_ifs with c
    · exact entries r j (le_trans hr.2 ix) c.1 c.2
    · rfl
  have Y : wordY F x = wordY B x := by
    rw [Boxes.wordY_eq_rank h.left h.span_left (by omega) xN,
      Boxes.wordY_eq_rank h.right h.span_right (by omega) xN, ranks x le_rfl,
      ranks (x - 1) (by omega)]
  refine ⟨?_, Y⟩
  have step : ∀ {A : Diagram}, IsCut A (x - 1) → IsCut A x → wordX A x = wordY A x := by
    intro A c d
    obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
    have e1 : wordHeight (wordX A) (wordY A) n = 1 := c.2
    have e2 : wordHeight (wordX A) (wordY A) (n + 1) = 1 := d.2
    rw [wordHeight_succ, e1] at e2
    omega
  rw [step cF dF, step cB dB, Y]

/-- **The literal tail** (`subsec:natural-heads`): after a common cut at `a + s₀`, `s₀ ≥ H`, if
`F` is cut at `a + e₀` with `max s₀ t ≤ e₀ < D + H`, then at the first cut `a + e` of `F` with
`e ≥ max s₀ t` the other word is also cut and the letters after `a + s₀` through `a + e` are the
same. -/
theorem literal_tail (L : LeadingLayer h φ m P) (hφ : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) (mN : N = m + H) (Pa : P ∣ a) (tP : t < P)
    (lag : ∀ k < D, uA h.left k = uA h.right k)
    {s₀ : ℕ} (Hs : H ≤ s₀) (cF : IsCut F (a + s₀)) (cB : IsCut B (a + s₀))
    {e₀ : ℕ} (He : s₀ ≤ e₀) (te : t ≤ e₀) (eD : e₀ < D + H) (stop : IsCut F (a + e₀)) :
    ∃ e, s₀ ≤ e ∧ t ≤ e ∧ e ≤ e₀ ∧ IsCut F (a + e) ∧ IsCut B (a + e) ∧
      ∀ i, s₀ < i → i ≤ e → wordX F (a + i) = wordX B (a + i) ∧
        wordY F (a + i) = wordY B (a + i) := by
  classical
  have ex : ∃ e, s₀ ≤ e ∧ t ≤ e ∧ IsCut F (a + e) := ⟨e₀, He, te, stop⟩
  set e := Nat.find ex with hedef
  obtain ⟨He', te', cut⟩ := Nat.find_spec ex
  have le : e ≤ e₀ := Nat.find_min' ex ⟨He, te, stop⟩
  have eN : a + e < N := h.span_left ▸ cut.1
  have DN : D ≤ N ∨ N < D := le_or_gt D N
  have turned : ∀ i, i < D → i ≤ N →
      uA (isConnectedSkew_rotate h.left) i = uA (isConnectedSkew_rotate h.right) i :=
    fun i iD iN => by
      rcases DN with c | c
      · exact Coefficient.uA_rotate_agree h c lag i iD
      · rcases lt_or_eq_of_le iN with d | rfl
        · exact Coefficient.uA_rotate_agree h le_rfl (fun k hk => lag k (by omega)) i d
        · rw [uA_of_le _ (by rw [show span (rotate F) = i from h.rot.span_left]),
            uA_of_le _ (by rw [show span (rotate B) = i from h.rot.span_right])]
  have walk : ∀ n c, a + e - c = n → a + s₀ ≤ c → c ≤ a + e → IsCut F c → IsCut B c →
      (∀ z, a + s₀ < z → z ≤ c → wordX F z = wordX B z ∧ wordY F z = wordY B z) →
      IsCut B (a + e) ∧ ∀ z, a + s₀ < z → z ≤ a + e →
        wordX F z = wordX B z ∧ wordY F z = wordY B z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hn lo hi dF dB known
      rcases eq_or_lt_of_le hi with eq | lt
      · subst eq
        exact ⟨dB, known⟩
      have xt : c + 1 ≤ a + t := by
        by_contra c'
        have := Nat.find_min ex (show c - a < e by omega)
        exact this ⟨by omega, by omega, by rwa [show a + (c - a) = c by omega]⟩
      have rows : ∀ j, c + 1 ≤ j → j ≤ N → ent h.xM (c + 1) (N - j) = 0 := fun j xj jN =>
        row_vanishes L hφ h1 mN Pa (by omega) (by omega) xj jN
      have dF' : IsCut F (c + 1 - 1) := by rwa [Nat.add_sub_cancel]
      have dB' : IsCut B (c + 1 - 1) := by rwa [Nat.add_sub_cancel]
      -- the next common cut
      obtain ⟨c', cc, ce, gF, gB, letters⟩ : ∃ c', c < c' ∧ c' ≤ a + e ∧ IsCut F c' ∧ IsCut B c' ∧
          ∀ z, c < z → z ≤ c' → wordX F z = wordX B z ∧ wordY F z = wordY B z := by
        by_cases one : heightB F (c + 1) = 1
        · have xF : IsCut F (c + 1) := ⟨by rw [h.span_left]; omega, one⟩
          have xB : IsCut B (c + 1) := by
            refine ⟨by rw [h.span_right]; omega, ?_⟩
            have pos : 0 < heightB B (c + 1) :=
              (closedWord_wordX_wordY h.right).height_pos _ (by rw [h.span_right]; omega)
            by_contra ne
            have ex' : ∃ k, c + 1 < k ∧ heightB B k = 1 := by
              refine ⟨N - 1, ?_, height_last h.right h.span_right⟩
              have := height_last h.right h.span_right
              rcases lt_trichotomy (c + 1) (N - 1) with d | d | d
              · exact d
              · rw [d] at ne
                exact absurd this ne
              · omega
            obtain ⟨k1, ret⟩ := Nat.find_spec ex'
            have kN : Nat.find ex' < N := by
              have := Nat.find_min' ex' (show c + 1 < N - 1 ∧ heightB B (N - 1) = 1 from by
                have l := height_last h.right h.span_right
                refine ⟨?_, l⟩
                rcases lt_trichotomy (c + 1) (N - 1) with d | d | d
                · exact d
                · rw [d] at ne
                  exact absurd l ne
                · omega)
              omega
            have iB : IsPositiveItem (wordX B) (wordY B) (c + 1) (Nat.find ex') := by
              refine ⟨by omega, k1, dB'.2, ret, fun k a1 a2 => ?_⟩
              have p : 0 < heightB B k := (closedWord_wordX_wordY h.right).height_pos _
                (by rw [h.span_right]; omega)
              have q : heightB B k ≠ 1 := by
                rcases eq_or_lt_of_le a1 with d | d
                · rwa [← d]
                · exact fun e' => Nat.find_min ex' a2 ⟨d, e'⟩
              change 1 < heightB B k
              omega
            obtain ⟨E', IB⟩ := exists_itemOf h.right iB (by rw [h.span_right]; exact kN)
            have nB := IB.extreme_ne_zero h.right h.span_right
            rw [show c + 1 + (Nat.find ex' - (c + 1)) = Nat.find ex' by omega,
              kap_eq h (by omega) (rows _ (by omega) kN.le)] at nB
            exact nB (cM_eq_zero_of_cut h.left h.span_left xF (i := c + 1) le_rfl k1 kN.le)
          have s := singleton_shared h (x := c + 1) (by omega) (by omega) dF' dB' xF xB
            (rows (c + 1) le_rfl (by omega))
          refine ⟨c + 1, by omega, by omega, xF, xB, fun z z1 z2 => ?_⟩
          rw [show z = c + 1 by omega]
          exact s
        · have pos : 0 < heightB F (c + 1) :=
            (closedWord_wordX_wordY h.left).height_pos _ (by rw [h.span_left]; omega)
          have at_e : c + 1 < a + e := by
            rcases lt_or_eq_of_le (show c + 1 ≤ a + e by omega) with d | d
            · exact d
            · rw [d] at one
              exact absurd cut.2 one
          have ex' : ∃ k, c + 1 < k ∧ heightB F k = 1 := ⟨a + e, at_e, cut.2⟩
          obtain ⟨k1, ret⟩ := Nat.find_spec ex'
          have ky : Nat.find ex' ≤ a + e := Nat.find_min' ex' ⟨at_e, cut.2⟩
          have above : ∀ k, c + 1 ≤ k → k < Nat.find ex' → 1 < heightB F k := by
            intro k a1 a2
            have p : 0 < heightB F k := (closedWord_wordX_wordY h.left).height_pos _
              (by rw [h.span_left]; omega)
            have q : heightB F k ≠ 1 := by
              rcases eq_or_lt_of_le a1 with d | d
              · rwa [← d]
              · exact fun e' => Nat.find_min ex' a2 ⟨d, e'⟩
            omega
          obtain ⟨gF, gB, w, -⟩ := item_shared h (x := c + 1) (y := Nat.find ex') (by omega) k1
            (by omega) dF' dB' ret above rows
            (fun i hi => turned i (by omega) (by omega)) (fun i hi => lag i (by omega))
          refine ⟨Nat.find ex', by omega, ky, gF, gB, fun z z1 z2 => ?_⟩
          have := w (z - (c + 1)) (by omega)
          rwa [show c + 1 + (z - (c + 1)) = z by omega] at this
      refine ih (a + e - c') (by omega) c' rfl (by omega) ce gF gB fun z z1 z2 => ?_
      rcases Nat.lt_or_ge c z with d | d
      · exact letters z d z2
      · exact known z z1 d
  obtain ⟨gB, letters⟩ := walk _ (a + s₀) rfl le_rfl (by omega) cF cB
    (fun z z1 z2 => absurd z2 (by omega))
  exact ⟨e, He', te', le, cut, gB, fun i i1 i2 => letters (a + i) (by omega) (by omega)⟩

/-- The rows of one word before a cut at `a - 1` do not respond to a later letter. -/
theorem qS_before_cut {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) {k : ℕ}
    (ak : k < a) (cut : IsCut A (a - 1)) (ℓ : ℕ+) (aℓ : a ≤ (ℓ : ℕ)) (ℓN : (ℓ : ℕ) ≤ N) :
    coeff k (qS hA ℓ) = 0 := by
  have aN : a - 1 < N := hN ▸ cut.1
  have W : PowerSeries.constantCoeff (wS hA) ≠ 0 := constantCoeff_wS hA
  have e : qM hA hN *ᵥ eVec N ℓ = cM hA hN *ᵥ (hankelW N (wS hA) *ᵥ eVec N ℓ) := by
    rw [mulVec_mulVec, cM, Matrix.mul_assoc, hankelInv_mul W, Matrix.mul_one]
  have e1 := congrFun e ⟨k, by omega⟩
  rw [qM_mulVec_eVec] at e1
  change coeff k (qS hA ℓ) = _ at e1
  rw [e1]
  change ∑ b, cM hA hN ⟨k, by omega⟩ b * (hankelW N (wS hA) *ᵥ eVec N ℓ) b = 0
  refine sum_eq_zero fun b _ => ?_
  have hℓ' : (ℓ : ℕ) < N + 1 := by omega
  by_cases c : b.val ≤ N - ℓ
  · have z := cM_eq_zero_of_cut hA hN cut (i := k) (j := N - b.val) (by omega) (by omega)
      (by omega)
    have bN : b.val < N + 1 := b.isLt
    rw [show N - (N - b.val) = b.val by omega, ent_of_lt _ (by omega) bN] at z
    rw [show cM hA hN ⟨k, by omega⟩ b = 0 from z, zero_mul]
  · have v : (hankelW N (wS hA) *ᵥ eVec N ℓ) b = 0 := by
      have := eVec_eq_single (N := N) ⟨ℓ, hℓ'⟩
      change (hankelW N (wS hA) *ᵥ eVec N (⟨ℓ, hℓ'⟩ : Fin (N + 1)).val) b = _
      rw [this, mulVec_single_one, col_apply]
      simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.le_def, Fin.val_rev]
      have := b.isLt
      rw [ite_eq_right (by omega)]
    rw [v, mul_zero]

/-- **The activation from a stop**: a natural head with `F` cut at `a + e₀`, `t ≤ e₀ < D + H`,
satisfies the hypotheses of `lem:stopped-power` at a stop `e ≤ e₀`. -/
theorem activation_of_stop (L : LeadingLayer h φ m P) (hφ : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) (mN : N = m + H) (HP : H < P) (Pa : P ∣ a) (a0 : 0 < a) (am : a < m)
    (active : ent h.xM a (m - a) ≠ 0) (cover : h.Covers a H a (a + H)) (tP : t < P)
    (lag : ∀ k < D, uA h.left k = uA h.right k)
    {e₀ : ℕ} (He : H ≤ e₀) (te : t ≤ e₀) (eD : e₀ < D + H) (stop : IsCut F (a + e₀))
    (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + H) :
    ∃ e ≤ e₀, Activation h D a H t e ℓ := by
  obtain ⟨cF₀, cF₁, -, cB₁, one⟩ := natural_head L hφ h1 mN HP Pa a0 am active cover
  obtain ⟨e, He', te', le, dF, dB, letters⟩ :=
    literal_tail L hφ h1 mN Pa tP lag le_rfl cF₁ cB₁ He te eD stop
  have sF := h.span_left
  have sB := h.span_right
  refine ⟨e, le, ?_⟩
  exact
    { cut := fun k hk => qS_before_cut h.left h.span_left hk cF₀ ℓ (by omega) (by omega)
      hse := te'
      hwe := He'
      heD := by omega
      hFe := dF.1
      hGe := dB.1
      before := cF₀.2
      stop := dF.2
      one := one
      literal := fun i i1 i2 => by
        have w := letters i i1 i2
        simp only [mem_boundaryX_iff, mem_boundaryY_iff, sF, sB, w.1, w.2, and_self] }

/-- **For `t ≤ H` the head itself is the stop.** -/
theorem activation_short (L : LeadingLayer h φ m P) (hφ : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) (mN : N = m + H) (HP : H < P) (Pa : P ∣ a) (a0 : 0 < a) (am : a < m)
    (active : ent h.xM a (m - a) ≠ 0) (cover : h.Covers a H a (a + H)) (tH : t ≤ H) (D0 : 0 < D)
    (lag : ∀ k < D, uA h.left k = uA h.right k) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + H) :
    Activation h D a H t H ℓ := by
  obtain ⟨-, cF₁, -, -, -⟩ := natural_head L hφ h1 mN HP Pa a0 am active cover
  obtain ⟨e, le, A⟩ := activation_of_stop L hφ h1 mN HP Pa a0 am active cover (t := t) (by omega)
    lag le_rfl tH (by omega) cF₁ ℓ hℓ
  have : e = H := le_antisymm le A.hwe
  rwa [this] at A

/-- **The trivial tangent through `H`** (`subsec:natural-heads`): at `H = N - m < l`, `m < N`
and `D = Q`, the inverse `z θ` of the normalizing change satisfies `θ^p = 1` through `H`, and the
rows `D + i`, `0 < i ≤ H`, of the comparison vanish. -/
theorem natural_tangent_of_data {Q s q₀ D₀ p l : ℕ} {W : ℤ → HField}
    (data : Entry h m N Q s D₀ q₀) (L : LeadingData h m N p l W)
    (G : Gridded h m N l D₀ q₀ l φ) (mlt : m < N) (narrow : N - m < l) (lagQ : D₀ = Q)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X) :
    (∀ i, 0 < i → i ≤ N - m → coeff i (θ ^ p) = 0) ∧
      ∀ i, 0 < i → i ≤ N - m → coeff (Q + i) (uS h.right * (uS h.left)⁻¹) = 0 ∧
        ∀ k : ℕ+, coeff (Q + i) (qS h.right k - qS h.left k) = 0 := by
  have mN : m ≤ N := data.mN
  have double := data.double
  have lagpos := data.lag_pos
  have lp : l ≤ p := Nat.le_of_dvd L.p_pos L.l_dvd
  have layer := leadingLayer_of data L G narrow
  obtain ⟨pQ, room⟩ := dvd_min_and_room data L
  have p0 := L.p_pos
  have Q0 : 0 < Q := by omega
  have pQle : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have mirror : ent h.xM (m - Q) (m - (m - Q)) ≠ 0 := by
    rw [show m - (m - Q) = Q by omega, h.ent_skew]
    exact neg_ne_zero.2 data.activeX
  have pQ' : p ∣ m - Q := layer.period _ (by omega) mirror
  have Hp : N - m < p := by omega
  have lag : ∀ k < Q, uA h.left k = uA h.right k := fun k hk => data.lag_eq k (by omega)
  have cov₁ := (covering_at data L mlt Hp lagQ).1
  have cov₂ := covering_turned data L mlt Hp lagQ
  have tail : ∀ a : ℕ, a ≤ m → ∀ i j, i ≤ a + (N - m) → j ≤ m - a → m < i + j →
      substXY φ (ent h.xM) i j = 0 := fun a am i j hi hj c => by
    rw [layer.lead i j (by omega), ite_eq_right (by omega)]
  set ℓ₁ : ℕ+ := ⟨Q + (N - m), by omega⟩ with hℓ₁
  set ℓ₂ : ℕ+ := ⟨m - Q + (N - m), by omega⟩ with hℓ₂
  have A₁ := activation_short layer G.zero G.one (by omega : N = m + (N - m)) Hp pQ Q0
    (by omega) data.activeX cov₁ (t := N - m) le_rfl Q0 lag ℓ₁ rfl
  have A₂ := activation_short layer G.zero G.one (by omega : N = m + (N - m)) Hp pQ'
    (by omega) (by omega) mirror cov₂ (t := N - m) le_rfl Q0 lag ℓ₂ rfl
  obtain ⟨triv, rows⟩ := natural_tangent h G.zero hθ inv data.vX layer.period mN Hp
    (show N - m < Q by omega) lag pQ pQ' Q0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (tail Q (by omega)) (tail (m - Q) (by omega)) data.activeX mirror
    rfl rfl A₁ A₂
  exact ⟨triv, rows rfl (lagQ ▸ data.lag_ne).symm⟩

end SkewExistenceAyb.OneShort
