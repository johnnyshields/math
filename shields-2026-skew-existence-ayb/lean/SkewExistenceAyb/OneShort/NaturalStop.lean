/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.Stop
import SkewExistenceAyb.OneShort.SubstOrdered
import SkewExistenceAyb.Placements.Board

/-!
# The stop after a natural head

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads`, the stopping condition, at a
partial cutoff `t`.  Let `N = m + H`, `H < p ≤ Q`, `p ∣ Q`, `p ∣ m`, with common cuts around the
heads at `Q` and `m - Q`.  Let `p ∣ a` and `t < p`, and let the transformed entries of positive
cost at most `t` vanish when both exponents are at most `m - p`.

* `no_long_item`: no item of `F` begins at a relative offset in `(H, t]` after the head at `a`
  and reaches relative offset `Q + H`.
* `stop_exists`: hence `F` has a cut at `a + e` with `max H t ≤ e < Q + H`.
* `natural_stop_tangent`: with the heads at `Q` and `m - Q`, `θ^p = 1` through `t` and the rows
  `Q + i`, `0 < i ≤ t`, of the comparison vanish.
* `one_cap_stop_tangent`: the same under `eq:one-cap`, given a natural head at a second position
  `a ≤ m - 2 p`.

**Differs from the paper's route.**  One use of the transformed ordered equation is made, at
`(x + Q, N - y, m - Q)`.  Either `F` has a cut in `[x + Q, y + Q)`, and then the equation reads
`X'_{m-Q, Q} [C]_{x, y} = 0`, which is false; or `F` has an item covering `[x + Q, y + Q]`,
which is again of the excluded kind with `a + Q` in place of `a`.  No nonzero value of `[C']`
is transported, and the second end power is taken from the head at `m - Q`, whose stop is the
last cut, instead of from the turned pair.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words
  Finset Matrix
open PowerSeries (coeff X)

variable {F B : Diagram} {N m P Q H t : ℕ} {h : Coequal F B N} {φ θ : PowerSeries HField}

/-- The data of the stopping condition: the comparison, the normalizing change, and the cuts
around the heads at `Q` and `m - Q`. -/
structure StopData (h : Coequal F B N) (φ : PowerSeries HField) (m P Q H t : ℕ) : Prop where
  zero : PowerSeries.constantCoeff φ = 0
  one : coeff 1 φ = 1
  span : N = m + H
  HP : H < P
  PQ : P ∣ Q
  Pm : P ∣ m
  Q0 : 0 < Q
  room : Q + P ≤ m
  tP : t < P
  below : VanishesBelow (ent h.xM) N m
  period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → P ∣ i
  lead : ∀ i j, i + j ≤ N → substXY φ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0
  vanish : ∀ i j, i + P ≤ m → j + P ≤ m → m < i + j → i + j ≤ m + t →
    substXY φ (ent h.xM) i j = 0
  low : ∀ n ≤ H + 1, coeff n φ = coeff n (X : PowerSeries HField)
  lag : ∀ k < Q, uA h.left k = uA h.right k
  headLo : IsCut F (Q - 1)
  farLo : IsCut F (m - Q - 1)
  farHi : IsCut F (m - Q + H)
  active : ent h.xM Q (m - Q) ≠ 0

namespace StopData

variable (S : StopData h φ m P Q H t)

include S

theorem PleQ : P ≤ Q := Nat.le_of_dvd S.Q0 S.PQ

omit S in
/-- The transformed individual kernel vanishes across a cut of `F`. -/
theorem cut_zero {c : ℕ} (cut : IsCut F c) {i j : ℕ} (ic : i ≤ c) (cj : c < j) (jN : j ≤ N) :
    substXY φ (ent (cM h.left h.span_left)) i (N - j) = 0 := by
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  have := mem_range.1 hp
  have := mem_range.1 hq
  rw [show q = N - (N - q) by omega,
    cM_eq_zero_of_cut h.left h.span_left cut (i := p) (j := N - q) (by omega) (by omega)
      (by omega), mul_zero]

/-- At an item of `F` the transformed kernel is the kernel. -/
theorem item_value {x y : ℕ} (x1 : 1 ≤ x) (xy : x < y) (yN : y < N)
    (cx : IsCut F (x - 1)) (cy : IsCut F y) :
    substXY φ (ent (cM h.left h.span_left)) x (N - y)
      = ent (cM h.left h.span_left) x (N - y) := by
  rw [substXY, sum_eq_single x, sum_eq_single (N - y), powC_self S.zero S.one,
    powC_self S.zero S.one, one_mul, one_mul]
  · intro q hq ne
    have := mem_range.1 hq
    rw [show q = N - (N - q) by omega,
      cM_eq_zero_of_cut h.left h.span_left cy (i := x) (j := N - q) (by omega) (by omega)
        (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
  · intro p hp ne
    have := mem_range.1 hp
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.1 hq
    rw [show q = N - (N - q) by omega,
      cM_eq_zero_of_cut h.left h.span_left cx (i := p) (j := N - q) (by omega) (by omega)
        (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c

/-- Entries of cost at most `t` off the leading grade vanish, with both exponents at most
`m - p`. -/
theorem off {i j : ℕ} (iP : i + P ≤ m) (jP : j + P ≤ m) (le : i + j ≤ m + t) (ne : i + j ≠ m) :
    substXY φ (ent h.xM) i j = 0 := by
  have := S.span
  rcases lt_or_gt_of_ne ne with c | c
  · rw [S.lead i j (by omega), ite_eq_right ne]
  · exact S.vanish i j iP jP c le

/-- The leading grade is unchanged. -/
theorem at_lead {i j : ℕ} (e : i + j = m) : substXY φ (ent h.xM) i j = ent h.xM i j := by
  have := S.span
  rw [S.lead i j (by omega), ite_eq_left e]

/-- A private position is inactive. -/
theorem private_zero {i j : ℕ} (e : i + j = m) (np : ¬P ∣ i) :
    substXY φ (ent h.xM) i j = 0 := by
  rw [S.at_lead e]
  by_contra c
  exact np (S.period i (by omega) (by rwa [show m - i = j by omega]))

end StopData

/-- **One use of the ordered equation**: an item `[x, y]` of `F` with `x + Q` private, cost
`H + Q - (y - x)` at most `t` and width above `H` forces an item covering `[x + Q, y + Q]`.
The shared hypothesis is used for items of width below `Q`. -/
theorem no_cut_free (S : StopData h φ m P Q H t) {x y : ℕ}
    (item : IsPositiveItem (wordX F) (wordY F) x y) (yN : y < N) (wH : H + P < y - x + P)
    (wt : Q + H ≤ y - x + t) (np : ¬P ∣ x + Q) (iP : x + Q + P ≤ m) (lP : N - y + P ≤ m)
    (shared : y - x < Q → ∀ u, x ≤ u → u + N = y + m → ent h.xM u (N - y) = 0)
    {c : ℕ} (cut : IsCut F c) (c1 : x + Q ≤ c) (c2 : c < y + Q) : False := by
  classical
  have x1 := item.one_le
  have xy := item.lt
  have cx : IsCut F (x - 1) := ⟨by rw [h.span_left]; omega, item.cut⟩
  have cy : IsCut F y := ⟨by rw [h.span_left]; exact yN, item.ret⟩
  have sp := S.span
  have PQ := S.PleQ
  have HP := S.HP
  have tP := S.tP
  have room := S.room
  have Q0 := S.Q0
  set C : ℕ → ℕ → HField := ent (cM h.left h.span_left) with hC
  set Y : ℕ → ℕ → HField := ent h.xM with hY
  set C' : ℕ → ℕ → HField := substXY φ C with hC'
  set Z : ℕ → ℕ → HField := substXY φ Y with hZ
  set T : ℕ → ℕ → HField := fun i j => if i ≤ N ∧ j ≤ N then Z i j else 0 with hT
  have Tz : ∀ i j, i ≤ N → j ≤ N → T i j = Z i j := fun i j a b => ite_eq_left ⟨a, b⟩
  have Yskew : ∀ i j, Y i j = -Y j i := fun i j => h.ent_skew i j
  have Zskew : ∀ i j, Z i j = -Z j i := by
    intro i j
    have e : (fun p q => Y q p) = fun p q => -Y p q :=
      funext fun p => funext fun q => by rw [Yskew q p]
    have := substXY_transpose (φ := φ) Y j i
    rw [e] at this
    have neg : substXY φ (fun p q => -Y p q) j i = -substXY φ Y j i := by
      simp only [substXY, mul_neg, sum_neg_distrib]
    rw [neg] at this
    rw [hZ]
    exact this.symm
  let Bd : Board HField :=
    { l := N
      e := H
      C := C'
      X := T
      deriv := fun a b k => linearPart C' T a b k + quadPart T a b k
      skew := fun i j => by
        by_cases c : i ≤ N ∧ j ≤ N
        · rw [Tz i j c.1 c.2, Tz j i c.2 c.1]
          exact Zskew i j
        · have c' : ¬(j ≤ N ∧ i ≤ N) := fun d => c ⟨d.2, d.1⟩
          simp only [hT, ite_eq_right c, ite_eq_right c', neg_zero]
      reach := fun i j lt => by
        simp only [hT]
        split_ifs with a
        · exact substXY_below S.below a.1 a.2 (by omega)
        · rfl
      X_supp := fun i j lt => ite_eq_right (by omega)
      ordered := fun _ _ _ _ _ _ => rfl }
  set i := x + Q with hi
  set l := N - y with hl
  set k := m - Q with hk
  -- the right side of `eq:ordered` at `(i, l, k)` vanishes
  have iN : i ≤ N := by omega
  have lN : l ≤ N := by omega
  have kN : k < N := by omega
  have total : i + l ≤ m + t := by omega
  have own : Z i l = 0 := by
    by_cases e : i + l = m
    · exact S.private_zero e np
    · exact S.off iP lP total e
  set s := Finset.Ico 1 N with hs
  have raw : ∀ a b r : ℕ, a ≤ N → b ≤ N → r < N →
      linearPart C Y a b r + quadPart Y a b r
        = dvf (s.image Nat.toPNat') (fun ℓ => ent (hankelInv N (wS h.left)) ℓ r) (Y a b) := by
    intro a b r ha hb hr
    have o := h.ordered (a := a) (b := b) (k := r) ha hb hr
    have inj : Set.InjOn Nat.toPNat' (s : Set ℕ) := by
      intro u hu v hv e
      rw [hs, coe_Ico, Set.mem_Ico] at hu hv
      have := congrArg (fun z : ℕ+ => (z : ℕ)) e
      simpa only [Nat.toPNat'_coe, ite_eq_left (show 0 < u by omega),
        ite_eq_left (show 0 < v by omega)] using this
    unfold dvf
    rw [sum_image inj]
    have back : ∀ u ∈ s, ent (hankelInv N (wS h.left)) (Nat.toPNat' u : ℕ) r * dh u.toPNat' (Y a b)
        = ent (hankelInv N (wS h.left)) u r * dh u.toPNat' (Y a b) := by
      intro u hu
      rw [hs, mem_Ico] at hu
      rw [Nat.toPNat'_coe, ite_eq_left (show 0 < u by omega)]
    rw [sum_congr rfl back]
    refine Eq.trans ?_ o.symm
    simp only [linearPart, quadPart, ← hC, ← hY, sum_add_distrib, sum_sub_distrib]
    ring
  set S' := s.image Nat.toPNat' with hS'
  set w : ℕ → ℕ+ → HField := fun r ℓ => ent (hankelInv N (wS h.left)) ℓ r with hw
  -- the derivation in the direction `k` after the substitution
  set cf : ℕ+ → HField := fun ℓ => ∑ r ∈ range (k + 1), powC φ k r * w r ℓ with hcf
  have comb : ∀ z, dvf S' cf z = ∑ r ∈ range (k + 1), powC φ k r * dvf S' (w r) z := by
    intro z
    simp only [dvf, hcf, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun ℓ _ => by ring
  have trans : linearPart C' Z i l k + quadPart Z i l k
      = substXY φ (fun p q => dvf S' cf (Y p q)) i l := by
    rw [hC', hZ, ← substXY_ordered S.zero]
    unfold subXYZ substXY
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have := mem_range.1 ha
    have := mem_range.1 hb
    dsimp only
    rw [comb, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have := mem_range.1 hr
    rw [raw a b r (by omega) (by omega) (by omega)]
    ring
  -- the chain terms
  have alpha : y - x < Q ∨ ∀ n, n + (y - x) = H + Q + 1 →
      coeff n (chainA S' cf φ) = 0 := by
    rcases Nat.lt_or_ge (y - x) Q with c | c
    · exact Or.inl c
    · exact Or.inr fun n hn => chainA_eq_zero fun r hr => S.low r (by omega)
  have a01 : ∀ n ≤ 1, coeff n (chainA S' cf φ) = 0 := fun n hn =>
    chainA_eq_zero fun r hr => S.low r (by omega)
  have chainU : ∑ n ∈ range (i + 1), coeff n (chainA S' cf φ)
      * (((i - n : ℕ) + 1) * substXY φ Y (i - n + 1) l) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have := mem_range.1 hn
    rcases le_or_gt n 1 with c | c
    · rw [a01 n c, zero_mul]
    by_cases e : i - n + 1 + l = m
    · rcases alpha with short | long
      · have z : ent h.xM (i - n + 1) (N - y) = 0 :=
          shared short _ (by omega) (by omega)
        have z' : substXY φ Y (i - n + 1) l = 0 := (S.at_lead e).trans z
        rw [z', mul_zero, mul_zero]
      · rw [long n (by omega), zero_mul]
    · have z' : substXY φ Y (i - n + 1) l = 0 := S.off (by omega) lP (by omega) e
      rw [z', mul_zero, mul_zero]
  have chainV : ∑ n ∈ range (l + 1), coeff n (chainA S' cf φ)
      * (((l - n : ℕ) + 1) * substXY φ Y i (l - n + 1)) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have := mem_range.1 hn
    rcases le_or_gt n 1 with c | c
    · rw [a01 n c, zero_mul]
    by_cases e : i + (l - n + 1) = m
    · have z' : substXY φ Y i (l - n + 1) = 0 := S.private_zero e np
      rw [z', mul_zero, mul_zero]
    · have z' : substXY φ Y i (l - n + 1) = 0 := S.off iP (by omega) (by omega) e
      rw [z', mul_zero, mul_zero]
  have zero : linearPart C' Z i l k + quadPart Z i l k = 0 := by
    have e := dvf_substXY (s := S') (c := cf) S.zero S.one Y i l
    rw [chainU, chainV, add_zero, add_zero, ← hZ, own, dvf_zero] at e
    rw [trans, ← e]
  -- the same right side on the board
  have same : Bd.deriv i l k = linearPart C' Z i l k + quadPart Z i l k := by
    change linearPart C' T i l k + quadPart T i l k = _
    have q : quadPart T i l k = quadPart Z i l k := by
      unfold quadPart
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
      all_goals
        refine sum_congr rfl fun p hp => ?_
        have := mem_range.1 hp
        rw [Tz _ _ (by omega) (by omega), Tz _ _ (by omega) (by omega)]
    have L : linearPart C' T i l k = linearPart C' Z i l k := by
      unfold linearPart
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
      all_goals
        refine sum_congr rfl fun p hp => ?_
        have := mem_range.1 hp
        rw [Tz _ _ (by omega) (by omega), Tz _ _ (by omega) (by omega)]
    rw [q, L]
  -- the families of `eq:padded-arms`
  have arms := Bd.ordered_arms (x := (x : ℤ)) (T := y - x) (t := Q + H) (I := i) (J := y)
    (U := H + N + 1) (by change _ = _ - ((H : ℕ) : ℤ); omega) (by omega) iN (by
      change y ≤ N; omega) (by omega) (by change Q + H ≤ N; omega) (by change H + N < _; omega)
  have l1 : Bd.l - y = l := rfl
  have l2 : Bd.l - (Q + H) = k := by change N - (Q + H) = m - Q; omega
  rw [l1, l2, same, zero] at arms
  have quad : quadPart Bd.X i l k = 0 :=
    Bd.quadPart_eq_zero (by change _ + 2 * H < 2 * N; omega)
  rw [quad, add_zero] at arms
  -- an interval of `[C']` across a cut vanishes
  have across : ∀ (a b : ℤ) (c : ℕ), IsCut F c → a ≤ c → (c : ℤ) < b → Bd.ent a b = 0 := by
    intro a b c hc ac cb
    change cint C' a ((N : ℤ) - b) = 0
    unfold cint
    split_ifs with z
    · have e : ((N : ℤ) - b).toNat = N - b.toNat := by omega
      rw [e, hC']
      exact StopData.cut_zero (h := h) (φ := φ) hc (i := a.toNat) (j := b.toNat) (by omega)
        (by omega) (by omega)
    · rfl
  have neg : ∀ a b : ℤ, a < 0 → Bd.ent a b = 0 := fun a b c => by
    change cint C' a _ = 0
    exact ite_eq_right (by omega)
  have value : Bd.ent x y = C x (N - y) := by
    change cint C' (x : ℤ) ((N : ℤ) - y) = _
    unfold cint
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((N : ℤ) - y).toNat = N - y by omega, hC']
    exact S.item_value x1 xy yN cx cy
  have two : ∀ u : ℕ, Bd.ent i ((y : ℤ) + (Q + H : ℕ) - (Bd.e : ℕ) + u) = 0 := by
    intro u
    change Bd.ent i ((y : ℤ) + (Q + H : ℕ) - (H : ℕ) + u) = 0
    exact across _ _ c cut (by omega) (by omega)
  have three : ∀ u : ℕ, Bd.ent (((Q + H : ℕ) : ℤ) - (y - x : ℕ) - u) (Q + H : ℕ) = 0 := by
    intro u
    exact across _ _ (Q - 1) S.headLo (by omega) (by omega)
  have four : ∀ u : ℕ, Bd.ent ((Bd.l : ℤ) - (Q + H : ℕ))
      ((Bd.l : ℤ) - (Q + H : ℕ) + (y - x : ℕ) + u) = 0 := by
    intro u
    change Bd.ent ((N : ℤ) - (Q + H : ℕ)) ((N : ℤ) - (Q + H : ℕ) + (y - x : ℕ) + u) = 0
    exact across _ _ (m - Q + H) S.farHi (by omega) (by omega)
  have first : ∀ u : ℕ, 0 < u → Bd.ent ((x : ℤ) - u) y = 0 := by
    intro u u0
    rcases le_or_gt u x with d | d
    · exact across _ _ (x - 1) cx (by omega) (by omega)
    · exact neg _ _ (by omega)
  have head : ∀ u, Bd.arms x (y - x) (Q + H) i y u
      = if u = 0 then Bd.arm 0 k * C x (N - y) else 0 := by
    intro u
    unfold Board.arms
    rw [l1, l2, two, three, four]
    split_ifs with c
    · subst c
      have z : Bd.arm 0 i = 0 := by
        change armF T N H 0 i = 0
        unfold armF
        rw [ite_eq_left (by omega), Tz _ _ iN (by omega)]
        exact S.private_zero (by omega) np
      rw [z, Nat.cast_zero, sub_zero, value]
      ring
    · rw [first u (Nat.pos_of_ne_zero c)]
      ring
  rw [sum_congr rfl fun u _ => head u, sum_ite_eq', ite_eq_left (mem_range.2 (by omega))] at arms
  have zk : Bd.arm 0 k ≠ 0 := by
    change armF T N H 0 k ≠ 0
    unfold armF
    rw [ite_eq_left (by omega), Tz _ _ (by omega) (by omega),
      show N + 0 - H - k = Q by omega, hZ, S.at_lead (show k + Q = m by omega),
      h.ent_skew, neg_ne_zero]
    exact S.active
  have ext : C x (N - y) ≠ 0 := by
    obtain ⟨E, IF⟩ := exists_itemOf h.left item (by rw [h.span_left]; exact yN)
    have := IF.extreme_ne_zero h.left h.span_left
    rwa [show x + (y - x) = y by omega] at this
  exact mul_ne_zero zk ext arms.symm

/-- The heads at `a` seen by the individual rows: the leading layer. -/
private theorem layer_of (S : StopData h φ m P Q H t) : LeadingLayer h φ m P :=
  ⟨S.lead, S.period⟩

/-- A common cut after a common cut, on private positions. -/
private theorem common_cut (S : StopData h φ m P Q H t) {a s e : ℕ} (Pa : P ∣ a) (Hs : H ≤ s)
    (se : s ≤ e) (et : e < t) (cF : IsCut F (a + s)) (cB : IsCut B (a + s))
    (cut : IsCut F (a + e)) : IsCut B (a + e) := by
  have tP := S.tP
  have PQ := S.PleQ
  have aN : e < Q + H := by omega
  obtain ⟨e', -, te, le, -, eB, -⟩ := literal_tail (layer_of S) S.zero S.one S.span Pa
    (t := e) (by omega) S.lag Hs cF cB se le_rfl aN cut
  rwa [show e' = e by omega] at eB

/-- **The excluded crossing** (`subsec:natural-heads`, the stopping condition): after a common
cut at `x - 1`, no item of `F` begins at a relative offset in `(H, t]` of `a`, with `p ∣ a`, and
reaches relative offset `Q + H`. -/
theorem no_long_item (S : StopData h φ m P Q H t) {a x y : ℕ} (Pa : P ∣ a)
    (item : IsPositiveItem (wordX F) (wordY F) x y) (cB : IsCut B (x - 1)) (lo : a + H < x)
    (xt : x ≤ a + t) (ya : a + Q + H ≤ y) (yN : y < N) : False := by
  classical
  induction hn : N - x using Nat.strong_induction_on generalizing a x y with
  | _ n ih =>
    have x1 := item.one_le
    have xy := item.lt
    have sp := S.span
    have PQ := S.PleQ
    have HP := S.HP
    have tP := S.tP
    have room := S.room
    have Q0 := S.Q0
    have cF : IsCut F (x - 1) := ⟨by rw [h.span_left]; omega, item.cut⟩
    have cy : IsCut F y := ⟨by rw [h.span_left]; exact yN, item.ret⟩
    have gap : ∀ u v : ℕ, P ∣ u → P ∣ v → u < v → u + P ≤ v := fun u v du dv uv => by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dv du)
      omega
    have aQ : a + Q + P ≤ m :=
      gap _ _ (Nat.dvd_add Pa S.PQ) S.Pm (by omega)
    have ym : y < m - Q := by
      by_contra c
      have := item.above (m - Q - 1) (by omega) (by omega)
      have e : wordHeight (wordX F) (wordY F) (m - Q - 1) = 1 := S.farLo.2
      omega
    have aQQ : a + Q + Q + P ≤ m :=
      gap _ _ (Nat.dvd_add (Nat.dvd_add Pa S.PQ) S.PQ) S.Pm (by omega)
    have np : ¬P ∣ x + Q := by
      intro d
      have r : P ∣ x - a := by
        have := Nat.dvd_sub d (Nat.dvd_add Pa S.PQ)
        rwa [show x + Q - (a + Q) = x - a by omega] at this
      have := Nat.le_of_dvd (by omega) r
      omega
    have lag : ∀ k < Q, uA h.left k = uA h.right k := S.lag
    have QN : Q ≤ N := by omega
    -- the item is shared when narrower than `Q`
    have shared : y - x < Q → IsCut B y ∧ ∀ i ≤ y - x, ent h.xM (x + i) (N - y) = 0 := by
      intro w
      have rows : ∀ j, x ≤ j → j ≤ N → ent h.xM x (N - j) = 0 := fun j xj jN =>
        row_vanishes (layer_of S) S.zero S.one S.span Pa lo (by omega) xj jN
      obtain ⟨-, gB, -, z⟩ := item_shared h x1 xy yN cF cB item.ret item.above rows
        (fun i hi => Coefficient.uA_rotate_agree h QN lag i (by omega))
        (fun i hi => lag i (by omega))
      exact ⟨gB, z⟩
    have key : ∀ c, IsCut F c → x + Q ≤ c → c < y + Q → False := by
      intro c cut c1 c2
      exact no_cut_free S item yN (by omega) (by omega) np (by omega) (by omega)
        (fun w u xu e => by
          have := (shared w).2 (u - x) (by omega)
          rwa [show x + (u - x) = u by omega] at this) cut c1 c2
    have w : y - x < Q := by
      by_contra c
      exact key y cy (by omega) (by omega)
    have nocut : ∀ c, x + Q ≤ c → c < y + Q → heightB F c ≠ 1 := by
      intro c c1 c2 e
      by_cases cN : c < span F
      · exact key c ⟨cN, e⟩ c1 c2
      · rw [h.span_left] at cN
        exact key (N - 1) ⟨by rw [h.span_left]; omega, height_last h.left h.span_left⟩
          (by omega) (by omega)
    have last : heightB F (N - 1) = 1 := height_last h.left h.span_left
    have yQ : y + Q ≤ N - 1 := by
      by_contra c
      exact nocut (N - 1) (by omega) (by omega) last
    have ex : ∃ k, y + Q ≤ k ∧ heightB F k = 1 := ⟨N - 1, yQ, last⟩
    set y' := Nat.find ex with hy'
    obtain ⟨yy', ret'⟩ : y + Q ≤ y' ∧ heightB F y' = 1 := Nat.find_spec ex
    have y'N : y' < N := by
      have := Nat.find_min' ex (show y + Q ≤ N - 1 ∧ heightB F (N - 1) = 1 from ⟨yQ, last⟩)
      omega
    set g := Nat.findGreatest (fun k => heightB F k = 1) (x + Q - 1) with hg
    have yg : y ≤ g := Nat.le_findGreatest (by omega) item.ret
    have gx : g ≤ x + Q - 1 := Nat.findGreatest_le _
    have gcut : heightB F g = 1 :=
      Nat.findGreatest_spec (P := fun k => heightB F k = 1) (m := y) (by omega) item.ret
    have above : ∀ k, g + 1 ≤ k → k < y' → 1 < heightB F k := by
      intro k k1 k2
      have pos : 0 < heightB F k :=
        (closedWord_wordX_wordY h.left).height_pos k (by rw [h.span_left]; omega)
      have ne : heightB F k ≠ 1 := by
        rcases Nat.lt_or_ge k (x + Q) with c | c
        · exact Nat.findGreatest_is_greatest (P := fun k => heightB F k = 1)
            (n := x + Q - 1) (k := k) (by omega) (by omega)
        rcases Nat.lt_or_ge k (y + Q) with d | d
        · exact nocut k c d
        · exact fun e => Nat.find_min ex k2 ⟨d, e⟩
      omega
    have item' : IsPositiveItem (wordX F) (wordY F) (g + 1) y' :=
      ⟨by omega, by omega, by rw [Nat.add_sub_cancel]; exact gcut, ret', above⟩
    -- the common cuts from `y` to `g`
    set a' := a + Q with ha'
    have Pa' : P ∣ a' := Nat.dvd_add Pa S.PQ
    have gB : IsCut B (g + 1 - 1) := by
      rw [Nat.add_sub_cancel]
      have cFy' : IsCut F (a' + (y - a')) := by rwa [show a' + (y - a') = y by omega]
      have cBy' : IsCut B (a' + (y - a')) := by
        rw [show a' + (y - a') = y by omega]
        exact (shared w).1
      have cFg : IsCut F (a' + (g - a')) := by
        rw [show a' + (g - a') = g by omega]
        exact ⟨by rw [h.span_left]; omega, gcut⟩
      have := common_cut S Pa' (s := y - a') (e := g - a') (by omega) (by omega) (by omega)
        cFy' cBy' cFg
      rwa [show a' + (g - a') = g by omega] at this
    exact ih (N - (g + 1)) (by omega) Pa' item' gB (by omega) (by omega) (by omega) y'N rfl

/-- **The stop** (`subsec:natural-heads`): after a common cut at `a + H`, with `p ∣ a`, `F` has
a cut at `a + e` with `max H t ≤ e < Q + H`. -/
theorem stop_exists (S : StopData h φ m P Q H t) {a : ℕ} (Pa : P ∣ a) (cF : IsCut F (a + H))
    (cB : IsCut B (a + H)) (atN : a + t < N) :
    ∃ e, H ≤ e ∧ t ≤ e ∧ e < Q + H ∧ IsCut F (a + e) := by
  classical
  have sp := S.span
  have PQ := S.PleQ
  have HP := S.HP
  have tP := S.tP
  have Q0 := S.Q0
  by_cases tH : t ≤ H
  · exact ⟨H, le_rfl, tH, by omega, cF⟩
  have haN : a + H < N := h.span_left ▸ cF.1
  have last : heightB F (N - 1) = 1 := height_last h.left h.span_left
  have ex : ∃ k, a + t ≤ k ∧ heightB F k = 1 := ⟨N - 1, by omega, last⟩
  set y := Nat.find ex with hy
  obtain ⟨ty, ret⟩ : a + t ≤ y ∧ heightB F y = 1 := Nat.find_spec ex
  have yN : y < N := by
    have := Nat.find_min' ex (show a + t ≤ N - 1 ∧ heightB F (N - 1) = 1 from ⟨by omega, last⟩)
    omega
  have cy : IsCut F y := ⟨by rw [h.span_left]; exact yN, ret⟩
  rcases Nat.lt_or_ge y (a + Q + H) with short | long
  · exact ⟨y - a, by omega, by omega, by omega, by rwa [show a + (y - a) = y by omega]⟩
  by_cases at_t : heightB F (a + t) = 1
  · exact ⟨t, by omega, le_rfl, by omega, by rw [h.span_left]; omega, at_t⟩
  exfalso
  set g := Nat.findGreatest (fun k => heightB F k = 1) (a + t - 1) with hg
  have aHg : a + H ≤ g := Nat.le_findGreatest (by omega) cF.2
  have gt : g ≤ a + t - 1 := Nat.findGreatest_le _
  have gcut : heightB F g = 1 :=
    Nat.findGreatest_spec (P := fun k => heightB F k = 1) (m := a + H) (by omega) cF.2
  have above : ∀ k, g + 1 ≤ k → k < y → 1 < heightB F k := by
    intro k k1 k2
    have pos : 0 < heightB F k :=
      (closedWord_wordX_wordY h.left).height_pos k (by rw [h.span_left]; omega)
    have ne : heightB F k ≠ 1 := by
      rcases lt_trichotomy k (a + t) with c | c | c
      · exact Nat.findGreatest_is_greatest (P := fun k => heightB F k = 1)
          (n := a + t - 1) (k := k) (by omega) (by omega)
      · rw [c]
        exact at_t
      · exact fun e => Nat.find_min ex k2 ⟨by omega, e⟩
    omega
  have item : IsPositiveItem (wordX F) (wordY F) (g + 1) y :=
    ⟨by omega, by omega, by rw [Nat.add_sub_cancel]; exact gcut, ret, above⟩
  have gB : IsCut B (g + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    have := common_cut S Pa (s := H) (e := g - a) le_rfl (by omega) (by omega) cF cB
      (by rw [show a + (g - a) = g by omega]; exact ⟨by rw [h.span_left]; omega, gcut⟩)
    rwa [show a + (g - a) = g by omega] at this
  exact no_long_item S Pa item gB (by omega) (by omega) long yN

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

/-- The stopping data of the natural head at `Q`, from the leading layer through total `N` and
the vanishing of the costs through `t` with both exponents at most `m - p`. -/
theorem stopData_of {m' Q s q₀ D₀ p l : ℕ} {W : ℤ → HField}
    (data : Entry h m' N Q s D₀ q₀) (L : LeadingData h m' N p l W)
    (G : Gridded h m' N l D₀ q₀ l φ) (mlt : m' < N) (narrow : N - m' < p) (Hl : N - m' < l)
    (lagQ : D₀ = Q)
    (tP : t < p)
    (vanish : ∀ i j, i + p ≤ m' → j + p ≤ m' → m' < i + j → i + j ≤ m' + t →
      substXY φ (ent h.xM) i j = 0) :
    StopData h φ m' p Q (N - m') t ∧ IsCut B (Q - 1) ∧ IsCut F (Q + (N - m'))
      ∧ IsCut B (Q + (N - m')) := by
  have mN : m' ≤ N := data.mN
  have double := data.double
  have lagpos := data.lag_pos
  have lp : l ≤ p := Nat.le_of_dvd L.p_pos L.l_dvd
  have layer := leadingLayer_of data L G Hl
  obtain ⟨pQ, room⟩ := dvd_min_and_room data L
  have p0 := L.p_pos
  have Q0 : 0 < Q := by omega
  have pQle : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have mirror : ent h.xM (m' - Q) (m' - (m' - Q)) ≠ 0 := by
    rw [show m' - (m' - Q) = Q by omega, h.ent_skew]
    exact neg_ne_zero.2 data.activeX
  have pQ' : p ∣ m' - Q := layer.period _ (by omega) mirror
  have pm : p ∣ m' := by
    have := Nat.dvd_add pQ' pQ
    rwa [show m' - Q + Q = m' by omega] at this
  have lag : ∀ k < Q, uA h.left k = uA h.right k := fun k hk => data.lag_eq k (by omega)
  have cov₁ := (covering_at data L mlt narrow lagQ).1
  have cov₂ := covering_turned data L mlt narrow lagQ
  have pm' : p ≤ m' - Q := Nat.le_of_dvd (by omega) pQ'
  obtain ⟨c₀, c₁, c₂, c₃, -⟩ := natural_head layer G.zero G.one
    (by omega : N = m' + (N - m')) narrow pQ Q0 (by omega) data.activeX cov₁
  obtain ⟨d₀, d₁, -, -, -⟩ := natural_head layer G.zero G.one
    (by omega : N = m' + (N - m')) narrow pQ' (by omega) (by omega) mirror cov₂
  have ψ := exists_subst_inverse G.zero G.one
  obtain ⟨V, V1, inv⟩ := ψ
  have triv := (natural_tangent_of_data data L G mlt Hl lagQ V1 inv).1
  refine ⟨?_, c₂, c₁, c₃⟩
  exact
    { zero := G.zero
      one := G.one
      span := by omega
      HP := narrow
      PQ := pQ
      Pm := pm
      Q0 := Q0
      room := by omega
      tP := tP
      below := data.vX
      period := layer.period
      lead := layer.lead
      vanish := vanish
      low := low_of_tangent p0 G.zero V1 inv triv
      lag := lag
      headLo := c₀
      farLo := d₀
      farHi := d₁
      active := data.activeX }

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
    have := (natural_head (layer_of S) S.zero S.one S.span S.HP S.PQ S.Q0 Qm S.active cov₁).2.1
    exact this
  have tP := S.tP
  have room := S.room
  obtain ⟨e, He, te, eQ, stop⟩ := stop_exists S S.PQ cF cBQ (by omega)
  obtain ⟨e₁, -, A₁⟩ := activation_of_stop (layer_of S) S.zero S.one S.span S.HP S.PQ S.Q0 Qm
    S.active cov₁ (t := t) (D := Q) S.tP S.lag He te eQ stop ℓ₁ hℓ₁
  subst hH
  obtain ⟨triv, rows⟩ := natural_tangent h S.zero hθ inv S.below S.period mN S.tP tQ S.lag
    S.PQ Pa S.Q0 a0 ne Qm.le am.le (by omega) at' tail₁ tail₂ S.active active₂ hℓ₁ hℓ₂ A₁ A₂
  exact ⟨triv, fun lne i i0 it => rows rfl lne i i0 it⟩

/-- **The trivial tangent through `t < p`** (`subsec:natural-heads`, after `eq:head-power`): if
the transformed entries of positive cost at most `t` vanish, then `θ^p = 1` through `t`, and the
rows `Q + i`, `0 < i ≤ t`, of the comparison vanish.  The second power is that of the head at
`m - Q`. -/
theorem natural_stop_tangent {Q s q₀ D₀ p l : ℕ} {W : ℤ → HField}
    (data : Entry h m N Q s D₀ q₀) (L : LeadingData h m N p l W)
    (G : Gridded h m N l D₀ q₀ l φ) (mlt : m < N) (narrow : N - m < p) (Hl : N - m < l)
    (lagQ : D₀ = Q)
    (tP : t < p)
    (vanish : ∀ i j, i ≤ N → j ≤ N → m < i + j → i + j ≤ m + t → substXY φ (ent h.xM) i j = 0)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X) :
    (∀ i, 0 < i → i ≤ t → coeff i (θ ^ p) = 0) ∧
      ∀ i, 0 < i → i ≤ t → coeff (Q + i) (uS h.right * (uS h.left)⁻¹) = 0 ∧
        ∀ k : ℕ+, coeff (Q + i) (qS h.right k - qS h.left k) = 0 := by
  have mN : m ≤ N := data.mN
  have double := data.double
  have lagpos := data.lag_pos
  obtain ⟨S, -, -, cBQ⟩ := stopData_of data L G mlt narrow Hl lagQ tP
    (fun i j iP jP c d => vanish i j (by omega) (by omega) c d)
  obtain ⟨pQ, room⟩ := dvd_min_and_room data L
  have p0 := L.p_pos
  have pQle : p ≤ Q := Nat.le_of_dvd S.Q0 pQ
  have mirror : ent h.xM (m - Q) (m - (m - Q)) ≠ 0 := by
    rw [show m - (m - Q) = Q by omega, h.ent_skew]
    exact neg_ne_zero.2 data.activeX
  have pQ' : p ∣ m - Q := (layer_of S).period _ (by omega) mirror
  have cov₁ := (covering_at data L mlt narrow lagQ).1
  have cov₂ := covering_turned data L mlt narrow lagQ
  have Qp : 0 < m - Q := by omega
  have pm' : p ≤ m - Q := Nat.le_of_dvd Qp pQ'
  set ℓ₁ : ℕ+ := ⟨Q + (N - m), by omega⟩ with hℓ₁
  set ℓ₂ : ℕ+ := ⟨m - Q + (N - m), by omega⟩ with hℓ₂
  have Q0 := S.Q0
  -- the stop of the last head is the last cut
  have far : IsCut F (m - Q + (Q + (N - m) - 1)) := by
    rw [show m - Q + (Q + (N - m) - 1) = N - 1 by omega]
    exact ⟨by rw [h.span_left]; omega, height_last h.left h.span_left⟩
  obtain ⟨e₂, -, A₂⟩ := activation_of_stop (layer_of S) S.zero S.one S.span S.HP pQ' Qp
    (by omega) mirror cov₂ (t := t) (D := Q) tP S.lag (e₀ := Q + (N - m) - 1) (by omega)
    (by omega) (by omega) far ℓ₂ rfl
  have ne : Q ≠ m - Q := by omega
  have out := tangent_of_second (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (Q' := Q) S mN hθ inv cov₁ cBQ (by omega)
    pQ' Qp (by omega) ne (by omega)
    (fun i j hi hj c => vanish i j (by omega) (by omega) c (by omega))
    (fun i j hi hj c => vanish i j (by omega) (by omega) c (by omega))
    mirror rfl rfl A₂ (by omega) rfl rfl
  exact ⟨out.1, out.2 (lagQ ▸ data.lag_ne).symm⟩

/-- **The one-cap version** (`subsec:natural-heads`, under `eq:one-cap`): if the only positive
layers through `t` are the caps `(p, m - p + u)` and their mirrors, a second natural head at a
position `a ≤ m - 2 p` gives `θ^p = 1` through `t`, and the rows `Q + i`, `0 < i ≤ t`, of the
comparison vanish. -/
theorem one_cap_stop_tangent {Q s q₀ D₀ p l a : ℕ} {W : ℤ → HField}
    (data : Entry h m N Q s D₀ q₀) (L : LeadingData h m N p l W)
    (G : Gridded h m N l D₀ q₀ l φ) (mlt : m < N) (narrow : N - m < p) (Hl : N - m < l)
    (lagQ : D₀ = Q)
    (tP : t < p)
    (caps : ∀ i j, i ≤ N → j ≤ N → m < i + j → i + j ≤ m + t → substXY φ (ent h.xM) i j ≠ 0 →
      (i = p ∧ m - p < j) ∨ (j = p ∧ m - p < i))
    (Pa : p ∣ a) (ap : p ≤ a) (am : a + 2 * p ≤ m) (ne : a ≠ Q)
    (active : ent h.xM a (m - a) ≠ 0) (cover : h.Covers a (N - m) a (a + (N - m)))
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X) :
    (∀ i, 0 < i → i ≤ t → coeff i (θ ^ p) = 0) ∧
      ∀ i, 0 < i → i ≤ t → coeff (Q + i) (uS h.right * (uS h.left)⁻¹) = 0 ∧
        ∀ k : ℕ+, coeff (Q + i) (qS h.right k - qS h.left k) = 0 := by
  have mN : m ≤ N := data.mN
  have double := data.double
  have lagpos := data.lag_pos
  have van : ∀ i j, i + p ≤ m → j + p ≤ m → m < i + j → i + j ≤ m + t →
      substXY φ (ent h.xM) i j = 0 := by
    intro i j iP jP c d
    by_contra z
    rcases caps i j (by omega) (by omega) c d z with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  obtain ⟨S, -, -, cBQ⟩ := stopData_of data L G mlt narrow Hl lagQ tP van
  obtain ⟨pQ, room⟩ := dvd_min_and_room data L
  have p0 := L.p_pos
  have pQle : p ≤ Q := Nat.le_of_dvd S.Q0 pQ
  have Q0 := S.Q0
  have cov₁ := (covering_at data L mlt narrow lagQ).1
  set ℓ₁ : ℕ+ := ⟨Q + (N - m), by omega⟩ with hℓ₁
  set ℓ₂ : ℕ+ := ⟨a + (N - m), by omega⟩ with hℓ₂
  obtain ⟨-, cF₂, -, cB₂, -⟩ := natural_head (layer_of S) S.zero S.one S.span S.HP Pa (by omega)
    (by omega) active cover
  obtain ⟨e, He, te, eQ, stop⟩ := stop_exists S Pa cF₂ cB₂ (by omega)
  obtain ⟨e₂, -, A₂⟩ := activation_of_stop (layer_of S) S.zero S.one S.span S.HP Pa (by omega)
    (by omega) active cover (t := t) (D := Q) tP S.lag He te eQ stop ℓ₂ rfl
  -- only the leading point is read
  have tail : ∀ b, p ≤ b → b + 2 * p ≤ m → ∀ i j, i ≤ b + t → j ≤ m - b → m < i + j →
      substXY φ (ent h.xM) i j = 0 := by
    intro b bp bm i j hi hj c
    by_contra z
    rcases caps i j (by omega) (by omega) c (by omega) z with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
  have out := tangent_of_second (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (Q' := Q) S mN hθ inv cov₁ cBQ (by omega)
    Pa (by omega) (by omega) ne.symm (by omega) (tail Q pQle (by omega)) (tail a ap am)
    active rfl rfl A₂ (by omega) rfl rfl
  exact ⟨out.1, out.2 (lagQ ▸ data.lag_ne).symm⟩


end SkewExistenceAyb.OneShort
