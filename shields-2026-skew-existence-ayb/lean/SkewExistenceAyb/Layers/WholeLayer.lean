/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.PositiveExcess

/-!
# The first carrier layer above the larger support minimum

`lem:whole-layer`, on the coefficient lists.  The first nonzero carrier slice of cost `r ≤ c`
satisfies `eq:order-choice`.  The strip lemma `lem:positive-excess` completes its regular values
to a cycle `F` with a proper period, and once the slice is anchored at the carrier minimum `Q`
(the value the final change of variable of order `r` sets) the residual `x - F` vanishes at
every position.
-/

namespace SkewExistenceAyb.Layers

open Finset

variable {K : Type*} [Field K]

/-- The lists of `subsec:higher-choice` at the first nonzero carrier cost `r`: the carrier slice
`x_i = X'_{m-i,i+r}`, the slice `y_i = Y'_{m-i,i+r-H}`, the opposite list `G_i = Y_{i-H,m-i}`
with cyclic profile `g`, and the leading carrier list `a_i = X_{i,m-i}` with least support `Q`. -/
structure Layer (K : Type*) [Field K] (d : ℕ) where
  m : ℤ
  H : ℤ
  c : ℤ
  r : ℤ
  Q : ℤ
  x : ℤ → K
  y : ℤ → K
  G : ℤ → K
  a : ℤ → K
  g : ZMod d → K
  hr : 0 < r
  hrc : r ≤ c
  hH : 0 ≤ H
  hd : H + 2 * c + 3 ≤ d
  hdm : (d : ℤ) ∣ m
  hm : 3 * (d : ℤ) ≤ m + c
  hQ : 0 < Q
  hdQ : (d : ℤ) ∣ Q
  aQ : a Q ≠ 0
  a_supp : ∀ i, a i ≠ 0 → (d : ℤ) ∣ i ∧ Q ≤ i ∧ i ≤ m - Q
  G_skew : ∀ i, G (m + H - i) = -G i
  G_zero : ∀ i, i ≤ H → G i = 0
  G_eq : ∀ i, H < i → i < m → ¬((d : ℤ) ∣ i - H ∧ (d : ℤ) ∣ m - i) → G i = g i
  g_per : ∀ h : ZMod d, (∀ s, g (s + h) = g s) → h = 0
  g_odd : ∀ s, g ((H : ZMod d) - s) = -g s
  g_blank : ∀ i : ℤ, -c ≤ i → i ≤ H + c → g i = 0
  x_skew : ∀ i, x (m - r - i) = -x i
  x_zero : ∀ i, i ≤ -r → x i = 0
  y_skew : ∀ i, y (m + H - r - i) = -y i
  /-- `eq:order-choice`. -/
  order : ∀ i j k : ℤ, -c ≤ i → i ≤ m → -c ≤ j → j ≤ m → -c ≤ k → k ≤ m →
    i + j + k = m + H - r →
    (x i * (G j + G k) + x j * (G k + G i) + x k * (G i + G j)) +
      (y i * (a j + a k) + y j * (a k + a i) + y k * (a i + a j)) = 0

namespace Layer

variable {d : ℕ} (L : Layer K d)

theorem a_private (i : ℤ) (h : (i : ZMod d) ≠ 0) : L.a i = 0 := by
  by_contra ha
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (L.a_supp i ha).1)

theorem a_zero : L.a 0 = 0 := by
  by_contra h
  have := (L.a_supp 0 h).2.1
  have := L.hQ
  omega

theorem a_neg (i : ℤ) (h : i ≤ 0) : L.a i = 0 := by
  by_contra ha
  have := (L.a_supp i ha).2.1
  have := L.hQ
  omega

theorem m_cast : (L.m : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 L.hdm

/-- The strip of `lem:positive-excess` at `A = m - H`, `w = H + c`, `σ = H + r`. -/
def strip : Strip K d where
  A := L.m - L.H
  w := L.H + L.c
  σ := L.H + L.r
  C j := L.G (j + L.H)
  x j := L.x (j + L.H)
  B s := L.g (s + L.H)
  hA := by have := L.hm; omega
  hσ := by have := L.hr; have := L.hH; omega
  hσw := by have := L.hrc; omega
  hw := by have := L.hd; have := L.hr; have := L.hrc; omega
  C_skew j := by
    have := L.G_skew (j + L.H)
    rwa [show L.m + L.H - (j + L.H) = L.m - L.H - j + L.H by ring] at this
  C_zero j h := L.G_zero _ (by omega)
  x_skew j := by
    have := L.x_skew (j + L.H)
    rwa [show L.m - L.r - (j + L.H) = L.m - L.H - (L.H + L.r) - j + L.H by ring] at this
  x_zero j h := L.x_zero _ (by omega)
  B_per h hh := L.g_per h fun s => by
    have := hh (s - L.H)
    rwa [show s - (L.H : ZMod d) + h + L.H = s + h by ring,
      show s - (L.H : ZMod d) + L.H = s by ring] at this
  B_odd s := by
    have := L.g_odd (s + L.H)
    rwa [show (L.H : ZMod d) - (s + L.H) = ((L.m - L.H : ℤ) : ZMod d) - s + L.H by
      push_cast; rw [L.m_cast]; ring] at this
  B_blank j h1 h2 := by
    have := L.g_blank (j + L.H) (by omega) (by have := L.hr; have := L.hrc; omega)
    push_cast at this
    exact this
  C_eq j h1 h2 h := by
    have e : ((j : ZMod d) + L.H) = ((j + L.H : ℤ) : ZMod d) := by push_cast; rfl
    show L.G (j + L.H) = L.g ((j : ZMod d) + L.H)
    rw [e]
    refine L.G_eq _ (by omega) (by omega) fun ⟨u, v⟩ => h ⟨?_, ?_⟩
    · simpa using u
    · rwa [show L.m - L.H - j = L.m - (j + L.H) by ring]
  tested i j k h1 h2 h3 h4 h5 h6 hs hj hk hi := by
    have hr := L.hr
    have hH := L.hH
    have priv : ∀ t : ℤ, (t : ZMod d) ≠ ((L.m - L.H : ℤ) : ZMod d) → L.a (t + L.H) = 0 := by
      intro t ht
      refine L.a_private _ fun h => ht ?_
      push_cast at h ⊢
      rw [L.m_cast]
      linear_combination h
    have hai : L.a (i + L.H) = 0 := by
      by_cases hc : (i : ZMod d) = ((L.m - L.H : ℤ) : ZMod d)
      swap
      · exact priv i hc
      have hlt := hi hc
      have dvd : (d : ℤ) ∣ i + L.H := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast at hc ⊢
        rw [hc, L.m_cast]
        ring
      by_cases hz : i + L.H ≤ 0
      · exact L.a_neg _ hz
      have := Int.le_of_dvd (by omega) dvd
      by_contra h
      have hge := Int.le_of_dvd (by omega : 0 < i + L.H) dvd
      omega
    have o := L.order (i + L.H) (j + L.H) (k + L.H) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [hai, priv j hj, priv k hk] at o
    simp only [add_zero, mul_zero] at o
    exact o

/-- An active class of the profile which the step `r` changes. -/
theorem exists_moving [NeZero d] : ∃ s : ZMod d, L.g s ≠ 0 ∧ L.g (s + L.r) ≠ L.g s := by
  classical
  by_contra hc
  push Not at hc
  have hsupp : ∀ s ∈ univ.filter (fun s => L.g s ≠ 0),
      s + (L.r : ZMod d) ∈ univ.filter (fun s => L.g s ≠ 0) := by
    intro s hs
    rw [mem_filter] at hs ⊢
    exact ⟨mem_univ _, by rw [hc s hs.2]; exact hs.2⟩
  have per : ∀ s, L.g (s + L.r) = L.g s := by
    intro s
    by_cases hs : L.g s = 0
    · rw [hs]
      by_contra h
      obtain ⟨y, hy, hyt⟩ := exists_pred_of_closed (univ.filter (fun s => L.g s ≠ 0))
        (L.r : ZMod d) hsupp (y := s + L.r) (by rw [mem_filter]; exact ⟨mem_univ _, h⟩)
      rw [add_right_cancel hyt, mem_filter] at hy
      exact hy.2 hs
    · exact hc s hs
  have h := L.g_per _ per
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := Int.le_of_dvd L.hr h
  have := L.hd
  have := L.hrc
  have := L.hH
  omega

/-- The opposite list is its profile at every private position below `m`. -/
theorem G_eq_g (t : ℤ) (h1 : -L.c ≤ t) (h2 : t < L.m) (hp : (t : ZMod d) ≠ 0) :
    L.G t = L.g t := by
  by_cases h : t ≤ L.H
  · rw [L.G_zero t h, L.g_blank t h1 (by have := L.hr; have := L.hrc; omega)]
  refine L.G_eq t (by omega) h2 fun ⟨_, v⟩ => hp ?_
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := Int.dvd_sub L.hdm v
  rwa [show L.m - (L.m - t) = t by ring] at this

/-- **The residual of `lem:whole-layer`.**  Once the slice is anchored at `Q`, it is the lift of
the completion at every position. -/
theorem eq_lift [NeZero d] [CharZero K] (H : CyclicSeparation K)
    (anchor : L.x L.Q = L.strip.lift (L.Q - L.H)) :
    ∀ i, -L.c ≤ i → i ≤ L.m → L.x i = L.strip.lift (i - L.H) := by
  have hr := L.hr
  have hrc := L.hrc
  have hH := L.hH
  have hd := L.hd
  have hm := L.hm
  have hQ := L.hQ
  have hQm : L.Q ≤ L.m - L.Q := by
    have := L.a_supp L.Q L.aQ
    exact this.2.2
  set S := L.strip with hS
  set z : ℤ → K := fun i => L.x i - S.lift (i - L.H) with hz
  suffices h : ∀ i, -L.c ≤ i → i ≤ L.m → z i = 0 by
    intro i h1 h2
    exact sub_eq_zero.1 (h i h1 h2)
  -- the residual satisfies the same equation
  have eqz : ∀ i j k : ℤ, -L.c ≤ i → i ≤ L.m → -L.c ≤ j → j ≤ L.m → -L.c ≤ k → k ≤ L.m →
      i + j + k = L.m + L.H - L.r →
      (z i * (L.G j + L.G k) + z j * (L.G k + L.G i) + z k * (L.G i + L.G j)) +
        (L.y i * (L.a j + L.a k) + L.y j * (L.a k + L.a i) + L.y k * (L.a i + L.a j)) = 0 := by
    intro i j k h1 h2 h3 h4 h5 h6 hs
    have o := L.order i j k h1 h2 h3 h4 h5 h6 hs
    have hom := S.lift_homogeneous H (i - L.H) (j - L.H) (k - L.H)
      (show -(L.H + L.c) ≤ i - L.H by omega) (show i - L.H ≤ L.m - L.H by omega)
      (show -(L.H + L.c) ≤ j - L.H by omega) (show j - L.H ≤ L.m - L.H by omega)
      (show -(L.H + L.c) ≤ k - L.H by omega) (show k - L.H ≤ L.m - L.H by omega)
      (show i - L.H + (j - L.H) + (k - L.H) = L.m - L.H - (L.H + L.r) by omega)
    unfold Triple at hom
    have c : ∀ t, S.C (t - L.H) = L.G t := fun t => by
      show L.G (t - L.H + L.H) = L.G t
      rw [sub_add_cancel]
    rw [c, c, c] at hom
    simp only [hz]
    linear_combination o - hom
  have xs : ∀ t, S.x (t - L.H) = L.x t := fun t => by
    show L.x (t - L.H + L.H) = L.x t
    rw [sub_add_cancel]
  -- positions up to `H`, and private positions
  have low : ∀ i, -L.c ≤ i → i ≤ L.H → z i = 0 := by
    intro i h1 h2
    have := S.residual (i - L.H) (show -(L.H + L.c) ≤ i - L.H by omega)
      (show i - L.H ≤ L.m - L.H by omega) (Or.inl (by omega))
    rw [xs] at this
    exact sub_eq_zero.2 this
  have priv : ∀ i, -L.c ≤ i → i ≤ L.m → (i : ZMod d) ≠ 0 → (i : ZMod d) ≠ -(L.r : ZMod d) →
      z i = 0 := by
    intro i h1 h2 p1 p2
    have := S.residual (i - L.H) (show -(L.H + L.c) ≤ i - L.H by omega)
      (show i - L.H ≤ L.m - L.H by omega) (Or.inr ⟨fun e => p1 (by
        change ((i - L.H : ℤ) : ZMod d) = ((L.m - L.H : ℤ) : ZMod d) at e
        push_cast at e
        rw [L.m_cast] at e
        linear_combination e), fun e => p2 (by
        change ((i - L.H : ℤ) : ZMod d) = -((L.H + L.r : ℤ) : ZMod d) at e
        push_cast at e
        linear_combination e)⟩)
    rw [xs] at this
    exact sub_eq_zero.2 this
  have top : z L.m = 0 := by
    have l0 : S.lift (L.m - L.H) = 0 := if_neg (fun c => lt_irrefl _ c.2)
    have x0 : L.x L.m = 0 := by
      have := L.x_skew (-L.r)
      rw [L.x_zero _ le_rfl, neg_zero] at this
      rwa [show L.m - L.r - -L.r = L.m by ring] at this
    show L.x L.m - S.lift (L.m - L.H) = 0
    rw [x0, l0, sub_zero]
  -- the class of the test
  obtain ⟨s, hs, hsr⟩ := L.exists_moving
  have blank : ∀ t : ℤ, -L.c ≤ t → t ≤ L.H + L.c → s ≠ (t : ZMod d) :=
    fun t h1 h2 h => hs (h ▸ L.g_blank t h1 h2)
  have s0 : s ≠ 0 := by
    have := blank 0 (by omega) (by omega)
    rwa [Int.cast_zero] at this
  have sH : s ≠ (L.H : ZMod d) := blank L.H (by omega) (by omega)
  have sHr : s ≠ (L.H : ZMod d) - L.r := by
    have := blank (L.H - L.r) (by omega) (by omega)
    rwa [Int.cast_sub] at this
  have sr : s ≠ -(L.r : ZMod d) := by
    have := blank (-L.r) (by omega) (by omega)
    rwa [Int.cast_neg] at this
  set δ := L.g s - L.g (s + L.r) with hδ
  have δ0 : δ ≠ 0 := sub_ne_zero.2 (Ne.symm hsr)
  -- the anchored equation
  have anchored : ∀ a j : ℤ, (d : ℤ) ∣ a → (d : ℤ) ≤ a → a < L.m → (j : ZMod d) = s → 0 ≤ j →
      j < L.m → -L.c ≤ L.m + L.H - L.r - a - j →
      z a * δ + L.a a * (L.y j - L.y (j + a)) = 0 := by
    intro a j hda ha1 ha2 hjs hj0 hjm hk
    set k := L.m + L.H - L.r - a - j with hkd
    have hac : (a : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hda
    have kc : (k : ZMod d) = (L.H : ZMod d) - L.r - s := by
      rw [hkd]
      push_cast
      rw [L.m_cast, hac, hjs]
      ring
    have jp : (j : ZMod d) ≠ 0 := hjs ▸ s0
    have jr : (j : ZMod d) ≠ -(L.r : ZMod d) := hjs ▸ sr
    have kp : (k : ZMod d) ≠ 0 := by
      rw [kc]
      intro h
      exact sHr (by linear_combination -h)
    have kr : (k : ZMod d) ≠ -(L.r : ZMod d) := by
      rw [kc]
      intro h
      exact sH (by linear_combination -h)
    have km : k < L.m := by omega
    have e := eqz a j k (by omega) (by omega) (by omega) (by omega) hk (by omega) (by omega)
    have Gj : L.G j = L.g s := by rw [L.G_eq_g j (by omega) hjm jp, hjs]
    have Gk : L.G k = -L.g (s + L.r) := by
      rw [L.G_eq_g k hk km kp, kc,
        show (L.H : ZMod d) - L.r - s = (L.H : ZMod d) - (s + L.r) by ring, L.g_odd]
    have yk : L.y k = -L.y (j + a) := by
      rw [show k = L.m + L.H - L.r - (j + a) by omega, L.y_skew]
    rw [priv j (by omega) (by omega) jp jr, priv k hk (by omega) kp kr, L.a_private j jp,
      L.a_private k kp, Gj, Gk, yk] at e
    rw [hδ]
    linear_combination e
  set j₀ : ℤ := (s.val : ℤ) with hj₀
  have j0s : (j₀ : ZMod d) = s := by simp [j₀]
  have j00 : 0 ≤ j₀ := by positivity
  have j0d : j₀ < d := by have := ZMod.val_lt s; omega
  have tc : ∀ t : ℕ, ((j₀ + t * d : ℤ) : ZMod d) = s := fun t => by simp [j0s]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, L.Q = n * d := by
    obtain ⟨q, hq⟩ := L.hdQ
    have q0 : 0 ≤ q := by
      by_contra h
      have : (d : ℤ) * q ≤ d * 0 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    lift q to ℕ using q0
    exact ⟨q, by rw [hq, mul_comm]⟩
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    omega
  have dQ : (d : ℤ) ≤ L.Q := Int.le_of_dvd hQ L.hdQ
  set f : ℕ → K := fun t => L.y (j₀ + t * d) with hf
  have period : ∀ t : ℕ, j₀ + t * d + L.Q ≤ L.m + L.H - L.r + L.c → f (t + n) = f t := by
    intro t ht
    have ht0 : 0 ≤ (t : ℤ) * d := by positivity
    have e := anchored L.Q (j₀ + t * d) L.hdQ dQ (by omega) (tc t) (by omega) (by omega)
      (by omega)
    have zQ : z L.Q = 0 := sub_eq_zero.2 anchor
    rw [zQ, zero_mul, zero_add] at e
    have := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left L.aQ)
    simp only [hf]
    rw [show j₀ + ((t + n : ℕ) : ℤ) * d = j₀ + t * d + L.Q by rw [hn]; push_cast; ring]
    exact this.symm
  have grid : ∀ a : ℤ, (d : ℤ) ∣ a → 0 < a → a < L.m → z a = 0 := by
    intro a hda ha0 ham
    have had : (d : ℤ) ≤ a := Int.le_of_dvd ha0 hda
    have had' : a ≤ L.m - d := by
      have := Int.le_of_dvd (by omega : 0 < L.m - a) (Int.dvd_sub L.hdm hda)
      omega
    by_cases haa : L.a a = 0
    · have e := anchored a j₀ hda had ham j0s j00 (by omega) (by omega)
      rw [haa, zero_mul, add_zero] at e
      exact (mul_eq_zero.1 e).resolve_right δ0
    obtain ⟨-, haQ, haQ'⟩ := L.a_supp a haa
    obtain ⟨q, hq⟩ := hda
    have q0 : 0 ≤ q := by
      by_contra h
      have : (d : ℤ) * q ≤ d * 0 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    lift q to ℕ using q0
    have each : ∀ t ∈ range n, z a * δ = L.a a * (f (t + q) - f t) := by
      intro t ht
      rw [mem_range] at ht
      have ht0 : 0 ≤ (t : ℤ) * d := by positivity
      have htQ : (t : ℤ) * d + d ≤ L.Q := by
        have : ((t : ℤ) + 1) * d ≤ n * d :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        rw [hn]
        linear_combination this
      have e := anchored a (j₀ + t * d) ⟨q, hq⟩ had ham (tc t) (by omega) (by omega) (by omega)
      simp only [hf]
      rw [show j₀ + ((t + q : ℕ) : ℤ) * d = j₀ + t * d + a by rw [hq]; push_cast; ring]
      linear_combination e
    have shift : ∀ e : ℕ, e ≤ q → ∑ t ∈ range n, f (t + e) = ∑ t ∈ range n, f t := by
      intro e
      induction e with
      | zero => simp
      | succ e ih =>
        intro he
        rw [← ih (by omega)]
        have h1 := sum_range_succ' (fun t => f (t + e)) n
        have h2 := sum_range_succ (fun t => f (t + e)) n
        have he' : (e : ℤ) * d + d ≤ a := by
          have : ((e : ℤ) + 1) * d ≤ q * d :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          rw [hq]
          linear_combination this
        have hp : f (e + n) = f e := period e (by omega)
        have : ∑ t ∈ range n, f (t + (e + 1)) = ∑ t ∈ range n, f (t + 1 + e) :=
          sum_congr rfl fun t _ => by rw [add_assoc, add_comm 1 e]
        rw [this]
        rw [h2, zero_add, add_comm n e, hp] at h1
        exact (add_right_cancel h1).symm
    have total := sum_congr rfl each
    rw [sum_const, card_range, ← mul_sum, sum_sub_distrib, shift q le_rfl, sub_self, mul_zero,
      nsmul_eq_mul] at total
    exact (mul_eq_zero.1 ((mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 n0))).resolve_right
      δ0
  intro i h1 h2
  by_cases hiH : i ≤ L.H
  · exact low i h1 hiH
  rcases eq_or_lt_of_le h2 with h | him
  · rw [h]
    exact top
  by_cases p1 : (i : ZMod d) = 0
  · exact grid i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 p1) (by omega) him
  by_cases p2 : (i : ZMod d) = -(L.r : ZMod d)
  swap
  · exact priv i h1 h2 p1 p2
  -- reflect the second mixed class onto the grid
  have refl : z (L.m - L.r - i) = -z i := by
    have := S.lift_odd (i - L.H)
    have e : S.A - S.σ - (i - L.H) = L.m - L.r - i - L.H := by
      show L.m - L.H - (L.H + L.r) - (i - L.H) = L.m - L.r - i - L.H
      ring
    rw [e] at this
    simp only [hz]
    rw [this, L.x_skew]
    ring
  have z' : z (L.m - L.r - i) = 0 := by
    by_cases h : L.m - L.r - i ≤ L.H
    · exact low _ (by omega) h
    refine grid _ ?_ (by omega) (by omega)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [L.m_cast, p2]
    ring
  rw [z'] at refl
  exact neg_eq_zero.1 refl.symm

end Layer

/-- `lem:whole-layer` on the lists, for a slice anchored at `Q`.  The completion `F` of the strip
gives the whole slice, `X'_{i,m+r-i} = F (-i - H)`; and if the slice is nonzero, `F` has a proper
period `k` dividing `d` and `H`, with `c - r < k` and the two blanks. -/
theorem whole_layer [CharZero K] (H : CyclicSeparation K) {d : ℕ} [NeZero d] (L : Layer K d)
    (anchor : L.x L.Q = L.strip.lift (L.Q - L.H))
    (nonzero : ∃ i, -L.r < i ∧ i < L.m ∧ L.x i ≠ 0) :
    (∀ i, -L.r < i → i < L.m → L.x i = L.strip.F ((i - L.H : ℤ) : ZMod d)) ∧
      (∀ s, L.strip.F (-(L.r : ZMod d) - s - L.H) =
        -L.strip.F (s - L.H)) ∧
      ∃ k : ℕ, 1 < k ∧ k < d ∧ k ∣ d ∧ (k : ℤ) ∣ L.H ∧
        (∀ s, L.strip.F (s + k) = L.strip.F s) ∧
        (∀ t : ℕ, (∀ s, L.strip.F (s + t) = L.strip.F s) → k ∣ t) ∧
        L.c - L.r < k ∧
        (∀ i : ℤ, 1 ≤ i → i ≤ L.c - L.r → L.strip.F ((i - L.H : ℤ) : ZMod d) = 0) ∧
        (∀ i : ℤ, -L.c ≤ i → i ≤ -L.r - 1 → L.strip.F ((i - L.H : ℤ) : ZMod d) = 0) := by
  have hr := L.hr
  have hrc := L.hrc
  have hH := L.hH
  have value : ∀ i, -L.r < i → i < L.m → L.x i = L.strip.F ((i - L.H : ℤ) : ZMod d) := by
    intro i h1 h2
    rw [L.eq_lift H anchor i (by omega) h2.le]
    exact if_pos ⟨show -(L.H + L.r) < i - L.H by omega, show i - L.H < L.m - L.H by omega⟩
  obtain ⟨-, odd, -, -, period, -, -⟩ := positive_excess H L.strip
  refine ⟨value, fun s => ?_, ?_⟩
  · have := odd (s - (L.H : ZMod d))
    rw [show -(L.r : ZMod d) - s - L.H =
      (L.strip.A : ZMod d) - L.strip.σ - (s - L.H) by
        show _ = ((L.m - L.H : ℤ) : ZMod d) - ((L.H + L.r : ℤ) : ZMod d) - (s - L.H)
        push_cast
        rw [L.m_cast]
        ring]
    exact this
  have hF : L.strip.F ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := nonzero
    intro h
    apply h3
    rw [value i h1 h2, h]
    rfl
  obtain ⟨k, k1, kd, kdvd, hkA, per, least, -, blank1, blank2, long⟩ := period hF
  have hkH : (k : ℤ) ∣ L.H := by
    have hkm : (k : ℤ) ∣ L.m := dvd_trans (Int.natCast_dvd_natCast.2 kdvd) L.hdm
    have : (k : ℤ) ∣ L.m - L.H := hkA
    have := Int.dvd_sub hkm this
    rwa [show L.m - (L.m - L.H) = L.H by ring] at this
  have long' : L.c - L.r < k := by
    change (L.H + L.c) - (L.H + L.r) < k at long
    omega
  have Hz : ((L.H : ℤ) : ZMod k) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hkH
  refine ⟨k, k1, kd, kdvd, hkH, per, least, long', fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · have : NeZero k := ⟨by omega⟩
    have e : L.strip.F ((i - L.H : ℤ) : ZMod d) = L.strip.F (i : ZMod d) := by
      rw [← periodic_val_castHom kdvd L.strip.F per ((i - L.H : ℤ) : ZMod d),
        ← periodic_val_castHom kdvd L.strip.F per (i : ZMod d), map_intCast, map_intCast,
        Int.cast_sub, Hz, sub_zero]
    rw [e]
    exact blank2 i h1 (show i ≤ (L.H + L.c) - (L.H + L.r) by omega)
  · exact blank1 (i - L.H) (show -(L.H + L.c) ≤ i - L.H by omega)
      (show i - L.H ≤ -(L.H + L.r) - 1 by omega)

/-! ### The hypotheses of `whole_layer` are satisfiable with a nonzero slice -/

def witness_wg : ZMod 10 → ℚ := fun s => if s = 2 then 1 else if s = 8 then -1 else 0

def witness_wG (t : ℤ) : ℚ := if 0 < t ∧ t < 30 then witness_wg t else 0

def witness_wx (t : ℤ) : ℚ := if -1 < t ∧ t < 30 then (if t % 2 = 0 then 1 else -1) else 0

theorem witness_wg_odd (s : ZMod 10) : witness_wg (-s) = -witness_wg s := by
  revert s
  unfold witness_wg
  intro s
  fin_cases s <;> simp +decide

theorem witness_wG_skew (t : ℤ) : witness_wG (30 - t) = -witness_wG t := by
  have e : ((30 - t : ℤ) : ZMod 10) = -(t : ZMod 10) := by
    have : ((30 : ℤ) : ZMod 10) = 0 := by decide
    rw [Int.cast_sub, this, zero_sub]
  unfold witness_wG
  by_cases h : 0 < t ∧ t < 30
  · rw [if_pos (by omega), if_pos h, e, witness_wg_odd]
  · rw [if_neg (by omega), if_neg h, neg_zero]

theorem witness_wG_support (t : ℤ) (h : witness_wG t ≠ 0) : t % 2 = 0 ∧ 0 < t ∧ t < 30 := by
  unfold witness_wG at h
  split_ifs at h with ht
  swap
  · exact absurd rfl h
  refine ⟨?_, ht⟩
  have key : (t : ZMod 10) = 2 ∨ (t : ZMod 10) = 8 := by
    unfold witness_wg at h
    split_ifs at h with a b
    · exact Or.inl a
    · exact Or.inr b
    · exact absurd rfl h
  rcases key with k | k
  · have := (ZMod.intCast_eq_intCast_iff' t 2 10).1 (by rw [k]; rfl)
    omega
  · have := (ZMod.intCast_eq_intCast_iff' t 8 10).1 (by rw [k]; rfl)
    omega

theorem witness_wx_pair (i j k : ℤ) (hj : 0 ≤ j) (hk : 0 ≤ k) (hj' : j < 30) (hk' : k < 30)
    (hs : i + j + k = 29) : witness_wG i * (witness_wx j + witness_wx k) = 0 := by
  by_cases h : witness_wG i = 0
  · rw [h, zero_mul]
  have := (witness_wG_support i h).1
  unfold witness_wx
  rw [if_pos (by omega : -1 < j ∧ j < 30), if_pos (by omega : -1 < k ∧ k < 30)]
  split_ifs <;> first | omega | simp

theorem witness_wx_axis (i j : ℤ) (hi : -1 ≤ i) (hj : -1 ≤ j) (hs : i + j = 30) :
    witness_wx i * witness_wG j + witness_wx j * witness_wG i = 0 := by
  have e : witness_wG j = -witness_wG i := by rw [show j = 30 - i by omega, witness_wG_skew]
  rw [e]
  by_cases h : witness_wG i = 0
  · rw [h]; ring
  obtain ⟨h2, h0, h30⟩ := witness_wG_support i h
  unfold witness_wx
  rw [if_pos (by omega : -1 < i ∧ i < 30), if_pos (by omega : -1 < j ∧ j < 30),
    if_pos h2, if_pos (by omega : j % 2 = 0)]
  ring

private def witness : Layer ℚ 10 where
  m := 30
  H := 0
  c := 1
  r := 1
  Q := 10
  x := witness_wx
  y := 0
  G := witness_wG
  a t := if t = 10 ∨ t = 20 then 1 else 0
  g := witness_wg
  hr := one_pos
  hrc := le_rfl
  hH := le_rfl
  hd := by norm_num
  hdm := by norm_num
  hm := by norm_num
  hQ := by norm_num
  hdQ := by norm_num
  aQ := by norm_num
  a_supp t h := by
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    rcases h with rfl | rfl <;> norm_num
  G_skew t := by rw [add_zero]; exact witness_wG_skew t
  G_zero t h := if_neg (by omega)
  G_eq t h1 h2 _ := if_pos ⟨h1, h2⟩
  g_per h hh := by
    have h2 := hh 2
    revert h2
    unfold witness_wg
    fin_cases h
    all_goals intro h2
    · exact rfl
    all_goals (simp +decide at h2 <;> norm_num at h2)
  g_odd s := by rw [Int.cast_zero, zero_sub]; exact witness_wg_odd s
  g_blank t h1 h2 := by
    have : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl | rfl <;> simp +decide [witness_wg]
  x_skew t := by
    unfold witness_wx
    by_cases h : -1 < t ∧ t < 30
    · rw [if_pos (by omega), if_pos h]
      split_ifs <;> first | omega | simp
    · rw [if_neg (by omega), if_neg h, neg_zero]
  x_zero t h := if_neg (by omega)
  y_skew t := by simp
  order i j k h1 h2 h3 h4 h5 h6 hs := by
    have hs' : i + j + k = 29 := by omega
    simp only [Pi.zero_apply, zero_mul, add_zero]
    have z : witness_wx (-1) = 0 ∧ witness_wG (-1) = 0 := ⟨if_neg (by omega), if_neg (by omega)⟩
    by_cases ei : i = -1
    · subst ei
      rw [z.1, z.2]
      linear_combination witness_wx_axis j k h3 h5 (by omega)
    by_cases ej : j = -1
    · subst ej
      rw [z.1, z.2]
      linear_combination witness_wx_axis i k h1 h5 (by omega)
    by_cases ek : k = -1
    · subst ek
      rw [z.1, z.2]
      linear_combination witness_wx_axis i j h1 h3 (by omega)
    linear_combination witness_wx_pair i j k (by omega) (by omega) (by omega) (by omega) hs' +
      witness_wx_pair j k i (by omega) (by omega) (by omega) (by omega) (by omega) +
      witness_wx_pair k i j (by omega) (by omega) (by omega) (by omega) (by omega)

example : witness.x witness.Q = witness.strip.lift (witness.Q - witness.H) ∧
    ∃ i, -witness.r < i ∧ i < witness.m ∧ witness.x i ≠ 0 := by
  constructor
  swap
  · refine ⟨0, show (-1 : ℤ) < 0 by norm_num, show (0 : ℤ) < 30 by norm_num, ?_⟩
    change witness_wx 0 ≠ 0
    norm_num [witness_wx]
  have hs : witness.strip.s = 0 := by
    have b := witness.strip.s_bounds
    have c := witness.strip.s_cast
    have c0 : (witness.strip.A : ZMod 10) = 0 := by
      change ((30 - 0 : ℤ) : ZMod 10) = 0
      decide
    rw [c0, ZMod.intCast_zmod_eq_zero_iff_dvd] at c
    exact Int.eq_zero_of_abs_lt_dvd c
      (abs_lt.2 ⟨show -((10 : ℕ) : ℤ) < witness.strip.s by
          have : -1 ≤ witness.strip.s := b.1
          omega,
        show witness.strip.s < ((10 : ℕ) : ℤ) by
          have : witness.strip.s < 10 - 1 := b.2
          omega⟩)
  have F0 : witness.strip.F ((10 - 0 : ℤ) : ZMod 10) = 1 := by
    have e : ((10 - 0 : ℤ) : ZMod 10) = (witness.strip.A : ZMod 10) := by
      change _ = ((30 - 0 : ℤ) : ZMod 10)
      decide
    rw [e, Strip.F_center, hs]
    change witness_wx (0 + 0) = 1
    norm_num [witness_wx]
  change witness_wx 10 = if -(0 + 1 : ℤ) < 10 - 0 ∧ (10 - 0 : ℤ) < 30 - 0 then
    witness.strip.F ((10 - 0 : ℤ) : ZMod 10) else 0
  rw [if_pos (by norm_num), F0]
  norm_num [witness_wx]

end SkewExistenceAyb.Layers
