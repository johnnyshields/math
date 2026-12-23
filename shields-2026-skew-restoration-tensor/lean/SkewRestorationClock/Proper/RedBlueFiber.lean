/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedBlueFiber.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedBlueLift
import SkewRestorationClock.Proper.RedGridded

/-!
# `lem:red-supply`: the blue increment is constant on a lift fiber and vanishes

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof), the step at `eq:blue-increment`: "Fix low `i` and let `j` run over all
`p/q` lifts of its residue, with `k` determined.  Then `K(i; j, k)` is fixed by the partner residues.
For `K(j; i, k)` and `K(k; i, j)` use the preceding conclusion with private first argument ...
Hence `eq:blue-increment` is constant on this fiber.  Each effective shift `i - h + a` permutes the
fiber, so each difference sums to zero and the constant vanishes."

* `Einc`: the increment `eq:blue-increment`;
* `eid`: the actual identity at a triple with a gridded middle entry equals the three combinations
  plus `Einc`;
* `einc_const`: `Einc i j = Einc i j'` for two lifts `j ≡ j'` of the same residue (both measured);
* `window_shift`, `einc_zero_of_window`: the constant vanishes when a window of `N` lifts is
  measured and the lists are `N q`-periodic on the private class.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewRestorationClock.Domino

variable {K : Type*} [Field K]

/-- Both ends private for the blue level of cost `A`: input `≢ w`, output `≢ 0`. -/
def PrivB (q : ℕ) (w b A : ℤ) (j : ℤ) : Prop := ¬ j ≡ w [ZMOD q] ∧ ¬ (j + (A - b) ≡ 0 [ZMOD q])

/-- The blue increment `eq:blue-increment` at a gridded `i` and a private-end `j`. -/
def Einc (q A : ℕ) (h : ℤ) (R G : ℕ → ℤ → K) (i j : ℤ) : K :=
  ∑ a ∈ Finset.range A, (if q ∣ a then R a i * (G (A - a) j - G (A - a) (j + i - h + a)) else 0)

theorem blueIncrementVanishes_iff {q A : ℕ} {w h : ℤ} {R G : ℕ → ℤ → K} {Priv : ℤ → Prop} :
    BlueIncrementVanishes q A w h R G Priv ↔
      ∀ i j : ℤ, i ≡ w [ZMOD q] → Priv j → Einc q A h R G i j = 0 := Iff.rfl

section Identity

variable {p q A : ℕ}

/-- **The actual identity at a triple `(j, i, k)` with private `j, k` and arbitrary middle entry `i`
reads: the three combinations plus the blue increment of `i` at `j`.** -/
theorem eid (w h b : ℤ) (F β : ℤ → K) (Fb R G : ℕ → ℤ → K)
    (hG : ∀ c x, G c (x + p) = G c x) (hGskew : ∀ c, c ≤ A → ∀ y, G c (w + b - c - y) = -G c y)
    (hRw : ∀ a < A, ∀ y, ¬ y ≡ w [ZMOD q] → R a y = 0)
    (hRq : ∀ a < A, ¬ q ∣ a → ∀ y, R a y = 0) {Λ : ℤ}
    (hact : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      (F i * (β j + β k) + F j * (β i + β k) + F k * (β i + β j)) +
        ∑ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) i j k = 0)
    {i j k : ℤ} (hsum : j + i + k ≡ (w + h + b - A) [ZMOD p]) (hj : ¬ j ≡ w [ZMOD q])
    (hk : ¬ k ≡ w [ZMOD q]) (hlow : LowRep p Λ j ∨ LowRep p Λ i ∨ LowRep p Λ k) :
    Phi A F β Fb (fun a => G (A - a)) j i k + Phi A F β Fb (fun a => G (A - a)) i j k +
      Phi A F β Fb (fun a => G (A - a)) k j i + Einc q A h R G i j = 0 := by
  classical
  have hact' := hact j i k hsum hj hk hlow
  have hrefl : ∀ a < A, G (A - a) k = -G (A - a) (j + i - h + a) := by
    intro a ha
    have h1 := hGskew (A - a) (Nat.sub_le _ _) k
    have h2 : G (A - a) (w + b - ((A - a : ℕ) : ℤ) - k) = G (A - a) (j + i - h + a) := by
      refine per_eq_of_modEq (F := G (A - a)) (c := p) (fun x => hG _ x) ?_
      refine Int.modEq_iff_dvd.2 ?_
      have hd := Int.modEq_iff_dvd.1 hsum
      have e : j + i - h + a - (w + b - ((A - a : ℕ) : ℤ) - k) =
          -((w + h + b - A) - (j + i + k)) := by
        rw [Nat.cast_sub ha.le]; ring
      rw [e]
      exact (dvd_neg).2 hd
    rw [h2] at h1
    linear_combination h1
  have hsplit : ∀ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) j i k =
      (G (A - a) j * (Fb a i + Fb a k) + G (A - a) i * (Fb a j + Fb a k) +
        G (A - a) k * (Fb a j + Fb a i)) +
        (if q ∣ a then R a i * (G (A - a) j - G (A - a) (j + i - h + a)) else 0) := by
    intro a ha
    have haA := Finset.mem_range.1 ha
    unfold ysymZ
    simp only [hRw a haA j hj, hRw a haA k hk, add_zero]
    by_cases hqa : q ∣ a
    · rw [if_pos hqa, hrefl a haA]; ring
    · rw [if_neg hqa, hRq a haA hqa i]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at hact'
  simp only [Phi, Einc, Finset.sum_add_distrib] at hact' ⊢
  linear_combination hact'

end Identity

section Const

variable {p q A : ℕ} {w S : ℤ} {F β : ℤ → K} {Fb R G : ℕ → ℤ → K}

/-- **The blue increment is the same at two lifts of one residue.**  `j ≡ j' (mod q)` private-end
lifts, both measured (through `i` or through themselves), with `k = S - i - j`. -/
theorem einc_const (h b : ℤ) (hw : S = w + h + b - A)
    (hG : ∀ c x, G c (x + p) = G c x) (hGskew : ∀ c, c ≤ A → ∀ y, G c (w + b - c - y) = -G c y)
    (hβ : ∀ x, β (x + q) = β x) (hFb : ∀ a x, Fb a (x + q) = Fb a x)
    (hRw : ∀ a < A, ∀ y, ¬ y ≡ w [ZMOD q] → R a y = 0)
    (hRq : ∀ a < A, ¬ q ∣ a → ∀ y, R a y = 0) {Λ : ℤ}
    (hact : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      (F i * (β j + β k) + F j * (β i + β k) + F k * (β i + β j)) +
        ∑ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) i j k = 0)
    (h2 : ∀ x d e : ℤ, ¬ x ≡ w [ZMOD q] → x + d + e ≡ S [ZMOD q] →
      Phi A F β Fb (fun a => G (A - a)) (x + q) d e = Phi A F β Fb (fun a => G (A - a)) x d e)
    {i j j' : ℤ} (hjj : j ≡ j' [ZMOD q]) (hj : ¬ j ≡ w [ZMOD q])
    (hk : ¬ (S - i - j) ≡ w [ZMOD q])
    (hlow : LowRep p Λ i ∨ (LowRep p Λ j ∧ LowRep p Λ j')) :
    Einc q A h R G i j = Einc q A h R G i j' := by
  subst hw
  set k : ℤ := (w + h + b - A) - i - j with hkdef
  set k' : ℤ := (w + h + b - A) - i - j' with hk'def
  have hkk : k ≡ k' [ZMOD q] := by
    refine Int.modEq_iff_dvd.2 ?_
    have := Int.modEq_iff_dvd.1 hjj
    rw [hkdef, hk'def,
      show (w + h + b - A - i - j') - (w + h + b - A - i - j) = -(j' - j) by ring]
    exact dvd_neg.2 this
  have hj' : ¬ j' ≡ w [ZMOD q] := fun h' => hj (hjj.trans h')
  have hk'' : ¬ k' ≡ w [ZMOD q] := fun h' => hk (hkk.trans h')
  have hs1 : j + i + k ≡ (w + h + b - A) [ZMOD p] := by
    rw [hkdef, show j + i + (w + h + b - A - i - j) = w + h + b - A by ring]
  have hs2 : j' + i + k' ≡ (w + h + b - A) [ZMOD p] := by
    rw [hk'def, show j' + i + (w + h + b - A - i - j') = w + h + b - A by ring]
  have e1 := eid w h b F β Fb R G hG hGskew hRw hRq hact hs1 hj hk
    (by rcases hlow with h1 | ⟨h1, _⟩ <;> tauto)
  have e2 := eid w h b F β Fb R G hG hGskew hRw hRq hact hs2 hj' hk''
    (by rcases hlow with h1 | ⟨_, h1⟩ <;> tauto)
  have hq1 : j + i + k ≡ w + h + b - A [ZMOD q] := by
    rw [hkdef, show j + i + (w + h + b - A - i - j) = w + h + b - A by ring]
  have hq2 : k + j + i ≡ w + h + b - A [ZMOD q] := by
    rw [hkdef, show w + h + b - A - i - j + j + i = w + h + b - A by ring]
  have t1 : Phi A F β Fb (fun a => G (A - a)) j' i k' =
      Phi A F β Fb (fun a => G (A - a)) j i k := by
    rw [phi_arg3 hβ hFb j' i hkk.symm, phi_lift_mod h2 hj hjj hq1]
  have t2 : Phi A F β Fb (fun a => G (A - a)) i j' k' =
      Phi A F β Fb (fun a => G (A - a)) i j k := by
    rw [phi_arg2 hβ hFb i k' hjj.symm, phi_arg3 hβ hFb i j hkk.symm]
  have t3 : Phi A F β Fb (fun a => G (A - a)) k' j' i =
      Phi A F β Fb (fun a => G (A - a)) k j i := by
    rw [phi_arg2 hβ hFb k' i hjj.symm, phi_lift_mod h2 hk hkk hq2]
  linear_combination e1 - e2 + t1 + t2 + t3

end Const

/-- **A periodic window sum is shift invariant**: for `H` with period `N`, the sum over `N`
consecutive arguments does not depend on the starting point. -/
theorem window_shift {N : ℕ} (H : ℤ → K) (hH : ∀ t, H (t + N) = H t) (m : ℤ) :
    ∑ t ∈ Finset.range N, H (t + m) = ∑ t ∈ Finset.range N, H t := by
  have step : ∀ m : ℤ, ∑ t ∈ Finset.range N, H (t + (m + 1)) = ∑ t ∈ Finset.range N, H (t + m) := by
    intro m
    have e1 := Finset.sum_range_succ' (fun t : ℕ => H (t + m)) N
    have e2 := Finset.sum_range_succ (fun t : ℕ => H (t + m)) N
    have e3 : ∀ t : ℕ, H (((t + 1 : ℕ) : ℤ) + m) = H (t + (m + 1)) := fun t => by
      congr 1; push_cast; ring
    simp only [e3] at e1
    have e4 : H (((N : ℕ) : ℤ) + m) = H (((0 : ℕ) : ℤ) + m) := by
      simpa [add_comm] using hH m
    simp only [Nat.cast_zero, zero_add] at e4 e1
    linear_combination e2 - e1 + e4
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at this
    exact this.symm.trans ih

section Fiber

variable {p q A N : ℕ} {w S : ℤ} {F β : ℤ → K} {Fb R G : ℕ → ℤ → K}

/-- **The blue increment vanishes on a class of private-end lifts, given constancy on a window.**
`einc_zero_of_window` supplies the constancy `hconst` for the `B₀` identity. -/
theorem einc_zero_of_const [CharZero K] {q A N : ℕ} {R G : ℕ → ℤ → K} (hq : 0 < q) (hN : 0 < N)
    (h w ω : ℤ) (hhw : h ≡ w [ZMOD q]) {i : ℤ} (hi : i ≡ w [ZMOD q]) (Pr : ℤ → Prop)
    (hPrq : ∀ j m : ℤ, (q : ℤ) ∣ m → (Pr (j + m) ↔ Pr j))
    (hPer : ∀ a < A, q ∣ a → ∀ y, Pr y → G (A - a) (y + (N : ℤ) * q) = G (A - a) y)
    (hconst : ∀ j0, Pr j0 → ω ≤ j0 → j0 < ω + q → ∀ t : ℕ, t < N →
      Einc q A h R G i (j0 + (t : ℤ) * q) = Einc q A h R G i j0) :
    ∀ j, Pr j → Einc q A h R G i j = 0 := by
  classical
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hia : ∀ a : ℕ, q ∣ a → (q : ℤ) ∣ i - h + a := by
    intro a hqa
    have d1 := Int.modEq_iff_dvd.1 (hi.trans hhw.symm)
    have : (q : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.2 hqa
    have e : i - h + a = -(h - i) + a := by ring
    rw [e]
    exact (dvd_neg.2 d1).add this
  have hPq : ∀ j (m : ℤ), Pr j → Pr (j + m * q) := fun j m hj =>
    (hPrq j (m * q) (Dvd.intro_left _ rfl)).2 hj
  -- period of the increment
  have hEper : ∀ y, Pr y → Einc q A h R G i (y + (N : ℤ) * q) = Einc q A h R G i y := by
    intro y hy
    unfold Einc
    refine Finset.sum_congr rfl fun a ha => ?_
    have haA := Finset.mem_range.1 ha
    split_ifs with hqa
    · have hy2 : Pr (y + (i - h + a)) := by
        obtain ⟨m, hm⟩ := hia a hqa
        rw [hm]
        exact (hPrq y _ (Dvd.intro _ rfl)).2 hy
      rw [show y + N * q + i - h + a = (y + (i - h + a)) + N * q by ring,
        hPer a haA hqa y hy, hPer a haA hqa _ hy2, show y + i - h + a = y + (i - h + a) by ring]
    · rfl
  have hEper' : ∀ (m : ℤ) y, Pr y → Einc q A h R G i (y + m * ((N : ℤ) * q)) =
      Einc q A h R G i y := by
    intro m y hy
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hP : Pr (y + n * ((N : ℤ) * q)) := by
        have := hPq y (n * N) hy
        rwa [show (n : ℤ) * N * q = n * ((N : ℤ) * q) by ring] at this
      rw [show y + ((n : ℤ) + 1) * ((N : ℤ) * q) = (y + n * ((N : ℤ) * q)) + (N : ℤ) * q by ring,
        hEper _ hP, ih]
    | pred n ih =>
      have hP : Pr (y + (-(n : ℤ) - 1) * ((N : ℤ) * q)) := by
        have := hPq y ((-(n : ℤ) - 1) * N) hy
        rwa [show (-(n : ℤ) - 1) * N * q = (-(n : ℤ) - 1) * ((N : ℤ) * q) by ring] at this
      have := hEper _ hP
      rw [show y + (-(n : ℤ) - 1) * ((N : ℤ) * q) + N * q = y + (-(n : ℤ)) * ((N : ℤ) * q) by ring]
        at this
      exact this.symm.trans ih
  have hsum0 : ∀ j0, Pr j0 →
      ∑ t ∈ Finset.range N, Einc q A h R G i (j0 + (t : ℤ) * q) = 0 := by
    intro j0 hj0
    unfold Einc
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    have haA := Finset.mem_range.1 ha
    by_cases hqa : q ∣ a
    · simp only [if_pos hqa]
      obtain ⟨m, hm⟩ := hia a hqa
      set H : ℤ → K := fun t => G (A - a) (j0 + t * q) with hHdef
      have hH : ∀ t : ℤ, H (t + N) = H t := by
        intro t
        simp only [hHdef]
        have := hPer a haA hqa (j0 + t * q) (hPq j0 t hj0)
        rw [show j0 + (t + N) * q = j0 + t * q + N * q by ring]
        exact this
      have hws := window_shift (N := N) H hH m
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have e : ∑ t ∈ Finset.range N, G (A - a) (j0 + (t : ℤ) * q + i - h + a) =
          ∑ t ∈ Finset.range N, H ((t : ℤ) + m) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [hHdef]
        congr 1
        have : (i - h + a : ℤ) = q * m := hm
        linear_combination this
      rw [e, hws]
      simp [hHdef]
    · simp only [if_neg hqa, Finset.sum_const_zero]
  intro j hj
  set c : ℤ := (j - ω) / q with hc
  set j0 : ℤ := ω + (j - ω) % q with hj0def
  have hjj : j = j0 + c * q := by
    have := Int.emod_add_mul_ediv (j - ω) q
    rw [hj0def, hc]
    linarith [mul_comm (q : ℤ) ((j - ω) / q)]
  have hj0 : Pr j0 := by
    have := hPq j (-c) hj
    have e : j + -c * q = j0 := by rw [hjj]; ring
    rwa [e] at this
  have h0 : ω ≤ j0 := by
    have := Int.emod_nonneg (j - ω) hqZ.ne'
    rw [hj0def]; linarith
  have h1 : j0 < ω + q := by
    have := Int.emod_lt_of_pos (j - ω) hqZ
    rw [hj0def]; linarith
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  have hu0 : 0 ≤ c % N := Int.emod_nonneg _ hNZ.ne'
  have hu1 : c % N < N := Int.emod_lt_of_pos _ hNZ
  set ut : ℕ := (c % N).toNat with hut
  have hutZ : (ut : ℤ) = c % N := Int.toNat_of_nonneg hu0
  have hutN : ut < N := by omega
  have hb0 : Pr (j0 + (ut : ℤ) * q) := hPq _ _ hj0
  have hjeq : j = (j0 + (ut : ℤ) * q) + (c / N) * ((N : ℤ) * q) := by
    rw [hutZ]
    have e2 := Int.emod_add_mul_ediv c N
    have e3 : j = j0 + c * q := hjj
    have e4 : c = c % N + N * (c / N) := by linarith
    rw [e3]
    nth_rewrite 1 [e4]
    ring
  have step1 : Einc q A h R G i j = Einc q A h R G i (j0 + (ut : ℤ) * q) := by
    conv_lhs => rw [hjeq]
    exact hEper' _ _ hb0
  have step2 := hconst j0 hj0 h0 h1 ut hutN
  have hall : ∑ t ∈ Finset.range N, Einc q A h R G i (j0 + (t : ℤ) * q) =
      ∑ t ∈ Finset.range N, Einc q A h R G i j0 :=
    Finset.sum_congr rfl fun t ht => hconst j0 hj0 h0 h1 t (Finset.mem_range.1 ht)
  have hz : (N : K) * Einc q A h R G i j0 = 0 := by
    have := hsum0 _ hj0
    rw [hall] at this
    simpa using this
  have hE0 : Einc q A h R G i j0 = 0 :=
    (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hN.ne')
  rw [step1, step2, hE0]


/-- **The blue increment vanishes on a class of private-end lifts, given a measured window.**
At a gridded `i`, let `Pr` be the class of private-end `j` (closed under shifts by `q`), let the
lists `G_{A-a}` (`q ∣ a`) have period `N q` on `Pr`, and let the lifts `j₀ + t q` (`t < N`) of every
residue `j₀` be measured (through `i` or through `j` itself).  Then the increment is constant on
the window (`einc_const`), the window sum telescopes to zero (each effective shift `i - h + a`
permutes the window), so `Einc i j = 0` on `Pr`. -/
theorem einc_zero_of_window [CharZero K] (hq : 0 < q) (hN : 0 < N) (h b : ℤ)
    (hw : S = w + h + b - A) (hhw : h ≡ w [ZMOD q])
    (hG : ∀ c x, G c (x + p) = G c x) (hGskew : ∀ c, c ≤ A → ∀ y, G c (w + b - c - y) = -G c y)
    (hβ : ∀ x, β (x + q) = β x) (hFb : ∀ a x, Fb a (x + q) = Fb a x)
    (hRw : ∀ a < A, ∀ y, ¬ y ≡ w [ZMOD q] → R a y = 0)
    (hRq : ∀ a < A, ¬ q ∣ a → ∀ y, R a y = 0) {Λ : ℤ}
    (hact : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      (F i * (β j + β k) + F j * (β i + β k) + F k * (β i + β j)) +
        ∑ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) i j k = 0)
    (h2 : ∀ x d e : ℤ, ¬ x ≡ w [ZMOD q] → x + d + e ≡ S [ZMOD q] →
      Phi A F β Fb (fun a => G (A - a)) (x + q) d e = Phi A F β Fb (fun a => G (A - a)) x d e)
    {i : ℤ} (hi : i ≡ w [ZMOD q]) (Pr : ℤ → Prop)
    (hPr1 : ∀ j, Pr j → ¬ j ≡ w [ZMOD q] ∧ ¬ (S - i - j) ≡ w [ZMOD q])
    (hPrq : ∀ j m : ℤ, (q : ℤ) ∣ m → (Pr (j + m) ↔ Pr j))
    (hPer : ∀ a < A, q ∣ a → ∀ y, Pr y → G (A - a) (y + (N : ℤ) * q) = G (A - a) y)
    (hwin : ∀ j0 : ℤ, 0 ≤ j0 → j0 < q → ∀ t : ℕ, t < N →
      LowRep p Λ i ∨ LowRep p Λ (j0 + (t : ℤ) * q)) :
    ∀ j, Pr j → Einc q A h R G i j = 0 := by
  classical
  refine einc_zero_of_const hq hN h w 0 hhw hi Pr hPrq hPer ?_
  intro j0 hj0 h0 h1 t ht
  rw [zero_add] at h1
  have hPt := hPrq j0 ((t : ℤ) * q) (Dvd.intro_left _ rfl) |>.2 hj0
  have hl : LowRep p Λ i ∨ (LowRep p Λ (j0 + (t : ℤ) * q) ∧ LowRep p Λ j0) := by
    rcases hwin j0 h0 h1 t ht with hh | hh
    · exact Or.inl hh
    · rcases hwin j0 h0 h1 0 hN with hh0 | hh0
      · exact Or.inl hh0
      · refine Or.inr ⟨hh, ?_⟩
        simpa using hh0
  have hmod : j0 + (t : ℤ) * q ≡ j0 [ZMOD q] := Int.modEq_iff_dvd.2 ⟨-(t : ℤ), by ring⟩
  exact einc_const h b hw hG hGskew hβ hFb hRw hRq hact h2 hmod
    (hPr1 _ hPt).1 (hPr1 _ hPt).2 hl

end Fiber

/-- Periodicity on a class closed under the shift transfers to all integer multiples of the shift. -/
theorem per_class_int {f : ℤ → K} {Pr : ℤ → Prop} {c : ℤ} (hPr : ∀ y, Pr (y + c) ↔ Pr y)
    (hf : ∀ y, Pr y → f (y + c) = f y) {y : ℤ} (hy : Pr y) (m : ℤ) :
    Pr (y + m * c) ∧ f (y + m * c) = f y := by
  induction m using Int.induction_on with
  | zero => simpa using hy
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : y + ((n : ℤ) + 1) * c = (y + n * c) + c := by ring
    rw [e]
    exact ⟨(hPr _).2 h1, (hf _ h1).trans h2⟩
  | pred n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : y + (-(n : ℤ) - 1) * c + c = y + (-(n : ℤ)) * c := by ring
    have h3 : Pr (y + (-(n : ℤ) - 1) * c) := by
      rw [← hPr, e]; exact h1
    refine ⟨h3, ?_⟩
    have := hf _ h3
    rw [e] at this
    exact this.symm.trans h2

theorem privB_add {q : ℕ} {w b A j m : ℤ} (hm : (q : ℤ) ∣ m) :
    PrivB q w b A (j + m) ↔ PrivB q w b A j := by
  have hm' : j + m ≡ j [ZMOD q] :=
    Int.modEq_iff_dvd.2 (by rw [show j - (j + m) = -m by ring]; exact dvd_neg.2 hm)
  unfold PrivB
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (hm'.trans h), fun h => h2 ((hm'.add_right _).trans h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (hm'.symm.trans h), fun h => h2 ((hm'.symm.add_right _).trans h)⟩

/-- A private-end `j` at a gridded `i` has a private reflected partner `S - i - j`. -/
theorem privB_partner {q : ℕ} {w h b A i j : ℤ} (hhw : h ≡ w [ZMOD q]) (hi : i ≡ w [ZMOD q])
    (hj : PrivB q w b A j) : ¬ j ≡ w [ZMOD q] ∧ ¬ (w + h + b - A - i - j) ≡ w [ZMOD q] := by
  refine ⟨hj.1, fun hk => hj.2 ?_⟩
  have d1 := Int.modEq_iff_dvd.1 hk
  have d2 := Int.modEq_iff_dvd.1 hi
  have d3 := Int.modEq_iff_dvd.1 hhw
  refine Int.modEq_iff_dvd.2 ?_
  have e : (0 : ℤ) - (j + (A - b)) =
      -(w - (w + h + b - A - i - j)) + (w - h) - (w - i) := by ring
  rw [e]
  exact ((dvd_neg.2 d1).add d3).sub d2

/-- **The leading shift gives `G_A(j + x) = G_A(j)`.**  From the vanishing increment at `i = h + x`:
the remaining terms are `d`-periodic in `j` by the lower levels, so `G_A(j) - G_A(j + x)` is
`d`-periodic, hence constant along the `x`-orbit, which closes up after `p` steps. -/
theorem G_shift_of_einc [CharZero K] {p q d A x : ℕ} (hp0 : 0 < p) {w b : ℤ} (h : ℤ)
    (R G : ℕ → ℤ → K) (hA : 0 < A)
    (hGA : ∀ y, G A (y + p) = G A y)
    (hGlow : ∀ c, 0 < c → c < A → q ∣ A - c → ∀ j, PrivB q w b A j → G c (j + d) = G c j)
    (hdx : d ∣ x) (hqd : (q : ℤ) ∣ d) (hqx : (q : ℤ) ∣ x) (hθ : R 0 (h + x) ≠ 0)
    (hE : ∀ j, PrivB q w b A j → Einc q A h R G (h + x) j = 0)
    {j : ℤ} (hj : PrivB q w b A j) : G A (j + x) = G A j := by
  classical
  set Pr : ℤ → Prop := PrivB q w b A with hPrdef
  have hPd : ∀ y, Pr (y + d) ↔ Pr y := fun y => privB_add hqd
  set Rem : ℤ → K := fun j => ∑ a ∈ (Finset.range A).erase 0,
    (if q ∣ a then R a (h + x) * (G (A - a) j - G (A - a) (j + x + a)) else 0) with hRem
  have hsplit : ∀ y, Pr y → R 0 (h + x) * (G A y - G A (y + x)) + Rem y = 0 := by
    intro y hy
    have h0 := hE y hy
    have hmem : 0 ∈ Finset.range A := Finset.mem_range.2 hA
    unfold Einc at h0
    rw [← Finset.add_sum_erase _ _ hmem] at h0
    simp only [dvd_zero, if_true, Nat.sub_zero, Nat.cast_zero, add_zero] at h0
    rw [show y + (h + x) - h = y + x by ring] at h0
    simp only [hRem]
    convert h0 using 3
  have hRemper : ∀ y, Pr y → Rem (y + d) = Rem y := by
    intro y hy
    simp only [hRem]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha0, haA⟩ := Finset.mem_erase.1 ha
    have haA' := Finset.mem_range.1 haA
    split_ifs with hqa
    · have hpos : 0 < A - a := by omega
      have hlt : A - a < A := by omega
      have hqa2 : q ∣ A - (A - a) := by rw [Nat.sub_sub_self haA'.le]; exact hqa
      have hqxa : (q : ℤ) ∣ x + a := dvd_add hqx (Int.natCast_dvd_natCast.2 hqa)
      have hP2 : Pr (y + x + a) := by
        have := (privB_add (w := w) (b := b) (A := A) (j := y) hqxa).2 hy
        rwa [← add_assoc] at this
      rw [hGlow _ hpos hlt hqa2 y hy, show y + d + x + a = (y + x + a) + d by ring,
        hGlow _ hpos hlt hqa2 _ hP2]
    · rfl
  set ρ : ℤ → K := fun y => G A y - G A (y + x) with hρ
  have hρper : ∀ y, Pr y → ρ (y + d) = ρ y := by
    intro y hy
    have h1 := hsplit y hy
    have h2 := hsplit (y + d) ((hPd y).2 hy)
    rw [hRemper y hy] at h2
    have : R 0 (h + x) * (ρ (y + d) - ρ y) = 0 := by
      simp only [hρ]
      linear_combination h2 - h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hθ)
  obtain ⟨u, hu⟩ := hdx
  have hρs : ∀ s : ℕ, ρ (j + (s : ℤ) * x) = ρ j := by
    intro s
    have := (per_class_int hPd hρper hj ((s : ℤ) * u)).2
    rw [show j + (s : ℤ) * u * d = j + (s : ℤ) * x by rw [hu]; push_cast; ring] at this
    exact this
  have hsum := Finset.sum_range_sub' (fun s : ℕ => G A (j + (s : ℤ) * x)) p
  have hlast : G A (j + (p : ℤ) * x) = G A j := by
    have := per_add_mul (F := G A) hGA j x
    rwa [show j + (x : ℤ) * p = j + (p : ℤ) * x by ring] at this
  have hterm : ∀ s ∈ Finset.range p,
      G A (j + (s : ℤ) * x) - G A (j + ((s + 1 : ℕ) : ℤ) * x) = ρ j := by
    intro s _
    rw [← hρs s]
    simp only [hρ]
    congr 2
    push_cast; ring
  rw [Finset.sum_congr rfl hterm] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_zero, zero_mul,
    add_zero, hlast] at hsum
  have hp : (p : K) * ρ j = 0 := by
    rw [hsum]; simp
  have := (mul_eq_zero.1 hp).resolve_left (Nat.cast_ne_zero.2 hp0.ne')
  simp only [hρ] at this
  exact (sub_eq_zero.1 this).symm

/-- **The blue increment `eq:blue-increment` vanishes at every gridded lift.**

Stage 1: at the low gridded `i = h + x` (`x` the least active shift) the increment vanishes by
`einc_zero_of_window` with the full fiber of `p / q` lifts.  Stage 2: `G_A(j + x) = G_A(j)` on the
private-end class (`G_shift_of_einc`), hence period `gcd(p, x)`, a multiple of `d`.  Stage 3: at an
arbitrary gridded `i`, the `gcd(p, x) / q` lifts of the private-end `j` in `[0, gcd(p, x))` are low,
and `einc_zero_of_window` applies with that window. -/
theorem blueIncrement_all [CharZero K] {p q d A x : ℕ} {w b : ℤ} (h : ℤ)
    (hp0 : 0 < p) (hq : 0 < q) (hqp : q ∣ p) (hA : 0 < A) (hhw : h ≡ w [ZMOD q])
    (F β : ℤ → K) (Fb R G : ℕ → ℤ → K)
    (hF : ∀ y, F (y + p) = F y) (hG : ∀ c y, G c (y + p) = G c y)
    (hGskew : ∀ c, c ≤ A → ∀ y, G c (w + b - c - y) = -G c y)
    (hβ : ∀ y, β (y + q) = β y) (hFb : ∀ a y, Fb a (y + q) = Fb a y)
    (hβsum : ∑ y ∈ Finset.range q, β y = 0) (hFbsum : ∀ a, ∑ y ∈ Finset.range q, Fb a y = 0)
    (hRw : ∀ a < A, ∀ y, ¬ y ≡ w [ZMOD q] → R a y = 0)
    (hRq : ∀ a < A, ¬ q ∣ a → ∀ y, R a y = 0) {Λ : ℤ} (hΛ : 2 * (q : ℤ) ≤ Λ + 1)
    (hact : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
      ¬ k ≡ w [ZMOD q] → (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      (F i * (β j + β k) + F j * (β i + β k) + F k * (β i + β j)) +
        ∑ a ∈ Finset.range A, ysymZ (fun y => Fb a y + R a y) (G (A - a)) i j k = 0)
    (hGlow : ∀ c, 0 < c → c < A → q ∣ A - c → ∀ j, PrivB q w b A j → G c (j + d) = G c j)
    (hqd : (q : ℤ) ∣ d) (hdp : d ∣ p) (hdx : d ∣ x) (hx0 : 0 < x)
    (hθ : R 0 (h + x) ≠ 0) (hxlow : LowRep p Λ (h + x)) (hxΛ : (x : ℤ) ≤ Λ + 1) :
    BlueIncrementVanishes q A w h R G (PrivB q w b A) := by
  classical
  have hqpZ : (q : ℤ) ∣ p := by exact_mod_cast hqp
  have hqxZ : (q : ℤ) ∣ x := hqd.trans (by exact_mod_cast hdx)
  have hg : ∀ a y, (fun a => G (A - a)) a (y + p) = (fun a => G (A - a)) a y := fun a y => hG _ y
  have Hpriv : ∀ i j k : ℤ, i + j + k ≡ (w + h + b - A) [ZMOD p] → ¬ i ≡ w [ZMOD q] →
      ¬ j ≡ w [ZMOD q] → ¬ k ≡ w [ZMOD q] →
      (LowRep p Λ i ∨ LowRep p Λ j ∨ LowRep p Λ k) →
      Phi A (F) β Fb (fun a => G (A - a)) i j k + Phi A F β Fb (fun a => G (A - a)) j i k +
        Phi A F β Fb (fun a => G (A - a)) k i j = 0 := by
    intro i j k hs hi hj hk hlow
    have := eid w h b F β Fb R G hG hGskew hRw hRq hact (i := i) (j := j) (k := k)
      (by rw [show j + i + k = i + j + k by ring]; exact hs) hj hk (by tauto)
    have hE : Einc q A h R G i j = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      split_ifs
      · rw [hRw a (Finset.mem_range.1 ha) i hi, zero_mul]
      · rfl
    rw [hE, add_zero] at this
    rw [Phi_perm (A := A) (f := F) (β := β) (Fb := Fb) (g := fun a => G (A - a)) k i j]
    linear_combination this
  have h1 := fun x' d' e' (hx : ¬ x' ≡ w [ZMOD q]) (hd : ¬ d' ≡ w [ZMOD q])
      (he : ¬ e' ≡ w [ZMOD q]) (hs : x' + d' + e' ≡ (w + h + b - A) [ZMOD q]) =>
    phi_lift_priv (A := A) (f := F) (β := β) (Fb := Fb) (g := fun a => G (A - a)) hp0 hq hqp hF hg
      hβ hFb hΛ Hpriv hx hd he hs
  have h2 := fun x' d' e' (hx : ¬ x' ≡ w [ZMOD q]) (hs : x' + d' + e' ≡ (w + h + b - A) [ZMOD q]) =>
    phi_lift_any (A := A) (f := F) (β := β) (Fb := Fb) (g := fun a => G (A - a)) hq hβ hFb hβsum
      hFbsum h1 hx hs
  -- stage 1
  have hqx' : h + x ≡ w [ZMOD q] := by
    have : h + x ≡ h + 0 [ZMOD q] := Int.ModEq.add_left _ ((Int.modEq_zero_iff_dvd).2 hqxZ)
    rw [add_zero] at this
    exact this.trans hhw
  have hN1 : 0 < p / q := Nat.div_pos (Nat.le_of_dvd hp0 hqp) hq
  have hNq1 : ((p / q : ℕ) : ℤ) * q = p := by exact_mod_cast Nat.div_mul_cancel hqp
  have hE1 : ∀ j, PrivB q w b A j → Einc q A h R G (h + x) j = 0 := by
    have := einc_zero_of_window (N := p / q) (S := w + h + b - A) hq hN1 h b rfl hhw hG hGskew hβ
      hFb hRw hRq hact h2 hqx' (PrivB q w b A) (fun j hj => privB_partner hhw hqx' hj)
      (fun j m hm => privB_add hm)
      (fun a _ _ y _ => by rw [hNq1]; exact hG _ y)
      (fun _ _ _ _ _ => Or.inl hxlow)
    exact this
  -- stage 2
  have hGx := fun j (hj : PrivB q w b A j) =>
    G_shift_of_einc hp0 h R G hA (hG A) hGlow hdx hqd hqxZ hθ hE1 hj
  -- stage 3
  have hD0 : 0 < Nat.gcd p x := Nat.gcd_pos_of_pos_left _ hp0
  have hqdN : q ∣ d := Int.natCast_dvd_natCast.1 hqd
  have hqD : q ∣ Nat.gcd p x := Nat.dvd_gcd hqp (hqdN.trans hdx)
  have hdD : d ∣ Nat.gcd p x := Nat.dvd_gcd hdp hdx
  have hN3 : 0 < Nat.gcd p x / q := Nat.div_pos (Nat.le_of_dvd hD0 hqD) hq
  have hNq3 : ((Nat.gcd p x / q : ℕ) : ℤ) * q = (Nat.gcd p x : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hqD
  have hD0x : Nat.gcd p x ≤ x := Nat.gcd_le_right _ hx0
  have hPrd : ∀ y, PrivB q w b A (y + d) ↔ PrivB q w b A y := fun y => privB_add hqd
  have hPrx : ∀ y, PrivB q w b A (y + x) ↔ PrivB q w b A y := fun y => privB_add hqxZ
  intro i j hi hj
  have hper3 : ∀ a < A, q ∣ a → ∀ y, PrivB q w b A y →
      G (A - a) (y + ((Nat.gcd p x / q : ℕ) : ℤ) * q) = G (A - a) y := by
    intro a haA hqa y hy
    rw [hNq3]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.sub_zero]
      have hbez := Nat.gcd_eq_gcd_ab p x
      have h3 := per_class_int hPrx (fun y hy => hGx y hy) hy (Nat.gcdB p x)
      have h4 := per_add_mul (F := G A) (hG A) (y + Nat.gcdB p x * x) (Nat.gcdA p x)
      rw [show y + (Nat.gcd p x : ℤ) = (y + Nat.gcdB p x * x) + Nat.gcdA p x * p by
        rw [hbez]; ring, h4, h3.2]
    · have hpos : 0 < A - a := by omega
      have hlt : A - a < A := by omega
      have hqa2 : q ∣ A - (A - a) := by rw [Nat.sub_sub_self haA.le]; exact hqa
      obtain ⟨v, hv⟩ := hdD
      have := (per_class_int hPrd (fun y hy => hGlow _ hpos hlt hqa2 y hy) hy (v : ℤ)).2
      rw [show y + (v : ℤ) * d = y + (Nat.gcd p x : ℤ) by rw [hv]; push_cast; ring] at this
      exact this
  refine einc_zero_of_window (N := Nat.gcd p x / q) (S := w + h + b - A) hq hN3 h b rfl hhw hG hGskew
    hβ hFb hRw hRq hact h2 hi (PrivB q w b A) (fun j hj => privB_partner hhw hi hj)
    (fun j m hm => privB_add hm) hper3 ?_ j hj
  intro j0 h0 hq0 t ht
  right
  refine ⟨j0 + (t : ℤ) * q, Int.ModEq.refl _, by positivity, ?_⟩
  have htZ : (t : ℤ) + 1 ≤ ((Nat.gcd p x / q : ℕ) : ℤ) := by exact_mod_cast ht
  have : (t : ℤ) * q + q ≤ ((Nat.gcd p x / q : ℕ) : ℤ) * q := by nlinarith
  rw [hNq3] at this
  have hD0xZ : (Nat.gcd p x : ℤ) ≤ x := by exact_mod_cast hD0x
  linarith

end SkewRestorationClock.Proper
