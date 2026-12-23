/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedDiag2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedDiag1

/-!
# The diagonal class of `lem:ordered-step`: the system on the lifts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:two-private`): "Reflection-transposition in the opposite reading supplies
the gridded row with private column".

`DiagEnv`: the system of the diagonal class `y ≡ T ≢ w (mod q)` on the multiples `x` of `q`
(lifts of the class).  With `t x = Θ (h + x)` (odd about `ρ = w - h`), `A = Θ T`, and
`g x = c (T + x) - e` the unknown, for every shift `n` in the available set `Av` and for `n = 0`
`(t n - t (x + n)) g x - (t n + A) g (x + n) = E_n` with `E_n` independent of `x`.  The available
shifts are the active shifts except possibly one residue `e`, and together with `p` generate
`q ℤ/p ℤ`.

`DiagEnv.g_eq_zero`: `g = 0` on the lifts.  Proof.  Put `κ = -E_0`; then
`(t x + A) g x = κ`, `E_n = -κ`, and the equations become
`(m_x + m_n - m_{x+n}) g x = m_n g (x + n)` with `m = t + A`.

* `κ ≠ 0`: `g = κ / m`, `(m_{x+n} - m_x)(m_{x+n} - m_n) = 0`, `m_n = m_0` on the available shifts,
  `m` is constant on the lifts, and `t` constant contradicts the oddness.
* `κ = 0`: `g` is supported on `{m = 0}`.  The support `D` is stable under every available shift
  `n` with `m_n ≠ 0`, and `m_{x+n} = 0` for `x ∈ D`.  If `A = 0` every available shift is stable,
  so `D` is everything.  If `A ≠ 0`, the reflection of `x ∈ D` is an active shift with
  `t = A`, hence available (or `e`) and stable, which puts `ρ` or `ρ - e` in `D`; the remaining
  cases end in a contradiction between the values `t = ±A` at `0, ρ, e, -e`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K] {p q : ℕ}

/-- **The system of the diagonal class on the lifts.** -/
structure DiagEnv (K : Type*) [Field K] (p q : ℕ) where
  t : ℤ → K
  g : ℤ → K
  A : K
  ρ : ℤ
  e : ℤ
  Av : ℤ → Prop
  hp : 0 < p
  hq : 0 < q
  hqp : q ∣ p
  hqlt : q < p
  htp : ∀ x, t (x + p) = t x
  hgp : ∀ x, g (x + p) = g x
  hρ : (q : ℤ) ∣ ρ
  he : (q : ℤ) ∣ e
  odd : ∀ x, (q : ℤ) ∣ x → t (ρ - x) = - t x
  hAv : ∀ n, Av n → (q : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ n ∧ t n ≠ 0
  hact : ∀ n, (q : ℤ) ∣ n → ¬ (p : ℤ) ∣ n → t n ≠ 0 → Av n ∨ n ≡ e [ZMOD p]
  hgen : ∀ y : ℤ, (q : ℤ) ∣ y → y ∈ AddSubgroup.closure (insert (p : ℤ) {n | Av n})
  H0 : ∃ E : K, ∀ x, (q : ℤ) ∣ x → (t 0 - t x) * g x - (t 0 + A) * g x = E
  H : ∀ n, Av n → ∃ E : K, ∀ x, (q : ℤ) ∣ x →
    (t n - t (x + n)) * g x - (t n + A) * g (x + n) = E

namespace DiagEnv

variable [CharZero K] (E : DiagEnv K p q)

theorem t_cong {x y : ℤ} (h : x ≡ y [ZMOD p]) : E.t x = E.t y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have : x = y + p * k := by linarith
  rw [this]
  exact periodicZ E.htp y k

theorem g_cong {x y : ℤ} (h : x ≡ y [ZMOD p]) : E.g x = E.g y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have : x = y + p * k := by linarith
  rw [this]
  exact periodicZ E.hgp y k

/-- Some shift is available. -/
theorem Av_nonempty : ∃ n, E.Av n := by
  by_contra hne
  push_neg at hne
  have h1 := E.hgen (q : ℤ) (dvd_refl _)
  have e : {n : ℤ | E.Av n} = ∅ := by
    ext n; simp [hne n]
  rw [e, insert_empty_eq, AddSubgroup.mem_closure_singleton] at h1
  obtain ⟨k, hk⟩ := h1
  have hq0 := E.hq
  have hqlt := E.hqlt
  have : (p : ℤ) ∣ q := ⟨k, by rw [← hk]; simp [mul_comm]⟩
  have := Int.le_of_dvd (by exact_mod_cast hq0) this
  omega

/-- `t` is not constant on the multiples of `q` (oddness). -/
theorem t_not_const (c : K) (hc : ∀ x, (q : ℤ) ∣ x → E.t x = c) : False := by
  obtain ⟨n, hn⟩ := E.Av_nonempty
  obtain ⟨hnq, -, hnt⟩ := E.hAv n hn
  have h1 := E.odd 0 (dvd_zero _)
  rw [hc _ (dvd_sub E.hρ (dvd_zero _)), hc 0 (dvd_zero _)] at h1
  have hc0 : c = 0 := by
    have : (2 : K) * c = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  apply hnt
  rw [hc n hnq, hc0]

/-- The constant `κ = -E_0`: `(t x + A) g x = κ` on the lifts. -/
theorem kappa_eq : ∃ κ : K, ∀ x, (q : ℤ) ∣ x → (E.t x + E.A) * E.g x = κ := by
  obtain ⟨E0, h⟩ := E.H0
  refine ⟨-E0, fun x hx => ?_⟩
  have := h x hx
  linear_combination -this

/-- The equations with `E_n = -κ` eliminated. -/
theorem iii {κ : K} (hκ : ∀ x, (q : ℤ) ∣ x → (E.t x + E.A) * E.g x = κ) {n : ℤ} (hn : E.Av n)
    {x : ℤ} (hx : (q : ℤ) ∣ x) :
    (E.t x + E.t n - E.t (x + n) + E.A) * E.g x = (E.t n + E.A) * E.g (x + n) := by
  obtain ⟨En, hEn⟩ := E.H n hn
  have h0 := hEn 0 (dvd_zero _)
  simp only [zero_add] at h0
  have hk := hκ n (E.hAv n hn).1
  have h1 := hEn x hx
  have hxx := hκ x hx
  linear_combination h1 - h0 - hk + hxx

/-- **`κ ≠ 0` is impossible.** -/
theorem kappa_zero {κ : K} (hκ : ∀ x, (q : ℤ) ∣ x → (E.t x + E.A) * E.g x = κ) : κ = 0 := by
  by_contra hκ0
  have hm : ∀ x, (q : ℤ) ∣ x → E.t x + E.A ≠ 0 := fun x hx h =>
    hκ0 (by rw [← hκ x hx, h, zero_mul])
  have quad : ∀ n, E.Av n → ∀ x, (q : ℤ) ∣ x →
      (E.t (x + n) + E.A - (E.t x + E.A)) * (E.t (x + n) + E.A - (E.t n + E.A)) = 0 := by
    intro n hn x hx
    have hnq := (E.hAv n hn).1
    have e1 := E.iii hκ hn hx
    have e2 := hκ x hx
    have e3 := hκ (x + n) (dvd_add hx hnq)
    have : κ * ((E.t (x + n) + E.A - (E.t x + E.A)) * (E.t (x + n) + E.A - (E.t n + E.A))) = 0 := by
      linear_combination ((E.t x + E.A + (E.t n + E.A) - (E.t (x + n) + E.A)) * (E.t (x + n) + E.A)) * e2
        - ((E.t x + E.A) * (E.t (x + n) + E.A)) * e1 - ((E.t x + E.A) * (E.t n + E.A)) * e3
    exact (mul_eq_zero.mp this).resolve_left hκ0
  have step : ∀ n, E.Av n → ∀ x, (q : ℤ) ∣ x → E.t (x + n) = E.t x ∨ E.t (x + n) = E.t n := by
    intro n hn x hx
    rcases mul_eq_zero.mp (quad n hn x hx) with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hmn : ∀ n, E.Av n → E.t n = E.t 0 := by
    intro n hn
    have hnq := (E.hAv n hn).1
    have hk : ∀ k : ℕ, 1 ≤ k → E.t ((k : ℤ) * n) = E.t n := by
      intro k hk1
      induction k, hk1 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have := step n hn ((k : ℤ) * n) (dvd_mul_of_dvd_right hnq _)
        rw [show (k : ℤ) * n + n = ((k + 1 : ℕ) : ℤ) * n by push_cast; ring] at this
        rcases this with h | h
        · rw [h, ih]
        · exact h
    obtain ⟨M, hM⟩ := E.hqp
    obtain ⟨a, ha⟩ := hnq
    have hM1 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with rfl | h
      · have := E.hp; omega
      · exact h
    have h2 := hk M hM1
    have e : (M : ℤ) * n = 0 + p * a := by rw [ha, hM]; push_cast; ring
    rw [e, periodicZ E.htp 0 a] at h2
    exact h2.symm
  have hP : ∀ x : ℤ, ((q : ℤ) ∣ x + p ∧ E.t (x + p) = E.t 0) ↔ ((q : ℤ) ∣ x ∧ E.t x = E.t 0) := by
    intro x
    rw [E.htp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using (dvd_sub h1 (Int.natCast_dvd_natCast.mpr E.hqp)), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨dvd_add h1 (Int.natCast_dvd_natCast.mpr E.hqp), h2⟩
  have hinv := set_invariant (K := K) (p := p) (q := q) E.hp E.hqp
    (P := fun x => (q : ℤ) ∣ x ∧ E.t x = E.t 0) hP (gens := {n | E.Av n})
    (fun n hn => ⟨(E.hAv n hn).1, fun x hx => ⟨dvd_add hx.1 (E.hAv n hn).1, by
      rcases step n hn x hx.1 with h | h
      · rw [h, hx.2]
      · rw [h, hmn n hn]⟩⟩) E.hgen
  apply E.t_not_const (E.t 0)
  intro y hy
  have := hinv y hy 0 ⟨dvd_zero _, rfl⟩
  simpa using this.2

/-- **The case `κ = 0`.** -/
theorem g_zero_of_kappa_zero (hκ : ∀ x, (q : ℤ) ∣ x → (E.t x + E.A) * E.g x = 0) :
    ∀ x, (q : ℤ) ∣ x → E.g x = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x0, hx0q, hx0⟩ := hcon
  have hqp' : (q : ℤ) ∣ (p : ℤ) := Int.natCast_dvd_natCast.mpr E.hqp
  have hZ : ∀ x, (q : ℤ) ∣ x → E.g x ≠ 0 → E.t x + E.A = 0 := fun x hx hg =>
    (mul_eq_zero.mp (hκ x hx)).resolve_right hg
  let D : ℤ → Prop := fun x => (q : ℤ) ∣ x ∧ E.g x ≠ 0
  have hDp : ∀ x, D (x + p) ↔ D x := by
    intro x
    simp only [D, E.hgp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using dvd_sub h1 hqp', h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨dvd_add h1 hqp', h2⟩
  -- stability under an available shift with `m_n ≠ 0`
  have hDfwd : ∀ n, E.Av n → E.t n + E.A ≠ 0 → ∀ x, D x → D (x + n) := by
    intro n hn hm
    have hnq := (E.hAv n hn).1
    have hb : ∀ x, D x → D (x - n) := by
      intro x hx
      refine ⟨dvd_sub hx.1 hnq, fun hg => ?_⟩
      have := E.iii hκ hn (x := x - n) (dvd_sub hx.1 hnq)
      rw [hg, mul_zero, sub_add_cancel] at this
      exact hx.2 ((mul_eq_zero.mp this.symm).resolve_left hm)
    exact stable_fwd E.hp E.hqp hDp hnq hb
  -- the shifted support lies in the zero set of `m`
  have hDc : ∀ n, E.Av n → ∀ x, (q : ℤ) ∣ x → E.g x ≠ 0 → E.t (x + n) + E.A = 0 := by
    intro n hn x hx hg
    have hnq := (E.hAv n hn).1
    have hm := hZ x hx hg
    have h1 := E.iii hκ hn hx
    by_cases hmn : E.t n + E.A = 0
    · have h2 : (E.t n - E.t (x + n)) * E.g x = 0 := by
        rw [hmn, zero_mul] at h1
        linear_combination h1 - E.g x * hm
      have := (mul_eq_zero.mp h2).resolve_right hg
      linear_combination hmn - this
    · have hD := hDfwd n hn hmn x ⟨hx, hg⟩
      exact hZ _ hD.1 hD.2
  by_cases hA0 : E.A = 0
  · -- `A = 0`: every available shift is stable
    have hinv := set_invariant (K := K) (p := p) (q := q) E.hp E.hqp (P := D) hDp
      (gens := {n | E.Av n})
      (fun n hn => ⟨(E.hAv n hn).1, hDfwd n hn (by rw [hA0, add_zero]; exact (E.hAv n hn).2.2)⟩)
      E.hgen
    apply E.t_not_const 0
    intro y hy
    have h1 := hinv (y - x0) (dvd_sub hy hx0q) x0 ⟨hx0q, hx0⟩
    rw [add_sub_cancel] at h1
    have := hZ y hy h1.2
    rw [hA0, add_zero] at this
    exact this
  · have hA2 : (2 : K) * E.A ≠ 0 := mul_ne_zero two_ne_zero hA0
    have hS1 : ∀ x, (q : ℤ) ∣ x → E.g x ≠ 0 → E.g E.ρ ≠ 0 ∨ x ≡ E.ρ - E.e [ZMOD p] := by
      intro x hx hg
      have hmx := hZ x hx hg
      have hy : (q : ℤ) ∣ E.ρ - x := dvd_sub E.hρ hx
      have hty : E.t (E.ρ - x) = E.A := by
        rw [E.odd x hx]
        linear_combination -hmx
      by_cases hpy : (p : ℤ) ∣ E.ρ - x
      · left
        have : x ≡ E.ρ [ZMOD p] := Int.modEq_iff_dvd.mpr hpy
        rw [← E.g_cong this]
        exact hg
      · rcases E.hact _ hy hpy (by rw [hty]; exact hA0) with hv | hv
        · left
          have hm : E.t (E.ρ - x) + E.A ≠ 0 := by
            rw [hty]; intro h; exact hA2 (by linear_combination h)
          have := hDfwd _ hv hm x ⟨hx, hg⟩
          rw [show x + (E.ρ - x) = E.ρ by ring] at this
          exact this.2
        · right
          calc x = E.ρ - (E.ρ - x) := by ring
            _ ≡ E.ρ - E.e [ZMOD p] := (Int.ModEq.refl _).sub hv
    by_cases hρD : E.g E.ρ ≠ 0
    · have hDρ : D E.ρ := ⟨E.hρ, hρD⟩
      have htρ := hZ E.ρ E.hρ hρD
      have ht0 : E.t 0 = E.A := by
        have := E.odd 0 (dvd_zero _)
        rw [sub_zero] at this
        linear_combination this - htρ
      have hstabcong : ∀ n n' : ℤ, n ≡ n' [ZMOD p] → (∀ x, D x → D (x + n)) →
          (q : ℤ) ∣ n' → ∀ x, D x → D (x + n') := by
        intro n n' hnn hs hq' x hx
        have h1 := hs x hx
        refine ⟨dvd_add hx.1 hq', ?_⟩
        have : x + n ≡ x + n' [ZMOD p] := (Int.ModEq.refl x).add hnn
        rw [← E.g_cong this]
        exact h1.2
      have hstabadd : ∀ a b : ℤ, (∀ x, D x → D (x + a)) → (∀ x, D x → D (x + b)) →
          ∀ x, D x → D (x + (a + b)) := by
        intro a b ha hb x hx
        rw [← add_assoc]
        exact hb _ (ha x hx)
      have hS3a : ∀ n, E.Av n → (E.t n = E.A ∧ E.t n + E.A ≠ 0 ∧ ∀ x, D x → D (x + n)) ∨
          n ≡ -E.e [ZMOD p] := by
        intro n hn
        obtain ⟨hnq, hnp, hnt⟩ := E.hAv n hn
        have h1 := hDc n hn E.ρ E.hρ hρD
        have h2 := E.odd (E.ρ + n) (dvd_add E.hρ hnq)
        rw [show E.ρ - (E.ρ + n) = -n by ring] at h2
        have htn : E.t (-n) = E.A := by linear_combination h2 - h1
        have hq' : (q : ℤ) ∣ -n := dvd_neg.mpr hnq
        have hp' : ¬ (p : ℤ) ∣ -n := fun h => hnp (dvd_neg.mp h)
        rcases E.hact _ hq' hp' (by rw [htn]; exact hA0) with hv | hv
        · left
          have hm' : E.t (-n) + E.A ≠ 0 := by
            rw [htn]; intro h; exact hA2 (by linear_combination h)
          have hD := hDfwd _ hv hm' E.ρ hDρ
          have h3 := hZ _ hD.1 hD.2
          have h4 := E.odd n hnq
          rw [show E.ρ + -n = E.ρ - n by ring] at h3
          have htn' : E.t n = E.A := by linear_combination h4 - h3
          have hmn : E.t n + E.A ≠ 0 := by
            rw [htn']; intro h; exact hA2 (by linear_combination h)
          exact ⟨htn', hmn, hDfwd n hn hmn⟩
        · right
          have := (hv : -n ≡ E.e [ZMOD p]).neg
          simpa using this
      have hS3b : ∃ n0, E.Av n0 ∧ ¬ (∀ x, D x → D (x + n0)) := by
        by_contra hno
        push_neg at hno
        have hinv := set_invariant (K := K) (p := p) (q := q) E.hp E.hqp (P := D) hDp
          (gens := {n | E.Av n}) (fun n hn => ⟨(E.hAv n hn).1, hno n hn⟩) E.hgen
        apply E.t_not_const (-E.A)
        intro y hy
        have h1 := hinv (y - E.ρ) (dvd_sub hy E.hρ) E.ρ hDρ
        rw [add_sub_cancel] at h1
        have := hZ y hy h1.2
        linear_combination this
      obtain ⟨n0, hn0, hn0s⟩ := hS3b
      obtain ⟨hn0q, hn0p, -⟩ := E.hAv n0 hn0
      have hn0m : E.t n0 + E.A = 0 := by
        by_contra hm
        exact hn0s (hDfwd n0 hn0 hm)
      have hn0e : n0 ≡ -E.e [ZMOD p] := by
        rcases hS3a n0 hn0 with ⟨-, h, -⟩ | h
        · exact absurd hn0m h
        · exact h
      have hS3c : ∀ n, E.Av n → n ≡ -E.e [ZMOD p] := by
        intro n hn
        by_contra hne
        obtain ⟨hnq, hnp, -⟩ := E.hAv n hn
        obtain ⟨htn, hmn, hst⟩ : E.t n = E.A ∧ E.t n + E.A ≠ 0 ∧ ∀ x, D x → D (x + n) := by
          rcases hS3a n hn with h | h
          · exact h
          · exact absurd h hne
        have hDρn := hst E.ρ hDρ
        have h1 := hDc n0 hn0 _ hDρn.1 hDρn.2
        have hh : E.ρ + n + n0 ≡ E.ρ + n - E.e [ZMOD p] := by
          have := (Int.ModEq.refl (E.ρ + n)).add hn0e
          simpa [sub_eq_add_neg] using this
        have h2 : E.t (E.ρ + n - E.e) + E.A = 0 := by
          rw [← E.t_cong hh]; exact h1
        have h3 := E.odd (E.ρ + n - E.e) (dvd_sub (dvd_add E.hρ hnq) E.he)
        rw [show E.ρ - (E.ρ + n - E.e) = E.e - n by ring] at h3
        have hten : E.t (E.e - n) = E.A := by linear_combination h3 - h2
        have hstab_e : ∀ x, D x → D (x + E.e) := by
          by_cases hpe : (p : ℤ) ∣ E.e - n
          · have : n ≡ E.e [ZMOD p] := Int.modEq_iff_dvd.mpr hpe
            exact hstabcong n E.e this hst E.he
          · rcases E.hact _ (dvd_sub E.he hnq) hpe (by rw [hten]; exact hA0) with hv | hv
            · have hm'' : E.t (E.e - n) + E.A ≠ 0 := by
                rw [hten]; intro h; exact hA2 (by linear_combination h)
              have hst2 := hDfwd _ hv hm''
              have := hstabadd n (E.e - n) hst hst2
              rw [show n + (E.e - n) = E.e by ring] at this
              exact this
            · exfalso
              apply hnp
              have := Int.modEq_iff_dvd.mp (hv : E.e - n ≡ E.e [ZMOD p])
              simpa using this
        have hb := stable_back E.hp E.hqp hDp E.he hstab_e
        have hst_neg : ∀ x, D x → D (x + -E.e) := fun x hx => by
          have := hb (x - E.e) (by rwa [sub_add_cancel])
          simpa [sub_eq_add_neg] using this
        exact hn0s (hstabcong (-E.e) n0 hn0e.symm hst_neg hn0q)
      have htn0' : E.t n0 = -E.A := by linear_combination hn0m
      have hρe1 : E.t (E.ρ - E.e) = -E.A := by
        have h1 := hDc n0 hn0 E.ρ E.hρ hρD
        rw [← E.t_cong (show E.ρ + n0 ≡ E.ρ - E.e [ZMOD p] by
          simpa [sub_eq_add_neg] using (Int.ModEq.refl E.ρ).add hn0e)]
        linear_combination h1
      have hte2 : E.t E.e = E.A := by
        have h3 := E.odd E.e E.he
        linear_combination h3 - hρe1
      have hstar : ∀ z, (q : ℤ) ∣ z → ¬ (p : ℤ) ∣ z → E.t z ≠ 0 →
          z ≡ -E.e [ZMOD p] ∨ z ≡ E.e [ZMOD p] := by
        intro z hz hpz htz
        rcases E.hact z hz hpz htz with h | h
        · left; exact hS3c z h
        · right; exact h
      have hρp : ¬ (p : ℤ) ∣ E.ρ := by
        intro hpd
        have := E.t_cong (Int.modEq_zero_iff_dvd.mpr hpd)
        exact hA2 (by linear_combination htρ - this - ht0)
      have hρt0 : E.t E.ρ ≠ 0 := fun h => hA0 (by linear_combination htρ - h)
      rcases hstar E.ρ E.hρ hρp hρt0 with hρe | hρe
      · by_cases hpe : (p : ℤ) ∣ E.ρ - E.e
        · have := E.t_cong (Int.modEq_zero_iff_dvd.mpr hpe)
          exact hA2 (by linear_combination hρe1 - this - ht0)
        · rcases hstar (E.ρ - E.e) (dvd_sub E.hρ E.he) hpe
            (fun h => hA0 (by linear_combination hρe1 - h)) with h | h
          · apply hρp
            have h5 : E.ρ - E.e + E.e ≡ -E.e + E.e [ZMOD p] := h.add_right E.e
            have := Int.modEq_zero_iff_dvd.mp (by simpa using h5)
            exact this
          · have := E.t_cong h
            exact hA2 (by linear_combination hρe1 - this - hte2)
      · have := E.t_cong hρe
        exact hA2 (by linear_combination htρ - this - hte2)
    · -- `g ρ = 0`: the support is the single point `ρ - e`
      have hxe : ∀ x, (q : ℤ) ∣ x → E.g x ≠ 0 → x ≡ E.ρ - E.e [ZMOD p] :=
        fun x hx hg => (hS1 x hx hg).resolve_left hρD
      have hAvt : ∀ n, E.Av n → E.t n + E.A = 0 := by
        intro n hn
        by_contra hm
        obtain ⟨hnq, hnp, -⟩ := E.hAv n hn
        have hD := hDfwd n hn hm x0 ⟨hx0q, hx0⟩
        have h1 := hxe _ hD.1 hD.2
        have h2 := hxe x0 hx0q hx0
        apply hnp
        have h3 : x0 + n ≡ x0 [ZMOD p] := h1.trans h2.symm
        have := Int.modEq_iff_dvd.mp h3.symm
        simpa using this
      obtain ⟨n0, hn0⟩ := E.Av_nonempty
      obtain ⟨hn0q, hn0p, -⟩ := E.hAv n0 hn0
      have htn0 := hAvt n0 hn0
      have hx0t := hZ x0 hx0q hx0
      have hx0e := hxe x0 hx0q hx0
      have hte : E.t E.e = E.A := by
        have h1 : E.t (E.ρ - E.e) = -E.A := by
          rw [← E.t_cong hx0e]; linear_combination hx0t
        have h2 := E.odd E.e E.he
        linear_combination h2 - h1
      have hdc := hDc n0 hn0 x0 hx0q hx0
      have hQ : (q : ℤ) ∣ E.e - n0 := dvd_sub E.he hn0q
      have htA : E.t (E.e - n0) = E.A := by
        have h1 := E.odd (x0 + n0) (dvd_add hx0q hn0q)
        have h2 : E.ρ - (x0 + n0) ≡ E.e - n0 [ZMOD p] := by
          have := ((Int.ModEq.refl E.ρ).sub hx0e).sub (Int.ModEq.refl n0)
          calc E.ρ - (x0 + n0) = E.ρ - x0 - n0 := by ring
            _ ≡ E.ρ - (E.ρ - E.e) - n0 [ZMOD p] := this
            _ = E.e - n0 := by ring
        rw [← E.t_cong h2, h1]
        linear_combination -hdc
      by_cases hpe : (p : ℤ) ∣ E.e - n0
      · have h1 : n0 ≡ E.e [ZMOD p] := Int.modEq_iff_dvd.mpr (by simpa using hpe)
        have h2 := E.t_cong h1
        exact hA2 (by linear_combination htn0 - h2 - hte)
      · rcases E.hact _ hQ hpe (by rw [htA]; exact hA0) with hv | hv
        · have := hAvt _ hv
          rw [htA] at this
          exact hA2 (by linear_combination this)
        · apply hn0p
          have := Int.modEq_iff_dvd.mp (hv : E.e - n0 ≡ E.e [ZMOD p])
          simpa using this

/-- **The diagonal system forces `g = 0` on the lifts.** -/
theorem g_eq_zero : ∀ x, (q : ℤ) ∣ x → E.g x = 0 := by
  obtain ⟨κ, hκ⟩ := E.kappa_eq
  have h0 := E.kappa_zero hκ
  subst h0
  exact E.g_zero_of_kappa_zero hκ

end DiagEnv

end SkewRestorationClock.Domino
