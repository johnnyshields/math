/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.Measured

/-!
# The transfers at the measured divisor

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:all-earlier`, when `q = p` and
`E < p`: the repetition of the transfer calculations at the measured divisor `E`, and
`eq:homogeneous-average` on the regular classes modulo `E` when the whole cycle fits.

* `progression_period`: the conclusion of `lem:product` along a progression of totals.
* `AnchorStep.err_eq_zero`: no incoming error at any grid position before the far cap.
* `TopLists.measured_transfers`: regular and singular periods and `eq:gamma` at modulus `E`.
* `TopLists.measured_period`: `y^v`, `0 < v < E`, has period `a + u` on the regular classes for
  every nonzero pair `x^u_a` whose cycle fits.

The singular classes and the pairs near the far end (`eq:separate-small`,
`eq:landing-correction`, the exterior pairs) are not treated, so the full period `E` is not
obtained.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

/-- If `∑_{u < r} c_u (Z_{r-u}(t) - Z_{r-u}(t + a + u)) = 0` on a class modulo `n` of a cycle,
for every total `r ≤ R` congruent to `R`, and the active `u` are multiples of `n` while `R` is
not, then `Z_{R-u}` has period `a + u` on the class for every active `u < R`. -/
theorem progression_period {np n mm : ℕ} [NeZero n] [NeZero mm] [NeZero np] (hmm : np = n * mm)
    (π : ZMod np →+* ZMod n) (c : ZMod np) (cf : ℕ → K) (a : ℤ) (ha : (n : ℤ) ∣ a)
    (Z : ℕ → ZMod np → K) (R : ℕ) (hR : R % n ≠ 0) (hsupp : ∀ u < R, cf u ≠ 0 → n ∣ u)
    (h : ∀ r ≤ R, r % n = R % n → ∀ t, π t = π c →
      ∑ u ∈ range r, cf u * (Z (r - u) t - Z (r - u) (t + ((a + u : ℤ) : ZMod np))) = 0)
    {u : ℕ} (hu : u < R) (hcu : cf u ≠ 0) {t : ZMod np} (ht : π t = π c) :
    Z (R - u) (t + ((a + u : ℤ) : ZMod np)) = Z (R - u) t := by
  have hn0 := NeZero.pos n
  have hφ0 : ((Int.castAddHom (ZMod np)).comp (AddMonoidHom.mulLeft (n : ℤ))) (mm : ℤ) = 0 := by
    change (((n : ℤ) * (mm : ℤ) : ℤ) : ZMod np) = 0
    rw [← Nat.cast_mul, ← hmm, Int.cast_natCast, ZMod.natCast_self]
  set φ : ZMod mm →+ ZMod np := ZMod.lift mm ⟨_, hφ0⟩ with hφdef
  have hφ : ∀ s : ℤ, φ (s : ZMod mm) = ((n * s : ℤ) : ZMod np) := fun s => by
    rw [hφdef, ZMod.lift_coe]
    rfl
  have hπn : π (n : ZMod np) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hφπ : ∀ z, π (φ z) = 0 := fun z => by
    obtain ⟨s, rfl⟩ := ZMod.intCast_surjective z
    rw [hφ, Int.cast_mul, map_mul, Int.cast_natCast, hπn, zero_mul]
  set v0 := R % n with hv0
  set F : ℕ → ZMod mm → K := fun b z => Z (v0 + n * b) (c + φ z) with hF
  set sh : ℕ → ZMod mm := fun α => ((a / n + α : ℤ) : ZMod mm) with hsh
  set cc : ℕ → K := fun α => cf (n * α) with hcc
  have hshift : ∀ (α : ℕ) z, φ (z + sh α) = φ z + ((a + (n * α : ℕ) : ℤ) : ZMod np) := by
    intro α z
    rw [map_add, hsh]
    simp only
    rw [hφ, mul_add, Int.mul_ediv_cancel' ha]
    push_cast
    ring
  have hsum : ∀ t' ≤ R / n, ∃ β, ∀ z, ∑ e ∈ HasAntidiagonal.antidiagonal t',
      cc e.1 * (F e.2 (z + sh e.1) - F e.2 z) = β := by
    intro t' ht'
    refine ⟨0, fun z => ?_⟩
    set r := v0 + n * t' with hr
    have hrR : r ≤ R := by
      have h1 := Nat.mod_add_div R n
      have h2 : n * t' ≤ n * (R / n) := Nat.mul_le_mul_left _ ht'
      omega
    have hrmod : r % n = v0 := by
      rw [hr, Nat.add_mul_mod_self_left, hv0, Nat.mod_mod]
    have h0 := h r hrR hrmod (c + φ z) (by rw [map_add, hφπ, add_zero])
    set g : ℕ → K := fun w => if w < r then cf w * (Z (r - w) (c + φ z)
      - Z (r - w) (c + φ z + ((a + w : ℤ) : ZMod np))) else 0 with hg
    have h1 : ∑ w ∈ range r, cf w * (Z (r - w) (c + φ z)
          - Z (r - w) (c + φ z + ((a + w : ℤ) : ZMod np))) = ∑ w ∈ range (r + 1), g w := by
      rw [sum_range_succ, show g r = 0 from ite_eq_right (lt_irrefl _), add_zero]
      exact sum_congr rfl fun w hw => (ite_eq_left (mem_range.1 hw)).symm
    have h2 : ∑ w ∈ range (r + 1), g w = ∑ α ∈ range (t' + 1), g (n * α) := by
      rw [← sum_image (f := g) (g := fun α => n * α) (s := range (t' + 1))
        fun a _ b _ e => Nat.eq_of_mul_eq_mul_left hn0 e]
      symm
      refine sum_subset (fun w hw => ?_) fun w hw hw' => ?_
      · obtain ⟨α, hα, rfl⟩ := mem_image.1 hw
        rw [mem_range] at hα ⊢
        have : n * α ≤ n * t' := Nat.mul_le_mul_left _ (by omega)
        omega
      · rw [mem_range] at hw
        simp only [hg]
        split_ifs with hwr
        swap
        · rfl
        refine mul_eq_zero_of_left (by_contra fun hx => ?_) _
        obtain ⟨α, rfl⟩ := hsupp w (by omega) hx
        refine hw' (mem_image.2 ⟨α, mem_range.2 ?_, rfl⟩)
        by_contra hα
        have h3 : n * (t' + 1) ≤ n * α := Nat.mul_le_mul_left _ (by omega)
        have h4 : v0 < n := Nat.mod_lt _ hn0
        rw [Nat.mul_add] at h3
        omega
    rw [h1, h2] at h0
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun α b => cc α * (F b (z + sh α) - F b z)), ← neg_eq_zero, ← sum_neg_distrib, ← h0]
    refine sum_congr rfl fun α hα => ?_
    rw [mem_range] at hα
    have hαt : n * α ≤ n * t' := Nat.mul_le_mul_left _ (by omega)
    have hv : r - n * α = v0 + n * (t' - α) := by
      rw [Nat.mul_sub]
      omega
    have hv00 : 0 < v0 := Nat.pos_of_ne_zero hR
    simp only [hg]
    rw [ite_eq_left (show n * α < r by omega), hv]
    simp only [hF, hcc]
    rw [hshift, ← add_assoc]
    ring
  have hdvd := hsupp u hu hcu
  have hdiv : n * (u / n) = u := Nat.mul_div_cancel' hdvd
  have hun : u / n ≤ R / n := Nat.div_le_div_right hu.le
  have hv : v0 + n * (R / n - u / n) = R - u := by
    have h1 := Nat.mod_add_div R n
    have h2 : n * (u / n) ≤ n * (R / n) := Nat.mul_le_mul_left _ hun
    rw [Nat.mul_sub]
    omega
  obtain ⟨z, hz⟩ : ∃ z : ZMod mm, t = c + φ z := by
    have h1 : π (t - c) = 0 := by rw [map_sub, ht, sub_self]
    have h2 : (((t - c).val : ℤ) : ZMod np) = t - c := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← h2, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    obtain ⟨e, he⟩ := h1
    refine ⟨(e : ZMod mm), ?_⟩
    rw [hφ, ← he, h2]
    ring
  have key := mul_diff_eq_zero cc sh F (R / n) hsum
    (a := u / n) (b := R / n - u / n) (by omega) z
  have hcc' : cc (u / n) ≠ 0 := by
    simp only [hcc]
    rwa [hdiv]
  have h2 := (mul_eq_zero.1 key).resolve_left hcc'
  simp only [hF, sub_eq_zero] at h2
  rw [hv, hshift, hdiv, ← add_assoc] at h2
  rw [hz]
  exact h2

namespace AnchorStep

variable {r : ℕ}

/-- **No incoming error before the far cap**: at every grid position `H < a < N - p` and regular
`j` for which the equation exists, the two cap terms vanish. -/
theorem err_eq_zero (S : AnchorStep N p d H q G x y r) (hr0 : 0 < r) {a j : ℤ} (hda : d ∣ a)
    (haH : H < a) (haN : a < N - p) (hj1 : ¬d ∣ j) (hj2 : ¬d ∣ H - r - j) (hj0 : 0 ≤ j)
    (hjp : j < p) (hk : 0 ≤ N + H - r - a - j) : err x y N p H q r a j = 0 := by
  have T := S.lists
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hdp := S.lt
  have hfive := T.five
  have hrp := S.le
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdpd := T.d_dvd
  by_cases hwin : ∃ i m : ℤ, (i = 1 ∨ i = 2) ∧ a = N - i * p - m ∧ d ∣ m ∧ 0 < m ∧ m < r - H
  swap
  · have haH' : a ≤ N - p - (r - H) := by
      by_contra h
      exact hwin ⟨1, N - p - a, Or.inl rfl, by ring, (hdN.sub hdpd).sub hda, by omega, by omega⟩
    exact S.err_off le_rfl hda haH (by omega) haH'
      (fun m h1 h2 h3 h4 => hwin ⟨2, m, Or.inr rfl, h4, h1, h2, h3⟩) hj1 hj2 hj0 hjp
  obtain ⟨i, m, hi, ha, hdm, hm0, hm⟩ := hwin
  have hmp : m < p := by omega
  have hip : p ≤ i * p ∧ i * p ≤ 2 * p := by rcases hi with h | h <;> subst h <;> omega
  have ha0 : 0 < a := by omega
  refine (S.window hr0 le_rfl hi ha hdm hm0 hm hj1 hj2 fun u hu hxu n' hn'0 hn' hnn' j' hj' hj'0
    hj'p => ?_).1 j (by rw [sub_self]; exact dvd_zero d) hj0 hjp hk (by omega)
  have hdu : d ∣ (u : ℤ) := by
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact dvd_zero d
    rcases S.grid u hu0 hu a hxu with ⟨-, h⟩ | ⟨-, h | h⟩
    · exact h
    · have := hda.sub hdpd
      rw [h, show p - (u : ℤ) - p = -u by ring] at this
      exact dvd_neg.1 this
    · omega
  have d1 : ¬d ∣ j' := fun e => hj1 (by
    have := e.sub hj'
    rwa [sub_sub_cancel] at this)
  have d2 : ¬d ∣ H - n' - j' := fun e => hj2 (by
    have := (e.add hj').sub hnn'
    rwa [show H - (n' : ℤ) - j' + (j' - j) - (r - n') = H - r - j by ring] at this)
  refine S.clean_of (by omega) ((hdN.sub hdu).sub hda) (by omega) (by omega) d1 d2 hj'0 hj'p
    fun m'' hm'' hm''0 hm''n e => ?_
  obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm''0.le
  rw [e]
  exact S.two_cap (by omega) hm'' (by omega) hm''n d1 d2 hj'0 hj'p

end AnchorStep

namespace TopLists

/-- **The transfers at the measured divisor**, `q = p` and `E < p`.  Let `E` be a multiple of `d`
dividing `p` which divides every counted exponent.  Then the lists are `TopData` at the modulus
`E`, and at every grade `v < p` there hold the regular period and the singular period at modulus
`E`, and `eq:gamma`. -/
theorem measured_transfers (T : TopLists N p d H q G x y) (hqp : q = p) {E : ℤ} (hE0 : 0 < E)
    (hdE : d ∣ E) (hEp : E ∣ p) (hlt : E < p)
    (hcount : ∀ e ∈ countedExponents x N p q, E ∣ e) :
    TopData N p E H q G x y ∧ ∀ v : ℕ, 0 < v → (v : ℤ) < p →
      XRegular E x v ∧ XGrid N p E q x v ∧ YRegular N p E H y v ∧ YSingular N p E H q y v ∧
        Gamma x y N p E H v := by
  have hp := T.p_pos
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hfive := T.five
  have hdE' : d ≤ E := Int.le_of_dvd hE0 hdE
  have hdp : d < p := lt_of_le_of_lt hdE' hlt
  have TE : TopData N p E H q G x y :=
    { T.toTopData with
      d_pos := hE0
      d_dvd := hEp
      H_lt := by omega
      G_periodic := fun i => by
        obtain ⟨c, hc⟩ := hdE
        have := Periodic.int_mul T.G_periodic c i
        simp only [Int.cast_id] at this
        rwa [show i + E = i + c * d by rw [hc]; ring] }
  have hEN : E ∣ N := hEp.trans T.p_dvd_N
  -- the carrier below `p` is on the `E`-grid up to the cap pair
  have hgrid : ∀ v : ℕ, 0 < v → (v : ℤ) < p → XGrid N p E q x v := by
    intro v hv0 hvp i hi
    by_cases h1 : i = p - v
    · exact Or.inr ⟨hqp, Or.inl h1⟩
    by_cases h2 : i = N - p
    · exact Or.inr ⟨hqp, Or.inr h2⟩
    have c1 : N - i ∈ countedExponents x N p q :=
      ⟨v, i, hv0, hvp, hi, fun _ => ⟨by omega, by omega⟩, Or.inl rfl⟩
    have c2 : i + v ∈ countedExponents x N p q :=
      ⟨v, i, hv0, hvp, hi, fun _ => ⟨by omega, by omega⟩, Or.inr rfl⟩
    have e1 : E ∣ i := by
      have := hEN.sub (hcount _ c1)
      rwa [sub_sub_cancel] at this
    refine Or.inl ⟨e1, ?_⟩
    have := (hcount _ c2).sub e1
    rwa [add_sub_cancel_left] at this
  have hreg : ∀ v : ℕ, 0 < v → (v : ℤ) < p → XRegular E x v := by
    intro v hv0 hvp i h1 h2
    by_contra hi
    rcases hgrid v hv0 hvp i hi with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact h1 h
    · exact h2 (by rwa [h, sub_add_cancel])
    · exact h1 (h ▸ hEN.sub hEp)
  refine ⟨TE, fun v => ?_⟩
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv0 hvp
    have IH : ∀ u, 0 < u → u < v → XRegular E x u ∧ XGrid N p E q x u ∧ YRegular N p E H y u ∧
        YSingular N p E H q y u ∧ Gamma x y N p E H u :=
      fun u h0 h => ih u h h0 (by omega)
    have h1 := hreg v hv0 hvp
    have h2 := hgrid v hv0 hvp
    have h3 : YRegular N p E H y v := fun j hj1 hj2 hj0 hjN hjH => by
      have := TE.yRegular_lag hv0 hvp h1 (fun u a b => (IH u a b).2.1)
        (fun u a b => (IH u a b).2.2.2.1) hj1 hj2 hj0 (hqp.symm ▸ hjN) (hqp.symm ▸ hjH)
      rwa [hqp] at this
    refine ⟨h1, h2, h3, ?_⟩
    by_cases hvd : (v : ℤ) < d
    · obtain ⟨-, -, -, hs, -⟩ := T.low_grades hqp hdp v hv0 hvd
      refine ⟨fun hvH i hi0 hiN hiH _ _ => ?_, fun _ m hdm hm0 hm => ?_⟩
      · refine hs (fun c => ?_) i hi0 hiN hiH (fun ⟨_, m, a, b, c', _⟩ => ?_)
          (fun ⟨_, m, a, b, c', _⟩ => ?_)
        · -- below `d` only `v = H` has `d ∣ v - H`
          have : (v : ℤ) - H = 0 := by
            obtain ⟨e, he⟩ := c
            have c1 : -1 < e := by
              by_contra h
              have : d * e ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) hd.le
              omega
            have c2 : e < 1 := by
              by_contra h
              have : d * 1 ≤ d * e := mul_le_mul_of_nonneg_left (by omega) hd.le
              omega
            rw [he, show e = 0 by omega, mul_zero]
          exact hvH (this ▸ dvd_zero E)
        · have := Int.le_of_dvd b a
          omega
        · have := Int.le_of_dvd b a
          omega
      · have := Int.le_of_dvd (by omega) hdm
        omega
    have S : AnchorStep N p E H q G x y v :=
      { lists := TE
        anchor := hqp
        lt := hlt
        le := hvp
        regular := fun u a b => hreg u a (by omega)
        period := fun u a b => by
          rcases lt_or_eq_of_le b with b | rfl
          · exact (IH u a b).2.2.1
          · exact h3
        grid := fun u a b => (IH u a b).2.1
        singular := fun u a b => (IH u a b).2.2.2.1
        gamma := fun u a b => (IH u a b).2.2.2.2 }
    have hvan : ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0 := fun u a b =>
      (T.low_grades hqp hdp u a (by omega)).2.2.2.2
    exact S.singular_step hv0 h2 (by omega) hvan

/-- **`eq:homogeneous-average` on the regular classes**, `q = p` and `E < p`.  Let `0 < v < E`
and let `x^u_a` be a nonzero pair with `a` on the `E`-grid, `H < a < N - p`, whose whole cycle fits
at the total `u + v < p`.  Then `y^v` has period `a + u` on the classes private modulo `E`. -/
theorem measured_period (T : TopLists N p d H q G x y) (hqp : q = p) {E : ℤ} (hE0 : 0 < E)
    (hdE : d ∣ E) (hEp : E ∣ p) (hlt : E < p)
    (hcount : ∀ e ∈ countedExponents x N p q, E ∣ e) {u v : ℕ} (hv0 : 0 < v) (hvE : (v : ℤ) < E)
    (huv : (u : ℤ) + v < p) {a : ℤ} (hx : x u a ≠ 0) (hEa : E ∣ a) (haH : H < a)
    (haN : a < N - p) (hfit : a + p ≤ N + H - (u + v)) {j : ℤ} (hj1 : ¬E ∣ j) (hj2 : ¬E ∣ H - v - j)
    (hj0 : 0 ≤ j) (hjH : j + (a + u) ≤ N + H - v) :
    y v (j + (a + u)) = y v j := by
  obtain ⟨TE, all⟩ := T.measured_transfers hqp hE0 hdE hEp hlt hcount
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hfive := T.five
  have hdE' : d ≤ E := Int.le_of_dvd hE0 hdE
  have hEN : E ∣ N := hEp.trans T.p_dvd_N
  have h2E : 2 * E ≤ p := by
    obtain ⟨c, hc⟩ := hEp
    have : 1 < c := by
      by_contra h
      have : E * c ≤ E * 1 := mul_le_mul_of_nonneg_left (by omega) hE0.le
      omega
    have : E * 2 ≤ E * c := mul_le_mul_of_nonneg_left (by omega) hE0.le
    omega
  -- the active pair is on the grid
  have hgrid : ∀ w : ℕ, (w : ℤ) < p → x w a ≠ 0 → E ∣ (w : ℤ) := by
    intro w hwp hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · exact dvd_zero E
    rcases (all w hw0 hwp).2.1 a hw with ⟨-, h⟩ | ⟨-, h | h⟩
    · exact h
    · have := hEa.sub hEp
      rw [h, show p - (w : ℤ) - p = -w by ring] at this
      exact dvd_neg.1 this
    · omega
  have hdu : E ∣ (u : ℤ) := hgrid u (by omega) hx
  set R := u + v with hR
  have hRp : (R : ℤ) < p := by omega
  obtain ⟨np, hnp⟩ : ∃ k : ℕ, (k : ℤ) = p := ⟨p.toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ k : ℕ, (k : ℤ) = E := ⟨E.toNat, by omega⟩
  have : NeZero np := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hdvd : n ∣ np := by
    rw [← Int.natCast_dvd_natCast, hn, hnp]
    exact hEp
  obtain ⟨mm, hmm⟩ := hdvd
  have : NeZero mm := ⟨fun h => by
    rw [h, mul_zero] at hmm
    exact NeZero.ne np hmm⟩
  set π := ZMod.castHom (show n ∣ np from ⟨mm, hmm⟩) (ZMod n) with hπ
  set Z : ℕ → ZMod np → K := fun w t => y w t.val with hZ
  have hun : n ∣ u := by rwa [← Int.natCast_dvd_natCast, hn]
  have hRmod : R % n = v := by
    obtain ⟨c, hc⟩ := hun
    rw [hR, hc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hAS : ∀ r : ℕ, 0 < r → (r : ℤ) < p → AnchorStep N p E H q G x y r := fun r hr0 hrp =>
    { lists := TE
      anchor := hqp
      lt := hlt
      le := hrp
      regular := fun w a b => (all w a (by omega)).1
      period := fun w a b => (all w a (by omega)).2.2.1
      grid := fun w a b => (all w a (by omega)).2.1
      singular := fun w a b => (all w a (by omega)).2.2.2.1
      gamma := fun w a b => (all w a (by omega)).2.2.2.2 }
  have d2 : ¬E ∣ H - R - j := fun e => hj2 (by
    have := e.add hdu
    rwa [show H - (R : ℤ) - j + u = H - v - j by omega] at this)
  have key := progression_period (np := np) (n := n) (mm := mm) hmm π (j : ZMod np)
    (fun w => x w a) a (hn ▸ hEa) Z R (by omega)
    (fun w hw h => by
      rw [← Int.natCast_dvd_natCast, hn]
      exact hgrid w (by omega) h)
    (fun r hr hrmod t ht => ?_) (u := u) (by omega) hx (t := (j : ZMod np)) rfl
  swap
  · -- the homogeneous identity at a total `r ≡ v`
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun c => by
      rw [c, Nat.zero_mod] at hrmod
      omega
    have hrp : (r : ℤ) < p := by omega
    have hEr : ¬E ∣ (r : ℤ) := fun c => by
      rw [← hn, Int.natCast_dvd_natCast] at c
      rw [Nat.mod_eq_zero_of_dvd c] at hrmod
      omega
    set s : ℤ := (t.val : ℤ) with hs
    have hst : (s : ZMod np) = t := by rw [hs, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hsp : s < p := by
      have := t.val_lt
      omega
    have hs0 : 0 ≤ s := Int.natCast_nonneg _
    have hsj : E ∣ s - j := by
      rw [← hst, map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, hn] at ht
      have := ht.neg_right
      rwa [neg_sub] at this
    have c1 : ¬E ∣ s := fun e => hj1 (by
      have := e.sub hsj
      rwa [sub_sub_cancel] at this)
    have hrR : E ∣ (R : ℤ) - r := by
      have h1 : (n : ℤ) ∣ (R : ℤ) - r :=
        Int.ModEq.dvd (Int.natCast_modEq_iff.2 hrmod)
      rwa [hn] at h1
    have c2 : ¬E ∣ H - r - s := fun e => d2 (by
      have := (e.add hsj).sub hrR
      rwa [show H - (r : ℤ) - s + (s - j) - (R - r) = H - R - j by ring] at this)
    have S := hAS r hr0 hrp
    have h := S.mixed_read hnp hr0 le_rfl hEa haH haN c1 c2 hs0 hsp (by omega)
    have he := S.err_eq_zero hr0 hEa haH haN c1 c2 hs0 hsp (by omega)
    have hxr : x r a = 0 := by
      by_contra c
      exact hEr (hgrid r hrp c)
    rw [he, hxr, zero_mul, add_zero, add_zero, hst] at h
    exact h
  -- read the two values of `y^v`
  have hRu : R - u = v := by omega
  rw [hRu] at key
  have S := hAS R (by omega) hRp
  have c3 : ¬E ∣ j + (a + u) := fun c => hj1 (by
    have := c.sub (hEa.add hdu)
    rwa [add_sub_cancel_right] at this)
  have c4 : ¬E ∣ H - v - (j + (a + u)) := fun c => hj2 (by
    have := c.add (hEa.add hdu)
    rwa [show H - (v : ℤ) - (j + (a + u)) + (a + u) = H - v - j by ring] at this)
  rw [S.read hnp hv0 (by omega) c3 c4 (by omega) hjH, S.read hnp hv0 (by omega) hj1 hj2 hj0
    (by omega), Int.cast_add j]
  exact key

end TopLists

end SkewExistenceAyb.Top
