/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.LaterSite

/-!
# The regular induction at a later first site

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:later-full`: the singular classes of
`y^r` at a later first site, and the induction over the grades `0 < r < p` when `q ≠ p`.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

/-- The earlier products with the leg `c` in front of the position `t`. -/
def earlier (x y : ℕ → ℤ → K) (r : ℕ) (c t : ℤ) : K :=
  ∑ u ∈ Ico 1 r, x u c * diff y (r - u) t (c + u)

namespace TopLists

omit [CharZero K] in
/-- The initial grade of `y` vanishes on the two grid classes when `H > 0`. -/
theorem _root_.SkewExistenceAyb.Top.TopData.y_zero_grid
    (T : TopData N p d H q G x y) (hH : 0 < H) {i : ℤ}
    (hi : d ∣ i ∨ d ∣ i - H) : y 0 i = 0 := by
  by_contra h
  have h1 := T.y_supp 0 i h
  have h2 : G i = 0 := by
    rcases hi with hi | hi
    · rw [T.G_congr (c := 0) (by rwa [sub_zero])]
      exact T.G_blank 0 le_rfl T.H_nonneg
    · rw [T.G_congr hi]
      exact T.G_blank H T.H_nonneg le_rfl
  rw [T.y_zero i h1.1 h1.2.2.1.le (fun e => absurd e hH.ne'), h2, neg_zero] at h
  exact h rfl

omit [CharZero K] in
/-- `eq:full-sum` with two legs on the `d`-grid, at a grade `r` with `d ∤ r - H`: the third leg is
private. -/
theorem singular_eq (T : TopLists N p d H q G x y) (hqp : q ≠ p) {r : ℕ} (hr0 : 0 < r)
    (hrp : (r : ℤ) ≤ p) (hrH : ¬d ∣ (r : ℤ) - H)
    (hx : ∀ u, 0 < u → u ≤ r → XGrid N p d q x u) {a j : ℤ} (hda : d ∣ a) (hdj : d ∣ j)
    (ha0 : 0 ≤ a) (haN : a ≤ N) (hj0 : 0 ≤ j) (hjN : j ≤ N) (hk0 : 0 ≤ N + H - r - a - j)
    (hkN : N + H - r - a - j ≤ N) :
    x 0 a * (y r j - y r (j + a)) + earlier x y r a j
      + x 0 j * (y r (N + H - r - a - j) - y r (N + H - r - a - j + j))
      + earlier x y r j (N + H - r - a - j) = 0 := by
  set k : ℤ := N + H - r - a - j with hk
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdk : ¬d ∣ k := fun c => hrH (by
    have := (((hdN.sub hda).sub hdj).sub c)
    rwa [show N - a - j - k = r - H by omega] at this)
  have hgrid : ∀ u, 0 < u → u ≤ r → ∀ c, x u c ≠ 0 → d ∣ c ∧ d ∣ (u : ℤ) :=
    fun u hu0 hur c h => by
      rcases hx u hu0 hur c h with h | ⟨h, -⟩
      · exact h
      · exact absurd h hqp
  have hxk : ∀ u, u ≤ r → x u k = 0 := by
    intro u hu
    by_contra h
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exact hdk (T.d_dvd.trans (T.x_zero k h))
    · exact hdk (hgrid u hu0 hu k h).1
  have hHpos : d ∣ (r : ℤ) → 0 < H := fun h => by
    refine lt_of_le_of_ne T.H_nonneg fun e => hrH ?_
    rwa [← e, sub_zero]
  have hAr : x r a * (y 0 j - y 0 (j + a + r)) = 0 := by
    by_cases h : x r a = 0
    · rw [h, zero_mul]
    have hdr := (hgrid r hr0 le_rfl a h).2
    have hH := hHpos hdr
    rw [T.y_zero_grid hH (Or.inl hdj), T.y_zero_grid hH (Or.inl ((hdj.add hda).add hdr)),
      sub_zero, mul_zero]
  have hBr : x r j * (y 0 k - y 0 (k + j + r)) = 0 := by
    by_cases h : x r j = 0
    · rw [h, zero_mul]
    have hdr := (hgrid r hr0 le_rfl j h).2
    have hH := hHpos hdr
    have hkH : d ∣ k - H := by
      have := ((hdN.sub hda).sub hdj).sub hdr
      rwa [show N - a - j - r = k - H by omega] at this
    have hfar : d ∣ k + j + r - H := by
      have := (hkH.add hdj).add hdr
      rwa [show k - H + j + r = k + j + r - H by ring] at this
    rw [T.y_zero_grid hH (Or.inr hkH), T.y_zero_grid hH (Or.inr hfar), sub_zero, mul_zero]
  have heq := T.full_sum r hrp a j k ha0 haN hj0 hjN hk0 hkN (by omega)
  rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hr0] at heq
  simp only [zero_add, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, add_zero] at heq
  rw [hAr, hBr, hxk 0 (Nat.zero_le r), hxk r le_rfl, sum_add_distrib, sum_add_distrib] at heq
  have hC : ∑ u ∈ Ico 1 r, x u k * (y (r - u) a - y (r - u) (a + k + u)) = 0 :=
    sum_eq_zero fun u hu => by rw [hxk u (mem_Ico.1 hu).2.le, zero_mul]
  have hA : ∑ u ∈ Ico 1 r, x u a * (y (r - u) j - y (r - u) (j + a + u)) = earlier x y r a j :=
    sum_congr rfl fun u _ => by rw [diff, add_assoc]
  have hB : ∑ u ∈ Ico 1 r, x u j * (y (r - u) k - y (r - u) (k + j + u)) = earlier x y r j k :=
    sum_congr rfl fun u _ => by rw [diff, add_assoc]
  rw [hA, hB, hC] at heq
  linear_combination heq

/-- **The singular classes at a later first site.**  Given the three assertions at the earlier
grades and the gridding at grade `r`, the `p`-period of `y^r` holds on the whole fitted range when
`d ∤ r - H`, once it holds at the regular classes. -/
theorem ySingular_later (T : TopLists N p d H q G x y) (hqp : q ≠ p) {r : ℕ} (hr0 : 0 < r)
    (hrp : (r : ℤ) < p) (hx : ∀ u, 0 < u → u ≤ r → XGrid N p d q x u)
    (hy : ∀ u, 0 < u → u < r → YSingular N p d H q y u) (hreg : YRegular N p d H y r) :
    YSingular N p d H q y r := by
  intro hrH i hi0 hiN hiH _ _
  have hd := T.d_pos
  have hp := T.p_pos
  have hfive := T.five
  have hroom := T.room
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp : d ≤ p := Int.le_of_dvd hp T.d_dvd
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdq : d ∣ q := T.d_dvd.trans T.p_dvd_q
  have h2p : 2 * p ≤ q := by
    obtain ⟨c, hc⟩ := T.p_dvd_q
    have hpq := T.p_le_q
    have : 1 < c := by
      by_contra h
      have : p * c ≤ p * 1 := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    have : p * 2 ≤ p * c := mul_le_mul_of_nonneg_left (by omega) hp.le
    omega
  obtain ⟨np, hnp⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, by omega⟩
  obtain ⟨nq, hnq⟩ : ∃ n : ℕ, (n : ℤ) = q := ⟨q.toNat, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ n : ℕ, (n : ℤ) = d := ⟨d.toNat, by omega⟩
  have : NeZero np := ⟨by omega⟩
  have : NeZero nq := ⟨by omega⟩
  have : NeZero nd := ⟨by have := T.d_pos; omega⟩
  have hpq : np ∣ nq := by
    rw [← Int.natCast_dvd_natCast, hnp, hnq]
    exact T.p_dvd_q
  have hdnp : nd ∣ np := by
    rw [← Int.natCast_dvd_natCast, hnd, hnp]
    exact T.d_dvd
  have hgrid : ∀ u, 0 < u → u ≤ r → ∀ c, x u c ≠ 0 → d ∣ c ∧ d ∣ (u : ℤ) :=
    fun u hu0 hur c h => by
      rcases hx u hu0 hur c h with h | ⟨h, -⟩
      · exact h
      · exact absurd h hqp
  -- the earlier lists are read modulo `p`
  set Z : ℕ → ZMod np → K := fun v w => y v w.val with hZ
  have hsing : ∀ u : ℕ, 0 < u → u < r → d ∣ (u : ℤ) → ¬d ∣ ((r - u : ℕ) : ℤ) - H := by
    intro u _ hur hdu c
    apply hrH
    have := c.add hdu
    rwa [show ((r - u : ℕ) : ℤ) - H + u = r - H by omega] at this
  have hread : ∀ u : ℕ, 0 < u → u < r → d ∣ (u : ℤ) → ∀ m : ℤ, 0 ≤ m →
      m ≤ N + H - ((r - u : ℕ) : ℤ) → y (r - u) m = Z (r - u) (m : ZMod np) := by
    intro u hu0 hur hdu m hm0 hm
    have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
    have hmod : Z (r - u) (m : ZMod np) = y (r - u) (m % p) := by
      simp only [hZ]
      rw [ZMod.val_intCast, hnp]
    rw [hmod]
    by_cases hmN : m ≤ N
    · exact TopData.y_emod (N := N) (H := H) (y := y) hp (fun _ => True) (fun _ _ => Iff.rfl)
        (fun j _ h0 h1 h2 => hy (r - u) (by omega) (by omega) (hsing u hu0 hur hdu) j h0 h1 h2
          (fun h => hqp h.1) (fun h => hqp h.1)) trivial hm0 hmN hm
    have h1 : y (r - u) m = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.2.1
      omega
    have h2 : m % p = m - N := by
      obtain ⟨c, hc⟩ := T.p_dvd_N
      rw [show m = (m - N) + p * c by omega, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [h1, h2]
    by_contra h
    have := (T.y_supp _ _ (Ne.symm h)).2.1
    omega
  set Q : ℤ → ZMod np → K := fun c w => ∑ u ∈ Ico 1 r,
    x u c * (Z (r - u) w - Z (r - u) (w + ((c + u : ℤ) : ZMod np))) with hQ
  have hE : ∀ c t : ℤ, 0 ≤ c → 0 ≤ t → t + c ≤ N + H - r → earlier x y r c t = Q c t := by
    intro c t hc0 ht0 hct
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    by_cases hxu : x u c = 0
    · rw [hxu, zero_mul, zero_mul]
    have hdu := (hgrid u (by omega) hu.2.le c hxu).2
    rw [diff, hread u (by omega) hu.2 hdu t ht0 (by omega),
      hread u (by omega) hu.2 hdu (t + (c + u)) (by omega) (by omega), Int.cast_add t]
  have hxq : ∀ u : ℕ, u ≤ r → ∀ c, c < q - u → x u c = 0 := fun u _ c hc => by
    by_contra h
    have := (T.x_supp u c h).1
    omega
  have hE0 : ∀ t, earlier x y r 0 t = 0 := fun t => sum_eq_zero fun u hu => by
    rw [mem_Ico] at hu
    rw [hxq u hu.2.le 0 (by omega), zero_mul]
  have hx00 : x 0 0 = 0 := by
    have := hxq 0 (Nat.zero_le r) 0 (by omega)
    exact this
  have hx0p : ∀ j : ℤ, ¬p ∣ j → x 0 j = 0 := fun j hj => by
    by_contra h
    exact hj (T.x_zero j h)
  have hpcast : ∀ a : ℤ, p ∣ a → (a : ZMod np) = 0 := fun a ha => by
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, hnp]
  have hkcast : ∀ a j : ℤ, p ∣ a →
      ((N + H - r - a - j : ℤ) : ZMod np) = ((H - r - j : ℤ) : ZMod np) := fun a j ha => by
    rw [show N + H - r - a - j = (H - r - j) + (N - a) by ring, Int.cast_add,
      hpcast _ (T.p_dvd_N.sub ha), add_zero]
  -- off `p ℤ` the products on the second pair of legs vanish
  have hBoff : ∀ j, d ∣ j → ¬p ∣ j → 0 ≤ j → j ≤ N - p → Q j ((H - r - j : ℤ) : ZMod np) = 0 := by
    intro j hdj hpj hj0 hjq
    have hjd : d ≤ j := Int.le_of_dvd
      (lt_of_le_of_ne hj0 fun e => hpj (e ▸ dvd_zero p)) hdj
    have h := T.singular_eq hqp hr0 hrp.le hrH hx (a := 0) (dvd_zero d) hdj le_rfl (by omega)
      hj0 (by omega) (by omega) (by omega)
    rw [hx00, hE0, hx0p j hpj, zero_mul, zero_mul, zero_add, zero_add, zero_add,
      hE j _ hj0 (by omega) (by omega), hkcast 0 j (dvd_zero p)] at h
    exact h
  have heqoff : ∀ a j, p ∣ a → 0 ≤ a → a ≤ N - p → d ∣ j → ¬p ∣ j → 0 ≤ j → j ≤ q →
      j + a ≤ N + H - r → H - r ≤ a + j → x 0 a * (y r j - y r (j + a)) + Q a j = 0 := by
    intro a j hpa ha0 haN hdj hpj hj0 hjq hja hHa
    have hda := T.d_dvd.trans hpa
    have h := T.singular_eq hqp hr0 hrp.le hrH hx hda hdj ha0 (by omega) hj0 (by omega)
      (by omega) (by omega)
    have h2 : earlier x y r j (N + H - r - a - j) = 0 := by
      rw [hE j _ hj0 (by omega) (by omega), hkcast a j hpa]
      exact hBoff j hdj hpj hj0 (by omega)
    rw [h2, hx0p j hpj, zero_mul, add_zero, add_zero, hE a j ha0 hj0 hja] at h
    exact h
  -- the lag step and the interior orbits on the classes off `p ℤ`
  set P : ℤ → Prop := fun i => d ∣ i ∧ ¬p ∣ i with hP
  have hPstab : ∀ i m : ℤ, P (i + m * q) ↔ P i := fun i m => by
    have h1 : p ∣ m * q := T.p_dvd_q.mul_left m
    simp only [hP]
    rw [dvd_add_left (T.d_dvd.trans h1), dvd_add_left h1]
  have hlag : ∀ j, P j → 0 ≤ j → j + q ≤ N → j + q ≤ N + H - r → y r (j + q) = y r j := by
    intro j ⟨hdj, hpj⟩ hj0 hjN hjH
    have hjd : d ≤ j := Int.le_of_dvd
      (lt_of_le_of_ne hj0 fun e => hpj (e ▸ dvd_zero p)) hdj
    have h := T.singular_eq hqp hr0 hrp.le hrH hx (a := q) hdq hdj (by omega) (by omega) hj0
      (by omega) (by omega) (by omega)
    have h1 : earlier x y r q j = 0 := sum_eq_zero fun u hu => by
      rw [mem_Ico] at hu
      rw [T.x_norm u (by omega) (by omega), zero_mul]
    have h2 : earlier x y r j (N + H - r - q - j) = 0 := by
      rw [hE j _ hj0 (by omega) (by omega), hkcast q j T.p_dvd_q]
      exact hBoff j hdj hpj hj0 (by omega)
    rw [h1, h2, hx0p j hpj, zero_mul, add_zero, add_zero, add_zero] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left T.x_zero_lag)).symm
  set π := ZMod.castHom hdnp (ZMod nd) with hπ
  have hperoff : ∀ i, d ∣ i → ¬p ∣ i → 0 ≤ i → i + p ≤ N → i + p ≤ N + H - r →
      y r (i + p) = y r i := by
    set Y : ZMod nq → K := fun z => y r z.val with hY
    have hlift : ∀ m : ℤ, P m → 0 ≤ m → m ≤ N → m ≤ N + H - r → y r m = Y (m : ZMod nq) := by
      intro m hm h0 h1 h2
      have := TopData.y_emod (N := N) (H := H) (y := y) (v := r) (n := q)
        (by omega) P hPstab hlag hm
        h0 h1 h2
      rw [this]
      simp only [hY]
      rw [ZMod.val_intCast, hnq]
    have hcast : ∀ m : ℤ, (π (m : ZMod np) = 0 ∧ (m : ZMod np) ≠ 0) ↔ P m := fun m => by
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Ne,
        ZMod.intCast_zmod_eq_zero_iff_dvd, hnd, hnp]
    have hcyc : ∀ z : ZMod nq, π (ZMod.castHom hpq (ZMod np) z) = 0 ∧
        ZMod.castHom hpq (ZMod np) z ≠ 0 → Y (z + p) = Y z := by
      intro z hz
      refine T.cycle_period hnp hnq hpq (fun w => π w = 0 ∧ w ≠ 0) Y Q
        (fun a ha1 ha2 ha3 z hz => ?_) hz
      have hpa := T.x_zero a ha3
      have haq : a ≤ N - q - p := by
        obtain ⟨c, hc⟩ := (T.p_dvd_N.sub T.p_dvd_q).sub hpa
        have : 0 < c := by
          by_contra h
          have : p * c ≤ p * 0 := mul_le_mul_of_nonneg_left (by omega) hp.le
          omega
        have : p * 1 ≤ p * c := mul_le_mul_of_nonneg_left (by omega) hp.le
        omega
      set j : ℤ := (z.val : ℤ) with hj
      have hjz : (j : ZMod nq) = z := by rw [hj, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hjp : (ZMod.castHom hpq (ZMod np) z) = (j : ZMod np) := by rw [← hjz, map_intCast]
      have hjq : j < q := by
        have := z.val_lt
        omega
      rw [hjp] at hz ⊢
      have hPj := (hcast j).1 hz
      have h := heqoff a j hpa (by omega) (by omega) hPj.1 hPj.2 (by omega) hjq.le (by omega)
        (by omega)
      have h1 : y r j = Y z := by
        rw [← hjz]
        exact hlift j hPj (by omega) (by omega) (by omega)
      have h2 : y r (j + a) = Y (z + a) := by
        rw [← hjz, ← Int.cast_add]
        refine hlift _ ⟨hPj.1.add (T.d_dvd.trans hpa), fun c => hPj.2 ?_⟩ (by omega) (by omega)
          (by omega)
        have := c.sub hpa
        rwa [add_sub_cancel_right] at this
      rwa [h1, h2] at h
    intro i hdi hpi hi0 hiN hiH
    have hPi : P i := ⟨hdi, hpi⟩
    have hPip : P (i + p) := ⟨hdi.add T.d_dvd, fun c => hpi (by
      have := c.sub (dvd_refl p)
      rwa [add_sub_cancel_right] at this)⟩
    rw [hlift i hPi hi0 (by omega) (by omega), hlift _ hPip (by omega) hiN hiH, Int.cast_add]
    refine hcyc _ ?_
    rw [map_intCast]
    exact (hcast i).2 hPi
  have hperiter : ∀ a j, p ∣ a → 0 ≤ a → d ∣ j → ¬p ∣ j → 0 ≤ j → j + a ≤ N →
      j + a ≤ N + H - r → y r (j + a) = y r j := by
    intro a j hpa ha0 hdj hpj hj0 hjN hjH
    have hemod : ∀ i, P i → 0 ≤ i → i ≤ N → i ≤ N + H - r → y r i = y r (i % p) :=
      fun i hi h0 h1 h2 => TopData.y_emod (N := N) (H := H) (y := y) (v := r) (n := p) hp P
        (fun i m => by
          have h3 : p ∣ m * p := dvd_mul_left p m
          simp only [hP]
          rw [dvd_add_left (T.d_dvd.trans h3), dvd_add_left h3])
        (fun j hj h0 h1 h2 => hperoff j hj.1 hj.2 h0 h1 h2) hi h0 h1 h2
    rw [hemod (j + a) ⟨hdj.add (T.d_dvd.trans hpa), fun c => hpj (by
        have := c.sub hpa
        rwa [add_sub_cancel_right] at this)⟩ (by omega) hjN hjH,
      hemod j ⟨hdj, hpj⟩ hj0 (by omega) (by omega)]
    congr 1
    obtain ⟨c, rfl⟩ := hpa
    exact Int.add_mul_emod_self_left ..
  -- the products in front of the position `0` vanish
  have hxfar : ∀ u : ℕ, u < r → ∀ a, p ∣ a → N - 2 * p < a → x u a = 0 := by
    intro u hu a hpa ha
    have haN : N - p ≤ a := by
      obtain ⟨c, hc⟩ := T.p_dvd_N.sub hpa
      by_contra h
      have : 1 < c := by
        by_contra h'
        have : p * c ≤ p * 1 := mul_le_mul_of_nonneg_left (by omega) hp.le
        omega
      have : p * 2 ≤ p * c := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    have h1 := T.x_odd u (N - u - a)
    rw [show N - (u : ℤ) - (N - u - a) = a by ring] at h1
    rw [h1, hxq u hu.le _ (by omega), neg_zero]
  have hQa : ∀ a, p ∣ a → 0 ≤ a → Q a 0 = 0 := by
    intro a hpa ha0
    have hda := T.d_dvd.trans hpa
    by_cases hfar : N - 2 * p < a
    · exact sum_eq_zero fun u hu => by rw [hxfar u (mem_Ico.1 hu).2 a hpa hfar, zero_mul]
    have hcls : ∀ w : ZMod np, π w = 0 → w ≠ 0 → Q a w = 0 := by
      intro w hw1 hw0
      set j : ℤ := (w.val : ℤ) with hj
      have hjw : (j : ZMod np) = w := by rw [hj, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hjp : j < p := by
        have := w.val_lt
        omega
      rw [← hjw] at hw1 hw0 ⊢
      have hPj : d ∣ j ∧ ¬p ∣ j := by
        rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hnd] at hw1
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, hnp] at hw0
        exact ⟨hw1, hw0⟩
      have hjd : d ≤ j := Int.le_of_dvd
        (lt_of_le_of_ne (by omega) fun e => hPj.2 (e ▸ dvd_zero p)) hPj.1
      have h := heqoff a j hpa ha0 (by omega) hPj.1 hPj.2 (by omega) (by omega) (by omega)
        (by omega)
      rwa [hperiter a j hpa ha0 hPj.1 hPj.2 (by omega) (by omega) (by omega), sub_self, mul_zero,
        zero_add] at h
    have hsum : ∑ w ∈ univ.filter (fun w => π w = 0), Q a w = 0 := by
      simp only [hQ]
      rw [sum_comm]
      refine sum_eq_zero fun u hu => ?_
      rw [mem_Ico] at hu
      by_cases hxu : x u a = 0
      · exact sum_eq_zero fun _ _ => by rw [hxu, zero_mul]
      have hdu := (hgrid u (by omega) hu.2.le a hxu).2
      rw [← mul_sum]
      refine mul_eq_zero_of_right _ (sum_fiber_sub_eq_zero π.toAddMonoidHom _ _ ?_)
      change π _ = 0
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hnd]
      exact hda.add hdu
    have h0mem : (0 : ZMod np) ∈ univ.filter (fun w => π w = 0) :=
      mem_filter.2 ⟨mem_univ _, map_zero π⟩
    rw [sum_eq_single_of_mem 0 h0mem (fun w hw h0 => hcls w (mem_filter.1 hw).2 h0)] at hsum
    exact hsum
  -- the multiples of `p`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) * p = N := by
    obtain ⟨c, hc⟩ := T.p_dvd_N
    have : 0 ≤ c := by
      by_contra h
      have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    exact ⟨c.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, hc]⟩
  have hM5 : 5 ≤ M := by
    by_contra h
    have : (M : ℤ) * p ≤ 4 * p := mul_le_mul_of_nonneg_right (by omega) hp.le
    omega
  have hmul : ∀ i : ℕ, 0 < i → i < M → p ≤ i * p ∧ (i : ℤ) * p ≤ N - p := by
    intro i hi0 hiM
    have h1 : 1 * p ≤ i * p := mul_le_mul_of_nonneg_right (by omega) hp.le
    have h2 : ((i : ℤ) + 1) * p ≤ M * p := mul_le_mul_of_nonneg_right (by omega) hp.le
    rw [add_mul] at h2
    omega
  set A : ℕ → K := fun i => x 0 (i * p) with hA
  set W : ℕ → K := fun i => y r (i * p) - y r 0 with hW
  have hzeroleg : ∀ i : ℕ, 0 < i → i < M → A i * W i = 0 := by
    intro i hi0 hiM
    obtain ⟨h1, h2⟩ := hmul i hi0 hiM
    set a : ℤ := i * p with ha
    have hpa : p ∣ a := Dvd.intro_left _ rfl
    have h := T.singular_eq hqp hr0 hrp.le hrH hx (T.d_dvd.trans hpa) (dvd_zero d) (by omega)
      (by omega) le_rfl (by omega) (by omega) (by omega)
    rw [hx00, zero_mul, add_zero, hE a 0 (by omega) le_rfl (by omega), Int.cast_zero,
      hQa a hpa (by omega), hE0, add_zero, add_zero, zero_add] at h
    simp only [hA, hW]
    linear_combination -h
  have hages : ∀ i k : ℕ, i + k < M →
      (A i + A k) * W (i + k) = A i * W k + A k * W i := by
    intro i k hik
    have hA0 : A 0 = 0 := by simpa [hA] using hx00
    have hW0 : W 0 = 0 := by simp [hW]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [hA0, hW0, zero_add, zero_mul, mul_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [hA0, zero_mul]
      · exact hzeroleg k hk0 (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [hA0, hW0, add_zero, zero_mul, mul_zero]
      exact hzeroleg i hi0 (by omega)
    obtain ⟨h1, -⟩ := hmul i hi0 (by omega)
    obtain ⟨h3, -⟩ := hmul k hk0 (by omega)
    obtain ⟨-, h5⟩ := hmul (i + k) (by omega) hik
    push_cast at h5
    rw [add_mul] at h5
    set a : ℤ := i * p with ha
    set j : ℤ := k * p with hj
    have hpa : p ∣ a := Dvd.intro_left _ rfl
    have hpj : p ∣ j := Dvd.intro_left _ rfl
    have h := T.singular_eq hqp hr0 hrp.le hrH hx (T.d_dvd.trans hpa) (T.d_dvd.trans hpj)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e1 : earlier x y r a j = 0 := by
      rw [hE a j (by omega) (by omega) (by omega), hpcast j hpj, hQa a hpa (by omega)]
    have e2 : earlier x y r j (N + H - r - a - j) = 0 := by
      rw [hE j _ (by omega) (by omega) (by omega), hkcast a j hpa]
      have : Q j ((H - r - j : ℤ) : ZMod np) = Q j 0 := by
        refine sum_congr rfl fun u hu => ?_
        rw [mem_Ico] at hu
        by_cases hxu : x u j = 0
        · rw [hxu, zero_mul, zero_mul]
        have hdu := (hgrid u (by omega) hu.2.le j hxu).2
        have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
        have hodd : ∀ w : ZMod np, π w = 0 →
            Z (r - u) (((H - (r - u : ℕ) : ℤ) : ZMod np) - w) = -Z (r - u) w := by
          intro w hw
          set i : ℤ := (w.val : ℤ) with hi
          have hiw : (i : ZMod np) = w := by rw [hi, Int.cast_natCast, ZMod.natCast_zmod_val]
          have hip : i < p := by
            have := w.val_lt
            omega
          have h1 := hread u (by omega) hu.2 hdu (N + H - (r - u : ℕ) - i) (by omega) (by omega)
          have h2 : y (r - u) i = Z (r - u) w := by
            simp only [hZ, hi]
          rw [T.y_odd, h2] at h1
          rw [h1, ← hiw, ← Int.cast_sub]
          congr 1
          rw [show N + H - (r - u : ℕ) - i = (H - (r - u : ℕ) - i) + N by ring, Int.cast_add,
            hpcast N T.p_dvd_N, add_zero]
        have hu0 : π ((u : ℤ) : ZMod np) = 0 := by
          rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hnd]
          exact hdu
        have e1 : ((H - r - j : ℤ) : ZMod np)
            = ((H - (r - u : ℕ) : ℤ) : ZMod np) - ((u : ℤ) : ZMod np) := by
          rw [← Int.cast_sub, hv, show H - ((r : ℤ) - u) - u = (H - r - j) + j by ring,
            Int.cast_add _ j, hpcast j hpj, add_zero]
        have e2 : ((H - r - j : ℤ) : ZMod np) + ((j + u : ℤ) : ZMod np)
            = ((H - (r - u : ℕ) : ℤ) : ZMod np) - 0 := by
          rw [sub_zero, ← Int.cast_add, hv]
          congr 1
          ring
        have e3 : (0 : ZMod np) + ((j + u : ℤ) : ZMod np) = ((u : ℤ) : ZMod np) := by
          rw [zero_add, Int.cast_add, hpcast j hpj, zero_add]
        rw [e2, e3, e1, hodd _ hu0, hodd 0 (map_zero π)]
        ring
      rw [this, hQa j hpj (by omega)]
    have o1 : y r (N + H - r - a - j) = -y r (a + j) := by
      rw [show N + H - (r : ℤ) - a - j = N + H - r - (a + j) by ring, T.y_odd]
    have o2 : y r (N + H - r - a - j + j) = -y r a := by
      rw [show N + H - (r : ℤ) - a - j + j = N + H - r - a by ring, T.y_odd]
    rw [e1, e2, o1, o2, add_zero, add_zero, add_comm j a] at h
    have e3 : ((i + k : ℕ) : ℤ) * p = a + j := by
      push_cast
      rw [add_mul]
    simp only [hA, hW, e3, ← ha, ← hj]
    linear_combination -h
  have hWz : ∀ i < M, W i = 0 := by
    have : NeZero M := ⟨by omega⟩
    refine age_eq_zero (by omega) (by simpa [hA] using hx00) (by simp [hW]) (fun i hi0 hiM h => ?_)
      ?_ hages
    · have h1 := T.x_odd 0 (i * p)
      rw [Nat.cast_zero, sub_zero] at h1
      have e : ((M - i : ℕ) : ℤ) * p = N - i * p := by
        rw [Nat.cast_sub hiM.le, sub_mul, hM]
      simp only [hA, e, h1]
      exact neg_ne_zero.2 h
    · set S : Set (ZMod M) := {z | ∃ i, i < M ∧ A i ≠ 0 ∧ (i : ZMod M) = z} with hS
      set U : AddSubgroup ℤ :=
        ((AddSubgroup.closure S).comap (Int.castAddHom (ZMod M))).map (AddMonoidHom.mulLeft p)
        with hU
      have hsupp : support (x 0) ⊆ U := by
        intro a ha
        rw [mem_support] at ha
        obtain ⟨c, hc⟩ := T.x_zero a ha
        have h1 := T.x_supp 0 a ha
        rw [Nat.cast_zero, sub_zero] at h1
        have hc0 : 0 < c := by
          by_contra h
          have : p * c ≤ p * 0 := mul_le_mul_of_nonneg_left (by omega) hp.le
          have := T.p_le_q
          omega
        have hcM : c < M := by
          by_contra h
          have : p * (M : ℤ) ≤ p * c := mul_le_mul_of_nonneg_left (by omega) hp.le
          have := T.p_le_q
          rw [mul_comm] at hM
          omega
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0.le
        refine ⟨n, AddSubgroup.subset_closure ⟨n, by omega, ?_, by simp⟩, hc.symm⟩
        simp only [hA]
        rwa [mul_comm, ← hc]
      have h1 := (AddSubgroup.closure_le _).2 hsupp
      rw [T.x_zero_gen, AddSubgroup.zmultiples_le] at h1
      obtain ⟨t, ht, ht1⟩ := h1
      have ht' : t = 1 := by
        change p * t = p at ht1
        exact mul_left_cancel₀ hp.ne' (ht1.trans (mul_one p).symm)
      have h2 : (1 : ZMod M) ∈ AddSubgroup.closure S := by
        have := ht
        rw [ht'] at this
        simpa using this
      rw [eq_top_iff]
      intro z _
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
      rw [show ((m : ℤ) : ZMod M) = m • (1 : ZMod M) by simp]
      exact (AddSubgroup.closure S).zsmul_mem h2 m
  -- the class `d ℤ`
  have hzero : ∀ i, d ∣ i → 0 ≤ i → i + p ≤ N → i + p ≤ N + H - r → y r (i + p) = y r i := by
    intro i hdi hi0 hiN hiH
    by_cases hpi : p ∣ i
    swap
    · exact hperoff i hdi hpi hi0 hiN hiH
    obtain ⟨c, hc⟩ := hpi
    have hc0 : 0 ≤ c := by
      by_contra h
      have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
    have hnM : n + 1 ≤ M := by
      by_contra h
      have : p * (M : ℤ) ≤ p * n := mul_le_mul_of_nonneg_left (by omega) hp.le
      rw [mul_comm] at hM
      omega
    have e1 : i = (n : ℤ) * p := by rw [hc, mul_comm]
    have e2 : i + p = ((n + 1 : ℕ) : ℤ) * p := by
      push_cast
      rw [add_mul, one_mul, e1]
    have h0 := hWz n (by omega)
    simp only [hW, ← e1, sub_eq_zero] at h0
    rcases lt_or_eq_of_le hnM with h | h
    · have h1 := hWz (n + 1) h
      simp only [hW, ← e2, sub_eq_zero] at h1
      rw [h1, h0]
    have hiN' : i + p = N := by rw [e2, h, hM]
    have hrH' : (r : ℤ) < H := by
      refine lt_of_le_of_ne (by omega) fun e => hrH ?_
      rw [e, sub_self]
      exact dvd_zero d
    have z1 : y r (i + p) = 0 := by
      by_contra hne
      have := (T.y_supp _ _ hne).2.2.1
      omega
    have z2 : y r 0 = 0 := by
      by_contra hne
      have := (T.y_supp _ _ hne).2.1
      omega
    rw [z1, h0, z2]
  -- the three kinds of classes
  by_cases hdi : d ∣ i
  · exact hzero i hdi hi0 hiN hiH
  by_cases hdi' : d ∣ H - r - i
  swap
  · exact hreg i hdi hdi' hi0 hiN hiH
  have hge : H - r ≤ i := by
    by_contra h
    have := Int.le_of_dvd (by omega) hdi'
    omega
  have h := hzero (N + H - r - i - p) (by
    have := (hdi'.add hdN).sub T.d_dvd
    rwa [show H - r - i + N - p = N + H - r - i - p by ring] at this) (by omega) (by omega)
    (by omega)
  rw [show N + H - (r : ℤ) - i - p + p = N + H - r - i by ring, T.y_odd,
    show N + H - (r : ℤ) - i - p = N + H - r - (i + p) by ring, T.y_odd, neg_inj] at h
  exact h.symm

omit [CharZero K] in
/-- `q ≠ p` means `q ≥ 2 p`. -/
theorem _root_.SkewExistenceAyb.Top.TopData.two_mul_le
    (T : TopData N p d H q G x y) (hqp : q ≠ p) : 2 * p ≤ q := by
  have hp := T.p_pos
  have hpq := T.p_le_q
  obtain ⟨c, hc⟩ := T.p_dvd_q
  have : 1 < c := by
    by_contra h
    have : p * c ≤ p * 1 := mul_le_mul_of_nonneg_left (by omega) hp.le
    omega
  have : p * 2 ≤ p * c := mul_le_mul_of_nonneg_left (by omega) hp.le
  omega

/-- The regular period at a later first site. -/
theorem yRegular_later (T : TopLists N p d H q G x y) (hqp : q ≠ p) {r : ℕ} (hr0 : 0 < r)
    (hrp : (r : ℤ) < p) (hreg : XRegular d x r) (hx : ∀ u, 0 < u → u < r → XGrid N p d q x u)
    (hy : ∀ u, 0 < u → u < r → YSingular N p d H q y u)
    (hyr : ∀ u, 0 < u → u < r → YRegular N p d H y u) : YRegular N p d H y r := by
  intro i hi1 hi2 hi0 hiN hiH
  have hd := T.d_pos
  have hp := T.p_pos
  have hfive := T.five
  have hroom := T.room
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdp : d ≤ p := Int.le_of_dvd hp T.d_dvd
  have h2p := T.two_mul_le hqp
  obtain ⟨np, hnp⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, by omega⟩
  obtain ⟨nq, hnq⟩ : ∃ n : ℕ, (n : ℤ) = q := ⟨q.toNat, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ n : ℕ, (n : ℤ) = d := ⟨d.toNat, by omega⟩
  have : NeZero np := ⟨by omega⟩
  have : NeZero nq := ⟨by omega⟩
  have hpq : np ∣ nq := by
    rw [← Int.natCast_dvd_natCast, hnp, hnq]
    exact T.p_dvd_q
  have hdnp : nd ∣ np := by
    rw [← Int.natCast_dvd_natCast, hnd, hnp]
    exact T.d_dvd
  set π := ZMod.castHom hdnp (ZMod nd) with hπ
  -- regular positions at a grade are stable under multiples of the period
  have hstab : ∀ (v : ℕ) (n : ℤ), p ∣ n → ∀ j m : ℤ,
      (¬d ∣ j + m * n ∧ ¬d ∣ H - v - (j + m * n)) ↔ (¬d ∣ j ∧ ¬d ∣ H - v - j) := by
    intro v n hn j m
    have h1 : d ∣ m * n := (T.d_dvd.trans hn).mul_left m
    rw [dvd_add_left h1, show H - (v : ℤ) - (j + m * n) = H - v - j - m * n by ring,
      dvd_sub_left h1]
  have hlag : ∀ j, (¬d ∣ j ∧ ¬d ∣ H - r - j) → 0 ≤ j → j + q ≤ N → j + q ≤ N + H - r →
      y r (j + q) = y r j := fun j hj h0 h1 h2 =>
    T.yRegular_lag hr0 hrp hreg hx hy hj.1 hj.2 h0 h1 h2
  have hper : ∀ v : ℕ, v ≤ r → 0 < v → ∀ j, ¬d ∣ j → ¬d ∣ H - v - j → 0 ≤ j → j + nq ≤ N →
      j + nq ≤ N + H - v → y v (j + nq) = y v j := by
    intro v hv hv0 j h1 h2 h0 hN hH
    rw [hnq] at hN hH ⊢
    rcases lt_or_eq_of_le hv with hv | rfl
    · obtain ⟨c, hc⟩ := T.p_dvd_q
      have hc0 : 0 ≤ c := by
        by_contra h
        have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
        have := T.p_le_q
        omega
      have e : ((c.toNat : ℕ) : ℤ) * p = q := by rw [Int.toNat_of_nonneg hc0, mul_comm, ← hc]
      have := T.y_add_mul (hyr v hv0 hv) h1 h2 h0 c.toNat (by omega) (by omega)
      rwa [e] at this
    · exact hlag j ⟨h1, h2⟩ h0 hN hH
  have hemodq : ∀ m, ¬d ∣ m → ¬d ∣ H - r - m → 0 ≤ m → m ≤ N → m ≤ N + H - r →
      y r m = y r (m % q) := fun m h1 h2 h0 h3 h4 =>
    TopData.y_emod (N := N) (H := H) (y := y) (v := r) (n := q) (by omega)
      (fun j => ¬d ∣ j ∧ ¬d ∣ H - r - j) (hstab r q T.p_dvd_q) hlag ⟨h1, h2⟩ h0 h3 h4
  set Z : ℕ → ZMod np → K := fun v w => y v w.val with hZ
  have hread : ∀ u : ℕ, 0 < u → u < r → ∀ m, ¬d ∣ m → ¬d ∣ H - ((r - u : ℕ) : ℤ) - m → 0 ≤ m →
      m ≤ N → m ≤ N + H - ((r - u : ℕ) : ℤ) → y (r - u) m = Z (r - u) (m : ZMod np) := by
    intro u hu0 hur m h1 h2 h0 h3 h4
    have := TopData.y_emod (N := N) (H := H) (y := y) (v := r - u) (n := p) hp
      (fun j => ¬d ∣ j ∧ ¬d ∣ H - ((r - u : ℕ) : ℤ) - j) (hstab (r - u) p dvd_rfl)
      (fun j hj a b c => hyr (r - u) (by omega) (by omega) j hj.1 hj.2 a b c) ⟨h1, h2⟩ h0 h3 h4
    rw [this]
    simp only [hZ]
    rw [ZMod.val_intCast, hnp]
  set Q : ℤ → ZMod np → K := fun c w => ∑ u ∈ Ico 1 r,
    x u c * (Z (r - u) w - Z (r - u) (w + ((u : ℤ) : ZMod np))) with hQ
  set Y : ZMod nq → K := fun z => y r z.val with hY
  have hYm : ∀ m, ¬d ∣ m → ¬d ∣ H - r - m → 0 ≤ m → m ≤ N → m ≤ N + H - r →
      y r m = Y (m : ZMod nq) := by
    intro m h1 h2 h0 h3 h4
    rw [hemodq m h1 h2 h0 h3 h4]
    simp only [hY]
    rw [ZMod.val_intCast, hnq]
  have hcast : ∀ m : ℤ, (π (m : ZMod np) ≠ 0 ∧ π (m : ZMod np) ≠ ((H - r : ℤ) : ZMod nd)) ↔
      (¬d ∣ m ∧ ¬d ∣ H - r - m) := fun m => by
    rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Ne,
      ZMod.intCast_eq_intCast_iff_dvd_sub, hnd]
  have hcyc : ∀ z : ZMod nq, π (ZMod.castHom hpq (ZMod np) z) ≠ 0 ∧
      π (ZMod.castHom hpq (ZMod np) z) ≠ ((H - r : ℤ) : ZMod nd) → Y (z + p) = Y z := by
    intro z hz
    refine T.cycle_period hnp hnq hpq (fun w => π w ≠ 0 ∧ π w ≠ ((H - r : ℤ) : ZMod nd)) Y Q
      (fun a ha1 ha2 ha3 z hz => ?_) hz
    have hpa := T.x_zero a ha3
    have hda := T.d_dvd.trans hpa
    have haq : a ≤ N - q - p := by
      obtain ⟨c, hc⟩ := (T.p_dvd_N.sub T.p_dvd_q).sub hpa
      have : 0 < c := by
        by_contra h
        have : p * c ≤ p * 0 := mul_le_mul_of_nonneg_left (by omega) hp.le
        omega
      have : p * 1 ≤ p * c := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    set j : ℤ := (z.val : ℤ) with hj
    have hjz : (j : ZMod nq) = z := by rw [hj, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hjp : (ZMod.castHom hpq (ZMod np) z) = (j : ZMod np) := by rw [← hjz, map_intCast]
    have hjq : j < q := by
      have := z.val_lt
      omega
    rw [hjp] at hz ⊢
    obtain ⟨hj1, hj2⟩ := (hcast j).1 hz
    have hk : ¬d ∣ N + H - r - a - j := fun e => hj2 (by
      have := (e.add hda).sub (T.d_dvd.trans T.p_dvd_N)
      rwa [show N + H - r - a - j + a - N = H - r - j by ring] at this)
    have hm := T.mixed hr0 hrp.le hreg hx hda hj1 hk (by omega) (by omega) (by omega) (by omega)
      (k := N + H - r - a - j) (by omega) (by omega) (by ring)
    have hcap : ∀ b b', capTerm p q x y r b b' = 0 := fun b b' =>
      ite_eq_right fun h => hqp h.1
    have hav := T.average hqp hr0 hrp hreg hx nq (hnq ▸ T.d_dvd.trans T.p_dvd_q) hper hda
      (by omega) (by omega) j
    rw [hcap, hcap, hav, add_zero, add_zero, add_zero] at hm
    have h1 : y r j = Y z := by
      rw [← hjz]
      exact hYm j hj1 hj2 (by omega) (by omega) (by omega)
    have h2 : y r (j + a) = Y (z + a) := by
      rw [← hjz, ← Int.cast_add]
      refine hYm _ (fun c => hj1 ?_) (fun c => hj2 ?_) (by omega) (by omega) (by omega)
      · have := c.sub hda
        rwa [add_sub_cancel_right] at this
      · have := c.add hda
        rwa [show H - (r : ℤ) - (j + a) + a = H - r - j by ring] at this
    have h3 : ∑ u ∈ Ico 1 r, x u a * diff y (r - u) j (a + u) = Q a (j : ZMod np) := by
      refine sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      by_cases hxu : x u a = 0
      · rw [hxu, zero_mul, zero_mul]
      have hdu : d ∣ (u : ℤ) := by
        rcases hx u (by omega) hu.2 a hxu with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h hqp
      have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
      have r1 : ¬d ∣ H - ((r - u : ℕ) : ℤ) - j := fun e => hj2 (by
        have := e.sub hdu
        rwa [show H - ((r - u : ℕ) : ℤ) - j - u = H - r - j by omega] at this)
      have r2 : ¬d ∣ j + (a + u) := fun c => hj1 (by
        have := c.sub (hda.add hdu)
        rwa [add_sub_cancel_right] at this)
      have r3 : ¬d ∣ H - ((r - u : ℕ) : ℤ) - (j + (a + u)) := fun e => hj2 (by
        have := e.add hda
        rwa [show H - ((r - u : ℕ) : ℤ) - (j + (a + u)) + a = H - r - j by omega] at this)
      have e : ((j + (a + u) : ℤ) : ZMod np) = (j : ZMod np) + ((u : ℤ) : ZMod np) := by
        have : (a : ZMod np) = 0 := by rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, hnp]
        rw [Int.cast_add, Int.cast_add, this, zero_add]
      rw [diff, hread u (by omega) hu.2 j hj1 r1 (by omega) (by omega) (by omega),
        hread u (by omega) hu.2 (j + (a + u)) r2 r3 (by omega) (by omega) (by omega), e]
    rw [diff, h1, h2, h3] at hm
    exact hm
  have hPi : (¬d ∣ i ∧ ¬d ∣ H - r - i) := ⟨hi1, hi2⟩
  have hPip := (hstab r p dvd_rfl i 1).2 hPi
  rw [one_mul] at hPip
  rw [hYm i hi1 hi2 hi0 (by omega) (by omega),
    hYm _ hPip.1 hPip.2 (by omega) hiN hiH, Int.cast_add]
  refine hcyc _ ?_
  rw [map_intCast]
  exact (hcast i).2 hPi

/-- The gridding at a later first site, including the exterior positions. -/
theorem xGrid_later (T : TopLists N p d H q G x y) (hqp : q ≠ p) {r : ℕ} (hr0 : 0 < r)
    (hrp : (r : ℤ) < p) (hreg : XRegular d x r) (hx : ∀ u, 0 < u → u < r → XGrid N p d q x u)
    (hyr : ∀ u : ℕ, 0 < u → u ≤ r → YRegular N p d H y u) : XGrid N p d q x r := by
  intro i hi
  have hd := T.d_pos
  have hp := T.p_pos
  have hHd := T.H_lt
  have hdp : d ≤ p := Int.le_of_dvd hp T.d_dvd
  have h2p := T.two_mul_le hqp
  obtain ⟨np, hnp⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, by omega⟩
  have : NeZero np := ⟨by omega⟩
  have hzero : ∀ a, d ∣ a → ¬d ∣ (r : ℤ) → x r a = 0 := by
    intro a hda hdr
    by_contra h
    have hs := T.x_supp r a h
    obtain ⟨c, -, -, hc⟩ := T.exists_change hdr
    have := T.average hqp hr0 hrp hreg hx np (hnp ▸ T.d_dvd) (fun v hv hv0 j h1 h2 h0 hN hH => by
      rw [hnp] at hN hH ⊢
      exact hyr v hv0 hv j h1 h2 h0 hN hH) hda (by omega) (by omega) c
    exact (mul_eq_zero.1 this).elim h (sub_ne_zero.2 hc)
  refine Or.inl ?_
  by_cases hdi : d ∣ i
  · exact ⟨hdi, by_contra fun c => hi (hzero i hdi c)⟩
  by_cases hdir : d ∣ i + r
  swap
  · exact absurd (hreg i hdi hdir) hi
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hda : d ∣ N - r - i := by
    have := hdN.sub hdir
    rwa [show N - (i + r) = N - r - i by ring] at this
  have hdr : d ∣ (r : ℤ) := by
    by_contra c
    have := hzero _ hda c
    rw [T.x_odd, neg_eq_zero] at this
    exact hi this
  refine ⟨?_, hdr⟩
  have := hdir.sub hdr
  rwa [add_sub_cancel_right] at this

/-- **The regular induction at a later first site** (`q ≠ p`): the three assertions of
`sec:top` at every grade `0 < r < p`. -/
theorem later_induction (T : TopLists N p d H q G x y) (hqp : q ≠ p) :
    ∀ r : ℕ, 0 < r → (r : ℤ) < p →
      XRegular d x r ∧ YRegular N p d H y r ∧ XGrid N p d q x r ∧ YSingular N p d H q y r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr0 hrp
    have IH : ∀ u, 0 < u → u < r →
        XRegular d x u ∧ YRegular N p d H y u ∧ XGrid N p d q x u ∧ YSingular N p d H q y u :=
      fun u hu0 hur => ih u hur hu0 (by omega)
    have hx : ∀ u, 0 < u → u < r → XGrid N p d q x u := fun u h0 h => (IH u h0 h).2.2.1
    have hy : ∀ u, 0 < u → u < r → YSingular N p d H q y u := fun u h0 h => (IH u h0 h).2.2.2
    have hyr : ∀ u, 0 < u → u < r → YRegular N p d H y u := fun u h0 h => (IH u h0 h).2.1
    have h1 : XRegular d x r := T.xRegular hr0 hrp.le hyr hx
    have h2 : YRegular N p d H y r := T.yRegular_later hqp hr0 hrp h1 hx hy hyr
    have h3 : XGrid N p d q x r := T.xGrid_later hqp hr0 hrp h1 hx fun u h0 h => by
      rcases lt_or_eq_of_le h with h | rfl
      · exact hyr u h0 h
      · exact h2
    refine ⟨h1, h2, h3, T.ySingular_later hqp hr0 hrp (fun u h0 h => ?_) hy h2⟩
    rcases lt_or_eq_of_le h with h | rfl
    · exact hx u h0 h
    · exact h3

/-- The regular vanishing also at the grade `p`, at a later first site. -/
theorem xRegular_at_p (T : TopLists N p d H q G x y) (hqp : q ≠ p) {r : ℕ} (hr : (r : ℤ) = p) :
    XRegular d x r := by
  have hp := T.p_pos
  exact T.xRegular (by omega) hr.le
    (fun u h0 h => (T.later_induction hqp u h0 (by omega)).2.1)
    (fun u h0 h => (T.later_induction hqp u h0 (by omega)).2.2.1)

end TopLists

end SkewExistenceAyb.Top
