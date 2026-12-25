/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.OneSubslot

/-!
# `subsec:relocation`: the case of a common divisor `g >= 2`

The relocation claim when neither pitch divides the other and `gcd f e >= 2`, from the first
property of the two words and the strict height test of their outers, taken as data.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

private abbrev sc (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

/-- The data of an oriented word at pitch `f` with variable slots `v1`, `v2`: the first property
and the outer of the two variable strings. -/
structure PitchData (C : Diagram) (f : ℕ) (v1 v2 : Label × ℕ) : Prop where
  ne : v1 ≠ v2
  lt1 : v1.2 < f
  lt2 : v2.2 < f
  three : 3 * f ≤ span C
  const : ∀ l, ∀ i ≤ span C, ∀ j ≤ span C, i % f = j % f → (l, i % f) ≠ v1 → (l, i % f) ≠ v2 →
    sc C l i = sc C l j
  two : ∀ v, v = v1 ∨ v = v2 → ∀ z : ℤ, z = 0 ∨ z = 1 → ∃ i ≤ span C, ∃ j ≤ span C, i ≠ j ∧
    i % f = v.2 ∧ j % f = v.2 ∧ sc C v.1 i = z ∧ sc C v.1 j = z
  head : ∀ v, v = v1 ∨ v = v2 → sc C v.1 v.2 = 1
  tail : ∀ v, v = v1 ∨ v = v2 → sc C v.1 (span C / f * f + v.2) = 0
  strict : ∀ j < span C / f, 0 < ∑ i ∈ range (j + 1),
    (sc C v1.1 (i * f + v1.2) + sc C v2.1 (i * f + v2.2) - 1)
  closed : ∑ i ∈ range (span C / f + 1),
    (sc C v1.1 (i * f + v1.2) + sc C v2.1 (i * f + v2.2) - 1) = 0
  le1 : v1.2 ≤ span C % f
  le2 : v2.2 ≤ span C % f

/-- Two strings whose minority values sit a half-pitch apart cannot be the two variable strings of
an outer. -/
private theorem no_outer {M t : ℕ} (ht : 3 ≤ t) {s1 s2 : ℕ → ℤ}
    (strict : ∀ j < M, 0 < ∑ i ∈ range (j + 1), (s1 i + s2 i - 1))
    (closed : ∑ i ∈ range (M + 1), (s1 i + s2 i - 1) = 0)
    (h1 : s1 0 = 1) (h2 : s2 0 = 1)
    (sh : ∀ s : ℕ → ℤ, s = s1 ∨ s = s2 →
      (∀ j ≤ M, s j = if j = 0 ∨ j = t then 1 else 0) ∧ t ≤ M ∧ M < 2 * t ∨
      (∀ j ≤ M, s j = if j = M - t ∨ j = M then 0 else 1) ∧ t ≤ M ∧ M < 2 * t) : False := by
  have sum_pair_ite : ∀ (n p q : ℕ), p ≠ q → p < n → q < n →
      ∑ i ∈ range n, (if i = p ∨ i = q then (1 : ℤ) else 0) = 2 := by
    intro n p q hpq hp hq
    rw [sum_boole]
    have : (range n).filter (fun i => i = p ∨ i = q) = {p, q} := by
      ext x
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      omega
    rw [this, card_pair hpq]; rfl
  rcases sh s1 (Or.inl rfl) with ⟨a1, tM, Mt⟩ | ⟨a1, tM, Mt⟩ <;>
    rcases sh s2 (Or.inr rfl) with ⟨a2, -, -⟩ | ⟨a2, -, -⟩
  · have := strict 1 (by omega)
    rw [sum_range_succ, sum_range_one, h1, h2, a1 1 (by omega), a2 1 (by omega),
      ite_eq_right (by omega)] at this
    omega
  · have zM : M - t ≠ 0 := by
      intro h
      have := a2 0 (by omega)
      rw [h2, ite_eq_left (Or.inl h.symm)] at this
      exact one_ne_zero this
    have := strict (M - t) (by omega)
    have e : ∑ i ∈ range (M - t + 1), (s1 i + s2 i - 1) = 0 := by
      have each : ∀ i ∈ range (M - t + 1),
          s1 i + s2 i - 1 = (if i = 0 then (1 : ℤ) else 0) - (if i = M - t then 1 else 0) := by
        intro i hi
        have := mem_range.mp hi
        rw [a1 i (by omega), a2 i (by omega)]
        have e1 : (i = 0 ∨ i = t) ↔ i = 0 := by omega
        have e2 : (i = M - t ∨ i = M) ↔ i = M - t := by omega
        simp only [e1, e2]
        split_ifs <;> ring
      rw [sum_congr rfl each, sum_sub_distrib, sum_ite_eq', sum_ite_eq',
        ite_eq_left (mem_range.mpr (by omega)), ite_eq_left (mem_range.mpr (by omega))]
      ring
    omega
  · have zM : M - t ≠ 0 := by
      intro h
      have := a1 0 (by omega)
      rw [h1, ite_eq_left (Or.inl h.symm)] at this
      exact one_ne_zero this
    have := strict (M - t) (by omega)
    have e : ∑ i ∈ range (M - t + 1), (s1 i + s2 i - 1) = 0 := by
      have each : ∀ i ∈ range (M - t + 1),
          s1 i + s2 i - 1 = (if i = 0 then (1 : ℤ) else 0) - (if i = M - t then 1 else 0) := by
        intro i hi
        have := mem_range.mp hi
        rw [a1 i (by omega), a2 i (by omega)]
        have e1 : (i = 0 ∨ i = t) ↔ i = 0 := by omega
        have e2 : (i = M - t ∨ i = M) ↔ i = M - t := by omega
        simp only [e1, e2]
        split_ifs <;> ring
      rw [sum_congr rfl each, sum_sub_distrib, sum_ite_eq', sum_ite_eq',
        ite_eq_left (mem_range.mpr (by omega)), ite_eq_left (mem_range.mpr (by omega))]
      ring
    omega
  · have zM : M - t ≠ 0 := by
      intro h
      have := a1 0 (by omega)
      rw [h1, ite_eq_left (Or.inl h.symm)] at this
      exact one_ne_zero this
    by_cases h1t : M - t = 1
    · have := a1 1 (by omega)
      rw [ite_eq_left (Or.inl h1t.symm)] at this
      have b := a2 1 (by omega)
      rw [ite_eq_left (Or.inl h1t.symm)] at b
      have := strict 1 (by omega)
      rw [sum_range_succ, sum_range_one, h1, h2] at this
      omega
    · have := a1 0 (by omega)
      have s := strict (M - t) (by omega)
      have e : ∑ i ∈ range (M - t + 1), (s1 i + s2 i - 1) = (M - t + 1 : ℕ) - 2 := by
        have each : ∀ i ∈ range (M - t + 1),
            s1 i + s2 i - 1 = 1 - 2 * (if i = M - t then (1 : ℤ) else 0) := by
          intro i hi
          have := mem_range.mp hi
          rw [a1 i (by omega), a2 i (by omega)]
          have e2 : (i = M - t ∨ i = M) ↔ i = M - t := by omega
          simp only [e2]
          split_ifs <;> ring
        rw [sum_congr rfl each, sum_sub_distrib, ← mul_sum, sum_ite_eq',
          ite_eq_left (mem_range.mpr (by omega)), sum_const, card_range]
        simp
      have total : ∑ i ∈ range (M + 1), (s1 i + s2 i - 1) = (M : ℤ) - 3 := by
        have each : ∀ i ∈ range (M + 1), s1 i + s2 i - 1
            = 1 - 2 * (if i = M - t then (1 : ℤ) else 0) - 2 * (if i = M then 1 else 0) := by
          intro i hi
          have := mem_range.mp hi
          rw [a1 i (by omega), a2 i (by omega)]
          by_cases p : i = M - t
          · rw [ite_eq_left (Or.inl p), ite_eq_left p, ite_eq_right (by omega)]; ring
          by_cases q : i = M
          · rw [ite_eq_left (Or.inr q), ite_eq_right p, ite_eq_left q]; ring
          rw [ite_eq_right (not_or.mpr ⟨p, q⟩), ite_eq_right p, ite_eq_right q]; ring
        rw [sum_congr rfl each, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
          sum_ite_eq', sum_ite_eq', ite_eq_left (mem_range.mpr (by omega)),
          ite_eq_left (mem_range.mpr (by omega)), sum_const, card_range]
        simp; ring
      omega

/-- **The relocation claim for a common divisor `g >= 2`.** -/
theorem relocation_of_gcd {C C' : Diagram} (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (hs : span C' = span C) {f e g : ℕ} (hg : g = Nat.gcd f e) (hg2 : 2 ≤ g) (hfe : ¬ f ∣ e)
    (hef : ¬ e ∣ f) {v1 v2 w1 w2 : Label × ℕ} (d : PitchData C f v1 v2)
    (d' : PitchData C' e w1 w2) {x y : Label × ℕ} (h1 : losses C C' ⊆ {x})
    (h2 : losses C' C ⊆ {y}) : CommonTemplate g C C' := by
  set L := span C with hL
  set s := f / g with hsdef
  set t := e / g with htdef
  have hfs : f = g * s := (Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_left f e)).symm
  have het : e = g * t := (Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_right f e)).symm
  have hco : Nat.Coprime s t := by
    rw [hsdef, htdef, hg]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hg]; omega)
  have f0 : f ≠ 0 := by have := d.lt1; omega
  have e0 : e ≠ 0 := by have := d'.lt1; omega
  have s2 : 2 ≤ s := by
    have n0 : s ≠ 0 := fun h => f0 (hfs.trans (by rw [h, Nat.mul_zero]))
    have n1 : s ≠ 1 := fun h => by
      have e1 : f = g := hfs.trans (by rw [h, Nat.mul_one])
      exact hfe (e1 ▸ hg ▸ Nat.gcd_dvd_right f e)
    clear_value s
    omega
  have t2 : 2 ≤ t := by
    have n0 : t ≠ 0 := fun h => e0 (het.trans (by rw [h, Nat.mul_zero]))
    have n1 : t ≠ 1 := fun h => by
      have e1 : e = g := het.trans (by rw [h, Nat.mul_one])
      exact hef (e1 ▸ hg ▸ Nat.gcd_dvd_left f e)
    clear_value t
    omega
  have g0 : 0 < g := by omega
  -- the sites of a `g`-slot
  set len : ℕ → ℕ := fun ρ => (L - ρ) / g + 1 with hlen
  have gL : 3 * f ≤ L := d.three
  have gL' : 3 * e ≤ L := hs ▸ d'.three
  have gf : g ≤ f := by rw [hfs]; exact Nat.le_mul_of_pos_right g (by omega)
  have site : ∀ ρ < g, ∀ k, k < len ρ ↔ ρ + g * k ≤ L := by
    intro ρ hρ k
    have : ρ ≤ L := by omega
    rw [hlen]
    change k < (L - ρ) / g + 1 ↔ _
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le g0, Nat.mul_comm]
    omega
  have long : ∀ ρ < g, ∀ m, g * m + g ≤ L → m < len ρ := fun ρ hρ m hm =>
    (site ρ hρ m).mpr (by omega)
  have sl : ∀ ρ < g, 3 * s ≤ len ρ ∧ 3 * t ≤ len ρ := by
    intro ρ hρ
    have key : ∀ u, 2 ≤ u → 3 * (g * u) ≤ L → 3 * u ≤ len ρ := by
      intro u hu h
      have : 3 * u - 1 < len ρ := long ρ hρ _ (by
        have e1 : g * (3 * u - 1) + g = 3 * (g * u) := by
          rw [← Nat.mul_succ, show (3 * u - 1).succ = 3 * u by omega]; ring
        omega)
      omega
    exact ⟨key s s2 (hfs ▸ gL), key t t2 (het ▸ gL')⟩
  have modg : ∀ ρ < g, ∀ k, (ρ + g * k) % g = ρ := fun ρ hρ k => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  -- the residues modulo a multiple of `g` along a slot
  have modm : ∀ (u ρ : ℕ), ρ < g → 0 < u → ∀ k, (ρ + g * k) % (g * u) = ρ + g * (k % u) := by
    intro u ρ hρ hu k
    have lt : ρ + g * (k % u) < g * u := by
      have := Nat.mod_lt k hu
      have : g * (k % u) + g ≤ g * u := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left g this
      omega
    have e1 : ρ + g * k = ρ + g * (k % u) + g * u * (k / u) := by
      have := Nat.mod_add_div k u
      calc ρ + g * k = ρ + g * (k % u + u * (k / u)) := by rw [this]
        _ = _ := by ring
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  -- a labeled `g`-slot on which the words are not one constant
  set Bad : Label × ℕ → Prop := fun σ => σ.2 < g ∧
    ¬ ∃ c : ℤ, ∀ i ≤ L, i % g = σ.2 → sc C σ.1 i = c ∧ sc C' σ.1 i = c with hBad
  classical
  set B : Finset (Label × ℕ) := (univ ×ˢ range g).filter Bad with hB
  have memB : ∀ σ, σ ∈ B ↔ Bad σ := by
    intro σ
    rw [hB, mem_filter, mem_product, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, h.1⟩, h⟩⟩
  suffices hcard : B.card ≤ 2 by
    refine ⟨hs.symm, B, hcard, fun l r hr hv => ?_⟩
    have : ∃ c : ℤ, ∀ i ≤ L, i % g = r → sc C l i = c ∧ sc C' l i = c := by
      by_contra h
      exact hv ((memB _).mpr ⟨hr, h⟩)
    obtain ⟨c, hc⟩ := this
    cases l
    · refine ⟨1 - c, fun i hi hir => ?_⟩
      have := hc i hi hir
      simp only [sc, SkewRestorationClock.Words.support] at this
      simp only [word]
      omega
    · refine ⟨c, fun i hi hir => ?_⟩
      have := hc i hi hir
      simp only [sc, SkewRestorationClock.Words.support] at this
      simp only [word]
      exact this
  by_contra hbig
  -- the number of variable subslots in a `g`-slot
  set slot : Label × ℕ → Label × ℕ := fun v => (v.1, v.2 % g) with hslot
  set cnt : Label × ℕ → ℕ := fun σ =>
    (({v1, v2} : Finset _).filter fun v => slot v = σ).card
      + (({w1, w2} : Finset _).filter fun v => slot v = σ).card with hcnt
  -- a fixed labeled class of `C` or of `C'` along a slot
  have perC : ∀ (E : Diagram) (p u : ℕ) (a1 a2 : Label × ℕ), PitchData E p a1 a2 → span E = L →
      p = g * u → 0 < u → ∀ (l : Label) (ρ : ℕ), ρ < g → ∀ k < len ρ, ∀ k' < len ρ,
      k % u = k' % u → (l, ρ + g * (k % u)) ≠ a1 → (l, ρ + g * (k % u)) ≠ a2 →
      sc E l (ρ + g * k) = sc E l (ρ + g * k') := by
    intro E p u a1 a2 dE hE hp hu l ρ hρ k hk k' hk' hkk n1 n2
    have m1 := modm u ρ hρ hu k
    have m2 := modm u ρ hρ hu k'
    rw [← hp] at m1 m2
    exact dE.const l _ (hE.symm ▸ (site ρ hρ k).mp hk) _ (hE.symm ▸ (site ρ hρ k').mp hk')
      (by rw [m1, m2, hkk]) (by rw [m1]; exact n1) (by rw [m1]; exact n2)
  have bin : ∀ (E : Diagram), IsConnectedSkew E → span E = L → ∀ l, ∀ i ≤ L,
      sc E l i = 0 ∨ sc E l i = 1 := fun E hE hsE l i hi =>
    support_binary (closedWord_wordX_wordY hE) l (hsE.symm ▸ hi)
  -- errors are the two losses
  have errs : ∀ l, ∀ i ≤ L, sc C l i ≠ sc C' l i → (l, i) = x ∨ (l, i) = y := by
    intro l i hi hne
    have a := bin C hC rfl l i hi
    have b := bin C' hC' hs l i hi
    rcases a with a | a
    · have b1 : sc C' l i = 1 := by omega
      have : (l, i) ∈ losses C' C := mem_losses.mpr ⟨by omega, b1, a⟩
      exact Or.inr (mem_singleton.mp (h2 this))
    · have b0 : sc C' l i = 0 := by omega
      have : (l, i) ∈ losses C C' := mem_losses.mpr ⟨by omega, a, b0⟩
      exact Or.inl (mem_singleton.mp (h1 this))
  -- a bad slot holds a variable subslot
  have cnt1 : ∀ σ ∈ B, 1 ≤ cnt σ := by
    intro σ hσ
    obtain ⟨hρ, hbad⟩ := (memB σ).mp hσ
    obtain ⟨l, ρ⟩ := σ
    by_contra h0
    have z : cnt (l, ρ) = 0 := by omega
    rw [hcnt] at z
    simp only [Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff, mem_insert,
      mem_singleton] at z
    have nv : ∀ (a : Label × ℕ) (u k : ℕ), 0 < u → slot a ≠ (l, ρ) → (l, ρ + g * (k % u)) ≠ a := by
      intro a u k _ h e'
      apply h
      rw [hslot, ← e']
      change (l, (ρ + g * (k % u)) % g) = (l, ρ)
      rw [modg ρ hρ]
    set a : ℕ → ℤ := fun k => sc C l (ρ + g * (k % s)) with ha
    set b : ℕ → ℤ := fun k => sc C' l (ρ + g * (k % t)) with hb
    have lt_len : ∀ k u, 2 ≤ u → 3 * u ≤ len ρ → k % u < len ρ := fun k u hu h => by
      have := Nat.mod_lt k (show 0 < u by omega)
      omega
    have ea : ∀ k < len ρ, a k = sc C l (ρ + g * k) := fun k hk =>
      perC C f s v1 v2 d rfl hfs (by omega) l ρ hρ _ (lt_len k s s2 (sl ρ hρ).1) k hk
        (Nat.mod_mod _ _) (by rw [Nat.mod_mod]; exact nv v1 s k (by omega) (z.1 (Or.inl rfl)))
        (by rw [Nat.mod_mod]; exact nv v2 s k (by omega) (z.1 (Or.inr rfl)))
    have eb : ∀ k < len ρ, b k = sc C' l (ρ + g * k) := fun k hk =>
      perC C' e t w1 w2 d' hs het (by omega) l ρ hρ _ (lt_len k t t2 (sl ρ hρ).2) k hk
        (Nat.mod_mod _ _) (by rw [Nat.mod_mod]; exact nv w1 t k (by omega) (z.2 (Or.inl rfl)))
        (by rw [Nat.mod_mod]; exact nv w2 t k (by omega) (z.2 (Or.inr rfl)))
    have binab : ∀ k, (a k = 0 ∨ a k = 1) ∧ (b k = 0 ∨ b k = 1) := fun k =>
      ⟨bin C hC rfl l _ ((site ρ hρ _).mp (lt_len k s s2 (sl ρ hρ).1)),
       bin C' hC' hs l _ ((site ρ hρ _).mp (lt_len k t t2 (sl ρ hρ).2))⟩
    -- the errors of each sign are unique
    have err1 : ∀ (z1 z2 : ℤ), z1 ≠ z2 → ∀ k < len ρ, a k = z1 → b k = z2 →
        (z1 = 1 → (l, ρ + g * k) = x) ∧ (z1 = 0 → (l, ρ + g * k) = y) := by
      intro z1 z2 hz k hk e1 e2
      rw [ea k hk] at e1
      rw [eb k hk] at e2
      have hi := (site ρ hρ k).mp hk
      have bb := bin C' hC' hs l _ hi
      constructor
      · intro h
        have : (l, ρ + g * k) ∈ losses C C' :=
          mem_losses.mpr ⟨by omega, e1.trans h, by change sc C' l _ = 0; omega⟩
        exact mem_singleton.mp (h1 this)
      · intro h
        have : (l, ρ + g * k) ∈ losses C' C :=
          mem_losses.mpr ⟨by omega, by change sc C' l _ = 1; omega, e1.trans h⟩
        exact mem_singleton.mp (h2 this)
    have pos : ∀ (z : Label × ℕ), ∃ p, ∀ k, (l, ρ + g * k) = z → k = p := by
      intro z
      refine ⟨(z.2 - ρ) / g, fun k h => ?_⟩
      have : ρ + g * k = z.2 := congrArg Prod.snd h
      rw [← this, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left k g0]
    obtain ⟨p, hp⟩ := pos x
    obtain ⟨q, hq⟩ := pos y
    have pa : Function.Periodic a s := fun k => by rw [ha]; simp only [Nat.add_mod_right]
    have pb : Function.Periodic b t := fun k => by rw [hb]; simp only [Nat.add_mod_right]
    obtain ⟨c, hc⟩ := eq_const_of_two_periods s2 t2 hco (sl ρ hρ).1 (sl ρ hρ).2
      (fun k => (binab k).1) (fun k => (binab k).2) pa pb (p := p) (q := q)
      (fun k hk e1 e2 => hp k ((err1 1 0 one_ne_zero k hk e1 e2).1 rfl))
      (fun k hk e1 e2 => hq k ((err1 0 1 zero_ne_one k hk e1 e2).2 rfl))
    refine hbad ⟨c, fun i hi hir => ?_⟩
    have hik : ρ + g * (i / g) = i := by
      have := Nat.mod_add_div i g
      rwa [show i % g = ρ from hir] at this
    have hk : i / g < len ρ := (site ρ hρ _).mpr (by omega)
    have := hc _ hk
    rw [ea _ hk, eb _ hk, hik] at this
    exact this
  -- two bad slots have a single variable subslot
  have total : ∑ σ ∈ B, cnt σ ≤ 4 := by
    have key : ∀ T : Finset (Label × ℕ), T.card ≤ 2 →
        ∑ σ ∈ B, (T.filter fun v => slot v = σ).card ≤ 2 := by
      intro T hT
      have := card_eq_sum_card_fiberwise (s := T.filter fun v => slot v ∈ B) (t := B) (f := slot)
        (fun v hv => (mem_filter.mp hv).2)
      have e1 : ∑ σ ∈ B, (T.filter fun v => slot v = σ).card
          = (T.filter fun v => slot v ∈ B).card := by
        rw [this]
        refine sum_congr rfl fun σ hσ => ?_
        rw [filter_filter]
        refine congrArg card (filter_congr fun v _ => ?_)
        exact ⟨fun h => ⟨h ▸ hσ, h⟩, fun h => h.2⟩
      rw [e1]
      exact (card_filter_le _ _).trans hT
    rw [hcnt, sum_add_distrib]
    have a := key {v1, v2} card_le_two
    have b := key {w1, w2} card_le_two
    omega
  obtain ⟨σ1, m1, σ2, m2, h12, c1, c2⟩ : ∃ σ1 ∈ B, ∃ σ2 ∈ B, σ1 ≠ σ2 ∧ cnt σ1 = 1 ∧
      cnt σ2 = 1 := by
    have one : 1 < (B.filter fun σ => cnt σ = 1).card := by
      have split := sum_filter_add_sum_filter_not B (fun σ => cnt σ = 1) cnt
      have c := card_filter_add_card_filter_not (s := B) (fun σ => cnt σ = 1)
      have s1 : ∑ σ ∈ B.filter (fun σ => cnt σ = 1), cnt σ
          = (B.filter fun σ => cnt σ = 1).card := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun σ hσ => (mem_filter.mp hσ).2
      have s2' : 2 * (B.filter fun σ => ¬ cnt σ = 1).card
          ≤ ∑ σ ∈ B.filter (fun σ => ¬ cnt σ = 1), cnt σ := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun σ hσ => ?_
        have := mem_filter.mp hσ
        have := cnt1 σ this.1
        omega
      omega
    obtain ⟨σ1, h1', σ2, h2', hne⟩ := one_lt_card.mp one
    exact ⟨σ1, (mem_filter.mp h1').1, σ2, (mem_filter.mp h2').1, hne, (mem_filter.mp h1').2,
      (mem_filter.mp h2').2⟩
  -- the structure of a slot with one variable subslot, on the side `E` which carries it
  have struct : ∀ (E E' : Diagram), IsConnectedSkew E → IsConnectedSkew E' → span E = L →
      span E' = L → ∀ (p p' u u' : ℕ) (a1 a2 b1 b2 : Label × ℕ), PitchData E p a1 a2 →
      PitchData E' p' b1 b2 → p = g * u → p' = g * u' → 2 ≤ u → 2 ≤ u' → Nat.Coprime u u' →
      (∀ ρ < g, 3 * u ≤ len ρ) → (∀ ρ < g, 3 * u' ≤ len ρ) →
      ∀ (σ : Label × ℕ), σ.2 < g → ∀ v, v = a1 ∨ v = a2 → slot v = σ →
      (∀ v', v' = a1 ∨ v' = a2 → v' ≠ v → slot v' ≠ σ) → slot b1 ≠ σ → slot b2 ≠ σ →
      ∀ z : Label × ℕ, (∀ i ≤ L, i % g = σ.2 → sc E σ.1 i ≠ sc E' σ.1 i → (σ.1, i) = z) →
      u = 2 ∧ 3 ≤ u' ∧ z.1 = σ.1 ∧ z.2 ≤ L ∧ z.2 % g = σ.2 ∧
      sc E σ.1 z.2 ≠ sc E' σ.1 z.2 ∧ ∃ c : ℤ, (c = 0 ∨ c = 1) ∧
        ((∀ j ≤ L / p, sc E v.1 (j * p + v.2) = if j = 0 ∨ j = u' then 1 - c else c) ∧ c = 0 ∨
         (∀ j ≤ L / p, sc E v.1 (j * p + v.2) = if j = L / p - u' ∨ j = L / p then 0 else 1) ∧
          c = 1) ∧ u' ≤ L / p ∧ L / p < 2 * u' := by
    intro E E' hE hE' sE sE' p p' u u' a1 a2 b1 b2 dE dE' hp hp' hu hu' hcu lu lu' σ hσ v hv
      hvσ hother hb1 hb2 z herr
    obtain ⟨l, ρ⟩ := σ
    have vl : v.1 = l := congrArg Prod.fst hvσ
    have vg : v.2 % g = ρ := congrArg Prod.snd hvσ
    have vp : v.2 < p := by
      rcases hv with h | h <;> rw [h]
      exacts [dE.lt1, dE.lt2]
    set h := v.2 / g with hh
    have vform : v.2 = ρ + g * h := by rw [← vg]; exact (Nat.mod_add_div _ _).symm
    have hlu : h < u := by
      rw [hh, Nat.div_lt_iff_lt_mul g0, Nat.mul_comm, ← hp]; exact vp
    set a : ℕ → ℤ := fun k => sc E l (ρ + g * k) with ha
    set b : ℕ → ℤ := fun k => sc E' l (ρ + g * (k % u')) with hb
    have lt_len : ∀ k, k % u' < len ρ := fun k => by
      have := Nat.mod_lt k (show 0 < u' by omega)
      have := lu' ρ hσ
      omega
    have nvb : ∀ (c : Label × ℕ) (k : ℕ), slot c ≠ (l, ρ) → (l, ρ + g * k) ≠ c := by
      intro c k hc e'
      apply hc
      rw [hslot, ← e']
      change (l, (ρ + g * k) % g) = (l, ρ)
      rw [modg ρ hσ]
    have eb : ∀ k < len ρ, b k = sc E' l (ρ + g * k) := fun k hk =>
      perC E' p' u' b1 b2 dE' sE' hp' (by omega) l ρ hσ _ (lt_len k) k hk (Nat.mod_mod _ _)
        (by rw [Nat.mod_mod]; exact nvb b1 _ hb1) (by rw [Nat.mod_mod]; exact nvb b2 _ hb2)
    have nva : ∀ k, k % u ≠ h → (l, ρ + g * (k % u)) ≠ a1 ∧ (l, ρ + g * (k % u)) ≠ a2 := by
      intro k hk
      have key : ∀ c, c = a1 ∨ c = a2 → (l, ρ + g * (k % u)) ≠ c := by
        intro c hc e'
        by_cases hcv : c = v
        · have : ρ + g * (k % u) = ρ + g * h := by
            have := congrArg Prod.snd (e'.trans hcv)
            exact this.trans vform
          exact hk (Nat.eq_of_mul_eq_mul_left g0 (by omega))
        · exact hother c hc hcv (by
            rw [hslot, ← e']
            change (l, (ρ + g * (k % u)) % g) = (l, ρ)
            rw [modg ρ hσ])
      exact ⟨key a1 (Or.inl rfl), key a2 (Or.inr rfl)⟩
    have pa : ∀ k < len ρ, k % u ≠ h → a k = a (k % u) := fun k hk hkh => by
      have : k % u < len ρ := lt_of_le_of_lt (Nat.mod_le _ _) hk
      exact perC E p u a1 a2 dE sE hp (by omega) l ρ hσ k hk _ this (Nat.mod_mod _ _).symm
        (nva k hkh).1 (nva k hkh).2
    -- sites of the variable subslot
    have sub : ∀ i ≤ L, i % p = v.2 → i % g = ρ ∧ i / g % u = h ∧ i / g < len ρ ∧
        ρ + g * (i / g) = i := by
      intro i hi hip
      have ig : i % g = ρ := by
        rw [← Nat.mod_mod_of_dvd i (show g ∣ p from hp ▸ Dvd.intro u rfl), hip, vg]
      have e' : ρ + g * (i / g) = i := ig ▸ Nat.mod_add_div i g
      refine ⟨ig, ?_, (site ρ hσ _).mpr (by omega), e'⟩
      have m := modm u ρ hσ (by omega) (i / g)
      rw [e', ← hp, hip, vform] at m
      exact (Nat.eq_of_mul_eq_mul_left g0 (by omega)).symm
    have var : ∀ z : ℤ, z = 0 ∨ z = 1 → ∃ i < len ρ, ∃ j < len ρ, i ≠ j ∧ i % u = h ∧
        j % u = h ∧ a i = z ∧ a j = z := by
      intro zz hzz
      obtain ⟨i, hi, j, hj, hij, mi, mj, ei, ej⟩ := dE.two v hv zz hzz
      rw [sE] at hi hj
      obtain ⟨-, ui, li, ii⟩ := sub i hi mi
      obtain ⟨-, uj, lj, jj⟩ := sub j hj mj
      refine ⟨i / g, li, j / g, lj, fun e' => hij (by rw [← ii, ← jj, e']), ui, uj, ?_, ?_⟩
      · change sc E l (ρ + g * (i / g)) = zz
        rw [ii, ← vl]; exact ei
      · change sc E l (ρ + g * (j / g)) = zz
        rw [jj, ← vl]; exact ej
    have binb : ∀ k, b k = 0 ∨ b k = 1 := fun k =>
      bin E' hE' sE' l _ ((site ρ hσ _).mp (lt_len k))
    have pb : Function.Periodic b u' := fun k => by rw [hb]; simp only [Nat.add_mod_right]
    obtain ⟨ee, hee⟩ : ∃ ee, ∀ k < len ρ, a k ≠ b k → k = ee := by
      refine ⟨(z.2 - ρ) / g, fun k hk hne => ?_⟩
      rw [eb k hk] at hne
      have := herr _ ((site ρ hσ k).mp hk) (modg ρ hσ k) hne
      have : ρ + g * k = z.2 := congrArg Prod.snd this
      rw [← this, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left k g0]
    obtain ⟨u2, u'2, eel, aee, μ, c, μlt, cbin, bform, par, ee', μ2, short⟩ :=
      one_subslot hu hu' hcu (lu ρ hσ) (lu' ρ hσ) binb pa var pb hee
    have hz := herr _ ((site ρ hσ ee).mp eel) (modg ρ hσ ee) (by rw [← eb ee eel]; exact aee)
    have z1 : z.1 = l := (congrArg Prod.fst hz).symm
    have z2 : ρ + g * ee = z.2 := congrArg Prod.snd hz
    have u3 : 3 ≤ u' := by omega
    have p2 : p = g * 2 := by rw [hp, u2]
    set M := L / p with hM
    have h2 : h < 2 := by omega
    -- visits of the variable slot
    have visit : ∀ j, j * p + v.2 = ρ + g * (h + 2 * j) := fun j => by
      rw [vform, p2]; ring
    have vM : M * p + v.2 ≤ L := by
      have le : v.2 ≤ L % p := by
        rw [← sE]
        rcases hv with h | h <;> rw [h]
        exacts [dE.le1, dE.le2]
      calc M * p + v.2 ≤ M * p + L % p := Nat.add_le_add_left le _
        _ = L := by rw [hM]; exact Nat.div_add_mod' L p
    have inlen : ∀ j ≤ M, h + 2 * j < len ρ := by
      intro j hj
      refine (site ρ hσ _).mpr ?_
      have : j * p ≤ M * p := Nat.mul_le_mul_right p hj
      have := visit j
      omega
    have val : ∀ j ≤ M, sc E v.1 (j * p + v.2) = if (h + 2 * j) % u' = μ then 1 - c else c := by
      intro j hj
      have il := inlen j hj
      have ne' : h + 2 * j ≠ ee := by
        intro e'
        have todd : u' % 2 = 1 := by
          have := Nat.coprime_two_left.mp (u2 ▸ hcu)
          exact Nat.odd_iff.mp this
        omega
      have : a (h + 2 * j) = b (h + 2 * j) := by
        by_contra hne
        exact ne' (hee _ il hne)
      rw [visit, vl]
      change a (h + 2 * j) = _
      rw [this, bform]
    have todd : u' % 2 = 1 := by
      have := Nat.coprime_two_left.mp (u2 ▸ hcu)
      exact Nat.odd_iff.mp this
    have hμ : h ≤ μ := by omega
    set j0 := (μ - h) / 2 with hj0
    have μj : μ = h + 2 * j0 := by omega
    have j0M : j0 + u' ≤ M := by
      have le : (μ + 2 * u') < len ρ := μ2
      have bound : ρ + g * (μ + 2 * u') ≤ L := (site ρ hσ _).mp le
      have e' : h + 2 * (j0 + u') = μ + 2 * u' := by omega
      rw [← e', ← visit] at bound
      have : (j0 + u') * p < (M + 1) * p := by
        have m : M * p + L % p = L := by rw [hM]; exact Nat.div_add_mod' L p
        have := Nat.mod_lt L (show 0 < p by omega)
        have e2 : (M + 1) * p = M * p + p := by ring
        omega
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    have Mlt : M < j0 + u' + u' / 2 + 1 := by
      have il : h + 2 * M < μ + 3 * u' := lt_of_lt_of_le (inlen M le_rfl) short
      omega
    have jform : ∀ j ≤ M, ((h + 2 * j) % u' = μ ↔ j = j0 ∨ j = j0 + u') := by
      intro j hj
      constructor
      · intro hm
        have il := inlen j hj
        have d := Nat.mod_add_div (h + 2 * j) u'
        rw [hm] at d
        have q3 : (h + 2 * j) / u' < 3 := by
          have il' : h + 2 * j < μ + 3 * u' := lt_of_lt_of_le il short
          refine Nat.lt_of_mul_lt_mul_left (a := u') ?_
          rw [Nat.mul_comm u' 3]
          omega
        generalize (h + 2 * j) / u' = q at d q3
        have cases3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
        rcases cases3 with rfl | rfl | rfl <;> omega
      · rintro (rfl | rfl)
        · rw [← μj, Nat.mod_eq_of_lt μlt]
        · rw [show h + 2 * (j0 + u') = μ + 2 * u' by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt μlt]
    refine ⟨u2, u3, z1, z2 ▸ (site ρ hσ ee).mp eel, z2 ▸ modg ρ hσ ee, ?_, c, cbin, ?_,
      by omega, by omega⟩
    · rw [← z2]
      change a ee ≠ _
      rw [← eb ee eel]; exact aee
    have val' : ∀ j ≤ M, sc E v.1 (j * p + v.2) = if j = j0 ∨ j = j0 + u' then 1 - c else c := by
      intro j hj
      rw [val j hj]
      exact if_congr (jform j hj) rfl rfl
    have head : sc E v.1 (0 * p + v.2) = 1 := by
      rw [Nat.zero_mul, Nat.zero_add]; exact dE.head v hv
    have tail : sc E v.1 (M * p + v.2) = 0 := by
      have := dE.tail v hv
      rwa [sE] at this
    rcases cbin with rfl | rfl
    · refine Or.inl ⟨fun j hj => ?_, rfl⟩
      rw [val' 0 (Nat.zero_le _)] at head
      have z0 : j0 = 0 := by
        split at head <;> omega
      rw [val' j hj, z0, Nat.zero_add]
    · refine Or.inr ⟨fun j hj => ?_, rfl⟩
      rw [val' M le_rfl] at tail
      have zM : j0 + u' = M := by
        split at tail <;> omega
      rw [val' j hj, show j0 = M - u' by omega, show M - u' + u' = M by omega]
      norm_num
  -- the two strings of one side, both variable in different slots, contradict the outer
  have finish : ∀ (E : Diagram), span E = L → ∀ (p u' : ℕ) (a1 a2 : Label × ℕ),
      PitchData E p a1 a2 → 3 ≤ u' →
      (∀ v, v = a1 ∨ v = a2 → ∃ c : ℤ,
        ((∀ j ≤ L / p, sc E v.1 (j * p + v.2) = if j = 0 ∨ j = u' then 1 - c else c) ∧ c = 0 ∨
         (∀ j ≤ L / p, sc E v.1 (j * p + v.2) = if j = L / p - u' ∨ j = L / p then 0 else 1) ∧
          c = 1) ∧ u' ≤ L / p ∧ L / p < 2 * u') → False := by
    intro E sE p u' a1 a2 dE u3 str
    have st := dE.strict
    have cl := dE.closed
    rw [sE] at st cl
    refine no_outer (M := L / p) (t := u') u3
      (s1 := fun j => sc E a1.1 (j * p + a1.2)) (s2 := fun j => sc E a2.1 (j * p + a2.2))
      st cl (by simpa using dE.head a1 (Or.inl rfl)) (by simpa using dE.head a2 (Or.inr rfl)) ?_
    intro w hw
    have key : ∀ v, v = a1 ∨ v = a2 →
        (∀ j ≤ L / p, sc E v.1 (j * p + v.2) = if j = 0 ∨ j = u' then 1 else 0) ∧
            u' ≤ L / p ∧ L / p < 2 * u' ∨
          (∀ j ≤ L / p, sc E v.1 (j * p + v.2)
              = if j = L / p - u' ∨ j = L / p then 0 else 1) ∧ u' ≤ L / p ∧ L / p < 2 * u' := by
      intro v hv
      obtain ⟨c, h, h3, h4⟩ := str v hv
      rcases h with ⟨h, rfl⟩ | ⟨h, -⟩
      · exact Or.inl ⟨fun j hj => by rw [h j hj]; norm_num, h3, h4⟩
      · exact Or.inr ⟨h, h3, h4⟩
    rcases hw with rfl | rfl
    exacts [key a1 (Or.inl rfl), key a2 (Or.inr rfl)]
  -- each of the two slots has its own loss
  set ex : Label × ℕ := slot x with hex
  set ey : Label × ℕ := slot y with hey
  have noerr : ∀ σ : Label × ℕ, σ ≠ ex → σ ≠ ey → ∀ i ≤ L, i % g = σ.2 →
      sc C σ.1 i = sc C' σ.1 i := by
    intro σ nx ny i hi hig
    by_contra hne
    rcases errs σ.1 i hi hne with h | h
    · exact nx (by rw [hex, hslot, ← h]; exact Prod.ext rfl hig.symm)
    · exact ny (by rw [hey, hslot, ← h]; exact Prod.ext rfl hig.symm)
  -- the structure of a single-subslot slot with at most one error
  have app : ∀ σ ∈ B, cnt σ = 1 → ∀ z : Label × ℕ,
      (∀ i ≤ L, i % g = σ.2 → sc C σ.1 i ≠ sc C' σ.1 i → (σ.1, i) = z) →
      slot z = σ ∧
      ((s = 2 ∧ 3 ≤ t ∧ ∃ v, (v = v1 ∨ v = v2) ∧ slot v = σ ∧ ∃ c : ℤ,
          ((∀ j ≤ L / f, sc C v.1 (j * f + v.2) = if j = 0 ∨ j = t then 1 - c else c) ∧ c = 0 ∨
           (∀ j ≤ L / f, sc C v.1 (j * f + v.2) = if j = L / f - t ∨ j = L / f then 0 else 1) ∧
            c = 1) ∧ t ≤ L / f ∧ L / f < 2 * t) ∨
       (t = 2 ∧ 3 ≤ s ∧ ∃ v, (v = w1 ∨ v = w2) ∧ slot v = σ ∧ ∃ c : ℤ,
          ((∀ j ≤ L / e, sc C' v.1 (j * e + v.2) = if j = 0 ∨ j = s then 1 - c else c) ∧ c = 0 ∨
           (∀ j ≤ L / e, sc C' v.1 (j * e + v.2) = if j = L / e - s ∨ j = L / e then 0 else 1) ∧
            c = 1) ∧ s ≤ L / e ∧ L / e < 2 * s)) := by
    intro σ hσ hc z herr
    have hρ := ((memB σ).mp hσ).1
    have single : ∀ a1 a2 b1 b2 : Label × ℕ,
        (({a1, a2} : Finset _).filter fun v => slot v = σ).card = 1 →
        (({b1, b2} : Finset _).filter fun v => slot v = σ).card = 0 →
        (∃ v, (v = a1 ∨ v = a2) ∧ slot v = σ ∧ ∀ v', v' = a1 ∨ v' = a2 → v' ≠ v → slot v' ≠ σ) ∧
          slot b1 ≠ σ ∧ slot b2 ≠ σ := by
      intro a1 a2 b1 b2 one zero
      obtain ⟨v, hv⟩ := card_eq_one.mp one
      have mv : v ∈ ({a1, a2} : Finset _).filter fun v => slot v = σ := hv ▸ mem_singleton_self v
      rw [mem_filter, mem_insert, mem_singleton] at mv
      refine ⟨⟨v, mv.1, mv.2, fun v' h' hne hs' => hne ?_⟩, ?_, ?_⟩
      · have : v' ∈ ({a1, a2} : Finset _).filter fun v => slot v = σ := by
          rw [mem_filter, mem_insert, mem_singleton]; exact ⟨h', hs'⟩
        rwa [hv, mem_singleton] at this
      · rw [card_eq_zero, filter_eq_empty_iff] at zero
        exact zero (mem_insert_self _ _)
      · rw [card_eq_zero, filter_eq_empty_iff] at zero
        exact zero (mem_insert_of_mem (mem_singleton_self _))
    have zslot : z.1 = σ.1 → z.2 % g = σ.2 → slot z = σ := fun a b => Prod.ext a b
    change (({v1, v2} : Finset _).filter fun v => slot v = σ).card
      + (({w1, w2} : Finset _).filter fun v => slot v = σ).card = 1 at hc
    have cases2 : ((({v1, v2} : Finset _).filter fun v => slot v = σ).card = 1 ∧
          (({w1, w2} : Finset _).filter fun v => slot v = σ).card = 0) ∨
        ((({w1, w2} : Finset _).filter fun v => slot v = σ).card = 1 ∧
          (({v1, v2} : Finset _).filter fun v => slot v = σ).card = 0) := by omega
    rcases cases2 with ⟨one, zero⟩ | ⟨one, zero⟩
    · obtain ⟨⟨v, hv, hvs, hoth⟩, n1, n2⟩ := single v1 v2 w1 w2 one zero
      obtain ⟨s2', t3, z1, -, z2, -, c, -, hstr⟩ := struct C C' hC hC' rfl hs f e s t v1 v2 w1 w2
        d d' hfs het s2 t2 hco (fun ρ h => (sl ρ h).1) (fun ρ h => (sl ρ h).2) σ hρ v hv hvs hoth
        n1 n2 z herr
      exact ⟨zslot z1 z2, Or.inl ⟨s2', t3, v, hv, hvs, c, hstr⟩⟩
    · obtain ⟨⟨v, hv, hvs, hoth⟩, n1, n2⟩ := single w1 w2 v1 v2 one zero
      obtain ⟨t2', s3, z1, -, z2, -, c, -, hstr⟩ := struct C' C hC' hC hs rfl e f t s w1 w2 v1 v2
        d' d het hfs t2 s2 hco.symm (fun ρ h => (sl ρ h).2) (fun ρ h => (sl ρ h).1) σ hρ v hv hvs
        hoth n1 n2 z (fun i hi hig hne => herr i hi hig hne.symm)
      exact ⟨zslot z1 z2, Or.inr ⟨t2', s3, v, hv, hvs, c, hstr⟩⟩
  have exy : ex ≠ ey := by
    intro h
    obtain ⟨σ, hσ, hc, hne⟩ : ∃ σ ∈ B, cnt σ = 1 ∧ σ ≠ ex := by
      by_cases h1 : σ1 = ex
      · exact ⟨σ2, m2, c2, fun h2 => h12 (h1.trans h2.symm)⟩
      · exact ⟨σ1, m1, c1, h1⟩
    have := (app σ hσ hc x fun i hi hig hd =>
      absurd (noerr σ hne (h ▸ hne) i hi hig) hd).1
    exact hne (this.symm.trans hex.symm)
  have own : ∀ σ ∈ B, cnt σ = 1 → ∃ z : Label × ℕ, ∀ i ≤ L, i % g = σ.2 →
      sc C σ.1 i ≠ sc C' σ.1 i → (σ.1, i) = z := by
    intro σ _ _
    have slot_of : ∀ (i : ℕ) (z : Label × ℕ), i % g = σ.2 → (σ.1, i) = z → σ = slot z :=
      fun i z hig h => by rw [hslot, ← h]; exact Prod.ext rfl hig.symm
    by_cases h : σ = ex
    · refine ⟨x, fun i hi hig hd => ?_⟩
      refine (errs σ.1 i hi hd).resolve_right fun hy => exy ?_
      rw [← h, slot_of i y hig hy]
    · refine ⟨y, fun i hi hig hd => ?_⟩
      exact (errs σ.1 i hi hd).resolve_left fun hx => h (slot_of i x hig hx)
  obtain ⟨z1, e1⟩ := own σ1 m1 c1
  obtain ⟨z2, e2⟩ := own σ2 m2 c2
  obtain ⟨-, r1⟩ := app σ1 m1 c1 z1 e1
  obtain ⟨-, r2⟩ := app σ2 m2 c2 z2 e2
  have diff : ∀ v v' : Label × ℕ, slot v = σ1 → slot v' = σ2 → v ≠ v' := fun v v' a b h =>
    h12 (a.symm.trans (h ▸ b))
  have pair : ∀ (a1 a2 v v' : Label × ℕ), (v = a1 ∨ v = a2) → (v' = a1 ∨ v' = a2) → v ≠ v' →
      ∀ u, u = a1 ∨ u = a2 → u = v ∨ u = v' := by
    intro a1 a2 v v' hv hv' hne u hu
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> rcases hu with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne
  rcases r1 with ⟨s2a, t3, v, hv, hvs, c, str⟩ | ⟨t2a, s3, v, hv, hvs, c, str⟩ <;>
    rcases r2 with ⟨s2b, t3', v', hv', hvs', c', str'⟩ | ⟨t2b, s3', v', hv', hvs', c', str'⟩
  · refine finish C rfl f t v1 v2 d t3 fun u hu => ?_
    rcases pair v1 v2 v v' hv hv' (diff v v' hvs hvs') u hu with rfl | rfl
    exacts [⟨c, str⟩, ⟨c', str'⟩]
  · omega
  · omega
  · refine finish C' hs e s w1 w2 d' s3 fun u hu => ?_
    rcases pair w1 w2 v v' hv hv' (diff v v' hvs hvs') u hu with rfl | rfl
    exacts [⟨c, str⟩, ⟨c', str'⟩]

end SkewExistenceAyb.Induction
