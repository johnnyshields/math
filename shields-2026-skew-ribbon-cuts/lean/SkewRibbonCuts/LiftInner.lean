/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Lift
import SkewRibbonCuts.Residues
import SkewRibbonCuts.CommonInnerAux
import SkewRibbonCoarsenings.LiteralFactor
import SkewRibbonCoarsenings.Unsigned

/-!
# Window balance and common inner weights

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `prop:lift`, the equivalence of (iii) and (iv).

For ribbons `F, H` of weight `d n` agreeing off the `d`-grid whose samples have equal inventories,
the internal word is constant on the components of `H_{n-1}` if and only if `F, H` have a common
inner weight divisible by `d` (`liftIII_iff_liftIV`).  The components are the residues modulo the
greatest common inner weight `D` of the samples (`thm:positions`(ii)): a full common inner weight
`d e'` gives a sampled one `e'`, hence `e' ∣ D` and the internal word repeats modulo `D`;
conversely the first `d D` cells of `F` form a common inner factor.

Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- `prop:lift`(iv): `F, H` have a common inner weight divisible by `d`. -/
def LiftIV (d n : ℕ) (F H : Finset ℕ) : Prop :=
  ∃ e, d ∣ e ∧ CommonInner (d * n) F H e

lemma internalWord_eq_iff (d : ℕ) (F : Finset ℕ) (a b : ℕ) :
    internalWord d F a = internalWord d F b ↔
      ∀ k, k + 1 < d → (d * a + k + 1 ∈ F ↔ d * b + k + 1 ∈ F) := by
  unfold internalWord
  rw [List.map_inj_left]
  simp only [List.mem_range, decide_eq_decide]
  constructor
  · intro h k hk; exact h k (by omega)
  · intro h k hk; exact h k (by omega)

lemma mod_mul_add {d e' a r : ℕ} (hr : r < d) :
    (d * a + r) % (d * e') = d * (a % e') + r := by
  rcases Nat.eq_zero_or_pos e' with rfl | he
  · simp [Nat.mod_zero]
  · have hd : 0 < d := by omega
    have h1 : d * a + r = (d * (a % e') + r) + (d * e') * (a / e') := by
      have := Nat.mod_add_div a e'
      calc d * a + r = d * (a % e' + e' * (a / e')) + r := by rw [this]
        _ = _ := by ring
    rw [h1, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have : a % e' < e' := Nat.mod_lt _ he
    calc d * (a % e') + r < d * (a % e') + d := by omega
      _ = d * (a % e' + 1) := by ring
      _ ≤ d * e' := Nat.mul_le_mul_left _ this

lemma isCutSet_filter_Ioo (e' : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    IsCutSet e' ((Finset.Ioo 0 e').filter p) := fun _ hx => (Finset.mem_filter.1 hx).1

/-- The sample of a ribbon with a full common inner factor of weight `d e'` is the composition of the
outer with the sampled inner. -/
lemma sampleCuts_comp {d n m e' : ℕ} {A E : Finset ℕ} (hd : 0 < d) (he' : 0 < e')
    (hn : n = m * e') (hA : IsCutSet m A) (hE : IsCutSet (d * e') E) :
    sampleCuts d n (compCuts m A (d * e') E) =
      compCuts m A e' ((Finset.Ioo 0 e').filter fun j => d * j ∈ E) := by
  have hEs := isCutSet_filter_Ioo e' (fun j => d * j ∈ E)
  have hc := compCuts_isCutSet he' hA hEs
  ext x
  rw [← hn] at hc
  rw [sampleCuts, Finset.mem_filter]
  by_cases hx : x < n
  · by_cases hdv : e' ∣ x
    · obtain ⟨y, rfl⟩ := hdv
      rw [mem_compCuts_of_dvd he' hEs y, show d * (e' * y) = d * e' * y by ring,
        mem_compCuts_of_dvd (Nat.mul_pos hd he') hE y]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h
        have := Finset.mem_Ioo.1 (hA h)
        refine ⟨Finset.mem_Ioo.2 ⟨Nat.mul_pos he' this.1, hx⟩, h⟩
    · rw [mem_compCuts_of_not_dvd he' hEs hdv (by rw [← hn]; exact hx)]
      have hdv' : ¬ (d * e') ∣ (d * x) := fun h => hdv (Nat.dvd_of_mul_dvd_mul_left hd h)
      have hxm : d * x < m * (d * e') := by
        calc d * x < d * n := Nat.mul_lt_mul_of_pos_left hx hd
          _ = m * (d * e') := by rw [hn]; ring
      rw [mem_compCuts_of_not_dvd (Nat.mul_pos hd he') hE hdv' hxm, Nat.mul_mod_mul_left]
      have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hdv (h ▸ dvd_zero _))
      have hr : x % e' ≠ 0 := fun h => hdv (Nat.dvd_of_mod_eq_zero h)
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨-, h⟩; exact ⟨⟨Nat.pos_of_ne_zero hr, Nat.mod_lt _ he'⟩, h⟩
      · rintro ⟨-, h⟩; exact ⟨⟨hx0, hx⟩, h⟩
  · constructor
    · rintro ⟨h, -⟩; exact absurd (Finset.mem_Ioo.1 h).2 hx
    · intro h; exact absurd (Finset.mem_Ioo.1 (hc h)).2 hx

/-- A full common inner factor of weight `d e'` of ribbons agreeing off the `d`-grid gives the common
inner factor `e'` of the samples. -/
lemma commonInner_sample {d n e' : ℕ} {F H : Finset ℕ} (hd : 0 < d)
    (hci : CommonInner (d * n) F H (d * e')) :
    CommonInner n (sampleCuts d n F) (sampleCuts d n H) e' := by
  obtain ⟨he0, hdvd, A, A', E, hA, hA', hE, hFe, hHe⟩ := hci
  have he'0 : 0 < e' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he0
  have hdn : e' ∣ n := Nat.dvd_of_mul_dvd_mul_left hd hdvd
  obtain ⟨m, hm⟩ := hdn
  have hq : d * n / (d * e') = m := by
    rw [hm, show d * (e' * m) = d * e' * m by ring, Nat.mul_div_cancel_left _ (Nat.mul_pos hd he'0)]
  rw [hq] at hA hA' hFe hHe
  have hnm : n = m * e' := by rw [hm]; ring
  have hP := sampleCuts_comp hd he'0 hnm hA hE
  have hQ := sampleCuts_comp hd he'0 hnm hA' hE
  rw [← hFe] at hP
  rw [← hHe] at hQ
  exact commonInner_of_decomp he'0 hnm.symm hA hA' (isCutSet_filter_Ioo e' _) hP hQ

/-- `prop:lift`, (iv) implies (iii). -/
theorem liftIII_of_liftIV {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) (h4 : LiftIV d n F H) :
    LiftIII d n F H := by
  obtain ⟨e, ⟨e', rfl⟩, hci0⟩ := h4
  have he'0 : 0 < e' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hci0; exact absurd hci0.1 (by simp)
  have hci : CommonInner n (sampleCuts d n F) (sampleCuts d n H) e' := commonInner_sample h.hd hci0
  obtain ⟨he0, hdvd, A, A', E, hA, hA', hE, hFe, hHe⟩ := hci0
  have hdn : e' ∣ n := Nat.dvd_of_mul_dvd_mul_left h.hd hdvd
  obtain ⟨m, hm⟩ := hdn
  have hq : d * n / (d * e') = m := by
    rw [hm, show d * (e' * m) = d * e' * m by ring, Nat.mul_div_cancel_left _ (Nat.mul_pos h.hd he'0)]
  rw [hq] at hA hA' hFe hHe
  have hnm : n = m * e' := by rw [hm]; ring
  have hdvdD := commonInner_dvd h.pos hci
  intro a b ha hb hab
  have hmod := (finest_residues h.pos a ha b hb).1 hab
  have hmod' : a ≡ b [MOD e'] := Nat.ModEq.of_dvd hdvdD hmod
  rw [internalWord_eq_iff]
  intro k hk
  have hFx : ∀ c, c ≤ n - 1 → (d * c + k + 1 ∈ F ↔ d * (c % e') + k + 1 ∈ E) := by
    intro c hc
    have hlt : d * c + k + 1 < m * (d * e') := by
      have : d * c + k + 1 < d * n := by
        calc d * c + k + 1 < d * c + d := by omega
          _ = d * (c + 1) := by ring
          _ ≤ d * n := Nat.mul_le_mul_left _ (by have := h.hn; omega)
      calc _ < d * n := this
        _ = m * (d * e') := by rw [hnm]; ring
    have hnd : ¬ (d * e') ∣ (d * c + k + 1) := by
      intro hdv
      have : d ∣ (d * c + k + 1) := (Dvd.intro _ rfl).trans hdv
      have h2 : d ∣ k + 1 := by
        have := (Nat.dvd_add_right (Dvd.intro c rfl)).1 (by rwa [add_assoc] at this)
        exact this
      have := Nat.le_of_dvd (by omega) h2
      omega
    rw [hFe, mem_compCuts_of_not_dvd (Nat.mul_pos h.hd he'0) hE hnd hlt,
      show d * c + k + 1 = d * c + (k + 1) by ring, mod_mul_add (r := k + 1) (e' := e') (by omega)]
    rw [show d * (c % e') + (k + 1) = d * (c % e') + k + 1 by ring]
  rw [hFx a ha, hFx b hb]
  have : a % e' = b % e' := hmod'
  rw [this]

/-- The first `d D` cells of `F` are a common inner factor of every ribbon `X` that agrees with `F`
off the `d`-grid and whose sample is `compCuts m A D Es`, when the internal word of `F` repeats
modulo `D` and the sample of `F` has the same inner factor `Es`. -/
lemma eq_compCuts_of_sample {d n D m : ℕ} {X F As AsF Es : Finset ℕ} (hd : 0 < d) (hD : 0 < D)
    (hnm : n = m * D) (hX : IsCutSet (d * n) X) (hAs : IsCutSet m As) (hEs : IsCutSet D Es)
    (hagree : ∀ x, 0 < x → x < d * n → ¬ d ∣ x → (x ∈ X ↔ x ∈ F))
    (hZ : ∀ a b, a ≤ n - 1 → b ≤ n - 1 → a ≡ b [MOD D] →
      internalWord d F a = internalWord d F b)
    (hsX : sampleCuts d n X = compCuts m As D Es)
    (hsF : sampleCuts d n F = compCuts m AsF D Es) :
    X = compCuts m As (d * D) ((Finset.Ioo 0 (d * D)).filter fun j => j ∈ F) := by
  have hE : IsCutSet (d * D) ((Finset.Ioo 0 (d * D)).filter fun j => j ∈ F) :=
    isCutSet_filter_Ioo _ _
  have he : 0 < d * D := Nat.mul_pos hd hD
  have hc := compCuts_isCutSet he hAs hE
  have hmn : m * (d * D) = d * n := by rw [hnm]; ring
  rw [hmn] at hc
  have hsXm : ∀ a, a < n → (a ∈ compCuts m As D Es ↔ 0 < a ∧ d * a ∈ X) := by
    intro a ha
    rw [← hsX, sampleCuts, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, ha⟩, h2⟩
  have hsFm : ∀ a, a < n → (a ∈ compCuts m AsF D Es ↔ 0 < a ∧ d * a ∈ F) := by
    intro a ha
    rw [← hsF, sampleCuts, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, ha⟩, h2⟩
  ext x
  by_cases hx : 0 < x ∧ x < d * n
  swap
  · constructor
    · intro h
      have := Finset.mem_Ioo.1 (hX h)
      exact absurd this hx
    · intro h
      have := Finset.mem_Ioo.1 (hc h)
      exact absurd this hx
  obtain ⟨hx0, hxn⟩ := hx
  have hxm : x < m * (d * D) := by rw [hmn]; exact hxn
  by_cases hed : d * D ∣ x
  · obtain ⟨y, rfl⟩ := hed
    rw [mem_compCuts_of_dvd he hE y]
    have hy : y < m := by
      by_contra hy
      have : m * (d * D) ≤ d * D * y := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hy0 : 0 < y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx0
    have hDy : D * y < n := by
      have : d * (D * y) < d * n := by rw [← Nat.mul_assoc]; exact hxn
      exact lt_of_mul_lt_mul_left this (Nat.zero_le d)
    have := hsXm (D * y) hDy
    rw [mem_compCuts_of_dvd hD hEs y] at this
    rw [show d * D * y = d * (D * y) by ring]
    rw [this]
    exact ⟨fun h => ⟨Nat.mul_pos hD hy0, h⟩, fun h => h.2⟩
  · rw [mem_compCuts_of_not_dvd he hE hed hxm]
    obtain ⟨a, r, hrd, hxar⟩ : ∃ a r, r < d ∧ x = d * a + r :=
      ⟨x / d, x % d, Nat.mod_lt _ hd, (Nat.div_add_mod x d).symm⟩
    subst hxar
    have han : a < n := by
      by_contra hh
      have : d * n ≤ d * a := Nat.mul_le_mul_left _ (by omega)
      omega
    have hmodx : (d * a + r) % (d * D) = d * (a % D) + r := mod_mul_add hrd
    have hD' : a % D < D := Nat.mod_lt _ hD
    have hDn : D ≤ n := by
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exfalso; rw [h0] at hnm; omega
        · exact h0
      rw [hnm]; exact Nat.le_mul_of_pos_left _ hm0
    have hbd : d * (a % D) + r < d * D := by
      calc d * (a % D) + r < d * (a % D) + d := by omega
        _ = d * (a % D + 1) := by ring
        _ ≤ d * D := Nat.mul_le_mul_left _ hD'
    rw [Finset.mem_filter, Finset.mem_Ioo, hmodx]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.add_zero] at hbd ⊢
      have hnd : ¬ D ∣ a := fun h => hed (Nat.mul_dvd_mul_left d h)
      have hmod0 : a % D ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      have hnd' : ¬ D ∣ a % D := fun h => hmod0 (Nat.eq_zero_of_dvd_of_lt h hD')
      have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx0
      have hX1 : d * a ∈ X ↔ a % D ∈ Es := by
        have h1 := hsXm a han
        rw [mem_compCuts_of_not_dvd hD hEs hnd (by rw [← hnm]; exact han)] at h1
        constructor
        · intro h; exact h1.2 ⟨ha0, h⟩
        · intro h; exact (h1.1 h).2
      have hF1 : d * (a % D) ∈ F ↔ a % D ∈ Es := by
        have h1 := hsFm (a % D) (by omega)
        rw [mem_compCuts_of_not_dvd hD hEs hnd' (by rw [← hnm]; omega), Nat.mod_mod] at h1
        constructor
        · intro h; exact h1.2 ⟨Nat.pos_of_ne_zero hmod0, h⟩
        · intro h; exact (h1.1 h).2
      rw [hX1]
      constructor
      · intro h
        exact ⟨⟨Nat.mul_pos hd (Nat.pos_of_ne_zero hmod0), hbd⟩, hF1.2 h⟩
      · rintro ⟨-, h⟩; exact hF1.1 h
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hnd : ¬ d ∣ d * a + r := by
        intro h
        have := (Nat.dvd_add_right (Dvd.intro a rfl)).1 h
        exact absurd (Nat.le_of_dvd hrpos this) (by omega)
      rw [hagree _ hx0 hxn hnd]
      have hz := hZ a (a % D) (by omega) (by omega) (Nat.mod_modEq a D).symm
      rw [internalWord_eq_iff] at hz
      have := hz (r - 1) (by omega)
      rw [show d * a + (r - 1) + 1 = d * a + r by omega,
        show d * (a % D) + (r - 1) + 1 = d * (a % D) + r by omega] at this
      rw [this]
      constructor
      · intro h; exact ⟨⟨by omega, hbd⟩, h⟩
      · intro h; exact h.2

/-- `prop:lift`, (iii) implies (iv): the first `d D` cells of `F` are a common inner factor, `D`
the greatest common inner weight of the samples. -/
theorem commonInner_dD {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) (h3 : LiftIII d n F H) :
    CommonInner (d * n) F H (d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H)) := by
  obtain ⟨hciD, -, hfin⟩ := residues_main h.hn (sampleCuts_isCutSet d n F)
    (sampleCuts_isCutSet d n H) h.inv
  generalize hDdef : commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H) = D at hciD hfin ⊢
  obtain ⟨hD0, hDn, As, As', Es, hAs, hAs', hEs, hPc, hQc⟩ := hciD
  have hnm : n = n / D * D := (Nat.div_mul_cancel hDn).symm
  have hZ : ∀ a b, a ≤ n - 1 → b ≤ n - 1 → a ≡ b [MOD D] →
      internalWord d F a = internalWord d F b := fun a b ha hb hab =>
    h3 a b ha hb ((hfin a b ha hb).2 hab)
  have hmn : n / D * (d * D) = d * n := by
    conv_rhs => rw [hnm]
    ring
  refine commonInner_of_decomp (Nat.mul_pos h.hd hD0) hmn hAs hAs'
    (isCutSet_filter_Ioo (d * D) (fun j => j ∈ F)) ?_ ?_
  · exact eq_compCuts_of_sample h.hd hD0 hnm h.hF hAs hEs (fun _ _ _ _ => Iff.rfl) hZ hPc hPc
  · exact eq_compCuts_of_sample h.hd hD0 hnm h.hH hAs' hEs
      (fun x h0 h1 h2 => (h.agree x h0 h1 h2).symm) hZ hQc hPc

/-- `prop:lift`: under (i)–(iv) the outers over the common inner factor of weight `d D` have equal
inventories, and so `F, H` have equal inventories (`s_F = s_H`). -/
theorem lift_outers {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) (h3 : LiftIII d n F H) :
    ∃ (m : ℕ) (A A' E : Finset ℕ),
      m * (d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H)) = d * n ∧
      IsCutSet m A ∧ IsCutSet m A' ∧
      IsCutSet (d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H)) E ∧
      F = compCuts m A (d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H)) E ∧
      H = compCuts m A' (d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H)) E ∧
      G m A = G m A' ∧ G (d * n) F = G (d * n) H := by
  obtain ⟨hciD, -, hfin⟩ := residues_main h.hn (sampleCuts_isCutSet d n F)
    (sampleCuts_isCutSet d n H) h.inv
  have hinv := h.inv
  generalize hDdef : commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H) = D at hciD hfin ⊢
  obtain ⟨hD0, hDn, As, As', Es, hAs, hAs', hEs, hPc, hQc⟩ := hciD
  have hnm : n = n / D * D := (Nat.div_mul_cancel hDn).symm
  have hZ : ∀ a b, a ≤ n - 1 → b ≤ n - 1 → a ≡ b [MOD D] →
      internalWord d F a = internalWord d F b := fun a b ha hb hab =>
    h3 a b ha hb ((hfin a b ha hb).2 hab)
  have hmn : n / D * (d * D) = d * n := by
    conv_rhs => rw [hnm]
    ring
  have hF' := eq_compCuts_of_sample h.hd hD0 hnm h.hF hAs hEs (fun _ _ _ _ => Iff.rfl) hZ hPc hPc
  have hH' := eq_compCuts_of_sample h.hd hD0 hnm h.hH hAs' hEs
      (fun x h0 h1 h2 => (h.agree x h0 h1 h2).symm) hZ hQc hPc
  have hE : IsCutSet (d * D) ((Finset.Ioo 0 (d * D)).filter fun j => j ∈ F) :=
    isCutSet_filter_Ioo _ _
  have he : 0 < d * D := Nat.mul_pos h.hd hD0
  have hGA : G (n / D) As = G (n / D) As' := by
    refine G_eq_of_comp hD0 hAs hAs' hEs ?_
    rw [← hnm, ← hPc, ← hQc]
    exact hinv
  refine ⟨n / D, As, As', _, hmn, hAs, hAs', hE, hF', hH', hGA, ?_⟩
  rw [← hmn, hF', hH', SkewRibbonAYB.G_compCuts he hAs hE, SkewRibbonAYB.G_compCuts he hAs' hE,
    hGA]

theorem liftIV_of_liftIII {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) (h3 : LiftIII d n F H) :
    LiftIV d n F H :=
  ⟨_, Dvd.intro _ rfl, commonInner_dD h h3⟩

/-- `prop:lift`: under (i)–(iv) the greatest common inner weight of `F, H` is `d D(P, Q)`. -/
theorem commonInnerWeight_lift {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H)
    (h3 : LiftIII d n F H) :
    commonInnerWeight (d * n) F H =
      d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H) := by
  have hdD := commonInner_dD h h3
  have hmax : ∀ u, CommonInner (d * n) F H u →
      u ∣ d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H) := by
    intro u hu
    have hL := commonInner_lcm h.hF h.hH hu hdD
    have hdL : d ∣ Nat.lcm u (d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H)) :=
      (Dvd.intro _ rfl).trans (Nat.dvd_lcm_right _ _)
    obtain ⟨e', he'⟩ := hdL
    rw [he'] at hL
    have hs := commonInner_sample h.hd hL
    have hdvd := commonInner_dvd h.pos hs
    have : Nat.lcm u (d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H)) ∣
        d * commonInnerWeight n (sampleCuts d n F) (sampleCuts d n H) := by
      rw [he']; exact Nat.mul_dvd_mul_left d hdvd
    exact (Nat.dvd_lcm_left _ _).trans this
  exact commonInnerWeight_eq (Nat.mul_pos h.hd h.hn) hdD hmax

/-- `prop:lift`, (iii) and (iv) are equivalent. -/
theorem liftIII_iff_liftIV {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) :
    LiftIII d n F H ↔ LiftIV d n F H :=
  ⟨liftIV_of_liftIII h, liftIII_of_liftIV h⟩

/-- `prop:lift`, the four conditions are equivalent. -/
theorem lift_equivalent {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) :
    (LiftI d n F H ↔ LiftII d n F H) ∧ (LiftII d n F H ↔ LiftIII d n F H) ∧
      (LiftIII d n F H ↔ LiftIV d n F H) :=
  ⟨liftI_iff_liftII h.hn h.inv, liftII_iff_liftIII h.hn, liftIII_iff_liftIV h⟩

end SkewRibbonCuts
