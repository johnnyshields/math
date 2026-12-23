/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ResiduesAux

/-!
# Terminal residues: the connecting modulus

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:residues` (the proof of
`thm:positions`(ii)): the graph on `{0, …, n-1}` whose edge distances are the births below `n - c`,
the moduli `c` for which it connects every residue class (`Req`), the choice `c = g`, the gcd of
the switches, and the least such divisor `b` of `n`, all of whose births below `n - b` are
multiples of `b`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The edge distances of the terminal graph below `n - c`. -/
noncomputable def edgeSet (P Q : Finset ℕ) (n c : ℕ) : Finset ℕ :=
  (births P Q (n - 1)).filter (· < n - c)

lemma mem_edgeSet {P Q : Finset ℕ} {n c d : ℕ} :
    d ∈ edgeSet P Q n c ↔ d ∈ births P Q (n - 1) ∧ d < n - c := by
  simp [edgeSet]

/-- The graph on `{0, …, n-1}` with the births below `n - c` as edge distances connects every
residue class modulo `c`. -/
def Req (P Q : Finset ℕ) (n c : ℕ) : Prop :=
  ∀ x y, x ≤ n - 1 → y ≤ n - 1 → x ≡ y [MOD c] → Reach (edgeSet P Q n c) (n - 1) x y

/-! ### Steps -/

/-- A repeated step. -/
lemma reach_mul_step {E : Finset ℕ} {t d : ℕ} (h : ∀ x, x + d ≤ t → Reach E t x (x + d)) :
    ∀ k x, x + k * d ≤ t → Reach E t x (x + k * d) := by
  intro k
  induction k with
  | zero =>
    intro x _
    rw [Nat.zero_mul, Nat.add_zero]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro x hx
    have h1 := ih x (by nlinarith)
    have h2 := h (x + k * d) (by nlinarith)
    have : x + (k + 1) * d = x + k * d + d := by ring
    rw [this]
    exact reach_trans h1 h2

/-- A step of the switch `s` is available when `s` is below `n - c`. -/
lemma switch_shift {n : ℕ} {P Q : Finset ℕ} {c s : ℕ} (hs : 1 ≤ s) (hsn : s < n)
    (hsc : s < n - c) (hsw : ¬ (s ∈ P ↔ s ∈ Q)) :
    ∀ x, x + s ≤ n - 1 → Reach (edgeSet P Q n c) (n - 1) x (x + s) := by
  intro x hx
  have h := switch_reach hs hsw
  have hsub : births P Q s ⊆ edgeSet P Q n c := by
    intro v hv
    rw [mem_edgeSet]
    exact ⟨births_mono (by omega) hv, by have := (births_subset hv).2; omega⟩
  have := reach_shift hsub (by omega : s ≤ n - 1) (Nat.zero_le _) le_rfl h (s := x) (by omega)
  simpa [Nat.add_comm] using this

/-- Cyclic translation by `d` is a path. -/
def CycGood (P Q : Finset ℕ) (n c d : ℕ) : Prop :=
  ∀ x, x ≤ n - 1 → Reach (edgeSet P Q n c) (n - 1) x ((x + d) % n)

lemma cyc_zero {n : ℕ} {P Q : Finset ℕ} {c : ℕ} (hn : 0 < n) : CycGood P Q n c 0 := by
  intro x hx
  rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  exact Relation.ReflTransGen.refl

lemma cyc_add {n : ℕ} {P Q : Finset ℕ} {c d₁ d₂ : ℕ} (hn : 0 < n) (h₁ : CycGood P Q n c d₁)
    (h₂ : CycGood P Q n c d₂) : CycGood P Q n c (d₁ + d₂) := by
  intro x hx
  have hy : (x + d₁) % n ≤ n - 1 := by have := Nat.mod_lt (x + d₁) hn; omega
  have := reach_trans (h₁ x hx) (h₂ _ hy)
  rw [Nat.mod_add_mod] at this
  rw [← Nat.add_assoc]
  exact this

lemma cyc_mul {n : ℕ} {P Q : Finset ℕ} {c d : ℕ} (hn : 0 < n) (h : CycGood P Q n c d) :
    ∀ k, CycGood P Q n c (k * d) := by
  intro k
  induction k with
  | zero => simpa using cyc_zero hn
  | succ k ih =>
    rw [Nat.succ_mul]
    exact cyc_add hn ih h

lemma cyc_sub {n : ℕ} {P Q : Finset ℕ} {c d₁ d₂ : ℕ} (hn : 0 < n) (h₁ : CycGood P Q n c d₁)
    (h₂ : CycGood P Q n c d₂) (hle : d₂ ≤ d₁) : CycGood P Q n c (d₁ - d₂) := by
  have h := cyc_add hn h₁ (cyc_mul hn h₂ (n - 1))
  intro x hx
  have := h x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, d₁ = d₂ + e := ⟨d₁ - d₂, by omega⟩
  have e1 : x + (d₂ + e + (m + 1 - 1) * d₂) = (x + (d₂ + e - d₂)) + (m + 1) * d₂ := by
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    ring
  rw [e1, Nat.add_mul_mod_self_left] at this
  exact this

lemma cyc_gcd {n : ℕ} {P Q : Finset ℕ} {c : ℕ} (hn : 0 < n) (a b : ℕ) :
    CycGood P Q n c a → CycGood P Q n c b → CycGood P Q n c (Nat.gcd a b) := by
  refine Nat.gcd.induction (P := fun a b => CycGood P Q n c a → CycGood P Q n c b →
    CycGood P Q n c (Nat.gcd a b)) a b ?_ ?_
  · intro m _ hm
    rwa [Nat.gcd_zero_left]
  · intro m k hm ih hmg hkg
    rw [Nat.gcd_rec]
    have hmod : CycGood P Q n c (k % m) := by
      have h := cyc_sub hn hkg (cyc_mul hn hmg (k / m)) (Nat.div_mul_le_self k m)
      have e : k - k / m * m = k % m := by
        have := Nat.mod_add_div k m
        have := Nat.mul_comm (k / m) m
        omega
      rwa [e] at h
    exact ih hmod hmg

lemma cyc_finset_gcd {n : ℕ} {P Q : Finset ℕ} {c : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (h : ∀ s ∈ S, CycGood P Q n c s) : CycGood P Q n c (S.gcd id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using cyc_zero hn
  | insert a S ha ih =>
    rw [Finset.gcd_insert]
    exact cyc_gcd hn _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

/-! ### The modulus `g` -/

/-- Steps by every multiple of `g` give the connectivity of the residue classes modulo `g`. -/
lemma req_of_steps {n : ℕ} {P Q : Finset ℕ} {g : ℕ}
    (hsteps : ∀ k x, x + k * g ≤ n - 1 → Reach (edgeSet P Q n g) (n - 1) x (x + k * g)) :
    Req P Q n g := by
  have key : ∀ x y, x ≤ y → y ≤ n - 1 → x ≡ y [MOD g] → Reach (edgeSet P Q n g) (n - 1) x y := by
    intro x y hxy hy hmod
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hxy).1 hmod
    have : y = x + k * g := by rw [Nat.mul_comm]; omega
    rw [this]
    exact hsteps k x (by omega)
  intro x y hx hy hmod
  rcases le_total x y with h | h
  · exact key x y h hy hmod
  · exact reach_symm (key y x h hx hmod.symm)

/-- For ribbons with `P ≠ Q` and equal inventories there is a divisor `c < n` of `n` for which
the births below `n - c` connect every residue class modulo `c`: the gcd of the switches. -/
lemma exists_req {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) (hn : 0 < n) (hne : P ≠ Q) :
    ∃ c, 0 < c ∧ c < n ∧ c ∣ n ∧ Req P Q n c ∧
      ∀ d, (∀ s, 0 < s → s < n → ¬ (s ∈ P ↔ s ∈ Q) → d ∣ s) → d ∣ c := by
  classical
  set S : Finset ℕ := (Finset.Ioo 0 n).filter (fun s => ¬ (s ∈ P ↔ s ∈ Q)) with hS
  have hmemS : ∀ s, s ∈ S ↔ 0 < s ∧ s < n ∧ ¬ (s ∈ P ↔ s ∈ Q) := by
    intro s
    simp only [hS, Finset.mem_filter, Finset.mem_Ioo]
    tauto
  have hSne : ∃ s, s ∈ S := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext x
    by_cases hx : 0 < x ∧ x < n
    · have := hcon x
      rw [hmemS] at this
      push Not at this
      exact this hx.1 hx.2
    · constructor
      · intro h; exact absurd (Finset.mem_Ioo.mp (hP h)) hx
      · intro h; exact absurd (Finset.mem_Ioo.mp (hQ h)) hx
  obtain ⟨s₀, hs₀⟩ := hSne
  set g := S.gcd id with hg
  have hgdvd : ∀ s ∈ S, g ∣ s := fun s hs => Finset.gcd_dvd (f := id) hs
  have hcompl : ∀ s ∈ S, n - s ∈ S := by
    intro s hs
    obtain ⟨h0, h1, h2⟩ := (hmemS s).1 hs
    exact (hmemS _).2 ⟨by omega, by omega, switch_compl hP hQ hG h0 h1 h2⟩
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · have := hgdvd s₀ hs₀
      rw [h] at this
      have := Nat.eq_zero_of_zero_dvd this
      have := ((hmemS s₀).1 hs₀).1
      omega
    · exact h
  have hgn : g ∣ n := by
    have h1 := hgdvd s₀ hs₀
    have h2 := hgdvd _ (hcompl s₀ hs₀)
    have := Nat.dvd_add h1 h2
    rwa [show s₀ + (n - s₀) = n by have := ((hmemS s₀).1 hs₀).2.1; omega] at this
  have hgs : g ≤ s₀ := Nat.le_of_dvd ((hmemS s₀).1 hs₀).1 (hgdvd s₀ hs₀)
  have hgn' : g < n := by have := ((hmemS s₀).1 hs₀).2.1; omega
  have hgmin : ∀ d, (∀ s, 0 < s → s < n → ¬ (s ∈ P ↔ s ∈ Q) → d ∣ s) → d ∣ g :=
    fun d hd => Finset.dvd_gcd fun s hs =>
      hd s ((hmemS s).1 hs).1 ((hmemS s).1 hs).2.1 ((hmemS s).1 hs).2.2
  refine ⟨g, hgpos, hgn', hgn, ?_, hgmin⟩
  by_cases hgS : g ∈ S
  · -- the switch `g` itself
    obtain ⟨m, hm⟩ := hgn
    have hm2 : 2 ≤ m := by
      by_contra h
      have : m ≤ 1 := by omega
      have : g * m ≤ g * 1 := Nat.mul_le_mul_left _ this
      omega
    have hm3 : m ≠ 2 := by
      intro h
      subst h
      obtain ⟨h0, h1, h2⟩ := (hmemS g).1 hgS
      exact h2 (mid_eq hP hQ hG h0 (by omega))
    have h3g : 3 * g ≤ n := by
      have : g * 3 ≤ g * m := Nat.mul_le_mul_left _ (by omega)
      omega
    have hsh : ∀ x, x + g ≤ n - 1 → Reach (edgeSet P Q n g) (n - 1) x (x + g) := by
      obtain ⟨h0, h1, h2⟩ := (hmemS g).1 hgS
      exact switch_shift (c := g) h0 h1 (by omega) h2
    exact req_of_steps (reach_mul_step hsh)
  · -- every switch lies strictly between `g` and `n - g`
    have hbound : ∀ s ∈ S, s < n - g := by
      intro s hs
      have h1 : g < s := lt_of_le_of_ne (Nat.le_of_dvd ((hmemS s).1 hs).1 (hgdvd s hs))
        (fun h => hgS (h ▸ hs))
      have hs' := hcompl s hs
      have h2 : g < n - s := lt_of_le_of_ne (Nat.le_of_dvd ((hmemS _).1 hs').1 (hgdvd _ hs'))
        (fun h => hgS (h ▸ hs'))
      have := ((hmemS s).1 hs).2.1
      omega
    have hsw : ∀ s ∈ S, ∀ x, x + s ≤ n - 1 → Reach (edgeSet P Q n g) (n - 1) x (x + s) := by
      intro s hs
      obtain ⟨h0, h1, h2⟩ := (hmemS s).1 hs
      exact switch_shift (c := g) h0 h1 (hbound s hs) h2
    have hcyc : ∀ s ∈ S, CycGood P Q n g s := by
      intro s hs x hx
      obtain ⟨h0, h1, h2⟩ := (hmemS s).1 hs
      by_cases hxs : x + s < n
      · rw [Nat.mod_eq_of_lt hxs]
        exact hsw s hs x (by omega)
      · have e : (x + s) % n = x + s - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [e]
        have := hsw (n - s) (hcompl s hs) (x + s - n) (by omega)
        rw [show x + s - n + (n - s) = x by omega] at this
        exact reach_symm this
    have hgood : CycGood P Q n g g := cyc_finset_gcd hn S hcyc
    refine req_of_steps fun k x hx => ?_
    have := cyc_mul hn hgood k x (by omega)
    rwa [show x + k * g = x + k * g from rfl, Nat.mod_eq_of_lt (by omega : x + k * g < n)]
      at this

/-! ### The least modulus -/

/-- The least divisor `b` of `n`, among the multiples of `h`, connecting every residue class
modulo `b` by the births below `n - b`; it exists when `h` divides every switch. -/
lemma exists_min_req_h {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) (hn : 0 < n) (hne : P ≠ Q) {h : ℕ}
    (hsw : ∀ s, 0 < s → s < n → ¬ (s ∈ P ↔ s ∈ Q) → h ∣ s) :
    ∃ b, 0 < b ∧ b < n ∧ b ∣ n ∧ h ∣ b ∧ Req P Q n b ∧
      ∀ c, 0 < c → c ∣ n → h ∣ c → Req P Q n c → b ≤ c := by
  classical
  obtain ⟨c₀, hc0, hcn, hc1, hc2, hc3⟩ := exists_req hP hQ hG hn hne
  have hhc : h ∣ c₀ := hc3 h hsw
  have hex : ∃ c, 0 < c ∧ c ∣ n ∧ h ∣ c ∧ Req P Q n c := ⟨c₀, hc0, hc1, hhc, hc2⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2.1,
    (Nat.find_spec hex).2.2.1, (Nat.find_spec hex).2.2.2,
    fun c h1 h2 h3 h4 => Nat.find_min' hex ⟨h1, h2, h3, h4⟩⟩
  exact lt_of_le_of_lt (Nat.find_min' hex ⟨hc0, hc1, hhc, hc2⟩) hcn

/-- The least divisor `b` of `n` connecting every residue class modulo `b` by the births below
`n - b`. -/
lemma exists_min_req {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) (hn : 0 < n) (hne : P ≠ Q) :
    ∃ b, 0 < b ∧ b < n ∧ b ∣ n ∧ Req P Q n b ∧
      ∀ c, 0 < c → c ∣ n → Req P Q n c → b ≤ c := by
  obtain ⟨b, h0, h1, h2, -, h4, h5⟩ := exists_min_req_h (h := 1) hP hQ hG hn hne
    (fun s _ _ _ => one_dvd s)
  exact ⟨b, h0, h1, h2, h4, fun c a b' c' => h5 c a b' (one_dvd c) c'⟩

/-- Every birth below `n - b` is a multiple of the least modulus `b`: otherwise the step by the
birth merges residue classes modulo `b`, and the connecting modulus drops to `gcd b v`. -/
lemma births_dvd_least_h {n : ℕ} {P Q : Finset ℕ} {b h : ℕ} (hb0 : 0 < b) (hbn : b < n)
    (hbd : b ∣ n) (hhb : h ∣ b) (hreq : Req P Q n b)
    (hmin : ∀ c, 0 < c → c ∣ n → h ∣ c → Req P Q n c → b ≤ c)
    {v : ℕ} (hhv : h ∣ v) (hv : v ∈ births P Q (n - 1)) (hvb : v < n - b) : b ∣ v := by
  by_contra hnd
  have hv1 : 1 ≤ v := (births_subset hv).1
  set b' := Nat.gcd b v with hb'
  have hb'b : b' ∣ b := Nat.gcd_dvd_left b v
  have hb'pos : 0 < b' := Nat.gcd_pos_of_pos_left _ hb0
  have hb'le : b' ≤ b := Nat.le_of_dvd hb0 hb'b
  have hb'lt : b' < b := lt_of_le_of_ne hb'le (fun h => hnd (h ▸ Nat.gcd_dvd_right b v))
  have hEv : v ∈ edgeSet P Q n b := mem_edgeSet.2 ⟨hv, hvb⟩
  -- classes modulo `b` are connected, and the step by `v` shifts the class by `v`
  have hk : ∀ k x y, x ≤ n - 1 → y ≤ n - 1 → y ≡ x + k * v [MOD b] →
      Reach (edgeSet P Q n b) (n - 1) x y := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy h
      exact hreq x y hx hy (by simpa using h.symm)
    | succ k ih =>
      intro x y hx hy h
      set w := (x + k * v) % b with hw
      have hwb : w < b := Nat.mod_lt _ hb0
      have h1 := ih x w hx (by omega) (Nat.mod_modEq _ _)
      have h2 : Reach (edgeSet P Q n b) (n - 1) w (w + v) :=
        Relation.ReflTransGen.single ⟨by omega, by omega, v, hEv, Or.inl rfl⟩
      have h3 : y ≡ w + v [MOD b] := by
        have : x + (k + 1) * v = (x + k * v) + v := by ring
        rw [this] at h
        exact h.trans ((Nat.mod_modEq _ _).symm.add_right v)
      have h4 := hreq (w + v) y (by omega) hy h3.symm
      exact reach_trans (reach_trans h1 h2) h4
  have hmono : edgeSet P Q n b ⊆ edgeSet P Q n b' := by
    intro d hd
    rw [mem_edgeSet] at hd ⊢
    exact ⟨hd.1, by omega⟩
  have hreq' : Req P Q n b' := by
    have key : ∀ x y, x ≤ y → y ≤ n - 1 → x ≡ y [MOD b'] →
        Reach (edgeSet P Q n b') (n - 1) x y := by
      intro x y hxy hy hmod
      obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hxy).1 hmod
      have hg : Nat.gcd v b < b := by rw [Nat.gcd_comm]; exact hb'lt
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hg
      have hm' : v * m ≡ b' [MOD b] := by
        change v * m % b = b' % b
        rw [hm, Nat.gcd_comm, Nat.mod_eq_of_lt hb'lt]
      have hyx : y ≡ x + (j * m) * v [MOD b] := by
        have e1 : x + j * m * v = x + j * (v * m) := by ring
        have e2 : y = x + j * b' := by rw [Nat.mul_comm]; omega
        rw [e1]
        conv_lhs => rw [e2]
        exact ((hm'.mul_left j).add_left x).symm
      exact reach_mono hmono le_rfl (hk (j * m) x y (by omega) hy hyx)
    intro x y hx hy hmod
    rcases le_total x y with h | h
    · exact key x y h hy hmod
    · exact reach_symm (key y x h hx hmod.symm)
  have := hmin b' hb'pos (hb'b.trans hbd) (Nat.dvd_gcd hhb hhv) hreq'
  omega

/-- `births_dvd_least_h` without the multiple of `h`. -/
lemma births_dvd_least {n : ℕ} {P Q : Finset ℕ} {b : ℕ} (hb0 : 0 < b) (hbn : b < n) (hbd : b ∣ n)
    (hreq : Req P Q n b) (hmin : ∀ c, 0 < c → c ∣ n → Req P Q n c → b ≤ c)
    {v : ℕ} (hv : v ∈ births P Q (n - 1)) (hvb : v < n - b) : b ∣ v :=
  births_dvd_least_h (h := 1) hb0 hbn hbd (one_dvd b) hreq
    (fun c h1 h2 _ h4 => hmin c h1 h2 h4) (one_dvd v) hv hvb

end SkewRibbonCuts
