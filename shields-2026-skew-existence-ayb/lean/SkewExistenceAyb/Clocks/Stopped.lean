/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Older
import SkewExistenceAyb.Clocks.Attainment

/-!
# Stopped periods

The assembly of `prop:stopped-period`: the stop, the grid of the first list through it, and the
fitted `E`-periods of the second list below `E`, from the inputs of the inductions at `b₀ = E`.

`X_i^v = U_i^{γ+v}` and `Y_i^s = V_i^{a+s}`.  The counted numbers at the cost `v` are the sites
`s ∈ [1, p]` of the nonzero values of `X^v`, with `v` itself.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- The gcd of a finite set of natural numbers is an integer combination of them. -/
theorem gcd_mem_closure (s : Finset ℕ) :
    ((s.gcd id : ℕ) : ℤ) ∈ AddSubgroup.closure ((fun n : ℕ => (n : ℤ)) '' (s : Set ℕ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert n s hn ih =>
    have h1 : (n : ℤ) ∈ AddSubgroup.closure ((fun n : ℕ => (n : ℤ)) '' (insert n s : Finset ℕ)) :=
      AddSubgroup.subset_closure ⟨n, mem_insert_self _ _, rfl⟩
    have h2 : ((s.gcd id : ℕ) : ℤ)
        ∈ AddSubgroup.closure ((fun n : ℕ => (n : ℤ)) '' (insert n s : Finset ℕ)) :=
      AddSubgroup.closure_mono (Set.image_mono (coe_subset.2 (subset_insert _ _))) ih
    rw [gcd_insert, id_eq, show GCDMonoid.gcd n (s.gcd id) = Nat.gcd n (s.gcd id) from rfl,
      Nat.gcd_eq_gcd_ab, mul_comm (n : ℤ), mul_comm ((s.gcd id : ℕ) : ℤ), ← smul_eq_mul,
      ← smul_eq_mul]
    exact add_mem (zsmul_mem h1 _) (zsmul_mem h2 _)

/-- A site of `(0, p]` on the grid is the representative of its class. -/
theorem siteRep_div {b q : ℕ} [NeZero q] (hb : 0 < b) {s : ℤ} (s0 : 0 < s)
    (sp : s ≤ (b * q : ℕ)) (hs : (b : ℤ) ∣ s) : siteRep b ((s / b : ℤ) : ZMod q) = s := by
  have r := siteRep_bounds (M := q) (q := b) hb ((s / b : ℤ) : ZMod q)
  have c := siteRep_intCast (M := q) (q := b) (s / b)
  rw [Int.mul_ediv_cancel' hs] at c
  have := Int.eq_zero_of_abs_lt_dvd c (by rw [abs_lt]; omega)
  omega

variable {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ} {γ a b c q g T R h : ℕ}

/-- **The fitted period below `E`.**  Let the inputs of the two inductions hold at the step `b`
for the residue `r < b`, and let `B = ⟨h, supp f⟩` with the counted shifts generate the whole
cycle.  Then the list of grade `a + r` is constant on each class of sites modulo `b` which is not
a class of simultaneous pairs: on the gridded class when `b ∤ a + r`, and on each class
`y₀ + bℤ` with `b ∤ a + r + y₀`. -/
theorem TerminalInput.fitted_period [CharZero K] [NeZero q] {r : ℕ}
    (D : TerminalInput U V M₀ N hU hV γ a r b c q g T R h)
    (period : ∀ z ∈ AddSubgroup.zmultiples (c : ZMod q), ∀ x : ZMod q,
      U γ (siteRep b (x + z - (g : ZMod q))) = U γ (siteRep b (x - (g : ZMod q))))
    (odd : ∀ x : ZMod q, U γ (siteRep b ((g : ZMod q) - x - (g : ZMod q)))
        = -U γ (siteRep b (x - (g : ZMod q))))
    (proper : ∃ x : ZMod q, x ∉ AddSubgroup.zmultiples (c : ZMod q)
      ∧ U γ (siteRep b (x - (g : ZMod q))) ≠ 0)
    (generate : ∀ G : AddSubgroup (ZMod q), (c : ZMod q) ∈ G →
      (∀ x : ZMod q, U γ (siteRep b (x - (g : ZMod q))) ≠ 0 → x ∈ G) →
      (∀ k ≤ T, ∀ x : ZMod q, U (γ + b * k : ℕ) (siteRep b (x - (g : ZMod q))) ≠ 0 →
        x + (k : ZMod q) ∈ G) → G = ⊤)
    {y0 : ℕ} (hy0 : y0 < b) (nsim : ¬ b ∣ a + r + y0) {s s' : ℤ}
    (s0 : 0 < s) (sp : s ≤ (b * q : ℕ)) (hs : (b : ℤ) ∣ s)
    (s0' : 0 < s') (sp' : s' ≤ (b * q : ℕ)) (hs' : (b : ℤ) ∣ s') :
    V (a + r : ℕ) (y0 + s) = V (a + r : ℕ) (y0 + s') := by
  classical
  have hb := D.step_pos
  set W0 : ZMod q → K := fun y => V (a + r : ℕ) (y0 + siteRep b (y - (g : ZMod q))) with hW0
  -- it is enough that the list is constant on the cycle
  suffices const : ∀ y y' : ZMod q, W0 y = W0 y' by
    have e : ∀ t : ℤ, 0 < t → t ≤ (b * q : ℕ) → (b : ℤ) ∣ t →
        W0 (((t / b : ℤ) : ZMod q) + (g : ZMod q)) = V (a + r : ℕ) (y0 + t) := fun t t0 tp ht => by
      simp only [hW0, add_sub_cancel_right]
      rw [siteRep_div hb t0 tp ht]
    rw [← e s s0 sp hs, ← e s' s0' sp' hs']
    exact const _ _
  set H := AddSubgroup.zmultiples (c : ZMod q) with hH
  set f : ZMod q → K := fun x => U γ (siteRep b (x - (g : ZMod q))) with hf
  set X : ℕ → ZMod q → K := fun k x => U (γ + b * k : ℕ) (siteRep b (x - (g : ZMod q))) with hX
  set G : AddSubgroup (ZMod q) := AddSubgroup.closure
    ((periodGroup H f : Set (ZMod q)) ∪ {t | ∃ k x, k ≤ T ∧ X k x ≠ 0 ∧ x + (k : ZMod q) = t})
    with hG
  have BG : ∀ z ∈ periodGroup H f, z ∈ G := fun z hz =>
    AddSubgroup.subset_closure (Or.inl hz)
  have top : G = ⊤ := by
    refine generate G (BG _ (AddSubgroup.subset_closure (Or.inl ?_))) (fun x hx => ?_)
      fun k hk x hx => AddSubgroup.subset_closure (Or.inr ⟨k, x, hk, hx, rfl⟩)
    · exact AddSubgroup.mem_zmultiples _
    · exact BG _ (AddSubgroup.subset_closure (Or.inr hx))
  -- invariance under `G`
  have inv : (∀ w ∈ periodGroup H f, ∀ y, W0 (y + w) = W0 y) →
      (∀ k ≤ T, ∀ x, X k x ≠ 0 → ∀ y, W0 (y + (x + (k : ZMod q))) = W0 y) →
      ∀ y y', W0 y = W0 y' := by
    intro per shift y y'
    have key : ∀ w ∈ G, ∀ y, W0 (y + w) = W0 y := by
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem w hw =>
        rcases hw with hw | ⟨k, x, hk, hx, rfl⟩
        · exact per w hw
        · exact shift k hk x hx
      | zero => simp
      | add u v _ _ hu hv => exact fun y => by rw [← add_assoc, hv, hu]
      | neg u _ hu =>
        intro y
        have := hu (y + -u)
        rwa [neg_add_cancel_right, eq_comm] at this
    have := key (y - y') (top ▸ AddSubgroup.mem_top _) y'
    rwa [add_sub_cancel] at this
  have nonzero : ∃ x, f x ≠ 0 := proper.imp fun _ h => h.2
  rcases Nat.eq_zero_or_pos y0 with rfl | y00
  · have third : ¬ b ∣ a + r := by simpa using nsim
    have G' := D.gridded third period odd nonzero
    have e : W0 = fun y => V (a + (r + 0 * b) : ℕ) (siteRep b (y - (g : ZMod q))) := by
      funext y
      simp [hW0]
    refine inv (fun w hw y => ?_) fun k hk x hx y => ?_
    · rw [e]
      exact G'.1 0 (Nat.zero_le _) w hw y
    · rw [e]
      exact G'.2 k 0 (by omega) x hx y
  · have ny : ¬ b ∣ y0 := fun d => by
      have := Nat.le_of_dvd y00 d
      omega
    have hbq : b ≤ b * q := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne q))
    have G' := D.oneLeg ny nsim (by omega) period odd proper
    have e : W0 = fun y => V (a + (r + 0 * b) : ℕ) (y0 + siteRep b (y - (g : ZMod q))) := by
      funext y
      simp [hW0]
    refine inv (fun w hw y => ?_) fun k hk x hx y => ?_
    · rw [e]
      exact G'.1 0 (Nat.zero_le _) w hw y
    · rw [e]
      exact sub_eq_zero.1 ((mul_eq_zero.1 (G'.2 k 0 (by omega) x y)).resolve_left hx)

/-- The counted numbers of the cost `v`: the sites of `(0, p]` where `X^v` is not zero, and `v`. -/
noncomputable def counted (U : ℤ → ℤ → K) (γ p v : ℕ) : Finset ℕ := by
  classical
  exact ((Icc 1 p).filter fun s : ℕ => U (γ + v : ℕ) s ≠ 0).biUnion fun s => {s, v}

theorem mem_counted {p v s : ℕ} (s0 : 1 ≤ s) (sp : s ≤ p) (hs : U (γ + v : ℕ) s ≠ 0) :
    s ∈ counted U γ p v ∧ v ∈ counted U γ p v := by
  classical
  unfold counted
  have m : s ∈ (Icc 1 p).filter fun s : ℕ => U (γ + v : ℕ) s ≠ 0 :=
    mem_filter.2 ⟨mem_Icc.2 ⟨s0, sp⟩, hs⟩
  exact ⟨mem_biUnion.2 ⟨s, m, mem_insert_self _ _⟩,
    mem_biUnion.2 ⟨s, m, mem_insert_of_mem (mem_singleton_self _)⟩⟩

/-- The divisor visible through the span: of `h`, `γ` and the counted numbers at the costs
`v ≤ Ω`. -/
noncomputable def throughDivisor (U : ℤ → ℤ → K) (γ p h Ω : ℕ) : ℕ :=
  Nat.gcd h (Nat.gcd γ (((range (Ω + 1)).biUnion (counted U γ p)).gcd id))

/-- **`prop:stopped-period`.**  Let `K` be the divisor visible through the span and `S > Ω` a
multiple of it.  There are a stop `J ∈ (Ω, S]` and a divisor `E ∣ K` with `E ∣ J` such that

* `E` is a multiple of every `g` dividing `h`, `γ` and the counted numbers through `S`, which is
  `g ∣ E` once the support paragraph has given the grid at `g`;
* every `X^v` with `v < J` is gridded on `E` on both axes; and
* whenever the inputs of the two inductions hold at the step `E` through the stop, each list
  `Y^r` with `r < E` is constant on every class of sites modulo `E` which is not a class of
  simultaneous pairs.

The mirror hypothesis is the skew reflection of the gridded list on the cycle. -/
theorem stopped_period [CharZero K] {p Ω S : ℕ} (hΩS : Ω < S)
    (hKS : throughDivisor U γ p h Ω ∣ S) :
    ∃ J E : ℕ, Ω < J ∧ J ≤ S ∧ E ∣ throughDivisor U γ p h Ω ∧ E ∣ J ∧ E ∣ h ∧ E ∣ γ ∧
      (∀ v < J, ∀ s : ℕ, 1 ≤ s → s ≤ p → U (γ + v : ℕ) s ≠ 0 → E ∣ s ∧ E ∣ v) ∧
      (∀ g : ℕ, g ∣ h → g ∣ γ → (∀ v ≤ S, ∀ n ∈ counted U γ p v, g ∣ n) → g ∣ E) ∧
      ∀ (c q g T R : ℕ) [NeZero q], E * (T + 1) = J → p = E * q →
        ∀ r < E, TerminalInput U V M₀ N hU hV γ a r E c q g T R h →
        (∀ z ∈ AddSubgroup.zmultiples (c : ZMod q), ∀ x : ZMod q,
          U γ (siteRep E (x + z - (g : ZMod q))) = U γ (siteRep E (x - (g : ZMod q)))) →
        (∀ x : ZMod q, U γ (siteRep E ((g : ZMod q) - x - (g : ZMod q)))
            = -U γ (siteRep E (x - (g : ZMod q)))) →
        (∃ x : ZMod q, x ∉ AddSubgroup.zmultiples (c : ZMod q)
          ∧ U γ (siteRep E (x - (g : ZMod q))) ≠ 0) →
        (∀ k ≤ T, ∀ x : ZMod q,
          U (γ + E * k : ℕ) (siteRep E ((g : ZMod q) - x - (k : ZMod q) - (g : ZMod q)))
            = -U (γ + E * k : ℕ) (siteRep E (x - (g : ZMod q)))) →
        ∀ y0 < E, ¬ E ∣ a + r + y0 → ∀ s s' : ℤ,
          0 < s → s ≤ p → (E : ℤ) ∣ s → 0 < s' → s' ≤ p → (E : ℤ) ∣ s' →
          V (a + r : ℕ) (y0 + s) = V (a + r : ℕ) (y0 + s') := by
  classical
  set A := counted U γ p with hA
  set K0 := throughDivisor U γ p h Ω with hK0
  obtain ⟨J, ΩJ, JS, EJ, -⟩ := exists_first_stop A hΩS hKS
  set E := stopDivisor K0 Ω A J with hE
  have EK : E ∣ K0 := stopDivisor_dvd _ _ _ _
  have Eh : E ∣ h := EK.trans (Nat.gcd_dvd_left _ _)
  have Eγ : E ∣ γ := EK.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have dvd : ∀ v < J, ∀ n ∈ A v, E ∣ n := by
    intro v vJ n hn
    by_cases vΩ : v ≤ Ω
    · refine EK.trans ((Nat.gcd_dvd_right _ _).trans ((Nat.gcd_dvd_right _ _).trans ?_))
      exact Finset.gcd_dvd (f := id) (mem_biUnion.2 ⟨v, mem_range.2 (by omega), hn⟩)
    · exact stopDivisor_dvd_exponent (by omega) vJ hn
  have grid : ∀ v < J, ∀ s : ℕ, 1 ≤ s → s ≤ p → U (γ + v : ℕ) s ≠ 0 → E ∣ s ∧ E ∣ v := by
    intro v vJ s s0 sp hs
    have m := mem_counted s0 sp hs
    exact ⟨dvd v vJ _ m.1, dvd v vJ _ m.2⟩
  have low : ∀ g : ℕ, g ∣ h → g ∣ γ → (∀ v ≤ S, ∀ n ∈ counted U γ p v, g ∣ n) → g ∣ E := by
    intro g gh gγ gA
    refine Nat.dvd_gcd (Nat.dvd_gcd gh (Nat.dvd_gcd gγ (Finset.dvd_gcd fun n hn => ?_)))
      (Finset.dvd_gcd fun n hn => ?_)
    · obtain ⟨v, hv, hn⟩ := mem_biUnion.1 hn
      rw [mem_range] at hv
      exact gA v (by omega) n hn
    · obtain ⟨v, hv, hn⟩ := mem_biUnion.1 hn
      rw [mem_Ioo] at hv
      exact gA v (by omega) n hn
  refine ⟨J, E, ΩJ, JS, EK, EJ, Eh, Eγ, grid, low, ?_⟩
  intro c q g T R _ hT hp r rE D period odd proper mirror y0 y0E nsim s s' s0 sp hs s0' sp' hs'
  have hb := D.step_pos
  have hg := D.age_grid
  have hc : h = E * c := D.prior
  refine D.fitted_period period odd proper (fun G cG fG XG => ?_) y0E nsim s0 (hp ▸ sp) hs s0'
    (hp ▸ sp') hs'
  -- the counted numbers, divided by `E`, lie in `G`
  have gG : (g : ZMod q) ∈ G := by
    obtain ⟨x, -, hx⟩ := proper
    have h' : U γ (siteRep E ((g : ZMod q) - x - (g : ZMod q))) ≠ 0 := by
      rw [odd]
      exact neg_ne_zero.2 hx
    have := add_mem (fG x hx) (fG _ h')
    rwa [add_sub_cancel] at this
  set S0 : Finset ℕ := insert h (insert γ ((range J).biUnion A)) with hS0
  have Edvd : E = S0.gcd id := by
    refine Nat.dvd_antisymm (Finset.dvd_gcd fun n hn => ?_) ?_
    · rcases mem_insert.1 hn with rfl | hn
      · exact Eh
      rcases mem_insert.1 hn with rfl | hn
      · exact Eγ
      obtain ⟨v, hv, hn⟩ := mem_biUnion.1 hn
      exact dvd v (mem_range.1 hv) n hn
    have gd : ∀ n ∈ S0, S0.gcd id ∣ n := fun n hn => Finset.gcd_dvd (f := id) hn
    have sub : ∀ v < J, ∀ n ∈ A v, n ∈ S0 := fun v vJ n hn =>
      mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.2 ⟨v, mem_range.2 vJ, hn⟩))
    refine Nat.dvd_gcd (Nat.dvd_gcd (gd h (mem_insert_self _ _)) (Nat.dvd_gcd
      (gd γ (mem_insert_of_mem (mem_insert_self _ _))) (Finset.dvd_gcd fun n hn => ?_)))
      (Finset.dvd_gcd fun n hn => ?_)
    · obtain ⟨v, hv, hn⟩ := mem_biUnion.1 hn
      rw [mem_range] at hv
      exact gd n (sub v (by omega) n hn)
    · obtain ⟨v, hv, hn⟩ := mem_biUnion.1 hn
      exact gd n (sub v (mem_Ioo.1 hv).2 n hn)
  have inG : ∀ n ∈ S0, ∀ m : ℕ, n = E * m → (m : ZMod q) ∈ G := by
    intro n hn m hm
    have cancel : ∀ m' : ℕ, E * m = E * m' → (m' : ZMod q) ∈ G → (m : ZMod q) ∈ G :=
      fun m' e h => by rwa [Nat.eq_of_mul_eq_mul_left hb e]
    rcases mem_insert.1 hn with rfl | hn
    · exact cancel c (hm.symm.trans hc) cG
    rcases mem_insert.1 hn with rfl | hn
    · exact cancel g (hm.symm.trans hg) gG
    obtain ⟨v, hv, hn⟩ := mem_biUnion.1 hn
    rw [mem_range] at hv
    rw [hA] at hn
    unfold counted at hn
    obtain ⟨t, ht, hn⟩ := mem_biUnion.1 hn
    rw [mem_filter, mem_Icc] at ht
    obtain ⟨Et, k, hk⟩ := grid v hv t ht.1.1 ht.1.2 ht.2
    obtain ⟨t', ht'⟩ := Et
    have kT : k ≤ T := by
      have : E * k < E * (T + 1) := by rw [hT, ← hk]; exact hv
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    set x : ZMod q := (t' : ZMod q) + g with hx
    have site : siteRep E (x - (g : ZMod q)) = (t : ℤ) := by
      have t0 : (0 : ℤ) < t := by omega
      have tp : (t : ℤ) ≤ (E * q : ℕ) := by rw [← hp]; exact_mod_cast ht.1.2
      have td : (E : ℤ) ∣ t := ⟨t', by exact_mod_cast ht'⟩
      have := siteRep_div (q := q) hb t0 tp td
      rw [show ((t : ℤ) / E) = (t' : ℤ) by
        rw [ht']; push_cast; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hb.ne')] at this
      rw [hx, add_sub_cancel_right]
      simpa using this
    have nz : U (γ + E * k : ℕ) (siteRep E (x - (g : ZMod q))) ≠ 0 := by
      rw [site, ← hk]
      exact ht.2
    have x1 := XG k kT x nz
    have x2 := XG k kT ((g : ZMod q) - x - k) (by rw [mirror k kT]; exact neg_ne_zero.2 nz)
    have xg : x - g ∈ G := by
      have := neg_mem x2
      rwa [show -((g : ZMod q) - x - k + k) = x - g by ring] at this
    have kG : (k : ZMod q) ∈ G := by
      have := sub_mem (sub_mem x1 xg) gG
      rwa [show x + (k : ZMod q) - (x - (g : ZMod q)) - g = k by ring] at this
    rcases mem_insert.1 hn with rfl | hn
    · refine cancel t' (hm.symm.trans ht') ?_
      rwa [hx, add_sub_cancel_right] at xg
    · rw [mem_singleton] at hn
      exact cancel k (hm.symm.trans (hn.trans hk)) kG
  -- hence `1 ∈ G`
  have all : ∀ z ∈ AddSubgroup.closure ((fun n : ℕ => (n : ℤ)) '' (S0 : Set ℕ)),
      ∃ m : ℤ, z = E * m ∧ (m : ZMod q) ∈ G := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨n, hn, rfl⟩ := hz
      obtain ⟨m, hm⟩ : E ∣ n := by rw [Edvd]; exact Finset.gcd_dvd (f := id) hn
      refine ⟨m, ?_, by simpa using inG n hn m hm⟩
      change (n : ℤ) = E * m
      exact_mod_cast hm
    | zero => exact ⟨0, by simp, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨m, rfl, hm⟩ := hu
      obtain ⟨m', rfl, hm'⟩ := hv
      exact ⟨m + m', by ring, by rw [Int.cast_add]; exact add_mem hm hm'⟩
    | neg u _ hu =>
      obtain ⟨m, rfl, hm⟩ := hu
      exact ⟨-m, by ring, by rw [Int.cast_neg]; exact neg_mem hm⟩
  have mem := gcd_mem_closure S0
  rw [← Edvd] at mem
  obtain ⟨m, hm, mG⟩ := all _ mem
  have m1 : m = 1 := by
    have : (E : ℤ) * 1 = E * m := by rw [mul_one]; exact hm
    exact (mul_left_cancel₀ (by exact_mod_cast hb.ne') this).symm
  rw [m1, Int.cast_one] at mG
  refine (AddSubgroup.eq_top_iff' G).2 fun x => ?_
  have := nsmul_mem mG x.val
  rwa [nsmul_one, ZMod.natCast_zmod_val] at this

end SkewExistenceAyb
