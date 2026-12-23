/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateLeast.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateTemplate

/-!
# `StripLeast` from the template at the fixed point `e(d - 2) = d`

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:private-period`, «Solutions starting at a
specified position» (`eq:private-fixed`) and the last paragraph of the proof ("The template implication
gives every signed period test at `d`, whereas the lists through depth `d - 2` already require `d`.
This proves the least-period assertion as well").

The pure algebra of the proof of (1) ⇒ (3), over `PrivJoint`:

* `IsJoint g M n c`, `eLev g M n`: the joint periods (multiples of `g`) of the private levels `v ≤ n`
  and the least one `e(n)`.  "Their preserving shifts form a subgroup containing `d_* ℤ`":
  `privJoint_add_aux`, `privJoint_sub_aux`, `eLev_dvd` (`e(n)` divides every joint period).
* "Thus `g ∣ e(v) ∣ d_*` and these periods increase by divisibility": `eLev_dvd_eLev`.
* "Choose the smallest `g ∣ d ∣ d_*` with `e(d - 2) = d` ... Iteration of `c ↦ e(c - 2)` from `d_*`
  decreases by divisibility ... No proper divisor `g ∣ c ∣ d` can satisfy `e(c - 2) ∣ c`":
  `exists_fixed_point`.
* `StripFixedTemplate S`: the remaining content of (1) ⇒ (3): at the smallest fixed point `d` the
  template count holds ("the union at `eq:private-fixed` has just one permanent rise").
* `stripLeast_of_fixedTemplate`: `StripLeast S` from `StripFixedTemplate S` (the least clause is the
  divisibility `e(D - 2) = d`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

section Joint

variable {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g : ℕ}

/-- A joint period of the private levels `v ≤ n` that is a positive multiple of `g`. -/
def IsJoint (g : ℕ) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (n : ℤ) (c : ℕ) : Prop :=
  0 < c ∧ g ∣ c ∧ PrivJoint g c M n

/-- `e(n)`: the least joint period at the levels `v ≤ n`. -/
noncomputable def eLev (g : ℕ) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (n : ℤ) : ℕ :=
  sInf {c | IsJoint g M n c}

theorem privJoint_mono {c : ℕ} {n n' : ℤ} (h : n ≤ n') (hJ : PrivJoint g c M n') :
    PrivJoint g c M n := fun v i hv hp => hJ v i (le_trans hv h) hp

theorem priv_shift {c : ℕ} (hgc : g ∣ c) {x : ℤ} (hx : ¬ (g : ℤ) ∣ x) : ¬ (g : ℤ) ∣ (x + c) := by
  intro h
  exact hx ((dvd_add_left (Int.natCast_dvd_natCast.2 hgc)).mp h)

theorem privJoint_add_aux {c c' : ℕ} {n : ℤ} (hgc : g ∣ c) (h1 : PrivJoint g c M n)
    (h2 : PrivJoint g c' M n) : PrivJoint g (c + c') M n := by
  intro v i hv hpriv
  have hp' : ¬ (g : ℤ) ∣ (((i + c : ℕ) : ℤ) + v) := by
    have := priv_shift hgc hpriv
    rwa [show ((i + c : ℕ) : ℤ) + v = (i : ℤ) + v + c by push_cast; ring]
  rw [show i + (c + c') = (i + c) + c' by ring, h2 v (i + c) hv hp', h1 v i hv hpriv]

theorem privJoint_sub_aux {c c' : ℕ} {n : ℤ} (hgc : g ∣ c) (hgc' : g ∣ c') (h1 : PrivJoint g c M n)
    (h2 : PrivJoint g c' M n) (hlt : c < c') : PrivJoint g (c' - c) M n := by
  intro v i hv hpriv
  obtain ⟨e, he⟩ : ∃ e, c' = c + e := ⟨c' - c, by omega⟩
  have hge : g ∣ e := by
    have : g ∣ c + e := he ▸ hgc'
    exact (Nat.dvd_add_right hgc).mp this
  have he' : c' - c = e := by omega
  rw [he']
  have hp' : ¬ (g : ℤ) ∣ (((i + e : ℕ) : ℤ) + v) := by
    have := priv_shift hge hpriv
    rwa [show ((i + e : ℕ) : ℤ) + v = (i : ℤ) + v + e by push_cast; ring]
  have := h1 v (i + e) hv hp'
  have h3 := h2 v i hv hpriv
  rw [he, show i + (c + e) = i + e + c by ring] at h3
  rw [← this, h3]

theorem isJoint_mul {c : ℕ} {n : ℤ} (hj : IsJoint g M n c) (k : ℕ) (hk : 0 < k) :
    IsJoint g M n (c * k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hj
    · obtain ⟨h1, h2, h3⟩ := ih hk'
      refine ⟨Nat.mul_pos hj.1 (Nat.succ_pos k), dvd_mul_of_dvd_left hj.2.1 _, ?_⟩
      rw [show c * (k + 1) = c * k + c by ring]
      exact privJoint_add_aux h2 h3 hj.2.2

theorem isJoint_p (hgp : g ∣ p) (hp : 0 < p) (n : ℤ) : IsJoint g M n p :=
  ⟨hp, hgp, fun v i _ _ => sLevel_add_p M v i⟩

theorem eLev_mem {n : ℤ} (hne : ∃ c, IsJoint g M n c) : IsJoint g M n (eLev g M n) :=
  Nat.sInf_mem hne

/-- `e(n)` divides every joint period: the shifts form a subgroup. -/
theorem eLev_dvd {n : ℤ} (hne : ∃ c, IsJoint g M n c) {c : ℕ} (hc : IsJoint g M n c) :
    eLev g M n ∣ c := by
  set e := eLev g M n with he
  obtain ⟨he0, hge, hJe⟩ := eLev_mem hne
  have hle : e ≤ c := Nat.sInf_le (show c ∈ {c | IsJoint g M n c} from hc)
  have hmod : c % e = 0 := by
    by_contra hr
    have hrpos : 0 < c % e := Nat.pos_of_ne_zero hr
    have hdiv : e * (c / e) + c % e = c := Nat.div_add_mod c e
    have hq : 0 < c / e := Nat.div_pos hle he0
    have hmul := isJoint_mul ⟨he0, hge, hJe⟩ (c / e) hq
    have hlt : e * (c / e) < c := by
      generalize e * (c / e) = t at hdiv ⊢
      omega
    have hsub := privJoint_sub_aux hmul.2.1 hc.2.1 hmul.2.2 hc.2.2 hlt
    have hgr : g ∣ c - e * (c / e) := Nat.dvd_sub hc.2.1 hmul.2.1
    have hr' : c - e * (c / e) = c % e := by
      generalize e * (c / e) = t at hdiv ⊢
      omega
    rw [hr'] at hsub hgr
    have hmem : IsJoint g M n (c % e) := ⟨hrpos, hgr, hsub⟩
    have h1 : e ≤ c % e := Nat.sInf_le (show c % e ∈ {c | IsJoint g M n c} from hmem)
    have h2 : c % e < e := Nat.mod_lt c he0
    omega
  exact Nat.dvd_of_mod_eq_zero hmod

/-- The periods increase by divisibility with the depth. -/
theorem eLev_dvd_eLev {n n' : ℤ} (h : n ≤ n') (hne : ∃ c, IsJoint g M n c)
    (hne' : ∃ c, IsJoint g M n' c) : eLev g M n ∣ eLev g M n' := by
  obtain ⟨h1, h2, h3⟩ := eLev_mem hne'
  exact eLev_dvd hne ⟨h1, h2, privJoint_mono h h3⟩

end Joint

section Fixed

variable {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g D : ℕ}

theorem exists_joint (hgp : g ∣ p) (hp : 0 < p) (n : ℤ) : ∃ c, IsJoint g M n c :=
  ⟨p, isJoint_p hgp hp n⟩

/-- Every `e(c - 2)`, `c ≤ D`, is realized as a divisor of `D`; descending from a divisor `c` of
`D` with `e(c - 2) ∣ c` reaches a fixed point `e(d - 2) = d` with `d ∣ c`
("Iteration of `c ↦ e(c - 2)` from `d_*` decreases by divisibility"). -/
theorem exists_fixed_below (hg2 : 2 ≤ g) (hgp : g ∣ p) (hp : 0 < p) (hDp : D ∣ p) :
    ∀ c : ℕ, g ∣ c → c ∣ D → eLev g M ((c : ℤ) - 2) ∣ c →
      ∃ d : ℕ, g ∣ d ∧ d ∣ c ∧ eLev g M ((d : ℤ) - 2) = d := by
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDp hp
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hgc hcD hdiv
    have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hcD hD0
    obtain ⟨h1, h2, h3⟩ := eLev_mem (exists_joint (M := M) hgp hp ((c : ℤ) - 2))
    by_cases heq : eLev g M ((c : ℤ) - 2) = c
    · exact ⟨c, hgc, dvd_rfl, heq⟩
    · have hle : eLev g M ((c : ℤ) - 2) ≤ c := Nat.le_of_dvd hc0 hdiv
      have hlt : eLev g M ((c : ℤ) - 2) < c := lt_of_le_of_ne hle heq
      set c1 := eLev g M ((c : ℤ) - 2) with hc1
      have hdvd : eLev g M ((c1 : ℤ) - 2) ∣ c1 := by
        have := eLev_dvd_eLev (M := M) (g := g) (n := (c1 : ℤ) - 2) (n' := (c : ℤ) - 2)
          (by omega) (exists_joint hgp hp _) (exists_joint hgp hp _)
        exact this
      obtain ⟨d, hgd, hdc, hd⟩ := ih c1 hlt h2 (dvd_trans hdiv hcD) hdvd
      exact ⟨d, hgd, dvd_trans hdc hdiv, hd⟩

/-- **The smallest fixed point** `e(d - 2) = d`, `g ∣ d ∣ D` (`eq:private-fixed`), and "no proper
divisor `g ∣ c ∣ d` can satisfy `e(c - 2) ∣ c`". -/
theorem exists_fixed_point (hg2 : 2 ≤ g) (hgD : g ∣ D) (hDp : D ∣ p) (hp : 0 < p)
    (hJ : PrivJoint g D M ((D : ℤ) - 2)) :
    ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ eLev g M ((d : ℤ) - 2) = d ∧
      ∀ c : ℕ, g ∣ c → c ∣ d → c < d → ¬ eLev g M ((c : ℤ) - 2) ∣ c := by
  classical
  have hgp : g ∣ p := dvd_trans hgD hDp
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDp hp
  have hDj : IsJoint g M ((D : ℤ) - 2) D := ⟨hD0, hgD, hJ⟩
  have hex : ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ eLev g M ((d : ℤ) - 2) = d :=
    exists_fixed_below hg2 hgp hp hDp D hgD dvd_rfl
      (eLev_dvd (exists_joint hgp hp _) hDj)
  let P : ℕ → Prop := fun d => g ∣ d ∧ d ∣ D ∧ eLev g M ((d : ℤ) - 2) = d
  obtain ⟨d0, hd0⟩ : ∃ d0, P d0 := hex
  have hP : ∃ d, P d := ⟨d0, hd0⟩
  refine ⟨Nat.find hP, (Nat.find_spec hP).1, (Nat.find_spec hP).2.1, (Nat.find_spec hP).2.2, ?_⟩
  intro c hgc hcd hlt hdiv
  have hcD : c ∣ D := dvd_trans hcd (Nat.find_spec hP).2.1
  obtain ⟨d, hgd, hdc, hd⟩ := exists_fixed_below hg2 hgp hp hDp c hgc hcD hdiv
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hcD hD0
  have hmin := Nat.find_min' hP (show P d from ⟨hgd, dvd_trans hdc hcD, hd⟩)
  have := Nat.le_of_dvd hc0 hdc
  omega

end Fixed

section Assembly

/-- **The content of (1) ⇒ (3)**: at the smallest fixed point `e(d - 2) = d` of `eq:private-fixed` the
union of the labels mod `d` is a template ("the union at `eq:private-fixed` has just one permanent
rise ... The sole rise gives excess one").  This is the part of the proof of `prop:private-period`
that is not algebra over `PrivJoint`; it is a named input. -/
def StripFixedTemplate (S : AnyStrip LambdaField p jtSeries) : Prop :=
  ∀ g d D : ℕ, 2 ≤ g → g ∣ d → d ∣ D → D ∣ p →
    PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) →
    eLev g (cycProj S.L jtSeries S.û) ((d : ℤ) - 2) = d →
    (∀ c : ℕ, g ∣ c → c ∣ d → c < d →
      ¬ eLev g (cycProj S.L jtSeries S.û) ((c : ℤ) - 2) ∣ c) →
    StripTmpl S d

/-- **`StripLeast` from `StripFixedTemplate`**: the least clause is the divisibility
`e(D - 2) = d` ("the lists through depth `d - 2` already require `d`"). -/
theorem stripLeast_of_fixedTemplate (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (h : StripFixedTemplate S) : StripLeast S := by
  intro g D hg hgD hDp hJ
  obtain ⟨d, hgd, hdD, he, hmin⟩ := exists_fixed_point (M := cycProj S.L jtSeries S.û) hg hgD hDp hp hJ
  have hT := h g d D hg hgd hdD hDp hJ he hmin
  refine ⟨d, hgd, hdD, hT, ?_⟩
  intro c hc hgc hJc
  have hgp : g ∣ p := dvd_trans hgD hDp
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDp hp
  have hdp : d ∣ p := dvd_trans hdD hDp
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdD hD0
  have hoff := offGrid_of_stripTmpl hp S hdp hT ((D : ℤ) - 2)
  have hdj : IsJoint g (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) d :=
    ⟨hd0, hgd, privJoint_of_offGrid hgd le_rfl hoff⟩
  have h1 : eLev g (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) ∣ d :=
    eLev_dvd (exists_joint hgp hp _) hdj
  have h2 : d ∣ eLev g (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) := by
    rw [← he]
    exact eLev_dvd_eLev (by have := Nat.le_of_dvd hD0 hdD; omega) (exists_joint hgp hp _)
      (exists_joint hgp hp _)
  have h3 : eLev g (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) = d := Nat.dvd_antisymm h1 h2
  have h4 : eLev g (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) ∣ c :=
    eLev_dvd (exists_joint hgp hp _) ⟨hc, hgc, hJc⟩
  rw [h3] at h4
  exact Nat.le_of_dvd hc h4

/-- **`LemPrivatePeriod` from `StripFixedTemplate`** for the four strips of every `SubgroupContext`. -/
theorem lemPrivatePeriod_of_fixedTemplate
    (h : ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
        ∀ S ∈ [S₁, S₂, S₃, S₄], StripFixedTemplate S) : LemPrivatePeriod :=
  lemPrivatePeriod_of_stripLeast fun p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS =>
    stripLeast_of_fixedTemplate (by have := ctx.setting.shift.hp; omega) S
      (h p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS)

end Assembly

end SkewRestorationClock.Domino
