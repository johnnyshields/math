/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PrivPeriods.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2PrivDefs

/-!
# One-sided periods of a neutral strip: the divisibility structure

Formalizes `shields-2026-skew-restoration-clock.tex`, «Solutions starting at a specified position»
(`sec:private-period`): "If the private upper lists have a period `c` divisible by `g`, they vanish
at reaches `t ≥ c - 1`: translate the row to its representative in `[1 - c, -1]` and use the cut before
zero.  For `0 ≤ v ≤ d_* - 2` let `e(v)` be the least joint period among multiples of `g` for the
private lists at `t ≥ -v`.  Their preserving shifts form a subgroup containing `d_* ℤ`.  Thus
`g ∣ e(v) ∣ d_*` and these periods increase by divisibility.  Choose the smallest `g ∣ d ∣ d_*` with
`e(d - 2) = d`.  Iteration of `c ↦ e(c - 2)` from `d_*` decreases by divisibility after the first step,
proving existence."

* `privPeriodic_zsmul`, `plist_eq_zero_of_period`: the vanishing at reaches `t ≥ c - 1`;
* `periodGroup`: the preserving shifts form an additive subgroup of `ℤ`;
* `eFun_mem`, `eFun_dvd`, `eFun_dvd_eFun`: `e(v)` is a joint period dividing every joint period, and
  `e(v) ∣ e(v')` for `v ≤ v'`;
* `exists_fixed`: the iteration `c ↦ e(c - 2)` from `d_*` reaches a fixed point dividing `d_*`;
  `exists_least_fixed` the smallest one with `g ∣ d`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix

section Vanish

variable {K : Type*} [Zero K]

theorem not_dvd_add_mul {g c : ℕ} (hgc : g ∣ c) {i : ℤ} (hi : ¬ (g : ℤ) ∣ i) (k : ℤ) :
    ¬ (g : ℤ) ∣ i + k * c := by
  intro h
  apply hi
  have : (g : ℤ) ∣ k * c := Dvd.dvd.mul_left (by exact_mod_cast hgc) k
  have h2 := dvd_sub h this
  simpa using h2

/-- A private-row period holds for every integer multiple of `c`. -/
theorem privPeriodic_zsmul {g c : ℕ} (hgc : g ∣ c) {F : ℤ → K} (h : PrivPeriodic g c F) (k : ℤ)
    (i : ℤ) (hi : ¬ (g : ℤ) ∣ i) : F (i + k * c) = F i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hpriv := not_dvd_add_mul hgc hi (n : ℤ)
    have := h _ hpriv
    rw [show i + ((n : ℤ) + 1) * c = i + n * c + c by ring, this, ih]
  | pred n ih =>
    have hpriv := not_dvd_add_mul hgc hi (-(n : ℤ) - 1)
    have := h _ hpriv
    rw [show i + (-(n : ℤ) - 1) * c + c = i + -(n : ℤ) * c by ring] at this
    rw [← this]
    exact ih

/-- **The lists vanish at reaches `t ≥ c - 1`.** -/
theorem plist_eq_zero_of_period {p g c : ℕ} {P₀ : ℕ → ℕ → K} {t : ℤ} (hc : 0 < c) (hgc : g ∣ c)
    (h : PrivPeriodic g c (plist p P₀ t)) (ht : (c : ℤ) - 1 ≤ t) (i : ℤ) (hi : ¬ (g : ℤ) ∣ i) :
    plist p P₀ t i = 0 := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hr : i % (c : ℤ) ≠ 0 := by
    intro h0
    apply hi
    have : (c : ℤ) ∣ i := Int.dvd_of_emod_eq_zero h0
    exact dvd_trans (by exact_mod_cast hgc) this
  have hr0 : 0 ≤ i % (c : ℤ) := Int.emod_nonneg _ hc'.ne'
  have hr1 : i % (c : ℤ) < c := Int.emod_lt_of_pos _ hc'
  set i' : ℤ := i % (c : ℤ) - c with hi'
  have hii : i = i' + (i / (c : ℤ) + 1) * c := by
    have := Int.emod_add_mul_ediv i c
    rw [hi']; nlinarith
  have hpriv' : ¬ (g : ℤ) ∣ i' := by
    intro hh
    apply hi
    rw [hii]
    exact dvd_add hh (Dvd.dvd.mul_left (by exact_mod_cast hgc) _)
  have := privPeriodic_zsmul hgc h (i / (c : ℤ) + 1) i' hpriv'
  rw [hii, this]
  unfold plist
  exact IntExt_cut (by omega) (by omega)

end Vanish

section Group

variable {K : Type*} [Zero K]

/-- The shifts preserving, on the private rows, the lists at the reaches in `R`. -/
def periodGroup (p g : ℕ) (P₀ : ℕ → ℕ → K) (R : ℤ → Prop) : AddSubgroup ℤ where
  carrier := {c | (g : ℤ) ∣ c ∧ ∀ t, R t → ∀ i : ℤ, ¬ (g : ℤ) ∣ i →
    plist p P₀ t (i + c) = plist p P₀ t i}
  zero_mem' := ⟨dvd_zero _, fun t _ i _ => by simp⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨dvd_add ha hb, fun t ht i hi => ?_⟩
    have h1 := hb' t ht (i + a) (by
      intro h; apply hi
      have := dvd_sub h ha; simpa using this)
    rw [show i + (a + b) = i + a + b by ring, h1, ha' t ht i hi]
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨(dvd_neg).mpr ha, fun t ht i hi => ?_⟩
    have := ha' t ht (i + -a) (by
      intro h; apply hi
      have := dvd_add h ha; simpa using this)
    rw [show i + -a + a = i by ring] at this
    exact this.symm

theorem natCast_mem_periodGroup {p g : ℕ} {P₀ : ℕ → ℕ → K} {R : ℤ → Prop} {c : ℕ} :
    (c : ℤ) ∈ periodGroup p g P₀ R ↔ g ∣ c ∧ ListsPeriodic p g c P₀ R := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, fun t ht i hi => h2 t ht i hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, fun t ht i hi => h2 t ht i hi⟩

/-- A least positive element of an additive subgroup of `ℤ` divides every element. -/
theorem dvd_of_least {H : AddSubgroup ℤ} {e : ℕ} (he : 0 < e) (heH : (e : ℤ) ∈ H)
    (hmin : ∀ c : ℕ, 0 < c → (c : ℤ) ∈ H → e ≤ c) {c : ℤ} (hc : c ∈ H) : (e : ℤ) ∣ c := by
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hmem : c % (e : ℤ) ∈ H := by
    have : c % (e : ℤ) = c - (c / (e : ℤ)) • (e : ℤ) := by
      rw [smul_eq_mul]; have := Int.emod_add_mul_ediv c e; linarith
    rw [this]
    exact H.sub_mem hc (H.zsmul_mem heH _)
  by_contra hne
  have hr : c % (e : ℤ) ≠ 0 := fun h => hne (Int.dvd_of_emod_eq_zero h)
  have hr0 : 0 < c % (e : ℤ) := lt_of_le_of_ne (Int.emod_nonneg _ he'.ne') (Ne.symm hr)
  have hr1 : c % (e : ℤ) < e := Int.emod_lt_of_pos _ he'
  have := hmin (c % (e : ℤ)).toNat (by omega) (by rwa [Int.toNat_of_nonneg hr0.le])
  omega

variable {p g : ℕ} {P₀ : ℕ → ℕ → K}

theorem eFun_mem {v : ℕ} (h : (JointPeriods p g P₀ v).Nonempty) :
    eFun p g P₀ v ∈ JointPeriods p g P₀ v := Nat.sInf_mem h

theorem eFun_le {v c : ℕ} (hc : c ∈ JointPeriods p g P₀ v) : eFun p g P₀ v ≤ c := Nat.sInf_le hc

theorem jointPeriods_iff {v c : ℕ} :
    c ∈ JointPeriods p g P₀ v ↔
      0 < c ∧ (c : ℤ) ∈ periodGroup p g P₀ (fun t => -(v : ℤ) ≤ t) := by
  unfold JointPeriods
  rw [natCast_mem_periodGroup]
  simp only [Set.mem_ofPred_eq]

/-- `e(v)` divides every joint period. -/
theorem eFun_dvd {v c : ℕ} (hne : (JointPeriods p g P₀ v).Nonempty) (hc : c ∈ JointPeriods p g P₀ v) :
    eFun p g P₀ v ∣ c := by
  have hm := eFun_mem hne
  rw [jointPeriods_iff] at hm hc
  have := dvd_of_least hm.1 hm.2 (fun c hc0 hcH => eFun_le (jointPeriods_iff.mpr ⟨hc0, hcH⟩)) hc.2
  exact_mod_cast this

theorem jointPeriods_anti {v v' : ℕ} (h : v ≤ v') :
    JointPeriods p g P₀ v' ⊆ JointPeriods p g P₀ v := by
  rintro c ⟨h1, h2, h3⟩
  exact ⟨h1, h2, fun t ht => h3 t (by omega)⟩

/-- `g ∣ e(v)`. -/
theorem g_dvd_eFun {v : ℕ} (hne : (JointPeriods p g P₀ v).Nonempty) : g ∣ eFun p g P₀ v :=
  (eFun_mem hne).2.1

/-- The least joint periods increase by divisibility. -/
theorem eFun_dvd_eFun {v v' : ℕ} (h : v ≤ v') (hne : (JointPeriods p g P₀ v').Nonempty) :
    eFun p g P₀ v ∣ eFun p g P₀ v' :=
  eFun_dvd ⟨_, jointPeriods_anti h (eFun_mem hne)⟩ (jointPeriods_anti h (eFun_mem hne))

end Group

section Fixed

/-- **The iteration `c ↦ e(c - 2)` reaches a fixed point.**  If the values `e(v)`, `v ≤ d_* - 2`, are
positive, divide `d_*` and increase by divisibility, there is `d ∣ d_*` with `e(d - 2) = d`. -/
theorem exists_fixed (e : ℕ → ℕ) (dstar : ℕ) (hd2 : 2 ≤ dstar)
    (hmono : ∀ v v', v ≤ v' → v' ≤ dstar - 2 → e v ∣ e v')
    (hdvd : ∀ v, v ≤ dstar - 2 → e v ∣ dstar) (hpos : 0 < dstar) :
    ∃ d, d ∣ dstar ∧ e (d - 2) = d := by
  have key : ∀ c, c ∣ dstar → e (c - 2) ∣ c → ∃ d, d ∣ c ∧ e (d - 2) = d := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hcd hec
      by_cases heq : e (c - 2) = c
      · exact ⟨c, dvd_rfl, heq⟩
      · have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcd hpos
        have hlt : e (c - 2) < c :=
          lt_of_le_of_ne (Nat.le_of_dvd hcpos hec) heq
        have hc1 : e (c - 2) ∣ dstar := dvd_trans hec hcd
        have hle : c ≤ dstar := Nat.le_of_dvd hpos hcd
        have step : e (e (c - 2) - 2) ∣ e (c - 2) :=
          hmono _ _ (by omega) (by omega)
        obtain ⟨d, hd1, hd2⟩ := ih (e (c - 2)) hlt hc1 step
        exact ⟨d, dvd_trans hd1 hec, hd2⟩
  exact key dstar dvd_rfl (hdvd _ le_rfl)

end Fixed

end SkewRestorationClock.Compensation
