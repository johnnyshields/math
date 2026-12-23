/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.CommonInnerAux

/-!
# The layer of a pair of ribbons with a common suffix

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `prop:layer` (`eq:layer`), in cut-set form.

Let `F = (A ∘ K) ∘ S` and `H = (A' ∘ K*) ∘ S`, with `K` of weight `k ≥ 2` having no common inner
weight with `K*` above one, and `S` of weight `e`.  Sampling at the multiples of `e` dilates the
births by `e` (`births_sample`); the births of the samples `A ∘ K`, `A' ∘ K*` are those of `K, K*`
up to the weight `k`, and none occur after, because the graph on the first `k` vertices is connected
(`conn_ext`).  Hence the births of `F, H` are `e` times those of `K, K*`, `D(F, H) = e`, and from
the total `e k - 1` on the components of `H_t` are the residues modulo `e`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-! ### The births depend only on the bits up to `t` -/

/-- The births up to `t` depend only on the bits at positions at most `t`. -/
lemma births_congr {P Q P' Q' : Finset ℕ} {t : ℕ}
    (h : ∀ x ≤ t, (x ∈ P ↔ x ∈ P') ∧ (x ∈ Q ↔ x ∈ Q')) : births P Q t = births P' Q' t := by
  induction t with
  | zero => rw [births_zero, births_zero]
  | succ t ih =>
    have ih' := ih (fun x hx => h x (by omega))
    have h1 := h (t + 1) le_rfl
    have key : t + 1 ∈ births P Q (t + 1) ↔ t + 1 ∈ births P' Q' (t + 1) := by
      rw [mem_births_succ_iff, mem_births_succ_iff, ih']
      have hb : ∀ s ∈ births P' Q' t,
          ((t + 1 - s ∈ P ↔ t + 1 ∉ P) ↔ (t + 1 - s ∈ P' ↔ t + 1 ∉ P')) := by
        intro s hs
        have hs' := (births_subset hs).2
        rw [(h (t + 1 - s) (by omega)).1, h1.1]
      constructor
      · rintro ⟨hr, hc⟩
        refine ⟨hr, ?_⟩
        rcases hc with hc | ⟨s, hs, hc⟩
        · left; rwa [h1.1, h1.2] at hc
        · exact Or.inr ⟨s, hs, (hb s hs).1 hc⟩
      · rintro ⟨hr, hc⟩
        refine ⟨hr, ?_⟩
        rcases hc with hc | ⟨s, hs, hc⟩
        · left; rwa [← h1.1, ← h1.2] at hc
        · exact Or.inr ⟨s, hs, (hb s hs).2 hc⟩
    by_cases hb : t + 1 ∈ births P Q (t + 1)
    · rw [births_succ_of_mem hb, births_succ_of_mem (key.mp hb), ih']
    · rw [births_succ_of_not_mem hb, births_succ_of_not_mem (fun h' => hb (key.mpr h')), ih']

/-! ### Dilation of paths -/

/-- A path of the sampled graph lifts to the dilated graph, at any offset. -/
lemma reach_lift_affine {B : Finset ℕ} {e r u t x y : ℕ} (hr : r + e * u ≤ t)
    (h : Reach B u x y) : Reach (B.image (e * ·)) t (r + e * x) (r + e * y) := by
  refine Relation.ReflTransGen.lift (fun z => r + e * z) ?_ x y h
  rintro a b ⟨ha, hb, d, hd, hab⟩
  change Adj (B.image (e * ·)) t (r + e * a) (r + e * b)
  have h1 := Nat.mul_le_mul_left e ha
  have h2 := Nat.mul_le_mul_left e hb
  refine ⟨by omega, by omega, e * d, Finset.mem_image_of_mem _ hd, ?_⟩
  rcases hab with h | h
  · left; subst h; ring
  · right; subst h; ring

/-- A path from `0` in the dilated graph stays on the multiples of `e` and descends to the sampled
graph. -/
lemma reach_dilate_inv {B : Finset ℕ} {e u : ℕ} (he : 0 < e) {z : ℕ}
    (h : Reach (B.image (e * ·)) (e * u) 0 z) : ∃ z', z = e * z' ∧ Reach B u 0 z' := by
  induction h with
  | refl => exact ⟨0, by simp, Relation.ReflTransGen.refl⟩
  | @tail c w _ hstep ih =>
    obtain ⟨z', rfl, hz⟩ := ih
    obtain ⟨hc, hw, d, hd, hd'⟩ := hstep
    obtain ⟨d', hdB, rfl⟩ := Finset.mem_image.mp hd
    have hz'u : z' ≤ u := Nat.le_of_mul_le_mul_left hc he
    rcases hd' with h | h
    · have hwu : e * (z' + d') ≤ e * u := by rw [Nat.mul_add]; omega
      exact ⟨z' + d', by rw [← h, Nat.mul_add], hz.tail ⟨hz'u, Nat.le_of_mul_le_mul_left hwu he,
        d', hdB, Or.inl rfl⟩⟩
    · have hle : e * d' ≤ e * z' := by omega
      have hd'z : d' ≤ z' := Nat.le_of_mul_le_mul_left hle he
      refine ⟨z' - d', ?_, hz.tail ⟨hz'u, by omega, d', hdB, Or.inr (by omega)⟩⟩
      rw [Nat.mul_sub]
      omega

/-! ### Sampling at the multiples of `e` -/

/-- Sampling at the multiples of `e`: the births of `X ∘ S`, `X' ∘ S` below the weight are `e`
times the births of `X, X'`. -/
lemma births_sample {e m : ℕ} {X X' S : Finset ℕ} (he : 0 < e) (hS : IsCutSet e S) :
    ∀ t, t < m * e → births (compCuts m X e S) (compCuts m X' e S) t =
      (births X X' (t / e)).image (e * ·) := by
  intro t
  induction t with
  | zero => intro _; simp [births_zero]
  | succ t ih =>
    intro htm
    have ih' := ih (by omega)
    by_cases hdvd : e ∣ t + 1
    · obtain ⟨u, hu⟩ := hdvd
      obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · subst h0; omega
        · omega⟩
      have hdiv1 : (t + 1) / e = v + 1 := by rw [hu]; exact Nat.mul_div_cancel_left _ he
      have hdiv0 : t / e = v := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; nlinarith
        · rw [Nat.mul_comm]; nlinarith
      rw [hdiv1]
      rw [hdiv0] at ih'
      have key : t + 1 ∈ births (compCuts m X e S) (compCuts m X' e S) (t + 1) ↔
          v + 1 ∈ births X X' (v + 1) := by
        rw [mem_births_succ_iff, mem_births_succ_iff, ih', hu]
        have hreach : Reach ((births X X' v).image (e * ·)) (e * (v + 1)) 0 (e * (v + 1)) ↔
            Reach (births X X' v) (v + 1) 0 (v + 1) := by
          constructor
          · intro h
            obtain ⟨z', hz', hr⟩ := reach_dilate_inv he h
            have : z' = v + 1 := Nat.eq_of_mul_eq_mul_left he hz'.symm
            rwa [this] at hr
          · intro h
            have := reach_lift_affine (r := 0) (e := e) (t := e * (v + 1)) (by simp) h
            simpa using this
        have hbit : ∀ (Y : Finset ℕ) (y : ℕ), e * y ∈ compCuts m Y e S ↔ y ∈ Y := fun Y y =>
          mem_compCuts_of_dvd he hS y
        rw [hreach, hbit, hbit]
        have hex : (∃ s ∈ (births X X' v).image (e * ·),
            (e * (v + 1) - s ∈ compCuts m X e S ↔ v + 1 ∉ X)) ↔
            ∃ s ∈ births X X' v, (v + 1 - s ∈ X ↔ v + 1 ∉ X) := by
          constructor
          · rintro ⟨s, hs, hc⟩
            obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
            refine ⟨s', hs', ?_⟩
            rw [← Nat.mul_sub, hbit] at hc
            exact hc
          · rintro ⟨s, hs, hc⟩
            refine ⟨e * s, Finset.mem_image_of_mem _ hs, ?_⟩
            rw [← Nat.mul_sub, hbit]
            exact hc
        rw [hex]
      by_cases hb : v + 1 ∈ births X X' (v + 1)
      · rw [births_succ_of_mem (key.mpr hb), births_succ_of_mem hb, ih', Finset.image_insert, hu]
      · rw [births_succ_of_not_mem (fun h' => hb (key.mp h')), births_succ_of_not_mem hb, ih']
    · rw [Nat.succ_div_of_not_dvd hdvd, ← ih']
      refine births_succ_of_not_mem ?_
      intro hmem
      obtain ⟨-, hc⟩ := mem_births_succ_iff.1 hmem
      have hbit : ∀ (Y : Finset ℕ) (x : ℕ), ¬ e ∣ x → x < m * e →
          (x ∈ compCuts m Y e S ↔ x % e ∈ S) := fun Y x hx hxm =>
        mem_compCuts_of_not_dvd he hS hx hxm
      rcases hc with hc | ⟨s, hs, hc⟩
      · rw [hbit X _ hdvd htm, hbit X' _ hdvd htm] at hc
        tauto
      · have hs1 := (births_subset hs).2
        rw [ih'] at hs
        obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hs
        have hs1 : e * s' ≤ t + 1 := by omega
        have hnd : ¬ e ∣ t + 1 - e * s' := fun h' => hdvd (by
          have := Nat.dvd_add h' (Dvd.intro s' rfl : e ∣ e * s')
          rwa [Nat.sub_add_cancel hs1] at this)
        have hmod : (t + 1 - e * s') % e = (t + 1) % e := Nat.sub_mul_mod hs1
        rw [hbit X _ hnd (by omega), hbit X _ hdvd htm, hmod] at hc
        tauto

/-! ### The samples -/

/-- The first `k` bits of `A ∘ K` are those of `K`. -/
lemma mem_cells {k m : ℕ} {K A : Finset ℕ} (hk : 0 < k) (hKc : IsCutSet k K) (hAc : IsCutSet m A)
    (hm : 0 < m) {x : ℕ} (hx : x < k) : x ∈ compCuts m A k K ↔ x ∈ K := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · constructor
    · intro h
      exact absurd (Finset.mem_Ioo.mp (compCuts_isCutSet hk hAc hKc h)).1 (lt_irrefl 0)
    · intro h
      exact absurd (Finset.mem_Ioo.mp (hKc h)).1 (lt_irrefl 0)
  · have hnd : ¬ k ∣ x := Nat.not_dvd_of_pos_of_lt hx0 hx
    rw [mem_compCuts_of_not_dvd hk hKc hnd (lt_of_lt_of_le hx (Nat.le_mul_of_pos_left k hm)),
      Nat.mod_eq_of_lt hx]

/-- Once the graph on the first `k` vertices is connected, so are the longer graphs. -/
lemma conn_ext {B : Finset ℕ} {k : ℕ} (hk : 2 ≤ k) (h0 : ∀ x ≤ k - 1, Reach B (k - 1) 0 x) :
    ∀ t, k - 1 ≤ t → ∀ x ≤ t, Reach B t 0 x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro x hx; exact h0 x hx
  | succ t ht ih =>
    intro x hx
    by_cases hxt : x ≤ t
    · exact reach_mono (Finset.Subset.refl _) (by omega) (ih x hxt)
    · have hx' : x = t + 1 := by omega
      subst hx'
      have hs : t + 1 - (k - 1) ≤ t := by omega
      have h1 := reach_shift (Finset.Subset.refl B) (by omega : k - 1 ≤ t + 1) (Nat.zero_le _)
        le_rfl (h0 (k - 1) le_rfl) (s := t + 1 - (k - 1)) (by omega)
      have h2 := reach_mono (Finset.Subset.refl _) (by omega : t ≤ t + 1) (ih _ hs)
      rw [Nat.zero_add, show k - 1 + (t + 1 - (k - 1)) = t + 1 by omega] at h1
      exact reach_trans h2 h1

/-- The births of the samples `A ∘ K`, `A' ∘ K'` are those of `K, K'`, which stop at the weight
`k`. -/
lemma births_cells {k m : ℕ} {K K' A A' : Finset ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hKc : IsCutSet k K) (hK'c : IsCutSet k K') (hAc : IsCutSet m A) (hA'c : IsCutSet m A')
    (h0 : ∀ x ≤ k - 1, Reach (births K K' (k - 1)) (k - 1) 0 x) :
    ∀ u, births (compCuts m A k K) (compCuts m A' k K') u = births K K' (min u (k - 1)) := by
  intro u
  induction u with
  | zero => simp [births_zero]
  | succ u ih =>
    by_cases hu : u + 1 ≤ k - 1
    · rw [Nat.min_eq_left hu]
      refine births_congr fun x hx => ⟨mem_cells (by omega) hKc hAc hm (by omega),
        mem_cells (by omega) hK'c hA'c hm (by omega)⟩
    · have hmin : min (u + 1) (k - 1) = k - 1 := Nat.min_eq_right (by omega)
      have hmin' : min u (k - 1) = k - 1 := Nat.min_eq_right (by omega)
      rw [hmin]
      rw [hmin'] at ih
      have hnot : u + 1 ∉ births (compCuts m A k K) (compCuts m A' k K') (u + 1) := by
        intro hmem
        obtain ⟨hr, -⟩ := mem_births_succ_iff.1 hmem
        rw [ih] at hr
        exact hr (conn_ext hk h0 (u + 1) (by omega) (u + 1) le_rfl)
      rw [births_succ_of_not_mem hnot, ih]

/-! ### The layer -/

/-- `prop:layer`, abstract form: `F = (A ∘ K) ∘ S`, `H = (A' ∘ K*) ∘ S` with `K` of weight at
least two, no common inner weight with `K*` above one, and `S` of weight `e`.  All births of `F, H`
are `e` times the births of `K, K*`; `D(F, H) = e`; from `t = e k - 1` on the components of `H_t`
are the residues modulo `e`. -/
theorem layer_abstract {k e m : ℕ} {K A A' S F H : Finset ℕ} (hk2 : 2 ≤ k) (he : 0 < e)
    (hm : 0 < m) (hKc : IsCutSet k K) (hAc : IsCutSet m A) (hA'c : IsCutSet m A')
    (hSc : IsCutSet e S) (hD : commonInnerWeight k K (revCuts k K) = 1)
    (hF : F = compCuts (m * k) (compCuts m A k K) e S)
    (hH : H = compCuts (m * k) (compCuts m A' k (revCuts k K)) e S)
    (hGe : G (m * k * e) F = G (m * k * e) H) :
    births F H (m * k * e - 1) = (births K (revCuts k K) (k - 1)).image (e * ·) ∧
      commonInnerWeight (m * k * e) F H = e ∧
      ∀ t, e * k - 1 ≤ t → t < m * k * e → ∀ a ≤ t, ∀ b ≤ t,
        (Reach (births F H t) t a b ↔ a ≡ b [MOD e]) := by
  have hk0 : 0 < k := by omega
  have hK'c := revCuts_isCutSet hKc
  have hKG : G k K = G k (revCuts k K) := (G_revCuts k K hKc).symm
  have h0 : ∀ x ≤ k - 1, Reach (births K (revCuts k K) (k - 1)) (k - 1) 0 x := fun x hx =>
    (finest_residues ⟨hk0, hKc, hK'c, hKG⟩ 0 (Nat.zero_le _) x hx).mpr (by
      rw [hD]; exact Nat.modEq_one)
  set B := births K (revCuts k K) (k - 1) with hB
  have hXc : IsCutSet (m * k) (compCuts m A k K) := compCuts_isCutSet hk0 hAc hKc
  have hX'c : IsCutSet (m * k) (compCuts m A' k (revCuts k K)) :=
    compCuts_isCutSet hk0 hA'c hK'c
  have hFc : IsCutSet (m * k * e) F := by rw [hF]; exact compCuts_isCutSet he hXc hSc
  have hHc : IsCutSet (m * k * e) H := by rw [hH]; exact compCuts_isCutSet he hX'c hSc
  have hN : 0 < m * k * e := Nat.mul_pos (Nat.mul_pos hm hk0) he
  have hbirths : ∀ t, t < m * k * e → births F H t = (births K (revCuts k K)
      (min (t / e) (k - 1))).image (e * ·) := by
    intro t ht
    rw [hF, hH, births_sample he hSc t ht,
      births_cells hk2 hm hKc hK'c hAc hA'c h0]
  have hke : k * e ≤ m * k * e := by
    rw [Nat.mul_comm m k]
    exact Nat.mul_le_mul_right e (Nat.le_mul_of_pos_right k hm)
  have hbig : ∀ t, e * k - 1 ≤ t → k - 1 ≤ t / e := by
    intro t ht
    apply (Nat.le_div_iff_mul_le he).2
    have : (k - 1) * e = k * e - e := Nat.sub_mul k 1 e |>.trans (by simp)
    rw [Nat.mul_comm e k] at ht
    omega
  have hbt : ∀ t, e * k - 1 ≤ t → t < m * k * e → births F H t = B.image (e * ·) := by
    intro t ht1 ht2
    rw [hbirths t ht2, Nat.min_eq_right (hbig t ht1)]
  have hall : ∀ d ∈ B.image (e * ·), e ∣ d := by
    intro d hd
    obtain ⟨d', -, rfl⟩ := Finset.mem_image.mp hd
    exact Dvd.intro d' rfl
  have hcomp : ∀ t, e * k - 1 ≤ t → t < m * k * e → ∀ a ≤ t, ∀ b ≤ t,
      (Reach (births F H t) t a b ↔ a ≡ b [MOD e]) := by
    intro t ht1 ht2 a ha b hb
    rw [hbt t ht1 ht2]
    constructor
    · exact reach_modEq hall
    · intro hab
      set r := a % e with hr
      have hre : r < e := Nat.mod_lt _ he
      have hbr : b % e = r := hab.symm
      set a' := a / e with ha'
      set b' := b / e with hb'
      have haeq : a = r + e * a' := (Nat.mod_add_div a e).symm
      have hbeq : b = r + e * b' := by rw [← hbr]; exact (Nat.mod_add_div b e).symm
      set t'' := (t - r) / e with ht''
      have hrt : r + e * t'' ≤ t := by
        have h1 : e * t'' ≤ t - r := Nat.mul_div_le (t - r) e
        have h2 : r ≤ a := Nat.mod_le a e
        omega
      have hk'' : k - 1 ≤ t'' := by
        apply (Nat.le_div_iff_mul_le he).2
        have : (k - 1) * e = k * e - e := Nat.sub_mul k 1 e |>.trans (by simp)
        rw [Nat.mul_comm e k] at ht1
        omega
      have ha'' : a' ≤ t'' := by
        apply (Nat.le_div_iff_mul_le he).2
        rw [Nat.mul_comm]
        omega
      have hb'' : b' ≤ t'' := by
        apply (Nat.le_div_iff_mul_le he).2
        rw [Nat.mul_comm]
        omega
      have p1 := conn_ext hk2 h0 t'' hk'' a' ha''
      have p2 := conn_ext hk2 h0 t'' hk'' b' hb''
      have p3 := reach_trans (reach_symm p1) p2
      have := reach_lift_affine (e := e) (r := r) (t := t) hrt p3
      rw [← haeq, ← hbeq] at this
      exact this
  refine ⟨?_, ?_, hcomp⟩
  · have hge : e * k - 1 ≤ m * k * e - 1 := by
      rw [Nat.mul_comm e k]
      omega
    rw [hbt _ hge (by omega)]
  · -- `D(F, H) = e`
    have hci : CommonInner (m * k * e) F H e := by
      refine commonInner_of_decomp he rfl ?_ ?_ hSc hF hH
      · exact hXc
      · exact hX'c
    have hdvd := commonInner_dvd ⟨hN, hFc, hHc, hGe⟩ hci
    have hrefl := (finest_residues ⟨hN, hFc, hHc, hGe⟩ 0 (Nat.zero_le _) e (by
      have : 2 * e ≤ m * k * e := by
        have hmk : 2 ≤ m * k := le_trans hk2 (Nat.le_mul_of_pos_left k hm)
        exact Nat.mul_le_mul_right e hmk
      omega)).1 (by
      have hge : e * k - 1 ≤ m * k * e - 1 := by
        rw [Nat.mul_comm e k]
        omega
      have := (hcomp (m * k * e - 1) hge (by omega) 0 (Nat.zero_le _) e (by
        have : 2 * e ≤ m * k * e := by
          have hmk : 2 ≤ m * k := le_trans hk2 (Nat.le_mul_of_pos_left k hm)
          exact Nat.mul_le_mul_right e hmk
        omega)).2 (by
        change 0 % e = e % e
        rw [Nat.mod_self, Nat.zero_mod])
      exact this)
    exact Nat.dvd_antisymm (Nat.modEq_zero_iff_dvd.1 hrefl.symm) hdvd

end SkewRibbonCuts
