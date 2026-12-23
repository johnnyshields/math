-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/SignedCap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/SignedCap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/SignedCap.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The signed cap lemma

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Signed cap routing" (`sec:boundary`,
`ge:signed-cap`).

Two binary words `US`, `UT` on `[0, H]`, `H = m g + a`, are `g`-periodic away from their variable
phases `p`, `q`, with phase caps `US p = UT q = 0` and `US (m g + p) = UT (m g + q) = 1`.  Their
complete comparison under the shift `u` differs from zero in exactly one position `e`.  Filling
the variable residue of each native word by a constant `c` gives the *filled native word*
`filledNative`.

* `signed_cap_high`: unaligned phases and `g ≤ e`: `e + a = V + q`, the zero-filled native words
  agree under the shift, and every proper port of either word in its observed window is zero.
* `signed_cap_low`: unaligned phases and `e + g ≤ V`: `e = p`, the one-filled native words agree,
  and the observed proper ports are one.
* `signed_cap_aligned`: aligned phases and either bound: the one-filled native words agree.

Equal filled cardinalities follow from agreement (`sum_shift_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

/-- A binary word on `[0, H]` that is `g`-periodic at every position whose residue is not the
variable phase `p`. -/
structure PhaseWord (g H p : ℕ) (U : ℕ → ℤ) : Prop where
  binary : ∀ x ≤ H, U x = 0 ∨ U x = 1
  periodic : ∀ x, x + g ≤ H → x % g ≠ p → U (x + g) = U x

/-- The native word of `U` with the variable residue `p` filled by the constant `c`. -/
def filledNative (U : ℕ → ℤ) (p : ℕ) (c : ℤ) (r : ℕ) : ℤ := if r = p then c else U r

/-- The two filled native words agree under the shift `u` on every residue modulo `g`. -/
def ShiftAgrees (g u : ℕ) (FS FT : ℕ → ℤ) : Prop := ∀ r < g, FT ((r + u) % g) = FS r

/-- The data of `ge:signed-cap`: the two phase words, their caps, and the one-error comparison. -/
structure SignedCapData (g m a p q u e : ℕ) (US UT : ℕ → ℤ) : Prop where
  hg : 2 ≤ g
  hm : 2 ≤ m
  ha : a < g
  hp : p ≤ a
  hq : q ≤ a
  hu : 0 < u
  huH : u < m * g + a
  he : e ≤ m * g + a - u
  src : PhaseWord g (m * g + a) p US
  tgt : PhaseWord g (m * g + a) q UT
  srcLow : US p = 0
  tgtLow : UT q = 0
  srcTop : US (m * g + p) = 1
  tgtTop : UT (m * g + q) = 1
  cmp : ∀ x ≤ m * g + a - u, UT (x + u) - US x = if x = e then 1 else 0

namespace PhaseWord

variable {g H p : ℕ} {U : ℕ → ℤ}

theorem add_mul_eq (h : PhaseWord g H p U) :
    ∀ k x, x + k * g ≤ H → x % g ≠ p → U (x + k * g) = U x := by
  intro k
  induction k with
  | zero => intro x _ _; simp
  | succ k ih =>
    intro x hx hxp
    have h1 : x + k * g + g ≤ H := by nlinarith
    have h2 : (x + k * g) % g ≠ p := by simpa using hxp
    have := h.periodic (x + k * g) h1 h2
    rw [show x + (k + 1) * g = x + k * g + g by ring, this]
    exact ih x (by nlinarith) hxp

/-- Native positions of one residue carry one value. -/
theorem native_eq (h : PhaseWord g H p U) {x y : ℕ} (hx : x ≤ H) (hy : y ≤ H)
    (hxy : x % g = y % g) (hxp : x % g ≠ p) : U x = U y := by
  rcases le_total x y with hle | hle
  · have hd : g ∣ y - x := (Nat.modEq_iff_dvd' hle).1 hxy
    obtain ⟨k, hk⟩ := hd
    have hy' : y = x + k * g := by rw [mul_comm]; omega
    rw [hy']
    exact (h.add_mul_eq k x (by rw [← hy']; exact hy) hxp).symm
  · have hd : g ∣ x - y := (Nat.modEq_iff_dvd' hle).1 hxy.symm
    obtain ⟨k, hk⟩ := hd
    have hx' : x = y + k * g := by rw [mul_comm]; omega
    rw [hx']
    exact h.add_mul_eq k y (by rw [← hx']; exact hx) (by rw [← hxy]; exact hxp)

end PhaseWord

/-- A bijective shift of the residues preserves the sum. -/
theorem sum_shift_eq {g u : ℕ} (hg : 0 < g) {F G : ℕ → ℤ} (h : ShiftAgrees g u F G) :
    ∑ r ∈ range g, G r = ∑ r ∈ range g, F r := by
  have hinj : Set.InjOn (fun r => (r + u) % g) (range g : Set ℕ) := by
    intro r hr r' hr' hrr
    simp only [coe_range, Set.mem_Iio] at hr hr'
    have : r % g = r' % g := Nat.ModEq.add_right_cancel' u hrr
    rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at this
  have himg : (range g).image (fun r => (r + u) % g) = range g := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_range.2 (Nat.mod_lt _ hg)
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ r ∈ range g, G r
      = ∑ s ∈ (range g).image (fun r => (r + u) % g), G s := by rw [himg]
    _ = ∑ r ∈ range g, G ((r + u) % g) := Finset.sum_image hinj
    _ = ∑ r ∈ range g, F r := Finset.sum_congr rfl fun r hr => h r (Finset.mem_range.1 hr)

namespace SignedCapData

variable {g m a p q u e : ℕ} {US UT : ℕ → ℤ}

/-- The observed window `V = H - u`. -/
abbrev V (_ : SignedCapData g m a p q u e US UT) : ℕ := m * g + a - u

theorem V_ge (D : SignedCapData g m a p q u e US UT) (hge : g ≤ e ∨ e + g ≤ D.V) : g ≤ D.V := by
  have := D.he
  rcases hge with h | h <;> simp only [V] at * <;> omega

theorem mod_cancel {x y : ℕ} (h : (x + u) % g = (y + u) % g) : x % g = y % g :=
  Nat.ModEq.add_right_cancel' u h

/-- A comparison between two native positions is clean when an error would repeat. -/
theorem ne_of_native (D : SignedCapData g m a p q u e US UT) (hge : g ≤ e ∨ e + g ≤ D.V)
    {x : ℕ} (hx : x ≤ D.V) (hxp : x % g ≠ p) (hxq : (x + u) % g ≠ q) : x ≠ e := by
  intro hxe
  subst hxe
  have hg := D.hg
  have hVH : D.V + u = m * g + a := by have := D.huH; have := D.he; simp only [V] at *; omega
  rcases hge with h | h
  · obtain ⟨x', rfl⟩ : ∃ x', x = x' + g := ⟨x - g, by omega⟩
    have hx' : x' ≤ D.V := by omega
    have c1 := D.cmp x' (by simpa [V] using hx')
    have c2 := D.cmp (x' + g) (by simpa [V] using hx)
    have m1 : (x' + g) % g = x' % g := Nat.add_mod_right x' g
    have p1 := D.src.periodic x' (by simp only [V] at hx; omega) (by rwa [m1] at hxp)
    have m2 : (x' + u + g) % g = (x' + u) % g := Nat.add_mod_right _ g
    have p2 := D.tgt.periodic (x' + u) (by omega) (by
      have : (x' + g + u) % g = (x' + u + g) % g := by rw [show x' + g + u = x' + u + g by ring]
      rw [this, m2] at hxq; exact hxq)
    have e1 : x' + g + u = x' + u + g := by ring
    rw [e1] at c2
    simp at c1 c2
    omega
  · have c1 := D.cmp x (by simpa [V] using hx)
    have c2 := D.cmp (x + g) (by simp only [V] at *; omega)
    have p1 := D.src.periodic x (by simp only [V] at *; omega) hxp
    have p2 := D.tgt.periodic (x + u) (by omega) hxq
    have e1 : x + g + u = x + u + g := by ring
    rw [e1] at c2
    simp at c1 c2
    omega

theorem cmp_ne (D : SignedCapData g m a p q u e US UT) {x : ℕ} (hx : x ≤ D.V) (hxe : x ≠ e) :
    UT (x + u) = US x := by
  have := D.cmp x hx
  simp [hxe] at this
  omega

theorem cmp_eq (D : SignedCapData g m a p q u e US UT) : UT (e + u) = US e + 1 := by
  have := D.cmp e D.he
  simp at this
  omega

theorem V_add (D : SignedCapData g m a p q u e US UT) : D.V + u = m * g + a := by
  have := D.huH; have := D.he; simp only [V] at *; omega

theorem mul_add_mod_of_lt (hq : q < g) : (m * g + q) % g = q := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

/-- **Signed cap lemma, high error.**  With unaligned phases and `g ≤ e`, the error is the target
terminal cap, the zero-filled native words agree under the shift, and every proper port of either
word in its observed window is zero. -/
theorem signed_cap_high (D : SignedCapData g m a p q u e US UT) (hal : (p + u) % g ≠ q)
    (hge : g ≤ e) :
    e + a = D.V + q ∧
    ShiftAgrees g u (filledNative US p 0) (filledNative UT q 0) ∧
    (∀ x ≤ D.V, x % g = p → p < x → x < m * g + p → US x = 0) ∧
    (∀ y, u ≤ y → y ≤ m * g + a → y % g = q → q < y → y < m * g + q → UT y = 0) := by
  have hg := D.hg
  have hga := D.ha
  have hpa := D.hp
  have hqa := D.hq
  have hVH := D.V_add
  have heV := D.he
  have hVe : e ≤ D.V := heV
  have hgV : g ≤ D.V := D.V_ge (Or.inl hge)
  have hclean : ∀ x, x ≤ D.V → x % g ≠ p → (x + u) % g ≠ q → x ≠ e :=
    fun x hx hp hq => D.ne_of_native (Or.inl hge) hx hp hq
  have hpV : p ≤ D.V := by omega
  have hpmod : p % g = p := Nat.mod_eq_of_lt (by omega)
  have hUp : UT (p + u) = 0 := by
    rw [D.cmp_ne hpV (by omega), D.srcLow]
  have hnatT : ∀ y, y ≤ m * g + a → y % g = (p + u) % g → UT y = 0 := by
    intro y hy hyp
    have := D.tgt.native_eq (x := p + u) (y := y) (by omega) hy hyp.symm hal
    rw [← this]; exact hUp
  have hep : e % g ≠ p := by
    intro hep
    have hee := D.cmp_eq
    have b1 := D.src.binary e (by omega)
    have b2 := D.tgt.binary (e + u) (by omega)
    have := hnatT (e + u) (by omega) (Nat.ModEq.add_right u (hep.trans hpmod.symm))
    omega
  have heq : (e + u) % g = q := by
    by_contra h
    exact hclean e hVe hep h rfl
  have hSe : US e = 0 ∧ UT (e + u) = 1 := by
    have hee := D.cmp_eq
    have b1 := D.src.binary e (by omega)
    have b2 := D.tgt.binary (e + u) (by omega)
    omega
  have hnatS : ∀ z, z ≤ m * g + a → z % g = e % g → US z = 0 := by
    intro z hz hzz
    have := D.src.native_eq (x := e) (y := z) (by omega) hz hzz.symm hep
    omega
  have hw : e + u = m * g + q := by
    have hwle : e + u ≤ m * g + q := by
      have h1 := Nat.div_add_mod (e + u) g
      rw [heq] at h1
      have hk : (e + u) / g ≤ m := by
        by_contra hc
        have : g * (m + 1) ≤ g * ((e + u) / g) := Nat.mul_le_mul_left g (by omega)
        nlinarith
      have : g * ((e + u) / g) ≤ g * m := Nat.mul_le_mul_left g hk
      nlinarith
    by_contra hne
    have hlt : e + u < m * g + q := by omega
    have hx0V : m * g + q - u ≤ D.V := by simp only [V]; omega
    have hx0e : m * g + q - u ≠ e := by omega
    have hc := D.cmp_ne hx0V hx0e
    rw [show m * g + q - u + u = m * g + q by omega, D.tgtTop] at hc
    have hmod : (m * g + q - u) % g = e % g := by
      apply mod_cancel
      rw [show m * g + q - u + u = m * g + q by omega, mul_add_mod_of_lt (by omega), heq]
    have := hnatS _ (by simp only [V] at hx0V; omega) hmod
    omega
  refine ⟨by simp only [V] at *; omega, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hrp : r = p
    · subst hrp
      simp only [filledNative, hal, eq_self, ↓reduceIte]
      exact hnatT _ (by have := Nat.mod_lt (r + u) (show 0 < g by omega); omega)
        (Nat.mod_mod _ _)
    · have hrmod : r % g = r := Nat.mod_eq_of_lt hr
      by_cases hrq : (r + u) % g = q
      · simp only [filledNative, hrq, hrp, ↓reduceIte]
        symm
        exact hnatS r (by omega) (by
          exact mod_cancel (hrq.trans heq.symm))
      · simp only [filledNative, hrq, hrp, ↓reduceIte]
        have h1 := D.tgt.native_eq (x := (r + u) % g) (y := r + u)
          (by have := Nat.mod_lt (r + u) (show 0 < g by omega); omega) (by omega)
          (Nat.mod_mod _ _) (by rwa [Nat.mod_mod])
        rw [h1]
        exact D.cmp_ne (by omega) (by omega)
  · intro x hx hxp _ _
    have hxe : x ≠ e := fun h => hep (h ▸ hxp)
    rw [← D.cmp_ne hx hxe]
    exact hnatT _ (by omega) (Nat.ModEq.add_right u (hxp.trans hpmod.symm))
  · intro y hyu hyH hyq _ hyt
    obtain ⟨x, rfl⟩ : ∃ x, y = x + u := ⟨y - u, by omega⟩
    have hxe : x ≠ e := by omega
    rw [D.cmp_ne (by simp only [V]; omega) hxe]
    exact hnatS x (by omega) (mod_cancel (hyq.trans heq.symm))

/-- **Signed cap lemma, low error.**  With unaligned phases and `e + g ≤ V`, the error is the source
initial cap, the one-filled native words agree under the shift, and every proper port of either
word in its observed window is one. -/
theorem signed_cap_low (D : SignedCapData g m a p q u e US UT) (hal : (p + u) % g ≠ q)
    (hle : e + g ≤ D.V) :
    e = p ∧
    ShiftAgrees g u (filledNative US p 1) (filledNative UT q 1) ∧
    (∀ x ≤ D.V, x % g = p → p < x → x < m * g + p → US x = 1) ∧
    (∀ y, u ≤ y → y ≤ m * g + a → y % g = q → q < y → y < m * g + q → UT y = 1) := by
  have hg := D.hg
  have hga := D.ha
  have hpa := D.hp
  have hqa := D.hq
  have hVH := D.V_add
  have hVe : e ≤ D.V := by omega
  have hgV : g ≤ D.V := D.V_ge (Or.inr hle)
  have hclean : ∀ x, x ≤ D.V → x % g ≠ p → (x + u) % g ≠ q → x ≠ e :=
    fun x hx hp hq => D.ne_of_native (Or.inr hle) hx hp hq
  have hpV : p ≤ D.V := by omega
  have hpmod : p % g = p := Nat.mod_eq_of_lt (by omega)
  have hx0V : m * g + q - u ≤ D.V := by simp only [V] at *; omega
  have hx0e : m * g + q - u ≠ e := by simp only [V] at *; omega
  have hx0u : m * g + q - u + u = m * g + q := by simp only [V] at *; omega
  have hUS1 : US (m * g + q - u) = 1 := by
    have := D.cmp_ne hx0V hx0e
    rw [hx0u, D.tgtTop] at this
    exact this.symm
  have hx0mod : (m * g + q - u + u) % g = q := by rw [hx0u]; exact mul_add_mod_of_lt (by omega)
  have hx0H : m * g + q - u ≤ m * g + a := by simp only [V] at *; omega
  have hnatS1 : ∀ z, z ≤ m * g + a → z % g = (m * g + q - u) % g → z % g ≠ p → US z = 1 := by
    intro z hz hzz hzp
    have := D.src.native_eq (x := z) (y := m * g + q - u) hz hx0H hzz hzp
    rw [this]; exact hUS1
  have hqmod : ∀ x, (x + u) % g = q → (x + u) % g = (m * g + q - u + u) % g := by
    intro x hx; rw [hx, hx0mod]
  have hep : e % g = p := by
    by_contra hep
    have hq' : (e + u) % g = q := by
      by_contra hq'
      exact hclean e (by omega) hep hq' rfl
    have h1 : e % g = (m * g + q - u) % g := mod_cancel (hqmod e hq')
    have h2 := hnatS1 e (by omega) h1 hep
    have hee := D.cmp_eq
    have b := D.tgt.binary (e + u) (by omega)
    omega
  have hpe : e = p := by
    by_contra hne
    have h1 := D.cmp_ne hpV (Ne.symm hne)
    rw [D.srcLow] at h1
    have hee := D.cmp_eq
    have b1 := D.src.binary e (by omega)
    have b2 := D.tgt.binary (e + u) (by omega)
    have h3 := D.tgt.native_eq (x := p + u) (y := e + u) (by omega) (by omega)
      (Nat.ModEq.add_right u (hpmod.trans hep.symm)) hal
    omega
  have hUp1 : UT (p + u) = 1 := by
    have h1 := D.cmp_eq
    rw [hpe, D.srcLow] at h1
    simpa using h1
  have hnatT1 : ∀ y, y ≤ m * g + a → y % g = (p + u) % g → UT y = 1 := by
    intro y hy hyp
    have := D.tgt.native_eq (x := p + u) (y := y) (by omega) hy hyp.symm hal
    rw [← this]; exact hUp1
  refine ⟨hpe, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hrp : r = p
    · subst hrp
      simp only [filledNative, hal, eq_self, ↓reduceIte]
      exact hnatT1 _ (by have := Nat.mod_lt (r + u) (show 0 < g by omega); omega)
        (Nat.mod_mod _ _)
    · have hrmod : r % g = r := Nat.mod_eq_of_lt hr
      by_cases hrq : (r + u) % g = q
      · simp only [filledNative, hrq, hrp, ↓reduceIte]
        symm
        exact hnatS1 r (by omega) (mod_cancel (hrq.trans hx0mod.symm)) (by rwa [hrmod])
      · simp only [filledNative, hrq, hrp, ↓reduceIte]
        have h1 := D.tgt.native_eq (x := (r + u) % g) (y := r + u)
          (by have := Nat.mod_lt (r + u) (show 0 < g by omega); omega) (by omega)
          (Nat.mod_mod _ _) (by rwa [Nat.mod_mod])
        rw [h1]
        exact D.cmp_ne (by omega) (by omega)
  · intro x hx hxp hpx _
    have hxe : x ≠ e := by omega
    rw [← D.cmp_ne hx hxe]
    exact hnatT1 _ (by omega) (Nat.ModEq.add_right u (hxp.trans hpmod.symm))
  · intro y hyu hyH hyq _ _
    obtain ⟨x, rfl⟩ : ∃ x, y = x + u := ⟨y - u, by omega⟩
    have hxe : x ≠ e := by
      intro h
      apply hal
      rw [← hyq, h, hpe]
    have hxp : x % g ≠ p := by
      intro h
      apply hal
      rw [← hyq]
      exact (Nat.ModEq.add_right u (h.trans hpmod.symm)).symm
    rw [D.cmp_ne (by simp only [V]; omega) hxe]
    exact hnatS1 x (by omega) (mod_cancel (hyq.trans hx0mod.symm)) hxp

/-- **Signed cap lemma, aligned phases.**  With aligned phases and either error bound, the
one-filled native words agree under the shift. -/
theorem signed_cap_aligned (D : SignedCapData g m a p q u e US UT) (hal : (p + u) % g = q)
    (hge : g ≤ e ∨ e + g ≤ D.V) :
    ShiftAgrees g u (filledNative US p 1) (filledNative UT q 1) := by
  have hg := D.hg
  have hga := D.ha
  have hpa := D.hp
  have hVH := D.V_add
  have hgV : g ≤ D.V := D.V_ge hge
  have hpmod : p % g = p := Nat.mod_eq_of_lt (by omega)
  have hVe : e ≤ D.V := D.he
  have hep : e % g = p := by
    by_contra hep
    have hq' : (e + u) % g ≠ q := by
      intro h
      apply hep
      have := mod_cancel (x := e) (y := p) (h.trans hal.symm)
      rwa [hpmod] at this
    exact D.ne_of_native hge hVe hep hq' rfl
  intro r hr
  have hrmod : r % g = r := Nat.mod_eq_of_lt hr
  by_cases hrp : r = p
  · subst hrp
    simp only [filledNative, hal, eq_self, ↓reduceIte]
  · have hrq : (r + u) % g ≠ q := by
      intro h
      apply hrp
      have := mod_cancel (x := r) (y := p) (h.trans hal.symm)
      rwa [hrmod, hpmod] at this
    simp only [filledNative, hrq, hrp, ↓reduceIte]
    have h1 := D.tgt.native_eq (x := (r + u) % g) (y := r + u)
      (by have := Nat.mod_lt (r + u) (show 0 < g by omega); omega) (by omega)
      (Nat.mod_mod _ _) (by rwa [Nat.mod_mod])
    rw [h1]
    refine D.cmp_ne (by omega) ?_
    intro h
    apply hrp
    rw [← hrmod, h, hep]

end SignedCapData

end SkewRibbonRecognition
