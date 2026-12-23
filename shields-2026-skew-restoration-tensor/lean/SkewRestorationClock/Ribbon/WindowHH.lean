/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowHH.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowDet
import SkewRestorationClock.Ribbon.BoardColor

/-!
# The reduced relation of a window of a Jacobi--Trudi system

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "The entry from `x_{i-1}` to `x_i + b`, including
the first forcing entry, is monic in `h_{b+x_i-x_{i-1}}` with only lower letters elsewhere."

`window_relation_hh` specializes `window_relation_blocks` to a matrix with entries
`h_{rv r - cv c}` over positions `rv`, `cv`: the blocks are ordered by both positions, the seat
columns are the unique minima of their blocks in the column position, the seat row `rκ` the unique
maximum in the row position, and the span of the right seat block is `b = rv rκ - cv cκ`.  The
inverse `Lm` of the system supplies the invertibility of the eliminated square
(`window_det_ne_zero`), which with the freeness of the seat fibers gives `hseat`; the letters
below `h_j`, `j = rv rκ - cv cl`, come from the positions.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators Matrix

section HH

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The matrix with entries `h_{rv r - cv c}`. -/
noncomputable def hhMat (rv cv : α → ℕ) : Matrix α α Lambda :=
  Matrix.of fun r c => hh ((rv r : ℤ) - (cv c : ℤ))

theorem hhMat_apply (rv cv : α → ℕ) (r c : α) : hhMat rv cv r c = hh ((rv r : ℤ) - (cv c : ℤ)) :=
  rfl

theorem hh_vars_lt {t : ℤ} {j : ℕ+} (ht : t < j) {k : ℕ+} (hk : k ∈ (hh t).vars) : k < j := by
  have hmem := hh_mem_le t ((j : ℕ) - 1) (by have := j.pos; omega)
  have := MvPolynomial.mem_supported.mp hmem (by exact hk)
  have hp : 0 < (j : ℕ) := j.pos
  exact PNat.coe_lt_coe _ _ |>.mp (by
    have h3 : (k : ℕ) ≤ (j : ℕ) - 1 := this
    omega)

theorem hh_free_of_lt {t : ℤ} {b : ℕ+} (ht : t < b) : b ∉ (hh t).vars := by
  have := hh_mem_supported t b (by omega)
  exact notMem_vars_of_mem_supported this

/-- **The reduced relation of a window of a Jacobi--Trudi system.** -/
theorem window_relation_hh {b j : ℕ+} {c₀ : KK} (hc₀ : c₀ ∈ lowSub b j) (hjb : j ≠ b)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c₀ p)
    (blk rv cv : α → ℕ)
    (hcut : ∀ r s, blk r < blk s → rv r < cv s)
    (hcutc : ∀ r s, blk r < blk s → cv r < cv s) (hcutr : ∀ r s, blk r < blk s → rv r < rv s)
    (u f : α → LambdaField)
    (hsolve : ∀ r, ∑ c, algebraMap Lambda LambdaField (hhMat rv cv r c) * u c = f r)
    (Lm : Matrix α α LambdaField)
    (hLM : (hhMat rv cv).map (algebraMap Lambda LambdaField) * Lm = 1)
    (hLlow : ∀ c r, blk c < blk r → Lm c r = 0)
    {lo hi : ℕ} (W : Finset α) (hW : ∀ c, c ∈ W ↔ lo ≤ blk c ∧ blk c ≤ hi)
    (cl cκ rl rκ : α) (hlo : blk cl = lo) (hhi : blk rκ = hi) (hlκ' : blk cl < blk cκ)
    (hκr : blk cκ = blk rκ) (hbl : blk cl = blk rl) (hrne : rl ≠ rκ)
    (τ : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} ≃
      {x // x ∈ W.filter fun x => x ≠ rl ∧ x ≠ rκ})
    (hτ : ∀ x, blk (τ x).1 = blk x.1)
    (hjdef : (j : ℕ) + cv cl = rv rκ)
    (hminl : ∀ c, blk c = blk cl → cv cl ≤ cv c ∧ (cv c = cv cl → c = cl))
    (hmaxκ : ∀ r, blk r = blk rκ → rv r ≤ rv rκ ∧ (rv r = rv rκ → r = rκ))
    (hminκ : ∀ c, blk c = blk cκ → cv cκ ≤ cv c ∧ (cv c = cv cκ → c = cκ))
    (hspan : rv rκ = cv cκ + (b : ℕ))
    (hfreeL : ∀ r c, blk r = blk cl → blk c = blk cl → r ≠ rl → c ≠ cl → rv r < cv c + (b : ℕ))
    (hfull : ∀ k, lo ≤ k → k ≤ hi → k ≠ blk cl → k ≠ blk cκ → (∃ c, blk c = k) →
      evalAt b c₀ ((hhMat rv cv).toSquareBlock blk k).det ≠ 0)
    (hLl : Lm cl rl ≠ 0)
    (hext : ι (Lm cκ rκ) = HahnSeries.single (-1 : ℤ) (1 : KK)) {a : ℤ}
    (hFr : PoleLE (ι (f rκ - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo),
      algebraMap Lambda LambdaField (hhMat rv cv rκ c) * u c)) a)
    (hFE : ∀ e : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ},
      PoleLE (ι (f (τ e).1 - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo),
        algebraMap Lambda LambdaField (hhMat rv cv (τ e).1 c) * u c)) a) :
    ∃ s g : LaurentSeries KK,
      (∃ σ : PowerSeries KK, s = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ) ∧
      PoleLE g a ∧ s * ι (u cl) + HahnSeries.single (1 : ℤ) (1 : KK) * ι (u cκ) = g := by
  classical
  set φ := algebraMap Lambda LambdaField with hφ
  have hlow : ∀ r c, blk r < blk c → hhMat rv cv r c = 0 := fun r c h => by
    rw [hhMat_apply]; exact hh_of_neg (by have := hcut r c h; omega)
  have hmemW := hW
  have hMLm : Lm * (hhMat rv cv).map φ = 1 := mul_eq_one_comm.mp hLM
  -- ordering on the window
  have hcl_le : ∀ c, lo ≤ blk c → cv cl ≤ cv c ∧ (cv c = cv cl → c = cl) := by
    intro c hc
    rcases (show blk cl = blk c ∨ blk cl < blk c by omega) with h | h
    · exact hminl c h.symm
    · exact ⟨(hcutc _ _ h).le, fun h' => absurd h' (hcutc _ _ h).ne'⟩
  have hrκ_le : ∀ r, blk r ≤ hi → rv r ≤ rv rκ ∧ (rv r = rv rκ → r = rκ) := by
    intro r hr
    rcases (show blk r = blk rκ ∨ blk r < blk rκ by omega) with h | h
    · exact hmaxκ r h
    · exact ⟨(hcutr _ _ h).le, fun h' => absurd h' (hcutr _ _ h).ne⟩
  -- `τ` as a pair of maps
  let κ' : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} → α := fun x => x.1
  let ρ : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} → α := fun x => (τ x).1
  have hmemE : ∀ x : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ},
      lo ≤ blk x.1 ∧ blk x.1 ≤ hi ∧ x.1 ≠ cl ∧ x.1 ≠ cκ := fun x => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp x.2
    exact ⟨((hmemW _).mp h1).1, ((hmemW _).mp h1).2, h2, h3⟩
  have hmemR : ∀ x : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ},
      lo ≤ blk (τ x).1 ∧ blk (τ x).1 ≤ hi ∧ (τ x).1 ≠ rl ∧ (τ x).1 ≠ rκ := fun x => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp (τ x).2
    exact ⟨((hmemW _).mp h1).1, ((hmemW _).mp h1).2, h2, h3⟩
  have hκrange : ∀ c, (lo ≤ blk c ∧ blk c ≤ hi ∧ c ≠ cl ∧ c ≠ cκ) ↔ ∃ x, κ' x = c := by
    intro c
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨c, Finset.mem_filter.mpr ⟨(hmemW c).mpr ⟨h1, h2⟩, h3, h4⟩⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact hmemE x
  have hρrange : ∀ r, (lo ≤ blk r ∧ blk r ≤ hi ∧ r ≠ rl ∧ r ≠ rκ) ↔ ∃ x, ρ x = r := by
    intro r
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨τ.symm ⟨r, Finset.mem_filter.mpr ⟨(hmemW r).mpr ⟨h1, h2⟩, h3, h4⟩⟩, by simp [ρ]⟩
    · rintro ⟨x, rfl⟩; exact hmemR x
  have hκinj : Function.Injective κ' := Subtype.val_injective
  have hρinj : Function.Injective ρ := fun x y h => τ.injective (Subtype.ext h)
  -- the extreme entry is nonzero
  have hLκ : Lm cκ rκ ≠ 0 := fun h0 => by
    have := hext; rw [h0, map_zero] at this
    have h1 := congrArg (fun x : LaurentSeries KK => x.coeff (-1)) this
    simp at h1
  have hlowφ : ∀ r c, blk r < blk c → (hhMat rv cv).map φ r c = 0 := fun r c h => by
    rw [Matrix.map_apply, hlow r c h, map_zero]
  have hlκ : blk cl < blk rκ := by omega
  have hDK := window_det_ne_zero blk ((hhMat rv cv).map φ) Lm hMLm hlowφ hLlow (lo := lo) (hi := hi)
    cl cκ rl rκ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    hlκ hrne hLl hLκ κ' ρ hκinj hρinj hκrange hρrange
  have hD : (Matrix.of fun x y : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} =>
      hhMat rv cv (τ x).1 y.1).det ≠ 0 := by
    intro h0
    apply hDK
    have e1 : (Matrix.of fun e e' => ((hhMat rv cv).map φ) (ρ e) (κ' e')) =
        (Matrix.of fun x y : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} =>
          hhMat rv cv (τ x).1 y.1).map φ := rfl
    rw [e1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hjpos : (j : ℤ) = (rv rκ : ℤ) - cv cl := by omega
  refine window_relation_blocks hc₀ hjb ι hι blk (hhMat rv cv) hlow u f hsolve W hW cl cκ rl rκ
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by intro h; subst h; omega)
    hbl hκr τ hτ ?_ ?_ hfull ?_ (fun c => Lm c rκ) ?_ ?_ ?_ hext hFr hFE
  · -- the corner is `h_j`
    rw [hhMat_apply, ← hjpos]
    exact hh_pnat j
  · intro r c hr1 hr2 hc1 hc2 hne k hk
    rw [hhMat_apply] at hk
    refine hh_vars_lt ?_ hk
    obtain ⟨h1, h2⟩ := hrκ_le r hr2
    obtain ⟨h3, h4⟩ := hcl_le c hc1
    by_cases hr : r = rκ
    · have hc : c ≠ cl := fun h => hne ⟨hr, h⟩
      have : cv cl < cv c := lt_of_le_of_ne h3 (fun h => hc (h4 h.symm))
      omega
    · have : rv r < rv rκ := lt_of_le_of_ne h1 (fun h => hr (h2 h))
      omega
  · intro k hk
    refine evalAt_det_fiber_of_det b c₀
      (Matrix.of fun x y : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} =>
        hhMat rv cv (τ x).1 y.1) (fun x => blk x.1) (fun x y h => ?_) hD k ?_
    · show hhMat rv cv (τ x).1 y.1 = 0
      exact hlow _ _ (by rw [hτ]; exact h)
    · intro x y hx hy
      show b ∉ (hhMat rv cv (τ x).1 y.1).vars
      rw [hhMat_apply]
      refine hh_free_of_lt ?_
      have hτx := hτ x
      obtain ⟨-, -, hx3, hx4⟩ := hmemR x
      obtain ⟨-, -, hy3, hy4⟩ := hmemE y
      rcases hk with rfl | rfl
      · have := hfreeL (τ x).1 y.1 (by rw [hτx]; exact hx) hy hx3 hy3
        omega
      · obtain ⟨h1, h2⟩ := hmaxκ (τ x).1 (by rw [hτx, hx, hκr])
        obtain ⟨h3, h4⟩ := hminκ y.1 hy
        have hr : rv (τ x).1 < rv rκ := lt_of_le_of_ne h1 (fun h => hx4 (h2 h))
        have hc : cv cκ < cv y.1 := lt_of_le_of_ne h3 (fun h => hy4 (h4 h.symm))
        omega
  · intro r
    have := congrFun (congrFun hLM r) rκ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · intro c hc; exact hLlow c rκ (by omega)
  · exact hLlow cl rκ hlκ

/-- **The pole order of the forcing seen by a window.**  If the unknowns of the earlier blocks have
pole order at most `a` and the forcing vanishes at the row, the forcing of the window at that row
has pole order at most `a`. -/
theorem forcing_poleLE (ι : LambdaField →+* LaurentSeries KK)
    (hreg : ∀ p : Lambda, Regular (ι (algebraMap Lambda LambdaField p))) (blk rv cv : α → ℕ)
    (u f : α → LambdaField) {lo : ℕ} {a : ℤ} (hu : ∀ c, blk c < lo → PoleLE (ι (u c)) a) (r : α)
    (hfr : f r = 0) :
    PoleLE (ι (f r - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo),
      algebraMap Lambda LambdaField (hhMat rv cv r c) * u c)) a := by
  rw [hfr, map_sub, map_zero, map_sum]
  refine PoleLE.sub (PoleLE.zero a) (PoleLE.sum _ _ fun c hc => ?_)
  rw [map_mul]
  exact PoleLE.mul_regular (hreg _) (hu c (Finset.mem_filter.mp hc).2)

end HH

end SkewRestorationClock.Ribbon
