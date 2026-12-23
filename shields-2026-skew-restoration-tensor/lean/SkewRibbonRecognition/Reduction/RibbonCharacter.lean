-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/RibbonCharacter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/RibbonCharacter.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/RibbonCharacter.lean (dependency closure of the cell admission)
import SkewMarkedFactor.CharacterExpansion

/-!
# Ribbon character values

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): the values `χ_Q(m)` and `χ_Q(m-2, 2)` of the character of a ribbon.

For a ribbon `D` of `m` cells, the character `χ(m)` is the ribbon sign `(-1)^{rows - 1}`
(`ribbonCharacter_single`).  A ribbon has one cell on each content diagonal, so a domino whose
removal leaves a ribbon contains one of the two end diagonals; `χ(2, m-2)` is therefore a signed
sum of at most two terms (`abs_ribbonCharacter_two_le`).  The exact value
`(-1)^{rows-1} (1 - [2 is a partial sum] - [m-2 is a partial sum])` is not needed for the
nonvanishing of the domino coefficient, which only uses `|χ(m-2,2)| ≤ 2` and `|θ| < p`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor

/-- A ribbon has one cell on each content diagonal. -/
theorem ribbon_content_injOn {D : Diagram} (hD : IsRibbon D) : Set.InjOn content (D : Set _) := by
  have h1 : (D.image content).card = D.card := by
    rw [hD.2]; rfl
  exact Finset.card_image_iff.mp h1

theorem ribbon_unique_content {D : Diagram} (hD : IsRibbon D) {x y : ℤ × ℤ} (hx : x ∈ D)
    (hy : y ∈ D) (h : content x = content y) : x = y :=
  ribbon_content_injOn hD hx hy h

theorem leftRibbons_card_self {E : Diagram} :
    leftRibbons E E.card = if IsRibbon E then {E} else ∅ := by
  ext Y
  rw [mem_leftRibbons]
  split_ifs with h
  · rw [Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hc, -, -⟩
      exact Finset.eq_of_subset_of_card_le hs (by omega)
    · rintro rfl
      exact ⟨subset_rfl, rfl, h, subset_rfl, fun x hx y hy _ _ => hx⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hs, hc, hr, -⟩
    exact h (by rwa [Finset.eq_of_subset_of_card_le hs (by omega)] at hr)

/-- The character of a diagram at its own area is its ribbon sign when it is a ribbon and zero
otherwise. -/
theorem ribbonCharacter_card (E : Diagram) :
    ribbonCharacter E [E.card] = if IsRibbon E then (ribbonSign E : ℚ) else 0 := by
  rw [ribbonCharacter, leftRibbons_card_self]
  split_ifs with h
  · simp [ribbonCharacter]
  · simp

/-- **`χ_Q(m)` for a ribbon.** -/
theorem ribbonCharacter_single {D : Diagram} (hD : IsRibbon D) :
    ribbonCharacter D [D.card] = ((-1 : ℤ) ^ (numRows D - 1) : ℤ) := by
  rw [ribbonCharacter_card, if_pos hD]
  rfl

theorem abs_ribbonSign (R : Diagram) : |(ribbonSign R : ℚ)| = 1 := by
  unfold ribbonSign
  simp

theorem contents_eq_Icc {D : Diagram} (h : IsConnectedSkew D) :
    contents D = Finset.Icc (minContent D) (maxContent D) :=
  (isConnectedSkew_iff_diagonal.mp h).contents_eq

theorem mem_contents_of_mem {D : Diagram} {x : ℤ × ℤ} (hx : x ∈ D) : content x ∈ contents D :=
  Finset.mem_image_of_mem _ hx

theorem exists_mem_of_mem_contents {D : Diagram} {k : ℤ} (hk : k ∈ contents D) :
    ∃ x ∈ D, content x = k := Finset.mem_image.mp hk

/-- A domino ribbon has contents `{a, a+1}` with `a` its minimum content. -/
theorem domino_contents {R : Diagram} (hR : IsRibbon R) (hc : R.card = 2) :
    maxContent R = minContent R + 1 := by
  have h1 := span_eq_of_isConnectedSkew hR.1
  have h2 : span R = 2 := by rw [← hR.2, hc]
  rw [h2] at h1
  push_cast at h1
  omega

/-- A domino of a ribbon is determined by its minimum content. -/
theorem domino_eq_of_minContent {D R R' : Diagram} (hD : IsRibbon D) (hR : IsRibbon R)
    (hR' : IsRibbon R') (hs : R ⊆ D) (hs' : R' ⊆ D) (hc : R.card = 2) (hc' : R'.card = 2)
    (h : minContent R = minContent R') : R = R' := by
  have e1 := domino_contents hR hc
  have e2 := domino_contents hR' hc'
  have c1 := contents_eq_Icc hR.1
  have c2 := contents_eq_Icc hR'.1
  have key : ∀ {A B : Diagram}, IsRibbon A → IsRibbon B → A ⊆ D → B ⊆ D →
      contents A = contents B → A ⊆ B := by
    intro A B hA hB hAD hBD hcont x hx
    obtain ⟨y, hy, hxy⟩ := exists_mem_of_mem_contents (hcont ▸ mem_contents_of_mem hx)
    have := ribbon_unique_content hD (hAD hx) (hBD hy) hxy.symm
    rwa [this]
  have hcont : contents R = contents R' := by rw [c1, c2, e1, e2, h]
  exact Finset.Subset.antisymm (key hR hR' hs hs' hcont) (key hR' hR hs' hs hcont.symm)

/-- A domino of a ribbon whose removal leaves a ribbon sits at an end of the ribbon. -/
theorem domino_at_end {D R : Diagram} (hD : IsRibbon D) (hR : IsRibbon R) (hs : R ⊆ D)
    (hc : R.card = 2) (hE : IsRibbon (D \ R)) :
    minContent R = minContent D ∨ minContent R = maxContent D - 1 := by
  have e1 := domino_contents hR hc
  have cD := contents_eq_Icc hD.1
  have cE := contents_eq_Icc hE.1
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hDne : D.Nonempty := hD.1.2.1
  have hlo : minContent D ≤ minContent R := by
    obtain ⟨x, hx, hxc⟩ := exists_mem_of_mem_contents (minContent_mem hRne : minContent R ∈ contents R)
    have := minContent_le (mem_contents_of_mem (hs hx) : content x ∈ contents D)
    omega
  have hhi : maxContent R ≤ maxContent D := by
    obtain ⟨x, hx, hxc⟩ := exists_mem_of_mem_contents (maxContent_mem hRne : maxContent R ∈ contents R)
    have := le_maxContent (mem_contents_of_mem (hs hx) : content x ∈ contents D)
    omega
  by_contra hno
  push Not at hno
  have hl : minContent D < minContent R := lt_of_le_of_ne hlo (Ne.symm hno.1)
  have hh : maxContent R < maxContent D := by omega
  -- the extreme contents of D survive in D \ R
  have hlo' : minContent D ∈ contents (D \ R) := by
    obtain ⟨x, hx, hxc⟩ := exists_mem_of_mem_contents (minContent_mem hDne : minContent D ∈ contents D)
    refine hxc ▸ mem_contents_of_mem (Finset.mem_sdiff.mpr ⟨hx, fun hxR => ?_⟩)
    have := minContent_le (mem_contents_of_mem hxR : content x ∈ contents R)
    omega
  have hhi' : maxContent D ∈ contents (D \ R) := by
    obtain ⟨x, hx, hxc⟩ := exists_mem_of_mem_contents (maxContent_mem hDne : maxContent D ∈ contents D)
    refine hxc ▸ mem_contents_of_mem (Finset.mem_sdiff.mpr ⟨hx, fun hxR => ?_⟩)
    have := le_maxContent (mem_contents_of_mem hxR : content x ∈ contents R)
    omega
  have hmid : minContent R ∈ contents (D \ R) := by
    rw [cE, Finset.mem_Icc]
    rw [cE, Finset.mem_Icc] at hlo' hhi'
    omega
  obtain ⟨z, hz, hzc⟩ := exists_mem_of_mem_contents hmid
  obtain ⟨y, hy, hyc⟩ := exists_mem_of_mem_contents (minContent_mem hRne : minContent R ∈ contents R)
  have hz' := Finset.mem_sdiff.mp hz
  have := ribbon_unique_content hD hz'.1 (hs hy) (by rw [hzc, hyc])
  exact hz'.2 (this ▸ hy)

/-- At most two dominoes of a ribbon can be removed on the left leaving a ribbon. -/
theorem card_removable_dominoes_le {D : Diagram} (hD : IsRibbon D) :
    ((leftRibbons D 2).filter fun R => IsRibbon (D \ R)).card ≤ 2 := by
  classical
  have hmem : ∀ R ∈ (leftRibbons D 2).filter fun R => IsRibbon (D \ R),
      R ⊆ D ∧ R.card = 2 ∧ IsRibbon R ∧ IsRibbon (D \ R) := by
    intro R hR
    rw [Finset.mem_filter, mem_leftRibbons] at hR
    exact ⟨hR.1.1, hR.1.2.1, hR.1.2.2.1, hR.2⟩
  have h := Finset.card_le_card_of_injOn (s := (leftRibbons D 2).filter fun R => IsRibbon (D \ R))
    (t := ({minContent D, maxContent D - 1} : Finset ℤ)) minContent
    (fun R hR => by
      obtain ⟨hs, hc, hrib, hE⟩ := hmem R hR
      rcases domino_at_end hD hrib hs hc hE with h | h <;> simp [h])
    (fun R hR R' hR' h => by
      obtain ⟨hs, hc, hrib, -⟩ := hmem R hR
      obtain ⟨hs', hc', hrib', -⟩ := hmem R' hR'
      exact domino_eq_of_minContent hD hrib hrib' hs hs' hc hc' h)
  exact h.trans (Finset.card_le_two)

/-- **`|χ_Q(2, m-2)| ≤ 2` for a ribbon of `m ≥ 3` cells**; by the commutation of the Hall
derivatives this is also the bound for `χ_Q(m-2, 2)`. -/
theorem abs_ribbonCharacter_two_le {D : Diagram} {k : ℕ} (hD : IsRibbon D) (hk : D.card = k + 2) :
    |ribbonCharacter D [2, k]| ≤ 2 := by
  classical
  rw [ribbonCharacter]
  have h1 : ∀ R ∈ leftRibbons D 2, |(ribbonSign R : ℚ) * ribbonCharacter (D \ R) [k]| ≤
      if IsRibbon (D \ R) then 1 else 0 := by
    intro R hR
    rw [mem_leftRibbons] at hR
    have hc : (D \ R).card = k := by
      rw [Finset.card_sdiff_of_subset hR.1, hk, hR.2.1]; omega
    rw [← hc, ribbonCharacter_card, abs_mul, abs_ribbonSign, one_mul]
    split_ifs with h
    · rw [abs_ribbonSign]
    · simp
  calc |∑ R ∈ leftRibbons D 2, (ribbonSign R : ℚ) * ribbonCharacter (D \ R) [k]|
      ≤ ∑ R ∈ leftRibbons D 2, |(ribbonSign R : ℚ) * ribbonCharacter (D \ R) [k]| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ R ∈ leftRibbons D 2, (if IsRibbon (D \ R) then (1 : ℚ) else 0) :=
        Finset.sum_le_sum h1
    _ = (((leftRibbons D 2).filter fun R => IsRibbon (D \ R)).card : ℚ) := by
        rw [Finset.sum_boole]
    _ ≤ 2 := by exact_mod_cast card_removable_dominoes_le hD

end SkewRibbonRecognition
